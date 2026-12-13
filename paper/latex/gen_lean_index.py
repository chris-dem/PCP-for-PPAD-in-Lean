"""Keep the paper and the Lean library in step, in both directions.

Lean side. Every Lean declaration that belongs to a statement of the paper ends its
docstring with a line
    Paper: `lem:replica-contraction`, `lem:coarse-sync`.
naming the LaTeX labels of those statements. This script appends, below that line,
links to the statements' numbers and pages in the PDF (read from main.aux), e.g.
    [Lemma 6.1 (Replica contraction), p. 22](file:///.../PCP-for-PPAD-readable.pdf#page=22)
Auxiliary declarations are `lemma`s, or say `Auxiliary.` in their docstring, and
carry no `Paper:` line.

Paper side. Every numbered statement (theorem, lemma, proposition, corollary,
definition, example) is followed by exactly one of
    \\lean[note]{Name1,Name2,...}   checked in Lean by these declarations
    \\notformalized{reason}         no Lean counterpart, for this reason
before the next statement or section.

The script writes
    lean-index.tex         one \\leandecl per declaration (used by \\ld and \\lean)
    lean-index-table.tex   the rows of the appendix "Index of Lean declarations"
    lean-status-table.tex  the rows of the status table in "What is machine-checked"
and rewrites the PDF links in the Lean docstrings.

Usage, from paper/latex:
    python3 gen_lean_index.py            regenerate everything, then report problems
    python3 gen_lean_index.py --check    change nothing; exit 1 if anything is out of
                                         date or any correspondence check fails
    --base-url URL                       link to URL instead of the local PDF (e.g. the
                                         PDF on GitHub once the repository is pushed)
Workflow: edit -> latexmk -pdf main.tex -> gen_lean_index.py -> latexmk -> --check.
"""
import argparse
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, "..", ".."))
LIB = "PcpForPpadFormalizationAndCleanup"
PREFIX = "PcpForPpad."
PDF = os.path.join(ROOT, "paper", "PCP-for-PPAD-readable.pdf")

ENVS = ("theorem", "lemma", "proposition", "corollary", "definition", "example")
ENV_KIND = {"theorem": "Theorem", "lemma": "Lemma", "proposition": "Proposition",
            "corollary": "Corollary", "definition": "Definition", "example": "Example"}
ANCHOR_KIND = dict(ENV_KIND, table="Table", equation="Eq.", section="Section",
                   subsection="Section", appendix="Appendix", figure="Figure")
LABEL_KIND = {"lem": "Lemma", "thm": "Theorem", "def": "Definition", "tab": "Table",
              "eq": "Eq.", "fig": "Figure", "sec": "Section", "cor": "Corollary",
              "ex": "Example", "prop": "Proposition"}

DECL = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:noncomputable |private |protected )*"
                  r"(theorem|lemma|def|structure|inductive|abbrev|instance) ([^\s:({\[]+)")
NS = re.compile(r"^\s*namespace (\S+)")
SEC = re.compile(r"^\s*section(?: (\S+))?\s*$")
END = re.compile(r"^\s*end(?: (\S+))?\s*$")
TAG = re.compile(r"Paper:((?:\s*`[^`]+`,?)+)")


def tex_name(s):
    return s.replace("_", r"\_\allowbreak{}").replace(".", r".\allowbreak{}")


# --------------------------------------------------------------------------- Lean

def lean_files():
    out = []
    for dirpath, _, files in os.walk(os.path.join(ROOT, LIB)):
        for f in sorted(files):
            if f.endswith(".lean"):
                path = os.path.join(dirpath, f)
                out.append((path, os.path.relpath(path, ROOT)))
    return sorted(out, key=lambda t: t[1])


def scan(text, rel):
    out = []
    stack = []
    lines = text.split("\n")
    doc = []
    in_doc = False
    for i, line in enumerate(lines, start=1):
        if "/--" in line:
            in_doc, doc = True, []
        if in_doc:
            doc.append(line)
            if "-/" in line:
                in_doc = False
            continue
        if m := NS.match(line):
            stack.append(("ns", m.group(1)))
        elif m := SEC.match(line):
            stack.append(("sec", m.group(1)))
        elif m := END.match(line):
            if stack:
                stack.pop()
        elif m := DECL.match(line):
            ns = ".".join(n for k, n in stack if k == "ns")
            full = (ns + "." if ns else "") + m.group(2)
            key = full[len(PREFIX):] if full.startswith(PREFIX) else full
            text_doc = " ".join(doc)
            labels = []
            if "Paper:" in text_doc:
                first = text_doc.split("Paper:", 1)[1].split("[", 1)[0]
                labels = re.findall(r"`([^`]+)`", first)
            out.append(dict(key=key, kind=m.group(1), file=rel, line=i, labels=labels,
                            aux="Auxiliary." in text_doc, has_doc=bool(doc)))
            doc = []
        elif line.strip() and not line.startswith(" "):
            doc = [] if not line.startswith("@[") else doc
    return out


def clean_title(t):
    t = t.replace(r"\leanmark", "").replace(r"\EOL{}", "End-of-Line")
    t = re.sub(r"\\(?:textsc|emph|textbf|mathrm)\{([^}]*)\}", r"\1", t)
    t = t.replace("$", "").replace("~", " ").replace("{", "").replace("}", "")
    t = re.sub(r"\\[a-zA-Z]+\s*", "", t)
    t = re.sub(r"\s+", " ", t).strip().rstrip(";,")
    return t


def rewrite_docstrings(text, aux, titles, kinds, url):
    """Regenerate the links below every `Paper:` line of a Lean file."""
    def repl(m):
        block = m.group(1)
        if "Paper:" not in block:
            return m.group(0)
        head, tail = block.split("Paper:", 1)
        first = tail.split("\n\n", 1)[0].split("[", 1)[0]
        labels = re.findall(r"`([^`]+)`", first)
        new = "Paper: " + ", ".join("`%s`" % l for l in labels) + "."
        links = []
        for l in labels:
            if l not in aux:
                continue
            num, page, anchor = aux[l]
            kind = kinds.get(l) or LABEL_KIND.get(l.split(":")[0]) or \
                ANCHOR_KIND.get(anchor.split(".")[0], "")
            name = "%s (%s)" % (kind, num) if kind == "Eq." else "%s %s" % (kind, num)
            if l in titles and titles[l]:
                name += " (%s)" % titles[l]
            links.append("[%s, p. %s](%s#page=%s)" % (name, page, url, page))
        if links:
            new += "\n\n" + "\n".join(links)
        return "/--" + head + new + " -/"
    return re.sub(r"/--(?!-)(.*?)\s*-/", repl, text, flags=re.S)


# ---------------------------------------------------------------------------- TeX

def strip_comments(s):
    return re.sub(r"(?<!\\)%.*", "", s)


def expand(name):
    path = os.path.join(HERE, name if name.endswith(".tex") else name + ".tex")
    s = strip_comments(open(path, encoding="utf-8").read())
    def sub(m):
        n = m.group(1)
        if n in ("lean-index", "lean-index-table", "lean-status-table"):
            return ""
        return expand(n)
    return re.sub(r"\\input\{([^}]+)\}", sub, s)


def read_group(s, i, op="{", cl="}"):
    """s[i] == op; return (content, index after the closing bracket)."""
    assert s[i] == op, (s[i:i + 40])
    depth, j = 0, i
    brace = 0
    while True:
        c = s[j]
        if op == "[":
            if c == "{":
                brace += 1
            elif c == "}":
                brace -= 1
            elif c == "[" and brace == 0:
                depth += 1
            elif c == "]" and brace == 0:
                depth -= 1
                if depth == 0:
                    return s[i + 1:j], j + 1
        else:
            if c == "{":
                depth += 1
            elif c == "}":
                depth -= 1
                if depth == 0:
                    return s[i + 1:j], j + 1
        j += 1


def parse_tex():
    doc = expand("main")
    doc = doc[doc.index(r"\begin{document}"):]
    stmts = []
    begin = re.compile(r"\\begin\{(%s)\}" % "|".join(ENVS))
    boundary = re.compile(r"\\begin\{(%s)\}|\\section\*?\{|\\part\{|\\appendix" % "|".join(ENVS))
    secs = []
    for m in re.finditer(r"\\section\{", doc):
        title, j = read_group(doc, m.end() - 1)
        lm = re.match(r"\s*\\label\{([^}]+)\}", doc[j:])
        secs.append((m.start(), lm.group(1) if lm else None, title))
    for m in begin.finditer(doc):
        env = m.group(1)
        j = m.end()
        title = ""
        if doc[j] == "[":
            title, j = read_group(doc, j, "[", "]")
        lm = re.match(r"\s*\\label\{([^}]+)\}", doc[j:])
        label = lm.group(1) if lm else None
        end = doc.index(r"\end{%s}" % env, j) + len(r"\end{%s}" % env)
        nxt = boundary.search(doc, end)
        zone = doc[end:nxt.start() if nxt else len(doc)]
        sec = None
        for pos, sl, st in secs:
            if pos < m.start():
                sec = (sl, st)
        stmts.append(dict(env=env, title=title, label=label, start=m.start(), end=end,
                          zone_end=nxt.start() if nxt else len(doc), boxes=parse_boxes(zone),
                          sec=sec))
    all_boxes = parse_boxes(doc)
    labels = set(re.findall(r"\\label\{([^}]+)\}", doc))
    lds = set(re.findall(r"\\ld\{([^}]+)\}", doc))
    return doc, stmts, all_boxes, labels, lds


def parse_boxes(s):
    """Every \\lean[note]{names} and \\notformalized{reason} in s, with positions."""
    out = []
    for m in re.finditer(r"\\lean(?![a-zA-Z])|\\notformalized(?![a-zA-Z])", s):
        j = m.end()
        while j < len(s) and s[j] in " \n":
            j += 1
        if m.group(0) == r"\lean":
            note = ""
            if s[j] == "[":
                note, j = read_group(s, j, "[", "]")
            names, j = read_group(s, j)
            out.append(dict(kind="lean", note=note.strip(), pos=m.start(),
                            names=[n.strip() for n in names.split(",") if n.strip()]))
        else:
            reason, j = read_group(s, j)
            out.append(dict(kind="not", note=reason.strip(), pos=m.start(), names=[]))
    return out


def parse_aux():
    path = os.path.join(HERE, "main.aux")
    aux = {}
    if not os.path.exists(path):
        return aux
    s = open(path, encoding="utf-8", errors="replace").read()
    for m in re.finditer(r"\\newlabel\{", s):
        label, j = read_group(s, m.end() - 1)
        if s[j] != "{":
            continue
        body, _ = read_group(s, j)
        parts, k = [], 0
        while k < len(body) and len(parts) < 4:
            if body[k] == "{":
                g, k = read_group(body, k)
                parts.append(g)
            else:
                k += 1
        if len(parts) >= 4:
            aux[label] = (parts[0], parts[1], parts[3])
    return aux


# ------------------------------------------------------------------------- output

def gen_index(decls):
    out = ["% Generated by gen_lean_index.py -- do not edit.",
           "\\providecommand{\\leanroot}{%s}" % ROOT]
    for d in decls:
        out.append("\\leandecl{%s}{%s}{%d}{%s}{%s}"
                   % (d["key"], d["file"], d["line"], d["kind"], tex_name(d["key"])))
    return "\n".join(out) + "\n"


def gen_index_table(decls):
    out = ["% Generated by gen_lean_index.py -- do not edit."]
    cur = None
    for d in decls:
        if d["file"] != cur:
            cur = d["file"]
            out.append("\\multicolumn{4}{@{}l}{\\leanfilehead{%s}{%s}}\\\\"
                       % (cur, tex_name(cur[len(LIB) + 1:])))
        refs = ", ".join(
            ("\\eqref{%s}" if l.startswith("eq:") else LABEL_KIND.get(l.split(":")[0], "")
             + "~\\ref{%s}") % l for l in d["labels"])
        out.append("\\leanindexrow{%s}{%s}{%s}\\\\" % (d["key"], d["kind"], refs))
    return "\n".join(out) + "\n"


def gen_status_table(stmts):
    out = ["% Generated by gen_lean_index.py -- do not edit."]
    cur = None
    for st in stmts:
        if not st["label"]:
            continue
        if st["sec"] and st["sec"] != cur:
            cur = st["sec"]
            out.append("\\multicolumn{3}{@{}l}{\\rule{0pt}{2.4ex}\\textit{\\S\\ref{%s} %s}}\\\\"
                       % (cur[0], cur[1]))
        lean = [b for b in st["boxes"] if b["kind"] == "lean"]
        notf = [b for b in st["boxes"] if b["kind"] == "not"]
        if lean:
            names = [n for b in lean for n in b["names"]]
            cell = ", ".join("\\ld{%s}" % n for n in names)
            notes = " ".join(b["note"] for b in lean if b["note"])
            if st["env"] == "definition":
                status = "Defined" if not notes else "Defined, with limits"
            else:
                status = "Proved" if not notes else "Proved, in part or under hypotheses"
        elif notf:
            cell, notes, status = "---", " ".join(b["note"] for b in notf), "Not formalized"
        else:
            cell, notes, status = "---", "", "MISSING"
        title = st["title"].replace(r"\leanmark", "")
        out.append("\\statusrow{%s}{%s}{%s}{%s}{%s}{%s}\\\\"
                   % (st["label"], ENV_KIND[st["env"]], title, cell, status, notes))
    return "\n".join(out) + "\n"


# ------------------------------------------------------------------------- checks

def checks(decls, lean_texts, stmts, all_boxes, labels, lds):
    errors = []
    by_key = {d["key"]: d for d in decls}
    in_zone = set()
    boxed = set()
    for st in stmts:
        name = "%s %s" % (ENV_KIND[st["env"]], st["label"] or "(%s)" % st["title"][:40])
        if not st["label"]:
            errors.append("%s has no \\label" % name)
            continue
        kinds = {b["kind"] for b in st["boxes"]}
        if not kinds:
            errors.append("%s has neither \\lean nor \\notformalized" % name)
        if kinds == {"lean", "not"}:
            errors.append("%s has both \\lean and \\notformalized" % name)
        for b in st["boxes"]:
            in_zone.add((b["kind"], b["note"], tuple(b["names"])))
            for n in b["names"]:
                boxed.add(n)
                if n not in by_key:
                    errors.append("%s: box names unknown declaration %s" % (name, n))
                elif st["label"] not in by_key[n]["labels"]:
                    errors.append("%s: %s's Paper: line omits %s" % (name, n, st["label"]))
    for b in all_boxes:
        if (b["kind"], b["note"], tuple(b["names"])) not in in_zone:
            errors.append("a \\%s box is not after any statement: %s"
                          % ("lean" if b["kind"] == "lean" else "notformalized",
                             ",".join(b["names"]) or b["note"][:50]))
    for d in decls:
        where = "%s:%d %s" % (d["file"], d["line"], d["key"])
        if d["kind"] == "lemma":
            if d["labels"]:
                errors.append("%s is a lemma (helper) but has a Paper: line" % where)
            continue
        if not d["labels"] and not d["aux"]:
            errors.append("%s has no Paper: line and is not marked Auxiliary." % where)
        for l in d["labels"]:
            if l not in labels:
                errors.append("%s cites unknown label %s" % (where, l))
        if d["labels"] and d["key"] not in boxed and d["key"] not in lds:
            errors.append("%s has a Paper: line but no box or \\ld mentions it" % where)
    for rel, text in lean_texts.items():
        code = re.sub(r"/-.*?-/", "", text, flags=re.S)
        code = re.sub(r"--.*", "", code)
        if re.search(r"\bsorry\b", code):
            errors.append("%s contains sorry" % rel)
    return errors


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--base-url", default="file://" + PDF)
    args = ap.parse_args()

    doc, stmts, all_boxes, labels, lds = parse_tex()
    aux = parse_aux()
    titles = {st["label"]: clean_title(st["title"]) for st in stmts if st["label"]}
    kinds = {st["label"]: ENV_KIND[st["env"]] for st in stmts if st["label"]}

    changes = []
    lean_texts = {}
    decls = []
    for path, rel in lean_files():
        old = open(path, encoding="utf-8").read()
        new = rewrite_docstrings(old, aux, titles, kinds, args.base_url)
        if new != old:
            changes.append(rel)
            if not args.check:
                open(path, "w", encoding="utf-8").write(new)
        lean_texts[rel] = new
        decls += scan(new, rel)
    decls.sort(key=lambda d: (d["file"], d["line"]))

    outputs = {"lean-index.tex": gen_index(decls),
               "lean-index-table.tex": gen_index_table(decls),
               "lean-status-table.tex": gen_status_table(stmts)}
    for name, content in outputs.items():
        path = os.path.join(HERE, name)
        old = open(path, encoding="utf-8").read() if os.path.exists(path) else None
        if old != content:
            changes.append("paper/latex/" + name)
            if not args.check:
                open(path, "w", encoding="utf-8").write(content)

    errors = checks(decls, lean_texts, stmts, all_boxes, labels, lds)
    missing_aux = sorted({l for d in decls for l in d["labels"] if l not in aux})
    n_lean = sum(1 for st in stmts if any(b["kind"] == "lean" for b in st["boxes"]))
    n_not = sum(1 for st in stmts if any(b["kind"] == "not" for b in st["boxes"]))
    print("%d declarations (%d with a Paper: line); %d statements: %d checked in Lean, "
          "%d not formalized" % (len(decls), sum(1 for d in decls if d["labels"]),
                                 len(stmts), n_lean, n_not))
    if missing_aux:
        print("labels not yet in main.aux (rerun latexmk, then this script):",
              ", ".join(missing_aux))
    if changes:
        print(("out of date: " if args.check else "updated: ") + ", ".join(changes))
    for e in errors:
        print("ERROR:", e)
    if errors or (args.check and (changes or missing_aux)):
        sys.exit(1)


if __name__ == "__main__":
    main()
