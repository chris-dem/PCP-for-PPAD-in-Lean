#!/usr/bin/env python3
"""Check the statement ledger and link Lean and the Final Version in both directions."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LIB = "PcpForPpadFormalizationAndCleanup"
PDF = HERE.parent / "PCP-for-PPAD-final.pdf"
LEDGER = HERE / "proof-ledger.json"
GITHUB = "https://github.com/chris-dem/PCP-for-PPAD-in-Lean/blob/main/"
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:noncomputable |private |protected )*"
                  r"(theorem|lemma|def|structure|inductive|abbrev|instance) ([^\s:({\[]+)")
DOC = re.compile(r"/--(?!-)(.*?)\s*-/", re.S)
TAG = re.compile(r"Paper:((?:\s*\x60[^\x60]+\x60,?)+)")
HEADER = "% Generated from proof-ledger.json and Lean. Do not edit.\n"


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def verify_sources(rows):
    for line in (HERE / "references.sha256").read_text().splitlines():
        digest, path = line.split(maxsplit=1)
        require(hashlib.sha256((ROOT / path).read_bytes()).hexdigest() == digest,
                f"Reference changed: {path}")
    roadmap = (ROOT / "ROADMAP.md").read_text()
    road = roadmap.split("## Statement map\n")[1].split("## Verification")[0]
    tasks = set(re.findall(r"^- \[[ x]\] \*\*(\d+\.\d+)", roadmap, re.M))
    originals = [s for line in road.splitlines() if line.startswith("| \x60")
                 for s in re.findall(r"\x60([^\x60]+)\x60", line.split("|")[1])]
    revised = re.findall(r"^\\statusrow\{([^}]+)\}",
                         (HERE.parent / "latex/lean-status-table.tex").read_text(), re.M)
    for field, names, count in (("original", originals, 91), ("revised", revised, 43)):
        actual = [name for row in rows for name in row[field]]
        require(len(set(names)) == count and sorted(actual) == sorted(names),
                f"{field} coverage or duplicate: {set(names) ^ set(actual)}")
    labels = {row["label"] for row in rows}
    require(len(labels) == len(rows), "Duplicate Final Version label")
    done = set()
    for row in rows:
        key = row["label"]
        require(row["status"] in {"defined", "proved", "conditional", "partial", "open", "bypassed"}
                and row["task"] and row["scope"] and row["title"], f"Incomplete entry: {key}")
        require(set(row["depends"]) <= labels, f"Unknown dependency of {key}")
        require({row["task"], *row.get("providers", {}).values()} <= tasks,
                f"Unknown roadmap task for {key}")
    while len(done) < len(rows):
        new = {r["label"] for r in rows if set(r["depends"]) <= done} - done
        require(new, f"Cyclic dependencies: {labels - done}")
        done.update(new)


def tags(doc):
    m = TAG.search(doc)
    require("Paper:" not in doc or m, f"Bad paper tag in {doc[:60]}")
    return re.findall(r"\x60([^\x60]+)\x60", m[1]) if m else []


def scan(text, path):
    """Scan named declarations following the library's top-level style."""
    stack, doc, inside = [], "", False
    for i, line in enumerate(text.splitlines(), 1):
        if line.startswith("/-"):
            doc, inside = "", True
        if inside:
            doc += line + "\n"
            inside = "-/" not in line
            if not inside and not doc.startswith("/--"):
                doc = ""
            continue
        if m := re.fullmatch(r"namespace (\S+)", line):
            stack.append(m[1])
        elif re.fullmatch(r"(?:noncomputable )?section(?: \S+)?", line):
            stack.append("")
        elif re.fullmatch(r"end(?: \S+)?", line):
            stack.pop()
        elif m := DECL.match(line):
            key = ".".join(filter(None, stack + [m[2]])).removeprefix("PcpForPpad.")
            labels = tags(doc)
            require(labels or m[1] == "lemma" or "Auxiliary." in doc,
                    f"{path}:{i} missing Paper tag for {key}")
            yield key, labels, i, m[1]
            doc = ""
        elif line and not line.startswith(("@[", " ")):
            doc = ""


def rewrite(text, path, pages, by_label):
    def replace(m):
        labels = tags(m[1])
        if not labels:
            return m[0]
        head = m[1][:TAG.search(m[1]).end()].rstrip(",") + "."
        links = []
        for label in labels:
            require(label in by_label and label in pages, f"{path}: unknown label {label}")
            page = pages[label]
            url = os.path.relpath(PDF, path.parent)
            links.append(f"[Final Version, {by_label[label]['title']}, p. {page}]({url}#page={page})")
        return "/--" + head + "\n\n" + "\n".join(links) + " -/"
    return DOC.sub(replace, text)


def tex(s):
    return s.replace("_", r"\_\allowbreak{}").replace(":", r":\allowbreak{}").replace(".", r".\allowbreak{}")


def tables(rows, symbols):
    status, index = [HEADER], [HEADER]
    for r in rows:
        label = r["label"]
        refs = []
        for key, prefix in [("original", "O"), ("revised", "R")]:
            if r[key]:
                refs.append(r"\textbf{" + prefix + r"} \texttt{" + ", ".join(map(tex, r[key])) + "}")
        sources = r"\par ".join(refs) or "New in this version"
        names = r", ".join(r"\href{" + GITHUB + symbols[n][0] + "#L" + str(symbols[n][1]) +
                           r"}{\texttt{" + tex(n) + "}}" for n in r["declarations"])
        if names:
            anchor = r"\hyperref[" + label + "]{" + r["title"] + "}"
            anchor += r"\par\hyperref[index:" + label + "]{Lean declarations}"
            index.append(r"\phantomsection\label{index:" + label + r"}\hyperref[" + label +
                         r"]{\texttt{" + tex(label) + "}} & " + names + r" \\\noalign{\vskip 2pt}" + "\n")
        else:
            anchor = r"\phantomsection\label{" + label + "}" + r["title"]
        status.append(r"\phantomsection\label{row:" + label + r"}\textbf{" + r["status"].capitalize() +
                      r"}\par " + r["task"] + " & " + anchor + r"\par\texttt{" + tex(label) +
                      "} & " + sources + r"\par " + r["scope"] + r" \\\noalign{\vskip 5pt}" + "\n")
    return {"status.tex": "".join(status), "index.tex": "".join(index)}


def audit(symbols, providers):
    # Compile names too. This catches namespace mistakes invisible to a text scanner.
    script = f"import {LIB}\n" + "".join(f"#print axioms PcpForPpad.{n}\n"
                                          for n in [*symbols, *providers])
    proc = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT, input=script,
                          stdout=subprocess.PIPE, text=True)
    require(not proc.returncode, proc.stdout)
    axioms = {a.strip() for group in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", proc.stdout)
              for a in group.split(",")}
    require(axioms <= {"propext", "Classical.choice", "Quot.sound"}, f"Unexpected axioms: {axioms}")
    print(f"Checked {len(symbols)} declarations, {len(providers)} fields and axioms {sorted(axioms)}")


def verify_pdf(path):
    objects = subprocess.check_output(["mutool", "show", str(path), "grep"])
    links = set(re.findall(rb"/URI\s*\((https://github\.com/[^)]+)\)", objects))
    expected = set(re.findall(rb"\\href\{([^}]+)\}", (HERE / "generated/index.tex").read_bytes()))
    require(expected and links == expected, f"Stale Lean links in {path}")
    print(f"Verified {len(links)} distinct Lean destinations in {path.name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--check", action="store_true", help="read-only consistency check")
    modes.add_argument("--sync-declarations", action="store_true", help="refresh ledger names from tags")
    parser.add_argument("--audit", action="store_true", help="audit the built Lean library")
    parser.add_argument("--pdf", type=Path, help="verify rendered source links with mutool")
    args = parser.parse_args()
    rows = json.loads(LEDGER.read_text())
    verify_sources(rows)
    by_label = {r["label"]: r for r in rows}
    aux = HERE / "main.aux"
    require(aux.exists(), "Build paper/final/main.tex first.")
    pages = dict(re.findall(r"\\newlabel\{([^}]+)\}\{\{[^}]*\}\{(\d+)\}", aux.read_text()))
    root = (ROOT / f"{LIB}.lean").read_text()
    changes, symbols, fields = {}, {}, set()
    found = {key: [] for key in by_label}
    for path in sorted((ROOT / LIB).rglob("*.lean")):
        rel = path.relative_to(ROOT).as_posix()
        require("import " + rel[:-5].replace("/", ".") in root.splitlines(), f"Missing import: {rel}")
        src = path.read_text()
        require(not re.search(r"\b(sorry|admit|axiom)\b", src), f"Check proof omissions in {rel}")
        updated = rewrite(src, path, pages, by_label)
        if updated != src:
            changes[path] = updated
        for key, labels, line, kind in scan(updated, rel):
            require(key not in symbols, f"Duplicate declaration: {key}")
            symbols[key] = (rel, line, kind)
            if kind == "structure":
                # The declaration scanner already resolved the enclosing namespaces.
                block = updated.split("\n", line - 1)[-1].split("\n\n", 1)[0]
                if ": Prop where\n" in block:
                    body = block.split(": Prop where\n", 1)[1]
                    fields.update(f"{key}.{f}" for f in re.findall(r"^  (\w+) : ", body, re.M))
            for label in labels:
                found[label].append(key)
    providers = {field for r in rows for field in r.get("providers", {})}
    require(fields == providers, f"Check obligation owners: {fields ^ providers}")
    for r in rows:
        label = r["label"]
        names = found[label]
        require(bool(names) == (r["status"] not in {"open", "bypassed"}), f"Check status: {label}")
        if r["status"] in {"proved", "conditional", "partial"}:
            require(any(symbols[n][2] in {"theorem", "lemma"} for n in names), f"No theorem: {label}")
        if args.sync_declarations:
            r["declarations"] = names
        require(r.get("declarations") == names, f"{label}: review tags and run --sync-declarations")
        if args.check:
            require(label in pages and "row:" + label in pages and
                    (not names or "index:" + label in pages), f"Rebuild PDF for {label}")
    if args.sync_declarations:
        changes[LEDGER] = json.dumps(rows, indent=2, ensure_ascii=False) + "\n"
    for filename, text in tables(rows, symbols).items():
        target = HERE / "generated" / filename
        if not target.exists() or target.read_text() != text:
            changes[target] = text
    if args.check:
        require(not changes, f"Stale files: {list(changes)}")
        log = (HERE / "main.log").read_text()
        require(not re.search(r"undefined references|multiply defined|Overfull \\[hv]box|Rerun to get", log),
                "Resolve LaTeX warnings in main.log")
    for path, content in changes.items():
        path.parent.mkdir(exist_ok=True)
        path.write_text(content)
    if args.audit:
        audit(symbols, providers)
    if args.pdf:
        verify_pdf(args.pdf)
    print(f"{len(rows)} entries, 91 original and 43 revised labels, {sum(map(len,found.values()))} links")


if __name__ == "__main__":
    main()
