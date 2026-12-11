"""Generate the TikZ figures for Section 5 (tapes/prefixes, and the four phases).

Uses the worked-example instance of Section 5.4 (n = 2, h = 8):
  S: 00->01, 01->11, 11->11, 10->10     P: 00->00, 01->00, 11->01, 10->10
Tape positions: 0,1 S inputs | 2,3 S outputs | 4,5 P inputs | 6,7 P outputs.
Writes ../latex/fig-tapes.tex and ../latex/fig-phases.tex.
"""
S = {"00": "01", "01": "11", "11": "11", "10": "10"}
P = {"00": "00", "01": "00", "11": "01", "10": "10"}
h = 8
PI_F = list(range(8))
PI_R = [4, 5, 6, 7, 0, 1, 2, 3]
W = 0.42  # cell width (cm)


def U(y):
    sy = S[y]
    return [int(c) for c in y + sy + sy + P[sy]]


def cells(x0, y0, content, occ, edit=None, labels=None, name=None, nums=None, bad=None):
    """TikZ for one tape row. occ[j] in {0,1}; content shown only where occupied."""
    out = []
    for j in range(h):
        x = x0 + j * W
        if occ[j]:
            fill = "blue!45" if content[j] else "blue!12"
            txt = r"\textcolor{white}{1}" if content[j] else "0"
        else:
            fill, txt = "white", ""
        if nums is not None:
            txt = r"\textcolor{black!60}{\tiny %s}" % nums[j]
        out.append(r"\node[cell,fill=%s] at (%.3f,%.3f) {%s};" % (fill, x + W / 2, y0, txt))
    if edit is not None:
        x = x0 + edit * W
        out.append(r"\draw[red!80!black,line width=1.1pt] (%.3f,%.3f) rectangle (%.3f,%.3f);"
                   % (x + 0.01, y0 - 0.2, x + W - 0.01, y0 + 0.2))
    if bad is not None:
        x = x0 + bad * W
        out.append(r"\node[text=red!80!black,font=\small\bfseries] at (%.3f,%.3f) {$\times$};" % (x + W / 2, y0))
    if name:
        out.append(r"\node[font=\scriptsize,anchor=east] at (%.3f,%.3f) {%s};" % (x0 - 0.08, y0, name))
    return out


def groups(x0, y0):
    out = []
    for k, lab in enumerate([r"$S$ in", r"$S$ out", r"$P$ in", r"$P$ out"]):
        a = x0 + 2 * k * W + 0.03
        b = x0 + (2 * k + 2) * W - 0.03
        out.append(r"\draw[decorate,decoration={brace,amplitude=3pt}] (%.3f,%.3f) -- (%.3f,%.3f) node[midway,above=2pt,font=\tiny] {%s};"
                   % (a, y0, b, y0, lab))
    return out


def posnums(x0, y0):
    return [r"\node[font=\tiny,text=black!50] at (%.3f,%.3f) {%d};" % (x0 + j * W + W / 2, y0, j) for j in range(h)]


style = r"""[x=1cm,y=1cm,
  cell/.style={draw=black!55,minimum width=%.2fcm,minimum height=0.4cm,inner sep=0pt,font=\scriptsize},
  ttl/.style={font=\scriptsize\bfseries,anchor=west},
  note/.style={font=\tiny,align=left,anchor=west},
  arr/.style={-{Stealth[length=1.6mm]},semithick}]""" % (W - 0.02)

# ======================= Figure: tapes, transcripts and prefixes =======================
L = [r"\begin{figure}[tbp]", r"\centering", r"\begin{tikzpicture}" + style]
# (a) a tape = content + occupation
Q01 = U("01")
pre = [Q01[j] if j < 5 else 0 for j in range(h)]
occ5 = [1 if j < 5 else 0 for j in range(h)]
L.append(r"\node[ttl] at (-1.6,1.35) {(a) a tape: content array $+$ occupation array};")
L += groups(0, 0.3)
L += cells(0, 0, pre, occ5, name="tape")
L += posnums(0, -0.33)
L.append(r"\node[font=\tiny,anchor=east] at (-0.08,-0.33) {position};")
for r, (lab, arr) in enumerate([("content $D$", pre), ("occupation $E$", occ5)]):
    y = -0.85 - 0.42 * r
    L.append(r"\node[font=\scriptsize,anchor=east] at (-0.08,%.2f) {%s};" % (y, lab))
    for j in range(h):
        L.append(r"\node[cell,fill=white] at (%.3f,%.2f) {\texttt{%d}};" % (j * W + W / 2, y, arr[j]))
L.append(r"\node[note] at (3.55,-0.85) {cells $5,6,7$: content $0$ \emph{and} empty;};")
L.append(r"\node[note] at (3.55,-1.15) {cells $0$ and $5$ both have content $0$, but};")
L.append(r"\node[note] at (3.55,-1.42) {only $E$ says that cell $0$ is filled};")
# (b) two orders
X = 8.6
L.append(r"\node[ttl] at (%.2f,1.35) {(b) the two filling orders};" % (X - 1.2))
L += groups(X, 0.3)
L += cells(X, 0, [0] * h, [0] * h, nums=[PI_F.index(j) for j in range(h)], name=r"$\pi_{\mathrm f}$")
L += cells(X, -0.55, [0] * h, [0] * h, nums=[PI_R.index(j) for j in range(h)], name=r"$\pi_{\mathrm r}$")
L.append(r"\node[note] at (%.2f,-1.0) {numbers $=$ when each cell is filled.};" % (X - 0.05))
L.append(r"\node[note] at (%.2f,-1.27) {forward: compute $S$, then $P$;};" % (X - 0.05))
L.append(r"\node[note] at (%.2f,-1.54) {reconstruction: compute $P$, then $S$.};" % (X - 0.05))
# (c) transcripts and templates
Y = -3.1
L.append(r"\node[ttl] at (-1.6,%.2f) {(c) a full transcript, and a prefix that gets stuck};" % (Y + 0.75))
L += groups(0, Y + 0.3)
L += cells(0, Y, Q01, [1] * h, name=r"$Q_{01}$")
L.append(r"\node[note] at (3.55,%.2f) {$S(01)=11$, $P(11)=01$: the $P$ outputs equal};" % (Y + 0.12))
L.append(r"\node[note] at (3.55,%.2f) {the input $01$, so every comparison passes \textcolor{green!45!black}{\checkmark}};" % (Y - 0.15))
U11 = U("11")
stuck = [U11[j] if j < 6 else 0 for j in range(h)]
L += cells(0, Y - 0.75, stuck, [1 if j < 6 else 0 for j in range(h)], name=r"prefix, $y{=}11$", bad=6)
L.append(r"\node[note] at (3.55,%.2f) {filling cell $6$ would write $P(S(11))_0=0$, but its};" % (Y - 0.63))
L.append(r"\node[note] at (3.55,%.2f) {comparison needs $y_0=1$: \textcolor{red!80!black}{fails}, so $k_{\mathrm f}(11)=6$};" % (Y - 0.9))
L.append(r"\node[note,text=black!70,text width=13.5cm] at (-1.6,%.2f) {Both rows are pieces of the template $U_y$ (run $S$ then $P$ on $y$, ignoring the checks): $Q_{01}=U_{01}$ is complete; for $y=11$ only the first $6$ cells of $U_{11}$ are allowed.};" % (Y - 1.45))
L.append(r"\end{tikzpicture}")
L.append(r"""
\vspace{1mm}
{\scriptsize
\fcolorbox{black!55}{white}{\strut}~empty cell\quad
\fcolorbox{black!55}{blue!12}{\strut}~filled, content $0$\quad
\fcolorbox{black!55}{blue!45}{\strut}~filled, content $1$\quad
\textcolor{red!80!black}{$\times$}~failed comparison}
\caption{Tapes, orders and prefixes on the worked example ($h=8$; positions
$0,1$: $S$ inputs, $2,3$: $S$ outputs, $4,5$: $P$ inputs, $6,7$: $P$ outputs).
(a) One tape holding the forward prefix of length $5$ of $Q_{01}$, drawn as cells
and as its two arrays. (b) The order in which cells are filled. (c) A complete
valid transcript, and a forward prefix that cannot be extended because a
comparison at a designated output fails (Lemma~\ref{lem:prefix}).}
\label{fig:tapes}
\end{figure}""")
open("../latex/fig-tapes.tex", "w").write("\n".join(L) + "\n")

# ======================= Figure: the four phases =======================
x, y = "00", "01"
Qx, Qy = U(x), U(y)
EMPTY = [0] * h
FULL = [1] * h


def pre_order(tmpl, order, k):
    c = [0] * h; o = [0] * h
    for p in order[:k]:
        c[p] = tmpl[p]; o[p] = 1
    return c, o


phases = []
# phase 1: fill B forward with U_y; A = Q_x
snap1 = [(0, (Qx, FULL), (EMPTY, EMPTY), None), (3, (Qx, FULL), pre_order(Qy, PI_F, 3), None),
         (4, (Qx, FULL), pre_order(Qy, PI_F, 4), ("B", PI_F[3])), (8, (Qx, FULL), (Qy, FULL), None)]
# phase 2: erase A in reverse reconstruction order (A = prefix of V_y = Q_x along pi_r of length 2h-s)
def A2(s):
    return pre_order(Qx, PI_R, 2 * h - s)
snap2 = [(8, A2(8), (Qy, FULL), None), (11, A2(11), (Qy, FULL), None),
         (12, A2(12), (Qy, FULL), ("A", PI_R[2 * h - 12])), (16, (EMPTY, EMPTY), (Qy, FULL), None)]
def A3(s):
    return pre_order(Qy, PI_F, s - 2 * h)
snap3 = [(16, (EMPTY, EMPTY), (Qy, FULL), None), (19, A3(19), (Qy, FULL), None),
         (20, A3(20), (Qy, FULL), ("A", PI_F[3])), (24, (Qy, FULL), (Qy, FULL), None)]
def B4(s):
    return pre_order(Qy, PI_F, 4 * h - s)
snap4 = [(24, (Qy, FULL), (Qy, FULL), None), (27, (Qy, FULL), B4(27), None),
         (28, (Qy, FULL), B4(28), ("B", PI_F[4 * h - 28])), (32, (Qy, FULL), (EMPTY, EMPTY), None)]
titles = [r"phase 1 (stages $0\to h$): fill $B$ with $y$'s transcript, forward order",
          r"phase 2 ($h\to2h$): erase $A$, reverse reconstruction order",
          r"phase 3 ($2h\to3h$): copy $B$ into $A$, forward order",
          r"phase 4 ($3h\to4h$): erase $B$, reverse forward order"]
why = [r"each new cell is computed from earlier cells (or $y$); at $P$ outputs it must also pass the comparison",
       r"the erased cell is recomputable from $B=Q_y$ via $P$, so the step can be undone",
       r"each copied cell is read off the full tape $B$; this never gets stuck",
       r"$A$ now holds $Q_y$; erasing $B$ resets it, and stage $4h$ is stage $0$ of the next edge"]
W = 0.34
style = style.replace("minimum width=0.40cm", "minimum width=0.32cm")
L = [r"\begin{figure}[tbp]", r"\centering", r"\begin{tikzpicture}" + style]
PW = 8 * W
for k, snaps in enumerate([snap1, snap2, snap3, snap4]):
    col, row = k % 2, k // 2
    X0 = col * 7.5
    Y0 = -row * 5.45
    L.append(r"\node[ttl,text width=7.2cm] at (%.2f,%.2f) {%s};" % (X0 - 0.4, Y0 + 0.55, titles[k]))
    for i, (st, (Ac, Ao), (Bc, Bo), ed) in enumerate(snaps):
        yy = Y0 - 0.25 - i * 0.95
        L.append(r"\node[font=\scriptsize,anchor=east] at (%.2f,%.2f) {$s=%d$};" % (X0 + 0.55, yy - 0.2, st))
        L += cells(X0 + 0.7, yy, Ac, Ao, edit=(ed[1] if ed and ed[0] == "A" else None))
        L += cells(X0 + 0.7 + PW + 0.35, yy, Bc, Bo, edit=(ed[1] if ed and ed[0] == "B" else None))
        L.append(r"\node[font=\tiny] at (%.2f,%.2f) {$A$};" % (X0 + 0.7 + PW / 2, yy - 0.33))
        L.append(r"\node[font=\tiny] at (%.2f,%.2f) {$B$};" % (X0 + 0.7 + 1.5 * PW + 0.35, yy - 0.33))
        if i == 1:
            L.append(r"\node[font=\tiny,text=red!70!black,anchor=east,align=right] at (%.2f,%.2f) {one step:\\$F_c\!\downarrow\ \uparrow\! R_c$};"
                     % (X0 + 0.62, yy - 0.6))
        if i == 2:
            pass
        if i < 3 and i != 1:
            L.append(r"\node[font=\tiny,text=black!55] at (%.2f,%.2f) {$\vdots$};" % (X0 + 0.25, yy - 0.5))
    L.append(r"\node[note,text width=7.0cm] at (%.2f,%.2f) {\emph{Why it works:} %s.};" % (X0 - 0.4, Y0 - 4.2, why[k]))
L.append(r"\end{tikzpicture}")
L.append(r"""
\vspace{1mm}
{\scriptsize
\fcolorbox{black!55}{white}{\strut}~empty\quad
\fcolorbox{black!55}{blue!12}{\strut}~content $0$\quad
\fcolorbox{black!55}{blue!45}{\strut}~content $1$\quad
\textcolor{red!80!black}{$\square$}~the one cell edited by the step from the row above}
\caption{The four phases on the worked example, for the edge $x=00\to y=S(00)=01$
(so $A$ starts as $Q_{00}$ and ends as $Q_{01}$). Each panel shows the two tapes at
the start of the phase, just before and just after one step, and at the end. One
step changes exactly one cell: the forward proposal $F_c$ does the edit shown, and
the reverse proposal $R_c$ undoes it. Phase~1 is the only place a forward step can
fail (no successor), phase~2 the only place a reverse step can fail (no
predecessor), Lemma~\ref{lem:reciprocity}.}
\label{fig:phases}
\end{figure}""")
open("../latex/fig-phases.tex", "w").write("\n".join(L) + "\n")
print("ok")
