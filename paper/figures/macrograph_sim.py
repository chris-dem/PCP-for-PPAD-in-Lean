"""Simulate the sparse macrograph (Section 5) on a toy End-of-Line instance.

Instance (n = 2):  S(00)=01, S(01)=11, S(11)=11, S(10)=10
                   P(00)=00, P(01)=00, P(11)=01, P(10)=10
Graph: 00 -> 01 -> 11, and 11 has no consistent successor (P(S(11)) = 01 != 11),
so 11 is the End-of-Line solution. 00 is the source.

Transcript layout (h = 8 positions): 0,1 = S inputs; 2,3 = S outputs;
4,5 = P inputs; 6,7 = P outputs.  Forward order pi_f = 0..7,
reconstruction order pi_r = 4,5,6,7,0,1,2,3.

We walk the macrograph from its source v_* to its sink and record, at every stage,
the contents and occupations of tapes A and B. Outputs (to ../latex/figures):
  macrograph_film.pdf  every step of the walk, one row per vertex
  macrograph_walk.pdf  number of occupied cells along the walk (the geometry of
                       the walk on the hypercube {0,1}^{4h})
"""
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle

S = {"00": "01", "01": "11", "11": "11", "10": "10"}
P = {"00": "00", "01": "00", "11": "01", "10": "10"}
h = 8
PI_F = list(range(8))
PI_R = [4, 5, 6, 7, 0, 1, 2, 3]
COMPARE_F = {6: 0, 7: 1}   # forward: P output bit j must equal y_j
COMPARE_R = {2: 0, 3: 1}   # reconstruction: S output bit j must equal y_j


def U(y):  # forward template
    sy = S[y]; psy = P[sy]
    return [int(c) for c in y + sy + sy + psy]


def V(y):  # reconstruction template (in the fixed position layout)
    py = P[y]; spy = S[py]
    return [int(c) for c in py + spy + y + py]


def k_max(template, order, compare, y):
    for k, pos in enumerate(order):
        if pos in compare and template[pos] != int(y[compare[pos]]):
            return k
    return h


rows = []   # (stage, A content, A occ, B content, B occ, changed (tape,pos), note)


def snap(stage, A, EA, B, EB, changed=None, note=""):
    rows.append((stage, A[:], EA[:], B[:], EB[:], changed, note))


# source v_*: B = Q_00 full, A = reconstruction prefix of V_00 of maximal length
y0 = "00"
kstar = k_max(V(y0), PI_R, COMPARE_R, y0)
A = [0] * h; EA = [0] * h
for pos in PI_R[:kstar]:
    A[pos] = V(y0)[pos]; EA[pos] = 1
B = U(y0)[:]; EB = [1] * h
stage = 2 * h - kstar
snap(stage, A, EA, B, EB, note=r"source $v_*$")


def run_phase2_to_0():
    """From inside phase 2, run phases 2,3,4 to stage 0."""
    global stage
    while stage < 2 * h:                         # phase 2: erase A in reverse pi_r
        pos = PI_R[2 * h - stage - 1]
        A[pos] = 0; EA[pos] = 0; stage += 1
        snap(stage, A, EA, B, EB, ("A", pos))
    while stage < 3 * h:                         # phase 3: copy B into A
        pos = PI_F[stage - 2 * h]
        A[pos] = B[pos]; EA[pos] = 1; stage += 1
        snap(stage, A, EA, B, EB, ("A", pos))
    while stage < 4 * h:                         # phase 4: erase B in reverse pi_f
        pos = PI_F[4 * h - stage - 1]
        B[pos] = 0; EB[pos] = 0; stage += 1
        snap(stage % (4 * h), A, EA, B, EB, ("B", pos))
    stage = 0


run_phase2_to_0()
rows[-1] = rows[-1][:6] + (r"vertex $00$ ($A=Q_{00}$)",)

for _ in range(2):
    x = "".join(str(b) for b in A[0:2])
    y = S[x]
    tmpl = U(y)
    kf = k_max(tmpl, PI_F, COMPARE_F, y)
    stuck = None
    while stage < h:                             # phase 1: fill B forward
        pos = PI_F[stage]
        if stage >= kf:
            stuck = pos
            break
        B[pos] = tmpl[pos]; EB[pos] = 1; stage += 1
        snap(stage, A, EA, B, EB, ("B", pos))
    if stuck is not None:
        rows[-1] = rows[-1][:6] + (r"sink: $P(S(%s))\neq %s$" % (y, y),)
        stuck_pos = stuck
        stuck_y = y
        break
    run_phase2_to_0()
    rows[-1] = rows[-1][:6] + (r"vertex $%s$ ($A=Q_{%s}$)" % (y, y),)

print("steps:", len(rows) - 1, "k* =", kstar, "solution =", stuck_y)

# ---------------------------------------------------------------- film strip
def phase(stage):
    return min(stage // h, 3) + 1


cmap = {(0, 0): "#ffffff", (1, 0): "#bfd7f2", (1, 1): "#1f4e8c"}
ncol = 2
per = int(np.ceil(len(rows) / ncol))
fig, axes = plt.subplots(1, ncol, figsize=(10.5, 0.2 * per + 1.3))
phase_col = {1: "#fde2c8", 2: "#fbd0d0", 3: "#d6ecd2", 4: "#e2dcf2"}
for c, ax in enumerate(axes):
    chunk = rows[c * per:(c + 1) * per]
    for r, (st, A_, EA_, B_, EB_, ch, note) in enumerate(chunk):
        yy = -r
        ax.add_patch(Rectangle((-2.6, yy - 0.5), 2.4, 1, color=phase_col[phase(st) if (c == 0 and r == 0) else phase((st - 1) % (4 * h))], lw=0))
        ax.text(-1.4, yy, str(st), ha="center", va="center", fontsize=6.5)
        for t, (cont, occ, x0) in enumerate([(A_, EA_, 0), (B_, EB_, 9)]):
            for j in range(h):
                col = cmap[(occ[j], cont[j] if occ[j] else 0)]
                ax.add_patch(Rectangle((x0 + j, yy - 0.45), 0.92, 0.9, fc=col, ec="#999999", lw=0.3))
                if occ[j]:
                    ax.text(x0 + j + 0.46, yy, str(cont[j]), ha="center", va="center", fontsize=5.5,
                            color="white" if cont[j] else "#1f4e8c")
        if ch:
            x0 = 0 if ch[0] == "A" else 9
            ax.add_patch(Rectangle((x0 + ch[1] - 0.02, yy - 0.5), 0.96, 1.0, fill=False, ec="#e53e3e", lw=1.3))
        if note:
            ax.text(17.4, yy, note, va="center", fontsize=7, color="#9b2c2c")
    if c == ncol - 1:
        yy = -(len(chunk) - 1)
        ax.text(9 + stuck_pos + 0.46, yy - 1, r"$\times$", ha="center", va="center", fontsize=11, color="#e53e3e")
        ax.text(9 + stuck_pos + 0.46, yy - 1.75, "comparison fails", ha="center", fontsize=6, color="#e53e3e")
    for x0, lab in [(0, "tape $A$"), (9, "tape $B$")]:
        ax.text(x0 + 4, 1.35, lab, ha="center", fontsize=8)
        for j, pl in enumerate(["$S$in", "", "$S$out", "", "$P$in", "", "$P$out", ""]):
            if pl:
                ax.text(x0 + j + 0.96, 0.8, pl, ha="center", fontsize=5.5, color="#555555")
    ax.text(-1.4, 1.35, "stage", ha="center", fontsize=7)
    ax.set_xlim(-2.8, 24.5); ax.set_ylim(-per - 1.5, 1.8)
    ax.axis("off")
fig.legend(handles=[Rectangle((0, 0), 1, 1, fc=cmap[(0, 0)], ec="#999999", label="empty (unoccupied)"),
                    Rectangle((0, 0), 1, 1, fc=cmap[(1, 0)], ec="#999999", label="occupied, bit 0"),
                    Rectangle((0, 0), 1, 1, fc=cmap[(1, 1)], ec="#999999", label="occupied, bit 1"),
                    Rectangle((0, 0), 1, 1, fill=False, ec="#e53e3e", lw=1.3, label="cell edited in this step")]
           + [Rectangle((0, 0), 1, 1, color=phase_col[k], label=l) for k, l in
              [(1, "phase 1: fill $B$"), (2, "phase 2: erase $A$"), (3, "phase 3: copy $B\\to A$"), (4, "phase 4: erase $B$")]],
           loc="lower center", ncol=4, fontsize=7, frameon=False)
fig.tight_layout(rect=(0, 0.06, 1, 1))
fig.savefig("../latex/figures/macrograph_film.pdf")

# ---------------------------------------------------------------- walk profile
occ = [sum(r[2]) + sum(r[4]) for r in rows]
stages = [r[0] for r in rows]
fig, ax = plt.subplots(figsize=(10, 2.9))
for i in range(len(rows) - 1):
    ph = phase(stages[i])
    ax.plot([i, i + 1], [occ[i], occ[i + 1]], color=["#dd6b20", "#e53e3e", "#38a169", "#805ad5"][ph - 1], lw=2.2)
ax.scatter(range(len(rows)), occ, s=6, color="#2d3748", zorder=3)
for i, r in enumerate(rows):
    if r[6]:
        ax.annotate(r[6], (i, occ[i]), xytext=(i, occ[i] + 4.5), ha="center", fontsize=8,
                    arrowprops=dict(arrowstyle="->", lw=0.7), color="#2d3748")
ax.set_ylim(-1, 22)
ax.set_xlabel("step along the macrograph path (each step edits one content bit and one occupation bit)")
ax.set_ylabel("occupied cells\n$|E^A|+|E^B|$")
from matplotlib.lines import Line2D
ax.legend(handles=[Line2D([], [], color=c, lw=2.2, label=l) for c, l in
                   [("#dd6b20", "phase 1: fill $B$ forward"), ("#e53e3e", "phase 2: erase $A$ (recompute backwards)"),
                    ("#38a169", "phase 3: copy $B$ into $A$"), ("#805ad5", "phase 4: erase $B$")]],
          fontsize=7, loc="upper center", ncol=4, frameon=False, bbox_to_anchor=(0.5, 1.13))
ax.spines[["top", "right"]].set_visible(False)
fig.tight_layout()
fig.savefig("../latex/figures/macrograph_walk.pdf")
