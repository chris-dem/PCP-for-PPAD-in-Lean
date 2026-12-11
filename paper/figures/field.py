"""Rubinstein's radial-interpolation field Phi around an encoded path, in 2D.

The paper's field lives in [-1,2]^{4m}; here we draw the same formula for a planar
polyline so the four regimes are visible:
  r <= tau        : follow the tangent T and pull toward the curve,
  tau..2tau       : rotate through the inward normal to -T,
  2tau..3tau      : rotate from -T to the default direction e,
  r >= 3tau       : the default direction e.
The field has a zero tau/2 past the far endpoint (the wanted one) and a second,
spurious zero 1.5 tau behind the start. The paper removes the spurious one by
starting the path with a "special vertical" segment that enters from outside the
cube, so that its open end is cut off by clipping.

Output: ../latex/figures/field.pdf
"""
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Circle

tau = 0.04
a0 = 0.14  # fillet radius for rounded corners
path = np.array([[0.15, 0.25], [0.75, 0.25], [0.75, 0.75], [0.35, 0.75]])
e = np.array([-1.0, -1.0]) / np.sqrt(2)  # default direction far from the curve


def rounded_samples(path, a0, h=0.0015):
    """Dense samples of the polyline with every corner replaced by a circular fillet."""
    pts = [path[0]]
    for k in range(1, len(path) - 1):
        P, C, Q = path[k - 1], path[k], path[k + 1]
        u = (P - C) / np.linalg.norm(P - C); w = (Q - C) / np.linalg.norm(Q - C)
        A, B = C + a0 * u, C + a0 * w          # tangent points (right-angle corners)
        O = C + a0 * (u + w)                     # fillet centre
        seg = np.linspace(0, 1, int(np.linalg.norm(A - pts[-1]) / h) + 2)[1:]
        pts += [pts[-1] + t * (A - pts[-1]) for t in seg]
        th0 = np.arctan2(*(A - O)[::-1]); th1 = np.arctan2(*(B - O)[::-1])
        dth = (th1 - th0 + np.pi) % (2 * np.pi) - np.pi
        for t in np.linspace(0, 1, int(abs(dth) * a0 / h) + 2)[1:]:
            pts.append(O + a0 * np.array([np.cos(th0 + t * dth), np.sin(th0 + t * dth)]))
    seg = np.linspace(0, 1, int(np.linalg.norm(path[-1] - pts[-1]) / h) + 2)[1:]
    pts += [pts[-1] + t * (path[-1] - pts[-1]) for t in seg]
    return np.array(pts)


curve = rounded_samples(path, a0)
tang = np.gradient(curve, axis=0)
tang /= np.linalg.norm(tang, axis=1, keepdims=True)


def closest(X):
    d = np.linalg.norm(curve - X, axis=1)
    k = int(np.argmin(d))
    return d[k], curve[k], tang[k]


def Phi(X):
    r, Z, T = closest(X)
    if r <= tau:
        return (1 - r / tau) * T + (Z - X) / tau
    if r <= 2 * tau:
        return -(r / tau - 1) * T + (2 * tau - r) / (tau * r) * (Z - X)
    if r <= 3 * tau:
        return -(3 * tau - r) / tau * T + (r - 2 * tau) / tau * e
    return e


n = 200
xs = np.linspace(0, 1, n)
U = np.zeros((n, n)); V = np.zeros((n, n)); R = np.zeros((n, n)); M = np.zeros((n, n))
for i, y in enumerate(xs):
    for j, x in enumerate(xs):
        v = Phi(np.array([x, y]))
        U[i, j], V[i, j] = v
        M[i, j] = np.hypot(*v)
        R[i, j] = closest(np.array([x, y]))[0]

fig, ax = plt.subplots(figsize=(5.6, 5.0))
regime = np.digitize(R, [tau, 2 * tau, 3 * tau])
ax.contourf(xs, xs, regime, levels=[-0.5, 0.5, 1.5, 2.5, 3.5],
            colors=["#c6f6d5", "#fefcbf", "#fed7d7", "#f7fafc"], alpha=0.9)
ax.streamplot(xs, xs, U, V, density=1.3, color="#2d3748", linewidth=0.6,
              arrowsize=0.8)
ax.plot(curve[:, 0], curve[:, 1], "k-", lw=2.2)
ax.plot(*path[0], "o", color="#2b6cb0", ms=7)
end, Tend = path[-1], (path[-1] - path[-2]) / np.linalg.norm(path[-1] - path[-2])
zero = end + 0.5 * tau * Tend
ax.add_patch(Circle(zero, 0.018, fill=False, ec="#c53030", lw=2))
ax.annotate("source", path[0], xytext=(0.2, 0.36), fontsize=9, color="#2b6cb0", bbox=dict(fc="white", ec="none", alpha=0.9),
            arrowprops=dict(arrowstyle="->", color="#2b6cb0"))
T0 = (path[1] - path[0]) / np.linalg.norm(path[1] - path[0])
spur = path[0] - 1.5 * tau * T0
ax.add_patch(Circle(spur, 0.018, fill=False, ec="#dd6b20", lw=2))
ax.annotate("spurious zero behind the source\n(removed by the special vertical)",
            spur, xytext=(0.02, 0.06), fontsize=8, color="#dd6b20", bbox=dict(fc="white", ec="none", alpha=0.9),
            arrowprops=dict(arrowstyle="->", color="#dd6b20"))
ax.annotate(r"wanted zero: $\tau/2$ past the endpoint", zero, xytext=(0.02, 0.9),
            fontsize=9, color="#c53030", bbox=dict(fc="white", ec="none", alpha=0.9), arrowprops=dict(arrowstyle="->", color="#c53030"))
from matplotlib.patches import Patch
ax.legend(handles=[Patch(color="#c6f6d5", label=r"$r\leq\tau$: follow $T$, pull in"),
                   Patch(color="#fefcbf", label=r"$\tau\leq r\leq2\tau$: turn to $-T$"),
                   Patch(color="#fed7d7", label=r"$2\tau\leq r\leq3\tau$: turn to $\mathbf{e}$"),
                   Patch(color="#f7fafc", label=r"$r\geq3\tau$: default $\mathbf{e}$")],
          loc="lower right", fontsize=7.5, framealpha=0.95)
ax.set_xlim(0, 1); ax.set_ylim(0, 1); ax.set_aspect("equal")
ax.set_xticks([]); ax.set_yticks([])
ax.set_title(r"The displacement field $\Phi$ around one rounded path", fontsize=10)
fig.tight_layout()
fig.savefig("../latex/figures/field.pdf")

# numerical check: minimum field norm away from both zeros
mins = []
for i, y in enumerate(xs):
    for j, x in enumerate(xs):
        if np.hypot(x - end[0], y - end[1]) > 2 * tau and \
                np.hypot(x - spur[0], y - spur[1]) > tau:
            mins.append(M[i, j])
print("min |Phi| away from the two zeros:", min(mins))
