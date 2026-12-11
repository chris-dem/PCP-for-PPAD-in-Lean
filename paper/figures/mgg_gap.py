"""Spectral gap of the half-lazy Margulis-Gabber-Galil replica averaging operator.

A averages a replica with its 8 MGG neighbours on (Z/q)^2 plus 8 copies of itself:
    A = (8 I + sum of the 8 MGG moves) / 16.
The paper uses ||A Y|| <= (1 - kappa) ||Y|| on mean-zero Y with kappa = 1/100.
We compute the true contraction factor numerically for small q, and simulate the
synchronization dynamics X <- A X + (bounded adversarial drift).

Output: ../latex/figures/mgg_gap.pdf
"""
import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as spla
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt


def mgg_operator(q):
    n = q * q
    idx = lambda a, b: (a % q) * q + (b % q)
    rows, cols, vals = [], [], []
    for a in range(q):
        for b in range(q):
            i = idx(a, b)
            moves = [(a + 2 * b, b), (a - 2 * b, b),
                     (a + 2 * b + 1, b), (a - (2 * b + 1), b),
                     (a, b + 2 * a), (a, b - 2 * a),
                     (a, b + 2 * a + 1), (a, b - (2 * a + 1))]
            for (x, y) in moves:
                rows.append(i); cols.append(idx(x, y)); vals.append(1 / 16)
            rows.append(i); cols.append(i); vals.append(8 / 16)
    return sp.csr_matrix((vals, (rows, cols)), shape=(n, n))


def contraction_factor(q):
    """Norm of A on mean-zero vectors (A need not be symmetric: use singular values)."""
    A = mgg_operator(q)
    n = q * q
    P = lambda v: v - v.mean()
    op = spla.LinearOperator((n, n), matvec=lambda v: P(A @ P(v)),
                             rmatvec=lambda v: P(A.T @ P(v)))
    s = spla.svds(op, k=1, return_singular_vectors=False, tol=1e-8)
    return float(s[0])


qs = list(range(3, 41))
factors = [contraction_factor(q) for q in qs]

# synchronization dynamics with an adversarial bounded drift
rng = np.random.default_rng(0)
q = 25
A = mgg_operator(q)
n = q * q
b = 0.05  # per-replica drift bound (plays the role of 2 beta B_1 + C eps)
X = rng.uniform(-1, 2, size=n)
dis = []
for t in range(60):
    dis.append(np.sqrt(np.mean((X - X.mean()) ** 2)))
    drift = b * np.sign(rng.standard_normal(n))  # arbitrary bounded "wrong decisions"
    X = np.clip(A @ X + drift, -1, 2)
kappa_true = 1 - contraction_factor(q)

fig, axs = plt.subplots(1, 2, figsize=(9.2, 3.3))
ax = axs[0]
ax.plot(qs, factors, "o-", ms=3, color="#2b6cb0", label=r"true $\|A\|$ on mean-zero vectors")
ax.axhline(0.99, color="#c53030", ls="--", lw=1.2, label=r"paper's bound $1-\kappa=0.99$")
ax.set_xlabel(r"$q$ (replicas $=q^2$)")
ax.set_ylabel("contraction factor")
ax.set_ylim(0.5, 1.0)
ax.set_title("Expander gap of the replica averaging")
ax.legend(fontsize=8, loc="lower right")

ax = axs[1]
ax.semilogy(dis, color="#2f855a", label=r"$\|X-\bar X\|$ (rms)")
ax.axhline(b / kappa_true, color="#805ad5", ls=":", lw=1.4,
           label=r"bound $b/\kappa$ (true $\kappa$)")
ax.set_xlabel("update rounds")
ax.set_title(r"Synchronization despite wrong decisions ($q=25$)")
ax.legend(fontsize=8)
fig.tight_layout()
fig.savefig("../latex/figures/mgg_gap.pdf")
print("factors:", [round(f, 3) for f in factors])
print("kappa_true(q=25)=", kappa_true, "final disagreement", dis[-1])
