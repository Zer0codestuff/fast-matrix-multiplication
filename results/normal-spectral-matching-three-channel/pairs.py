"""Floating-point finite pairs following Section 3 of PROOF.md.

This is a numerical cross-check, not part of the proof. It does not import
check.py. A denser slow profile and a sharp Fourier cut-off replace the
Fejer average, so moderate orders already show the limit.
Usage: python3 pairs.py [cells bandwidth]. Needs NumPy and SciPy.
"""
import sys
from pathlib import Path
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

a, l = 0.482659758755, 0.109894297538
X = 3 * a
Y = X - 0.958
HA, HB = np.array([a, l, Y]), np.array([-a, -l, X])
rows = np.loadtxt(Path(__file__).with_name("points.txt"), skiprows=1) / 1e10
n = len(rows)
T = rows[:, 4:6].sum() / (n * np.pi)
M = 512
t = 2 * np.pi * np.arange(M) / M


def locate(h, q):
    """Cell and fraction where the integrated clock equals q."""
    left = (1 - h) * rows[:, 4] + h * rows[:, 6]
    right = (1 - h) * rows[:, 5] + h * rows[:, 7]
    total = np.r_[0, np.cumsum((left + right) / (2 * n))]
    i = np.clip(np.searchsorted(total, q, "right") - 1, 0, n - 1)
    r, slope = (q - total[i]) * n, (right[i] - left[i]) / 2
    root = np.sqrt(np.maximum(0, left[i] ** 2 + 4 * slope * r))
    return i, np.clip(2 * r / (left[i] + root), 0, 1)


def loop(s, d, blend):
    """Samples of U(y,t). The phase moves from t/2 (0) to the clock (1)."""
    h, back = min(1, (1 - s) / 0.003), t > np.pi
    i, u = locate(h, T * np.where(back, 2 * np.pi - t, t) / 2)
    f = 2 * np.arctan((i + u) / n)
    f = (1 - blend) * t / 2 + blend * np.where(back, np.pi - f, f)
    z = (1 - h) * ((1 - u)[:, None] * rows[i, 0:2] + u[:, None] * rows[i, 2:4])
    z[back, 1] *= -1
    W = np.zeros((M, 3, 3))
    W[:, :2, 2], W[:, 2, :2] = z, -z
    V = np.zeros((M, 3, 3), complex)
    V[:, 0, 0] = V[:, 1, 1] = s * np.cos(f)
    V[:, 0, 1] = -np.sin(f) + 1j * d * np.cos(f)
    V[:, 1, 0] = np.sin(f) + 1j * d * np.cos(f)
    V[:, 2, 2] = 1
    U = (2 * np.linalg.inv(np.eye(3) - W) - np.eye(3)) @ V
    U[:, :, :2] *= np.exp(-0.5j * t)[:, None, None]
    return U


def profile(y):
    """Plateau, phase blend, ramp in s, then the window 0.997 <= s <= 1."""
    if y > 0.5:
        s, d, blend = profile(1 - y)
        return s, -d, blend
    if y < 0.16:
        return 0.0, -1.0, max(0.0, (y - 0.06) / 0.1)
    edge = np.arcsin(0.997)
    if y < 0.26:
        angle = edge * (y - 0.16) / 0.1
    else:
        angle = edge + (np.pi / 2 - edge) * (y - 0.26) / 0.24
    return np.sin(angle), -np.cos(angle), 1.0


def distance(alpha, beta):
    """Bottleneck matching distance, by bisection over the pair distances."""
    gap = np.abs(alpha[:, None] - beta[None, :])
    levels = np.unique(np.round(gap[gap < 6], 9))
    lo, hi = 0, len(levels) - 1
    while lo < hi:
        mid = (lo + hi) // 2
        match = maximum_bipartite_matching(csr_matrix(gap <= levels[mid] + 1e-8))
        lo, hi = (lo, mid) if (match >= 0).all() else (mid + 1, hi)
    return levels[lo]


def pair(N, K):
    # Any unitary Q gives a valid pair, so the cut-off only affects the norm.
    if not 1 <= K < M // 2:
        raise ValueError("bandwidth out of range")
    Q = np.zeros((3 * N, 3 * (N + 1)), complex)
    for j in range(N + 1):
        F = np.fft.fft(loop(*profile(j / N)), axis=0) / M
        for k in range(max(-K, -j), min(K, N - 1 - j) + 1):
            Q[3 * (j + k) : 3 * (j + k) + 3, 3 * j : 3 * j + 3] = F[k]
    cell, label = np.divmod(np.arange(3 * (N + 1)), 3)
    keep = (label == 0) | ((cell < N) & ((label == 2) | (cell > 0)))
    cell, label = cell[keep], label[keep]
    u, _, vh = np.linalg.svd(Q[:, keep])
    Q = u @ vh
    alpha = 2 * cell + (label == 2) + 1j * T * HA[label]
    beta = (2 * np.arange(N)[:, None] + 1 + 1j * T * HB).ravel()
    norm = np.linalg.norm(Q * alpha - beta[:, None] * Q, 2)
    dist = distance(alpha, beta)
    print(f"order {3*N} bandwidth {K} norm {norm:.6f} limit {T:.6f} "
          f"distance {dist:.6f} formula {np.hypot(1, 2*a*T):.6f} "
          f"ratio {dist/norm:.6f}", flush=True)


if __name__ == "__main__":
    pair(*(map(int, sys.argv[1:3]) if len(sys.argv) > 2 else (400, 20)))
