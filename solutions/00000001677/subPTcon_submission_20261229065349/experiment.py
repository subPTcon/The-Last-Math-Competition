"""Optional floating-point illustration for TLMC 00000001677.

Requires NumPy. Run with OPENBLAS_NUM_THREADS=1 for small dense matrices.
The seed is reset for each row so each sample grows along a fixed history.
No numerical computation is used in the proof.
"""

import random

import numpy as np


def model(n, sample, fan=False):
    rng = random.Random(958322 + sample)
    faces = [(0, 1, 2)]
    adj = np.zeros((n, n))
    adj[:3, :3] = 1 - np.eye(3)
    for x in range(3, n):
        a, b, c = faces.pop(-1 if fan else rng.randrange(len(faces)))
        for u in (a, b, c):
            adj[u, x] = adj[x, u] = 1
        faces.extend([(x, b, c), (a, x, c), (a, b, x)])

    d = adj.sum(axis=1)
    assert d.sum() == 6 * n - 12
    if fan:
        assert d[0] == d[1] == n - 1 and d[2:].max() <= 4
    inv = 1 / np.sqrt(d)
    lap = np.eye(n) - adj * inv[:, None] * inv
    assert np.max(np.abs(lap - lap.T)) < 1e-14
    assert np.max(np.abs(lap @ np.sqrt(d))) < 1e-10
    spectrum = np.linalg.eigvalsh(lap)
    assert abs(spectrum[0]) < 1e-10
    assert 0 < spectrum[1] and spectrum[-1] <= 2 + 1e-10
    if fan:
        assert spectrum[1] >= 0.5 - 1e-10
    return float(spectrum[1])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the checks.")
    assert abs(model(3, 0) - 1.5) < 1e-12
    assert abs(model(4, 0) - 4 / 3) < 1e-12
    print("vertices  mean of 12 uniform gaps  fixed-edge gap")
    for order in (16, 32, 64, 128, 256, 512, 1024):
        gaps = [model(order, i) for i in range(12)]
        print(f"{order:8d}  {np.mean(gaps):23.7f}  {model(order, 0, True):14.7f}")
