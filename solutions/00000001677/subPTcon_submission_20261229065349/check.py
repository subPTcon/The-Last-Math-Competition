"""Exact, independent finite checks for TLMC 00000001677 (Python 3.10+).

Face slots are words, starting with the side of the seed triangle.
Children are generated from unordered pairs of vertices. No ordering
of the three corners, orientation of edges or floating point is needed.
All assertions concern cross-checks. The proof is entirely in Lean.
"""

from collections import Counter
from itertools import combinations
from math import prod
from random import Random


def children(face, v):
    return tuple(frozenset((a, b, v)) for a, b in combinations(sorted(face), 2))


def initial(sides):
    return {(i,): frozenset(range(3)) for i in range(sides)}


def step(front, word, v):
    new = front.copy()
    face = new.pop(word)
    for i, child in enumerate(children(face, v)):
        new[word + (i,)] = child
    return new


def marks(front, groups, counts, v):
    """Recompute all three one-step means with integer denominators."""
    for i, base in enumerate(children(frozenset(range(3)), 3)):
        root = (0, i)
        local = [g for w, g in front.items() if w[:2] == root]
        m, total = len(local), len(front)
        weight = sum(len(base & g) for g in local)
        t, volume, cut = counts.get(root, (0, 0, 0))
        assert m == 2 * t + 1 and weight == 3 + cut
        assert weight <= 3 * m
        if t:
            assert m <= volume
        else:
            assert m == 1 and weight == 3

        # A global choice outside the region leaves the ratio unchanged.
        # The common denominator for the sum of all next ratios is m*(m+2).
        numerator = (total - m) * weight * (m + 2)
        for g in local:
            replacement = sum(len(h & base) for h in children(g, v))
            next_weight = weight - len(g & base) + replacement
            numerator += m * next_weight
        assert numerator == (total * (m + 2) - m) * weight
        assert 3 * numerator <= (3 * total - 1) * (m + 2) * weight
    assert groups.get((0, 0), set()).isdisjoint(groups.get((0, 1), set()))


def check(sides, history, front):
    n = len(history) + 3
    assert len(front) == sides + 2 * len(history)
    if history:
        assert len(set(front.values())) == len(front)

    # Reconstruct the undirected graph, without parent arcs.
    adj = [set() for _ in range(n)]
    for v in range(3):
        adj[v] = set(range(3)) - {v}
    groups = {}
    for v, (word, face) in enumerate(history, 3):
        assert len(face) == 3 and max(face) < v
        assert all(b in adj[a] for a, b in combinations(face, 2))
        for u in face:
            adj[u].add(v)
            adj[v].add(u)
        for k in range(1, len(word) + 1):
            groups.setdefault(word[:k], set()).add(v)
    for face in front.values():
        assert len(face) == 3
        assert all(b in adj[a] for a, b in combinations(face, 2))
    total = sum(map(len, adj))
    assert total == 6 * n - 12

    counts = {}
    for v, (word, boundary) in enumerate(history, 3):
        vertices = groups[word]
        t = len(vertices)
        assert min(vertices) == v and vertices.isdisjoint(boundary)
        assert all(adj[u] & vertices & set(range(u)) for u in vertices if u != v)
        assert all(adj[u] - vertices <= boundary for u in vertices)
        volume = sum(len(adj[u]) for u in vertices)
        cut = sum(len(adj[u] - vertices) for u in vertices)
        twice = volume - cut
        assert twice % 2 == 0 and twice >= 2 * (t - 1)
        assert volume == 3 * t + twice // 2
        assert 4 * t - 1 <= volume <= 6 * t
        assert 2 * cut <= volume + 3
        counts[word] = (t, volume, cut)

    # Check every threshold at which the block argument applies.
    by_size = sorted(counts.values())
    for k in range(1, (n - 3) // 2 + 1):
        t, volume, cut = next(row for row in by_size if row[0] >= k)
        assert k <= t <= 3 * k
        assert 4 * k - 1 <= volume <= 18 * k
        if k >= 2 and 3 * k * k + 2 <= n:
            r = k - 1
            assert k * volume <= total
            assert 2 * r * cut * total <= (r + 2) * volume * (total - volume)
    if sides == 1 and history:
        marks(front, groups, counts, n)


def exhaustive(sides, depth):
    sizes = Counter()

    def visit(history, front):
        t = len(history)
        check(sides, history, front)
        sizes[t] += 1
        if t < depth:
            for w, face in front.items():
                visit(history + [(w, face)], step(front, w, 3 + t))

    visit([], initial(sides))
    for t in range(depth + 1):
        assert sizes[t] == prod(sides + 2 * i for i in range(t))
    print(f"{sides} side(s), histories by number of insertions: {list(sizes.values())}")
    return sum(sizes.values())


def larger():
    trials = 0
    for sides in (1, 2):
        for mode in ("fan", "breadth", "uniform"):
            rng = Random(1677)
            history, front = [], initial(sides)
            for v in range(3, 130):
                if mode == "fan":
                    w = next(w for w, g in front.items() if w[0] == 0 and {0, 1} <= g)
                elif mode == "breadth":
                    w = next(iter(front))
                else:
                    w = rng.choice(tuple(front))
                history.append((w, front[w]))
                front = step(front, w, v)
                if v + 1 in (13, 14, 28, 29, 49, 50, 77, 110, 130):
                    check(sides, history, front)
                    trials += 1
    print(f"Larger checks across thresholds: {trials}")
    assert trials == 54


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the checks.")
    total = exhaustive(1, 6) + exhaustive(2, 5)
    print(f"Exhaustive histories including all prefixes: {total}")
    larger()
    print("All exact checks passed.")
