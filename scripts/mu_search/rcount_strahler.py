"""
Test Gemini's claim: forced exponent = Strahler(merge tree) + 2, against the exact 2-valued BFS count.

Merge tree of a path-shaped system: leaves = components, internal node = edge (type U/E),
children = the two segments it joins (built by edges merged earlier).
Candidate Strahler-type rank (to be tested, several variants):
  leaf or U-free subtree -> -1 ; U node -> 0 ; E node with child ranks a, b -> a+1 if a == b (>= 0) else max(a, b)
and the formula count = rank + 2 (count = 0 is the slot-1 kill: the 1..k path has no U edge).
"""
import itertools, sys, time
from rcount import rcount, INF
from rcount_paths import path_links


def rank(k, types, order):
    # build the merge tree recursively over segment [lo, hi]
    def node(lo, hi):
        if lo == hi:
            return -1
        # the edge merged last within [lo, hi] (edges lo..hi-1)
        r = max(range(lo, hi), key=lambda e: order[e])
        a, b = node(lo, r), node(r + 1, hi)
        if types[r] == 'U':
            return 0
        if a == b == -1:
            return -1          # E-only subtree: free (crossed at a constant point)
        return a + 1 if a == b else max(a, b)
    return node(0, k - 1)


if __name__ == '__main__':
    kmax = int(sys.argv[1]) if len(sys.argv) > 1 else 7
    for k in range(2, kmax + 1):
        t0 = time.time()
        agree = disagree = 0
        bad = []
        hist = {}
        for types in itertools.product('UE', repeat=k - 1):
            for order in itertools.permutations(range(k - 1)):
                L = path_links(k, types, order)
                c = min(rcount(k, L, 1), rcount(k, L, 2))
                if 'U' not in types:
                    pred = 0
                else:
                    pred = rank(k, types, order) + 2
                hist[c] = hist.get(c, 0) + 1
                if c == pred:
                    agree += 1
                else:
                    disagree += 1
                    if len(bad) < 8:
                        bad.append((''.join(types), order, c, pred))
        h = {('inf' if a == INF else a): b for a, b in sorted(hist.items())}
        print(f"k={k}: histogram {h}; formula agrees {agree}, disagrees {disagree} ({time.time()-t0:.1f}s)")
        for b in bad:
            print("   mismatch:", b)
        sys.stdout.flush()
