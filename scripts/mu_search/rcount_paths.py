"""
Exhaustive R-count over path-shaped hybrid systems.

Reduction: only the tree path 1 = v_0 - v_1 - ... - v_m = k matters. Side branches never join two
path segments, and redundant links / earlier ("parallel") derivations only add equalities. So a
2-valued walk in the path-shaped system lifts to any system containing it, with the same number of R-steps.
Hence  max over path-shaped sequential systems  bounds the forced count for the whole class.

A path-shaped system: k components, edges e_r = (r, r+1), each with a type U/E and a merge time
(a permutation). The validity partition of e_r = the segments joined by edges merged before e_r.
"""
import itertools, sys, time
from rcount import rcount, INF


def path_links(k, types, order):
    """order[r] = merge time of edge r."""
    links = []
    for r in range(k - 1):
        # segments formed by edges merged strictly before e_r
        blocks, cur = [], [0]
        for s in range(k - 1):
            if order[s] < order[r]:
                cur.append(s + 1)
            else:
                blocks.append(cur)
                cur = [s + 1]
        blocks.append(cur)
        links.append((types[r], r, r + 1, blocks))
    return links


if __name__ == '__main__':
    kmax = int(sys.argv[1]) if len(sys.argv) > 1 else 7
    for k in range(2, kmax + 1):
        t0 = time.time()
        hist = {}
        ex = {}
        for types in itertools.product('UE', repeat=k - 1):
            for order in itertools.permutations(range(k - 1)):
                links = path_links(k, types, order)
                c1 = rcount(k, links, 1)
                c2 = rcount(k, links, 2)
                m = min(c1, c2)
                hist[m] = hist.get(m, 0) + 1
                ex.setdefault(m, (''.join(types), order, c1, c2))
        print(f"k={k}: {sum(hist.values())} systems, forced count histogram "
              f"{ {('inf' if a == INF else a): b for a, b in sorted(hist.items())} } ({time.time()-t0:.1f}s)")
        for m in sorted(ex):
            if m >= 3:
                print(f"   example with count {('inf' if m == INF else m)}: types={ex[m][0]} merge-order={ex[m][1]} slots=({ex[m][2]},{ex[m][3]})")
        sys.stdout.flush()
