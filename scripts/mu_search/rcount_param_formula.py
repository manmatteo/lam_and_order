import itertools, sys
from multiprocessing import Pool
from rcount_paths import path_links
from rcount_strahler import rank
from rcount_param2 import count, INF


def work(args):
    k, types = args
    agree = dis = 0
    bad = []
    for order in itertools.permutations(range(k - 1)):
        c = count(k, path_links(k, types, order))
        r = rank(k, types, order)
        pred = 0 if 'U' not in types else r + 1
        # the parameter component is the last one: a U-free path still forces count 0 (no U link at all)
        if c == pred:
            agree += 1
        else:
            dis += 1
            if len(bad) < 3:
                bad.append((types, order, c, r))
    return agree, dis, bad


if __name__ == '__main__':
    for k in range(2, int(sys.argv[1]) + 1):
        A = D = 0; B = []
        with Pool(10) as pool:
            for a, d, b in pool.imap_unordered(work, [(k, ''.join(t)) for t in itertools.product('UE', repeat=k - 1)]):
                A += a; D += d; B += b
        print(f"k={k}: count == rank+1 for {A}, differs for {D}; e.g. {B[:4]}", flush=True)
