"""
Hash-consed integer term store for the free order-n Hagemann-Mitschke (HM_n) algebra.

Every node id is a canonical NORMAL FORM under the confluent, terminating TRS
(LPO M_1 > ... > M_n):
    M_i(a, a, a) -> a
    M_1(a, b, b) -> a
    M_i(a, a, c) -> M_{i+1}(a, c, c)   (1 <= i < n)
    M_n(a, a, c) -> c

Because terms are normalized on interning, free-algebra equality is exact
integer equality of ids.

Automatically compiles and loads the C11 accelerator `hm_core.c` via `cc`/`clang`
(zero third-party Python dependencies), falling back to pure Python if no C
compiler is available.
"""
import ctypes
import os
import platform
import shutil
import subprocess
from array import array

_HERE = os.path.dirname(os.path.abspath(__file__))
_C_SRC = os.path.join(_HERE, 'hm_core.c')
_LIB_EXT = '.dylib' if platform.system() == 'Darwin' else '.so'
_C_LIB = os.path.join(_HERE, '_hm_core' + _LIB_EXT)
_LIB = None


def _load_c_lib():
    global _LIB
    if _LIB is not None:
        return _LIB if _LIB is not False else None
    if not os.path.exists(_C_SRC):
        _LIB = False
        return None
    need_build = (not os.path.exists(_C_LIB)) or (
        os.path.getmtime(_C_SRC) > os.path.getmtime(_C_LIB)
    )
    if need_build:
        cc = shutil.which('cc') or shutil.which('clang') or shutil.which('gcc')
        if not cc:
            _LIB = False
            return None
        flags = ['-O3', '-std=c11', '-fPIC']
        if platform.system() == 'Darwin':
            flags.append('-dynamiclib')
        else:
            flags.append('-shared')
        tmp = _C_LIB + '.tmp'
        cmd = [cc, *flags, _C_SRC, '-o', tmp]
        try:
            subprocess.run(cmd, check=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            os.replace(tmp, _C_LIB)
        except Exception:
            if os.path.exists(tmp):
                os.unlink(tmp)
            _LIB = False
            return None
    try:
        lib = ctypes.CDLL(_C_LIB)
    except OSError:
        _LIB = False
        return None

    u8_p = ctypes.POINTER(ctypes.c_uint8)
    u32_p = ctypes.POINTER(ctypes.c_uint32)
    u32_pp = ctypes.POINTER(u32_p)
    vp = ctypes.c_void_p

    lib.hm_create.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.c_int]
    lib.hm_create.restype = vp
    lib.hm_destroy.argtypes = [vp]
    lib.hm_destroy.restype = None
    lib.hm_size.argtypes = [vp]
    lib.hm_size.restype = ctypes.c_uint32
    lib.hm_node.argtypes = [vp, ctypes.c_uint32, u8_p, u32_p, u32_p, u32_p]
    lib.hm_node.restype = None
    lib.hm_mk.argtypes = [vp, ctypes.c_uint8, ctypes.c_uint32, ctypes.c_uint32, ctypes.c_uint32]
    lib.hm_mk.restype = ctypes.c_uint32
    lib.hm_mk_many.argtypes = [vp, ctypes.c_size_t, u8_p, u32_p, u32_p, u32_p, u32_p]
    lib.hm_mk_many.restype = None
    lib.hm_subst_many.argtypes = [vp, ctypes.c_size_t, u32_p, u32_p, u32_p]
    lib.hm_subst_many.restype = None
    lib.hm_mirror_many.argtypes = [vp, ctypes.c_size_t, u32_p, u32_p, u32_p]
    lib.hm_mirror_many.restype = None
    lib.hm_gen_depth1.argtypes = [vp, ctypes.c_size_t, u32_p, u32_pp]
    lib.hm_gen_depth1.restype = ctypes.c_uint32
    lib.hm_propagate_layer.argtypes = [
        vp, ctypes.c_size_t, u32_p, u32_p, u32_p,
        ctypes.c_size_t, u32_p, ctypes.c_int, ctypes.c_uint32,
        u32_pp, u32_pp, u32_pp,
    ]
    lib.hm_propagate_layer.restype = ctypes.c_uint32
    lib.hm_free_u32.argtypes = [u32_p]
    lib.hm_free_u32.restype = None
    _LIB = lib
    return lib


def _to_u32_buf(seq):
    if isinstance(seq, array) and seq.typecode == 'I':
        return seq
    return array('I', seq)


def _buf_ptr(buf):
    addr, _ = buf.buffer_info()
    return ctypes.cast(addr, ctypes.POINTER(ctypes.c_uint32))


class TermStore:
    """Hash-consed HM_n normal-form store (C-accelerated with pure-Python fallback)."""

    def __init__(self, n, nvars, cap_log=20, force_python=False):
        self.n = int(n)
        self.nvars = int(nvars)
        self._lib = None if force_python else _load_c_lib()
        if self._lib is not None:
            self._st = self._lib.hm_create(self.n, self.nvars, int(cap_log))
            if not self._st:
                raise MemoryError('hm_create failed')
        else:
            self._st = None
            self._op = [0] * self.nvars
            self._a = [0] * self.nvars
            self._b = [0] * self.nvars
            self._c = [0] * self.nvars
            self._ht = {}

    @property
    def backend(self):
        return 'c' if self._lib is not None else 'python'

    def __del__(self):
        if getattr(self, '_st', None) and getattr(self, '_lib', None):
            self._lib.hm_destroy(self._st)
            self._st = None

    def size(self):
        if self._lib is not None:
            return int(self._lib.hm_size(self._st))
        return len(self._op)

    def mk(self, op, a, b, c):
        if self._lib is not None:
            return int(self._lib.hm_mk(self._st, op, a, b, c))
        n = self.n
        while True:
            if a == b == c:
                return a
            if op == 1 and b == c:
                return a
            if a == b:
                if op == n:
                    return c
                op += 1
                b = c
                continue
            break
        key = (op, a, b, c)
        nid = self._ht.get(key)
        if nid is None:
            nid = len(self._op)
            self._op.append(op)
            self._a.append(a)
            self._b.append(b)
            self._c.append(c)
            self._ht[key] = nid
        return nid

    def node(self, i):
        if self._lib is not None:
            op = ctypes.c_uint8()
            a = ctypes.c_uint32()
            b = ctypes.c_uint32()
            c = ctypes.c_uint32()
            self._lib.hm_node(self._st, i, ctypes.byref(op), ctypes.byref(a), ctypes.byref(b), ctypes.byref(c))
            return (int(op.value), int(a.value), int(b.value), int(c.value))
        return (self._op[i], self._a[i], self._b[i], self._c[i])

    def intern(self, t, vmap):
        """Intern a tuple term (i, x, y, z) or variable name (str) -> canonical id."""
        if isinstance(t, str):
            return int(vmap[t])
        return self.mk(t[0], self.intern(t[1], vmap), self.intern(t[2], vmap), self.intern(t[3], vmap))

    def to_tuple(self, i, vnames):
        if i < self.nvars:
            return vnames[i]
        op, a, b, c = self.node(i)
        return (op, self.to_tuple(a, vnames), self.to_tuple(b, vnames), self.to_tuple(c, vnames))

    def show(self, i, vnames):
        if i < self.nvars:
            return vnames[i]
        op, a, b, c = self.node(i)
        return f"M{op}({self.show(a, vnames)},{self.show(b, vnames)},{self.show(c, vnames)})"

    def mk_many(self, ops, aa, bb, cc):
        """Batch-intern M_op(a, b, c) -> array('I')."""
        cnt = len(aa)
        if cnt == 0:
            return array('I')
        if self._lib is not None:
            obuf = ops if (isinstance(ops, array) and ops.typecode == 'B') else array('B', ops)
            abuf, bbuf, cbuf = _to_u32_buf(aa), _to_u32_buf(bb), _to_u32_buf(cc)
            out = array('I', [0]) * cnt
            oaddr, _ = obuf.buffer_info()
            self._lib.hm_mk_many(
                self._st, cnt,
                ctypes.cast(oaddr, ctypes.POINTER(ctypes.c_uint8)),
                _buf_ptr(abuf), _buf_ptr(bbuf), _buf_ptr(cbuf), _buf_ptr(out),
            )
            return out
        return array('I', (self.mk(o, a, b, c) for o, a, b, c in zip(ops, aa, bb, cc)))

    def identity(self):
        return list(range(self.nvars))

    def subst(self, roots, vmap):
        """Batch substitution on an iterable of term ids -> array('I')."""
        rbuf = _to_u32_buf(roots)
        cnt = len(rbuf)
        if cnt == 0:
            return array('I')
        if self._lib is not None:
            vbuf = _to_u32_buf(vmap)
            out = array('I', [0]) * cnt
            self._lib.hm_subst_many(self._st, cnt, _buf_ptr(rbuf), _buf_ptr(vbuf), _buf_ptr(out))
            return out
        memo = {v: int(vmap[v]) for v in range(self.nvars)}
        def go(i):
            r = memo.get(i)
            if r is not None:
                return r
            r = self.mk(self._op[i], go(self._a[i]), go(self._b[i]), go(self._c[i]))
            memo[i] = r
            return r
        return array('I', (go(i) for i in rbuf))

    def mirror(self, roots, vmap):
        """Batch HM_n self-duality: M_i(a,b,c) -> M_{n+1-i}(c',b',a'), var v -> vmap[v]."""
        rbuf = _to_u32_buf(roots)
        cnt = len(rbuf)
        if cnt == 0:
            return array('I')
        if self._lib is not None:
            vbuf = _to_u32_buf(vmap)
            out = array('I', [0]) * cnt
            self._lib.hm_mirror_many(self._st, cnt, _buf_ptr(rbuf), _buf_ptr(vbuf), _buf_ptr(out))
            return out
        memo = {v: int(vmap[v]) for v in range(self.nvars)}
        n1 = self.n + 1
        def go(i):
            r = memo.get(i)
            if r is not None:
                return r
            r = self.mk(n1 - self._op[i], go(self._c[i]), go(self._b[i]), go(self._a[i]))
            memo[i] = r
            return r
        return array('I', (go(i) for i in rbuf))

    def gen_depth1(self, base):
        """All unique depth<=1 normal forms built from base term ids -> array('I')."""
        bbuf = _to_u32_buf(base)
        if self._lib is not None:
            out_p = ctypes.POINTER(ctypes.c_uint32)()
            cnt = int(self._lib.hm_gen_depth1(self._st, len(bbuf), _buf_ptr(bbuf), ctypes.byref(out_p)))
            res = array('I', (out_p[i] for i in range(cnt)))
            self._lib.hm_free_u32(out_p)
            return res
        seen = set()
        out = array('I')
        for x in bbuf:
            if x not in seen:
                seen.add(x); out.append(x)
        for op in range(1, self.n + 1):
            for a in bbuf:
                for b in bbuf:
                    for c in bbuf:
                        nid = self.mk(op, a, b, c)
                        if nid not in seen:
                            seen.add(nid); out.append(nid)
        return out

    def propagate_layer(self, pool, in_map, out_map, targets_in, one_var_top=False, max_out=2_000_000):
        """
        Exact inverse-image propagation of one Bekic component layer:
        Find all distinct outgoing NF(T[out_map]) reachable by T built from `pool`
        (depth +1, or bare term in pool) with NF(T[in_map]) in `targets_in`.
        Returns (out_targets, witnesses, src_targets) as three array('I') of equal length.
        """
        pbuf = _to_u32_buf(pool)
        ibuf = _to_u32_buf(in_map)
        obuf = _to_u32_buf(out_map)
        tbuf = _to_u32_buf(targets_in)
        if self._lib is not None:
            ot_p = ctypes.POINTER(ctypes.c_uint32)()
            ow_p = ctypes.POINTER(ctypes.c_uint32)()
            os_p = ctypes.POINTER(ctypes.c_uint32)()
            cnt = int(self._lib.hm_propagate_layer(
                self._st, len(pbuf), _buf_ptr(pbuf), _buf_ptr(ibuf), _buf_ptr(obuf),
                len(tbuf), _buf_ptr(tbuf), 1 if one_var_top else 0, int(max_out),
                ctypes.byref(ot_p), ctypes.byref(ow_p), ctypes.byref(os_p),
            ))
            # fast bulk copy via ctypes slice/memoryview
            if cnt == 0:
                out_t, out_w, out_s = array('I'), array('I'), array('I')
            else:
                out_t = array('I'); out_t.frombytes(ctypes.string_at(ot_p, cnt * 4))
                out_w = array('I'); out_w.frombytes(ctypes.string_at(ow_p, cnt * 4))
                out_s = array('I'); out_s.frombytes(ctypes.string_at(os_p, cnt * 4))
            self._lib.hm_free_u32(ot_p)
            self._lib.hm_free_u32(ow_p)
            self._lib.hm_free_u32(os_p)
            return out_t, out_w, out_s

        # Pure-Python fallback (same exact 5-case inverse-image algorithm)
        in_imgs = self.subst(pbuf, ibuf)
        out_imgs = self.subst(pbuf, obuf)
        dedup = {}
        bkts = {}
        nvars = self.nvars
        for t, ii, oi in zip(pbuf, in_imgs, out_imgs):
            key = (ii, oi, (t < nvars) if one_var_top else False)
            if key not in dedup:
                dedup[key] = t
                bkts.setdefault(ii, []).append((t, oi))
        eq_pairs = []
        eq_seen = set()
        for items in bkts.values():
            if len(items) < 2:
                continue
            for t1, o1 in items:
                for t2, o2 in items:
                    if o1 == o2:
                        continue
                    k = (o1, o2, (t1 < nvars or t2 < nvars) if one_var_top else False)
                    if k not in eq_seen:
                        eq_seen.add(k)
                        eq_pairs.append((t1, t2, o1, o2))
        seen = set()
        out_t, out_w, out_s = array('I'), array('I'), array('I')
        def add(oid, op, a, b, c, bare, src):
            if len(out_t) >= max_out or oid in seen:
                return
            seen.add(oid)
            w = bare if op == 0 else self.mk(op, a, b, c)
            out_t.append(oid); out_w.append(w); out_s.append(src)
        n = self.n
        for G in tbuf:
            if len(out_t) >= max_out:
                break
            bg = bkts.get(G, ())
            for tx, ox in bg:
                add(ox, 0, 0, 0, 0, tx, G)
                vx = tx < nvars
                for t1, t2, o1, o2 in eq_pairs:
                    if one_var_top and not (vx or t1 < nvars or t2 < nvars):
                        continue
                    add(self.mk(1, ox, o1, o2), 1, tx, t1, t2, 0, G)
                    add(self.mk(n, o1, o2, ox), n, t1, t2, tx, 0, G)
            if n > 2 and len(bg) >= 2:
                for tx, ox in bg:
                    for ty, oy in bg:
                        for tz, oz in bg:
                            if ox == oy == oz:
                                continue
                            if one_var_top and not (tx < nvars or ty < nvars or tz < nvars):
                                continue
                            for op in range(2, n):
                                add(self.mk(op, ox, oy, oz), op, tx, ty, tz, 0, G)
            if G >= nvars:
                gop, ga, gb, gc = self.node(G)
                ba, bb, bc = bkts.get(ga, ()), bkts.get(gb, ()), bkts.get(gc, ())
                for tx, ox in ba:
                    for ty, oy in bb:
                        for tz, oz in bc:
                            if one_var_top and not (tx < nvars or ty < nvars or tz < nvars):
                                continue
                            add(self.mk(gop, ox, oy, oz), gop, tx, ty, tz, 0, G)
                if gop > 1 and gb == gc:
                    for tx, ox in ba:
                        for ty, oy in ba:
                            for tz, oz in bc:
                                if one_var_top and not (tx < nvars or ty < nvars or tz < nvars):
                                    continue
                                add(self.mk(gop - 1, ox, oy, oz), gop - 1, tx, ty, tz, 0, G)
        return out_t, out_w, out_s


if __name__ == '__main__':
    import random, time

    def ref_subst(t, env):
        if isinstance(t, str):
            return env.get(t, t)
        return (t[0], ref_subst(t[1], env), ref_subst(t[2], env), ref_subst(t[3], env))

    def make_ref_nf(n):
        memo = {}
        def nf(t):
            if isinstance(t, str):
                return t
            r = memo.get(t)
            if r is not None:
                return r
            i, a, b, c = t[0], nf(t[1]), nf(t[2]), nf(t[3])
            if a == b == c:
                r = a
            elif i == 1 and b == c:
                r = a
            elif a == b:
                r = c if i == n else nf((i + 1, a, c, c))
            else:
                r = (i, a, b, c)
            memo[t] = r
            return r
        return nf

    for n in (1, 2, 3, 4):
        ref_nf = make_ref_nf(n)
        V = ['x', 'y', 'z', 'u', 'v']
        names = {v: i for i, v in enumerate(V)}
        ts_c = TermStore(n, len(V), 16)
        ts_p = TermStore(n, len(V), 16, force_python=True)
        rnd = random.Random(n)
        def rt(d):
            if d == 0 or rnd.random() < 0.25:
                return rnd.choice(V)
            return (rnd.randint(1, n), rt(d - 1), rt(d - 1), rt(d - 1))
        bad = 0
        for _ in range(5000):
            t = rt(4)
            env = {v: rnd.choice(V) for v in V}
            want = ref_nf(ref_subst(t, env))
            m = [names[env[v]] for v in V]
            for ts in (ts_c, ts_p):
                i = ts.intern(t, names)
                got = ts.to_tuple(ts.subst([i], m)[0], V)
                bad += (got != want) or (ts.to_tuple(i, V) != ref_nf(t))
        print(f"n={n} (backend={ts_c.backend}): 5000 random terms x subst (C + Py), mismatches: {bad}")
    # Quick speed test on C backend
    ts = TermStore(3, 5, 22)
    t0 = time.time()
    d1 = ts.gen_depth1(range(5))
    t1 = time.time()
    print(f"n=3, 5 vars: |D1|={len(d1)} generated in {(t1-t0)*1000:.2f} ms (backend={ts.backend})")
