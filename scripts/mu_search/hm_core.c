/*
 * hm_core.c -- Fast hash-consed normalizer and inverse-image layer propagator
 * for the free order-n Hagemann-Mitschke (HM_n) algebra.
 *
 * Convergent TRS (LPO M1 > ... > Mn):
 *   M_i(x, x, x) -> x
 *   M_1(x, y, y) -> x
 *   M_i(x, x, y) -> M_{i+1}(x, y, y)   (1 <= i < n)
 *   M_n(x, x, y) -> y
 *
 * Every interned uint32_t id is a canonical normal form, so free-algebra
 * equality is exact integer equality.
 */

#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <stdio.h>

#define EMPTY_SLOT UINT32_MAX

typedef struct {
    int n;
    int nvars;
    uint32_t size;
    uint32_t cap;
    uint8_t  *op;
    uint32_t *a;
    uint32_t *b;
    uint32_t *c;
    uint32_t *ht;
    uint32_t ht_mask;
    /* reusable generation-stamped memo buffers for fast partial subst/mirror */
    uint32_t *memo_val;
    uint32_t *memo_gen;
    uint32_t memo_cap;
    uint32_t cur_gen;
} HMStore;

static inline uint32_t hash_node(uint8_t op, uint32_t a, uint32_t b, uint32_t c) {
    uint64_t x = ((uint64_t)op * 0x9e3779b97f4a7c15ULL) ^
                 ((uint64_t)a * 0xbf58476d1ce4e5b9ULL) ^
                 ((uint64_t)b * 0x94d049bb133111ebULL) ^
                 ((uint64_t)c * 0xd6e8feb86659fd93ULL);
    x ^= x >> 30;
    x *= 0xbf58476d1ce4e5b9ULL;
    x ^= x >> 27;
    x *= 0x94d049bb133111ebULL;
    x ^= x >> 31;
    return (uint32_t)x;
}

static int hm_grow(HMStore *st) {
    uint32_t new_cap = st->cap * 2;
    uint32_t new_ht_size = new_cap * 2;
    uint32_t new_mask = new_ht_size - 1;

    uint8_t  *op = (uint8_t  *)realloc(st->op, (size_t)new_cap * sizeof(uint8_t));
    uint32_t *a  = (uint32_t *)realloc(st->a,  (size_t)new_cap * sizeof(uint32_t));
    uint32_t *b  = (uint32_t *)realloc(st->b,  (size_t)new_cap * sizeof(uint32_t));
    uint32_t *c  = (uint32_t *)realloc(st->c,  (size_t)new_cap * sizeof(uint32_t));
    uint32_t *ht = (uint32_t *)malloc((size_t)new_ht_size * sizeof(uint32_t));
    if (!op || !a || !b || !c || !ht) {
        free(ht);
        return -1;
    }
    st->op = op; st->a = a; st->b = b; st->c = c;
    memset(ht, 0xff, (size_t)new_ht_size * sizeof(uint32_t));
    for (uint32_t id = (uint32_t)st->nvars; id < st->size; id++) {
        uint32_t slot = hash_node(st->op[id], st->a[id], st->b[id], st->c[id]) & new_mask;
        while (ht[slot] != EMPTY_SLOT) slot = (slot + 1) & new_mask;
        ht[slot] = id;
    }
    free(st->ht);
    st->ht = ht;
    st->ht_mask = new_mask;
    st->cap = new_cap;
    return 0;
}

HMStore *hm_create(int n, int nvars, int cap_log) {
    if (cap_log < 10) cap_log = 10;
    if (cap_log > 28) cap_log = 28;
    uint32_t cap = 1u << cap_log;
    while ((int)cap <= nvars + 16) cap *= 2;
    uint32_t ht_size = cap * 2;

    HMStore *st = (HMStore *)calloc(1, sizeof(HMStore));
    if (!st) return NULL;
    st->n = n;
    st->nvars = nvars;
    st->size = (uint32_t)nvars;
    st->cap = cap;
    st->ht_mask = ht_size - 1;
    st->op = (uint8_t  *)calloc(cap, sizeof(uint8_t));
    st->a  = (uint32_t *)calloc(cap, sizeof(uint32_t));
    st->b  = (uint32_t *)calloc(cap, sizeof(uint32_t));
    st->c  = (uint32_t *)calloc(cap, sizeof(uint32_t));
    st->ht = (uint32_t *)malloc((size_t)ht_size * sizeof(uint32_t));
    if (!st->op || !st->a || !st->b || !st->c || !st->ht) {
        free(st->op); free(st->a); free(st->b); free(st->c); free(st->ht); free(st);
        return NULL;
    }
    memset(st->ht, 0xff, (size_t)ht_size * sizeof(uint32_t));
    return st;
}

void hm_destroy(HMStore *st) {
    if (!st) return;
    free(st->op); free(st->a); free(st->b); free(st->c); free(st->ht);
    free(st->memo_val); free(st->memo_gen);
    free(st);
}

uint32_t hm_size(const HMStore *st) {
    return st->size;
}

void hm_node(const HMStore *st, uint32_t id, uint8_t *op, uint32_t *a, uint32_t *b, uint32_t *c) {
    *op = st->op[id];
    *a  = st->a[id];
    *b  = st->b[id];
    *c  = st->c[id];
}

uint32_t hm_mk(HMStore *st, uint8_t op, uint32_t a, uint32_t b, uint32_t c) {
    for (;;) {
        if (a == b && b == c) return a;
        if (op == 1 && b == c) return a;
        if (a == b) {
            if ((int)op == st->n) return c;
            op++;
            b = c;
            continue;
        }
        break;
    }
    if (st->size >= st->cap) {
        if (hm_grow(st) != 0) return EMPTY_SLOT;
    }
    uint32_t mask = st->ht_mask;
    uint32_t slot = hash_node(op, a, b, c) & mask;
    uint32_t *ht = st->ht;
    while (1) {
        uint32_t id = ht[slot];
        if (id == EMPTY_SLOT) {
            uint32_t nid = st->size++;
            st->op[nid] = op;
            st->a[nid]  = a;
            st->b[nid]  = b;
            st->c[nid]  = c;
            ht[slot] = nid;
            return nid;
        }
        if (st->op[id] == op && st->a[id] == a && st->b[id] == b && st->c[id] == c) {
            return id;
        }
        slot = (slot + 1) & mask;
    }
}

void hm_mk_many(HMStore *st, size_t count, const uint8_t *ops,
                const uint32_t *aa, const uint32_t *bb, const uint32_t *cc, uint32_t *out) {
    for (size_t i = 0; i < count; i++) {
        out[i] = hm_mk(st, ops[i], aa[i], bb[i], cc[i]);
    }
}

static void ensure_memo(HMStore *st, uint32_t need) {
    if (st->memo_cap < need) {
        uint32_t nc = st->memo_cap ? st->memo_cap : 1024;
        while (nc < need) nc *= 2;
        st->memo_val = (uint32_t *)realloc(st->memo_val, (size_t)nc * sizeof(uint32_t));
        st->memo_gen = (uint32_t *)realloc(st->memo_gen, (size_t)nc * sizeof(uint32_t));
        memset(st->memo_gen + st->memo_cap, 0, (size_t)(nc - st->memo_cap) * sizeof(uint32_t));
        st->memo_cap = nc;
    }
    st->cur_gen++;
    if (st->cur_gen == 0) {
        memset(st->memo_gen, 0, (size_t)st->memo_cap * sizeof(uint32_t));
        st->cur_gen = 1;
    }
}

static uint32_t subst_rec(HMStore *st, uint32_t id, const uint32_t *vmap) {
    if ((int)id < st->nvars) return vmap[id];
    uint32_t g = st->cur_gen;
    if (id < st->memo_cap && st->memo_gen[id] == g) return st->memo_val[id];
    uint8_t op = st->op[id];
    uint32_t a = st->a[id], b = st->b[id], c = st->c[id];
    uint32_t na = subst_rec(st, a, vmap);
    uint32_t nb = subst_rec(st, b, vmap);
    uint32_t nc = subst_rec(st, c, vmap);
    uint32_t res = hm_mk(st, op, na, nb, nc);
    if (id < st->memo_cap) {
        st->memo_gen[id] = g;
        st->memo_val[id] = res;
    }
    return res;
}

void hm_subst_many(HMStore *st, size_t count, const uint32_t *roots,
                   const uint32_t *vmap, uint32_t *out) {
    if (count == 0) return;
    uint32_t max_id = 0;
    for (size_t i = 0; i < count; i++) {
        if (roots[i] > max_id) max_id = roots[i];
    }
    ensure_memo(st, max_id + 1);
    uint32_t g = st->cur_gen;
    if (count * 8 >= (size_t)max_id) {
        for (int v = 0; v < st->nvars && (uint32_t)v <= max_id; v++) {
            st->memo_val[v] = vmap[v];
            st->memo_gen[v] = g;
        }
        for (uint32_t id = (uint32_t)st->nvars; id <= max_id; id++) {
            uint8_t op = st->op[id];
            uint32_t na = st->memo_val[st->a[id]];
            uint32_t nb = st->memo_val[st->b[id]];
            uint32_t nc = st->memo_val[st->c[id]];
            st->memo_val[id] = hm_mk(st, op, na, nb, nc);
            st->memo_gen[id] = g;
        }
        for (size_t i = 0; i < count; i++) {
            out[i] = st->memo_val[roots[i]];
        }
    } else {
        for (size_t i = 0; i < count; i++) {
            out[i] = subst_rec(st, roots[i], vmap);
        }
    }
}

static uint32_t mirror_rec(HMStore *st, uint32_t id, const uint32_t *vmap) {
    if ((int)id < st->nvars) return vmap[id];
    uint32_t g = st->cur_gen;
    if (id < st->memo_cap && st->memo_gen[id] == g) return st->memo_val[id];
    uint8_t op = (uint8_t)(st->n + 1 - st->op[id]);
    uint32_t a = st->a[id], b = st->b[id], c = st->c[id];
    uint32_t nc = mirror_rec(st, c, vmap);
    uint32_t nb = mirror_rec(st, b, vmap);
    uint32_t na = mirror_rec(st, a, vmap);
    uint32_t res = hm_mk(st, op, nc, nb, na);
    if (id < st->memo_cap) {
        st->memo_gen[id] = g;
        st->memo_val[id] = res;
    }
    return res;
}

void hm_mirror_many(HMStore *st, size_t count, const uint32_t *roots,
                    const uint32_t *vmap, uint32_t *out) {
    if (count == 0) return;
    uint32_t max_id = 0;
    for (size_t i = 0; i < count; i++) {
        if (roots[i] > max_id) max_id = roots[i];
    }
    ensure_memo(st, max_id + 1);
    for (size_t i = 0; i < count; i++) {
        out[i] = mirror_rec(st, roots[i], vmap);
    }
}

/* --- Small open-addressed sets/maps for inverse-image propagation --- */

typedef struct {
    uint64_t *keys;
    uint32_t *vals;
    uint32_t mask;
    uint32_t used;
} U64Map;

static U64Map u64map_create(uint32_t min_cap) {
    uint32_t cap = 64;
    while (cap < min_cap * 2) cap *= 2;
    U64Map m;
    m.keys = (uint64_t *)malloc((size_t)cap * sizeof(uint64_t));
    m.vals = (uint32_t *)malloc((size_t)cap * sizeof(uint32_t));
    memset(m.keys, 0xff, (size_t)cap * sizeof(uint64_t));
    m.mask = cap - 1;
    m.used = 0;
    return m;
}

static void u64map_free(U64Map *m) {
    free(m->keys);
    free(m->vals);
}

static inline uint32_t hash64(uint64_t k) {
    k ^= k >> 33;
    k *= 0xff51afd7ed558ccdULL;
    k ^= k >> 33;
    k *= 0xc4ceb9fe1a85ec53ULL;
    k ^= k >> 33;
    return (uint32_t)k;
}

static void u64map_grow(U64Map *m) {
    uint32_t old_cap = m->mask + 1;
    uint32_t new_cap = old_cap * 2;
    uint32_t new_mask = new_cap - 1;
    uint64_t *nk = (uint64_t *)malloc((size_t)new_cap * sizeof(uint64_t));
    uint32_t *nv = (uint32_t *)malloc((size_t)new_cap * sizeof(uint32_t));
    memset(nk, 0xff, (size_t)new_cap * sizeof(uint64_t));
    for (uint32_t i = 0; i < old_cap; i++) {
        if (m->keys[i] != UINT64_MAX) {
            uint32_t s = hash64(m->keys[i]) & new_mask;
            while (nk[s] != UINT64_MAX) s = (s + 1) & new_mask;
            nk[s] = m->keys[i];
            nv[s] = m->vals[i];
        }
    }
    free(m->keys); free(m->vals);
    m->keys = nk; m->vals = nv; m->mask = new_mask;
}

/* returns 1 if inserted (new), 0 if already present */
static inline int u64map_put_if_absent(U64Map *m, uint64_t key, uint32_t val) {
    if ((m->used + 1) * 2 >= m->mask + 1) u64map_grow(m);
    uint32_t s = hash64(key) & m->mask;
    while (1) {
        if (m->keys[s] == UINT64_MAX) {
            m->keys[s] = key;
            m->vals[s] = val;
            m->used++;
            return 1;
        }
        if (m->keys[s] == key) return 0;
        s = (s + 1) & m->mask;
    }
}

static inline uint32_t u64map_get(const U64Map *m, uint64_t key) {
    uint32_t s = hash64(key) & m->mask;
    while (1) {
        if (m->keys[s] == UINT64_MAX) return EMPTY_SLOT;
        if (m->keys[s] == key) return m->vals[s];
        s = (s + 1) & m->mask;
    }
}

typedef struct {
    uint32_t term;
    uint32_t in_id;
    uint32_t out_id;
} PoolItem;

static int cmp_pool_in(const void *p1, const void *p2) {
    const PoolItem *x = (const PoolItem *)p1;
    const PoolItem *y = (const PoolItem *)p2;
    if (x->in_id != y->in_id) return (x->in_id < y->in_id) ? -1 : 1;
    if (x->out_id != y->out_id) return (x->out_id < y->out_id) ? -1 : 1;
    return (x->term < y->term) ? -1 : (x->term > y->term);
}

typedef struct {
    uint32_t t1, t2;
    uint32_t o1, o2;
} EqPair;

typedef struct {
    uint32_t *out_ids;
    uint32_t *wit_ids;
    uint32_t *src_ids;
    uint32_t len;
    uint32_t cap;
    uint32_t max_cap;
    U64Map seen;
} OutBuf;

static inline void outbuf_add(OutBuf *ob, HMStore *st, uint32_t out_id,
                              uint8_t op, uint32_t a, uint32_t b, uint32_t c,
                              uint32_t bare_term, uint32_t src_target) {
    if (ob->len >= ob->max_cap) return;
    if (!u64map_put_if_absent(&ob->seen, (uint64_t)out_id, ob->len)) return;
    if (ob->len == ob->cap) {
        uint32_t nc = ob->cap * 2;
        if (nc > ob->max_cap) nc = ob->max_cap;
        ob->out_ids = (uint32_t *)realloc(ob->out_ids, (size_t)nc * sizeof(uint32_t));
        ob->wit_ids = (uint32_t *)realloc(ob->wit_ids, (size_t)nc * sizeof(uint32_t));
        ob->src_ids = (uint32_t *)realloc(ob->src_ids, (size_t)nc * sizeof(uint32_t));
        ob->cap = nc;
    }
    uint32_t w = (op == 0) ? bare_term : hm_mk(st, op, a, b, c);
    uint32_t idx = ob->len++;
    ob->out_ids[idx] = out_id;
    ob->wit_ids[idx] = w;
    ob->src_ids[idx] = src_target;
}

/*
 * Exact inverse-image propagation of one Bekic layer:
 *   Given child pool P (depth <= d-1), incoming subst in_map, incoming targets T_in,
 *   and outgoing subst out_map:
 *   Enumerates ALL terms T of depth <= d (built from P, optionally requiring at least
 *   one top-level variable when one_var_top != 0) such that
 *       NF(T[in_map]) in T_in,
 *   and collects one witness T per distinct outgoing normal form NF(T[out_map]).
 *
 * Returns number of distinct outgoing targets (written to *out_targets_p, *out_wits_p, *out_srcs_p,
 * which caller must free via hm_free_u32).
 */
uint32_t hm_propagate_layer(
    HMStore *st,
    size_t n_pool, const uint32_t *pool,
    const uint32_t *in_map, const uint32_t *out_map,
    size_t n_targets, const uint32_t *targets_in,
    int one_var_top,
    uint32_t max_out,
    uint32_t **out_targets_p,
    uint32_t **out_wits_p,
    uint32_t **out_srcs_p
) {
    uint32_t *in_imgs  = (uint32_t *)malloc(n_pool * sizeof(uint32_t));
    uint32_t *out_imgs = (uint32_t *)malloc(n_pool * sizeof(uint32_t));
    hm_subst_many(st, n_pool, pool, in_map, in_imgs);
    hm_subst_many(st, n_pool, pool, out_map, out_imgs);

    /* Deduplicate pool by (in_id, out_id) -- also keeping var vs compound flag if one_var_top */
    U64Map dedup = u64map_create((uint32_t)n_pool + 16);
    PoolItem *items = (PoolItem *)malloc(n_pool * sizeof(PoolItem));
    uint32_t n_items = 0;
    for (size_t i = 0; i < n_pool; i++) {
        /* when one_var_top is set, a variable and a compound term with the same (in, out) must both be kept */
        uint64_t is_v = (one_var_top && (int)pool[i] < st->nvars) ? 1ULL : 0ULL;
        uint64_t key = (((uint64_t)in_imgs[i] << 32) | (uint64_t)out_imgs[i]) ^ (is_v << 63);
        if (u64map_put_if_absent(&dedup, key, n_items)) {
            items[n_items].term   = pool[i];
            items[n_items].in_id  = in_imgs[i];
            items[n_items].out_id = out_imgs[i];
            n_items++;
        }
    }
    u64map_free(&dedup);
    free(in_imgs);
    free(out_imgs);

    qsort(items, n_items, sizeof(PoolItem), cmp_pool_in);

    /* Index buckets by in_id: map in_id -> bucket index, bkt_start[b]..bkt_end[b] */
    U64Map bkt_map = u64map_create(n_items + 16);
    uint32_t *bkt_start = (uint32_t *)malloc((n_items + 1) * sizeof(uint32_t));
    uint32_t *bkt_end   = (uint32_t *)malloc((n_items + 1) * sizeof(uint32_t));
    uint32_t n_bkts = 0;
    for (uint32_t i = 0; i < n_items; ) {
        uint32_t id = items[i].in_id;
        uint32_t j = i + 1;
        while (j < n_items && items[j].in_id == id) j++;
        bkt_start[n_bkts] = i;
        bkt_end[n_bkts] = j;
        u64map_put_if_absent(&bkt_map, (uint64_t)id, n_bkts);
        n_bkts++;
        i = j;
    }

    /* Precompute equal-in_id pairs (Y, Z) with distinct out_ids (for head/last collapse cases) */
    uint32_t eq_cap = 1024;
    uint32_t n_eq = 0;
    EqPair *eq_pairs = (EqPair *)malloc((size_t)eq_cap * sizeof(EqPair));
    U64Map eq_seen = u64map_create(1024);
    for (uint32_t b = 0; b < n_bkts; b++) {
        uint32_t s = bkt_start[b], e = bkt_end[b];
        if (e - s < 2) continue;
        for (uint32_t i = s; i < e; i++) {
            for (uint32_t j = s; j < e; j++) {
                if (items[i].out_id == items[j].out_id) continue;
                uint64_t is_v = (one_var_top && ((int)items[i].term < st->nvars || (int)items[j].term < st->nvars)) ? 1ULL : 0ULL;
                uint64_t key = (((uint64_t)items[i].out_id << 32) | (uint64_t)items[j].out_id) ^ (is_v << 63);
                if (u64map_put_if_absent(&eq_seen, key, 1)) {
                    if (n_eq == eq_cap) {
                        eq_cap *= 2;
                        eq_pairs = (EqPair *)realloc(eq_pairs, (size_t)eq_cap * sizeof(EqPair));
                    }
                    eq_pairs[n_eq].t1 = items[i].term;
                    eq_pairs[n_eq].t2 = items[j].term;
                    eq_pairs[n_eq].o1 = items[i].out_id;
                    eq_pairs[n_eq].o2 = items[j].out_id;
                    n_eq++;
                }
            }
        }
    }
    u64map_free(&eq_seen);

    OutBuf ob;
    ob.cap = 1024;
    if (ob.cap > max_out) ob.cap = max_out;
    ob.max_cap = max_out;
    ob.len = 0;
    ob.out_ids = (uint32_t *)malloc((size_t)ob.cap * sizeof(uint32_t));
    ob.wit_ids = (uint32_t *)malloc((size_t)ob.cap * sizeof(uint32_t));
    ob.src_ids = (uint32_t *)malloc((size_t)ob.cap * sizeof(uint32_t));
    ob.seen = u64map_create(1024);

    int n = st->n;
    int nvars = st->nvars;

    for (size_t ti = 0; ti < n_targets && ob.len < ob.max_cap; ti++) {
        uint32_t G = targets_in[ti];

        /* Case 0: bare term from pool (depth <= d-1) */
        uint32_t bg = u64map_get(&bkt_map, (uint64_t)G);
        if (bg != EMPTY_SLOT) {
            for (uint32_t i = bkt_start[bg]; i < bkt_end[bg]; i++) {
                outbuf_add(&ob, st, items[i].out_id, 0, 0, 0, 0, items[i].term, G);
            }
            /* Case (b): head collapse M_1(X, Y, Z) -> X, with in(X)=G, in(Y)=in(Z) */
            for (uint32_t ix = bkt_start[bg]; ix < bkt_end[bg]; ix++) {
                uint32_t tx = items[ix].term, ox = items[ix].out_id;
                int vx = (int)tx < nvars;
                for (uint32_t pe = 0; pe < n_eq; pe++) {
                    if (one_var_top && !vx && (int)eq_pairs[pe].t1 >= nvars && (int)eq_pairs[pe].t2 >= nvars)
                        continue;
                    uint32_t oid = hm_mk(st, 1, ox, eq_pairs[pe].o1, eq_pairs[pe].o2);
                    outbuf_add(&ob, st, oid, 1, tx, eq_pairs[pe].t1, eq_pairs[pe].t2, 0, G);
                }
            }
            /* Case (d): last collapse M_n(X, Y, Z) -> Z, with in(Z)=G, in(X)=in(Y) */
            for (uint32_t iz = bkt_start[bg]; iz < bkt_end[bg]; iz++) {
                uint32_t tz = items[iz].term, oz = items[iz].out_id;
                int vz = (int)tz < nvars;
                for (uint32_t pe = 0; pe < n_eq; pe++) {
                    if (one_var_top && !vz && (int)eq_pairs[pe].t1 >= nvars && (int)eq_pairs[pe].t2 >= nvars)
                        continue;
                    uint32_t oid = hm_mk(st, (uint8_t)n, eq_pairs[pe].o1, eq_pairs[pe].o2, oz);
                    outbuf_add(&ob, st, oid, (uint8_t)n, eq_pairs[pe].t1, eq_pairs[pe].t2, tz, 0, G);
                }
            }
            /* Case (e): idempotence M_i(X, Y, Z) -> G for 1 < i < n, with in(X)=in(Y)=in(Z)=G */
            if (n > 2 && bkt_end[bg] - bkt_start[bg] >= 2) {
                uint32_t s = bkt_start[bg], e = bkt_end[bg];
                for (uint32_t ix = s; ix < e; ix++) {
                    int vx = (int)items[ix].term < nvars;
                    for (uint32_t iy = s; iy < e; iy++) {
                        int vy = (int)items[iy].term < nvars;
                        for (uint32_t iz = s; iz < e; iz++) {
                            if (items[ix].out_id == items[iy].out_id && items[iy].out_id == items[iz].out_id)
                                continue;
                            if (one_var_top && !vx && !vy && (int)items[iz].term >= nvars) continue;
                            for (int op = 2; op < n; op++) {
                                uint32_t oid = hm_mk(st, (uint8_t)op, items[ix].out_id, items[iy].out_id, items[iz].out_id);
                                outbuf_add(&ob, st, oid, (uint8_t)op, items[ix].term, items[iy].term, items[iz].term, 0, G);
                            }
                        }
                    }
                }
            }
        }

        if ((int)G >= nvars) {
            uint8_t gop = st->op[G];
            uint32_t ga = st->a[G], gb = st->b[G], gc = st->c[G];
            uint32_t ba = u64map_get(&bkt_map, (uint64_t)ga);
            uint32_t bb = u64map_get(&bkt_map, (uint64_t)gb);
            uint32_t bc = u64map_get(&bkt_map, (uint64_t)gc);

            /* Case (a): no top-level collapse M_{gop}(X, Y, Z) */
            if (ba != EMPTY_SLOT && bb != EMPTY_SLOT && bc != EMPTY_SLOT) {
                for (uint32_t ix = bkt_start[ba]; ix < bkt_end[ba]; ix++) {
                    int vx = (int)items[ix].term < nvars;
                    for (uint32_t iy = bkt_start[bb]; iy < bkt_end[bb]; iy++) {
                        int vy = (int)items[iy].term < nvars;
                        for (uint32_t iz = bkt_start[bc]; iz < bkt_end[bc]; iz++) {
                            if (one_var_top && !vx && !vy && (int)items[iz].term >= nvars) continue;
                            uint32_t oid = hm_mk(st, gop, items[ix].out_id, items[iy].out_id, items[iz].out_id);
                            outbuf_add(&ob, st, oid, gop, items[ix].term, items[iy].term, items[iz].term, 0, G);
                        }
                    }
                }
            }

            /* Case (c): step collapse M_{gop-1}(X, Y, Z) -> M_{gop}(ga, gc, gc) when gb == gc and gop > 1 */
            if (gop > 1 && gb == gc && ba != EMPTY_SLOT && bc != EMPTY_SLOT) {
                uint8_t prev_op = (uint8_t)(gop - 1);
                for (uint32_t ix = bkt_start[ba]; ix < bkt_end[ba]; ix++) {
                    int vx = (int)items[ix].term < nvars;
                    for (uint32_t iy = bkt_start[ba]; iy < bkt_end[ba]; iy++) {
                        int vy = (int)items[iy].term < nvars;
                        for (uint32_t iz = bkt_start[bc]; iz < bkt_end[bc]; iz++) {
                            if (one_var_top && !vx && !vy && (int)items[iz].term >= nvars) continue;
                            uint32_t oid = hm_mk(st, prev_op, items[ix].out_id, items[iy].out_id, items[iz].out_id);
                            outbuf_add(&ob, st, oid, prev_op, items[ix].term, items[iy].term, items[iz].term, 0, G);
                        }
                    }
                }
            }
        }
    }

    u64map_free(&bkt_map);
    u64map_free(&ob.seen);
    free(bkt_start);
    free(bkt_end);
    free(eq_pairs);
    free(items);

    *out_targets_p = ob.out_ids;
    *out_wits_p    = ob.wit_ids;
    *out_srcs_p    = ob.src_ids;
    return ob.len;
}

void hm_free_u32(uint32_t *p) {
    free(p);
}

uint32_t hm_gen_depth1(HMStore *st, size_t n_base, const uint32_t *base, uint32_t **out_p) {
    U64Map seen = u64map_create(1024);
    uint32_t cap = 1024, len = 0;
    uint32_t *out = (uint32_t *)malloc((size_t)cap * sizeof(uint32_t));
    for (size_t i = 0; i < n_base; i++) {
        if (u64map_put_if_absent(&seen, (uint64_t)base[i], 1)) {
            if (len == cap) { cap *= 2; out = (uint32_t *)realloc(out, (size_t)cap * sizeof(uint32_t)); }
            out[len++] = base[i];
        }
    }
    for (int op = 1; op <= st->n; op++) {
        for (size_t i = 0; i < n_base; i++) {
            for (size_t j = 0; j < n_base; j++) {
                for (size_t k = 0; k < n_base; k++) {
                    uint32_t id = hm_mk(st, (uint8_t)op, base[i], base[j], base[k]);
                    if (u64map_put_if_absent(&seen, (uint64_t)id, 1)) {
                        if (len == cap) { cap *= 2; out = (uint32_t *)realloc(out, (size_t)cap * sizeof(uint32_t)); }
                        out[len++] = id;
                    }
                }
            }
        }
    }
    u64map_free(&seen);
    *out_p = out;
    return len;
}
