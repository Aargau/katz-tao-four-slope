"""Standalone pure-stdlib zero-float verifier for Section 7 of katz_tao_four_slope.tex:
rectangle-excess arboricity/refinement vs. integer parabola refutation of excess-scaled
stability above 3/2 (resolving Open Problem 1), one-corner arithmetic decoder rigidity
vs. growing-alphabet splices, single-fiber decoded-triple DRC sifting realizations over Z^2,
four-slope shared-linear-hash variance obstructions, 107-flat 4-cycle feasibility at 7/4,
and the 4-projection arithmetic entropy body U_Z (4-face parity-uniqueness witnesses,
15-vertex cube and proper-shadow cube inclusions, single/pairwise optimal dual-weight
floors, and exact finite star balancing).

Dependencies: Python >= 3.11 standard library ONLY (zero floats, zero third-party packages).
Passes the CI AST zero-float audit (zero float literals, zero float() calls).

Usage:
  python -I -B verifiers/verify_structural_separations.py
  python -I -B verifiers/verify_structural_separations.py --selftest
"""
from __future__ import annotations

import sys
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations, product
from math import gcd, prod


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


@cache
def ln_bounds(z: Fraction, terms: int = 36) -> tuple[Fraction, Fraction]:
    """Outward rational enclosure [lo, hi] for ln(z), z in [1/2, 2], via 2*atanh((z-1)/(z+1))."""
    require(Fraction(1, 2) <= z <= Fraction(2, 1), "ln_bounds argument outside [1/2, 2]")
    u = (z - 1) / (z + 1)
    u2 = u * u
    acc = Fraction(0)
    pw = u
    for j in range(terms):
        acc += pw / (2 * j + 1)
        pw *= u2
    lo_mid = 2 * acc
    rem = (2 * abs(pw)) / ((2 * terms + 1) * (1 - u2))
    return lo_mid - rem, lo_mid + rem


@cache
def ln_pos_int_iv(k: int) -> tuple[Fraction, Fraction]:
    """Outward rational enclosure [lo, hi] for ln(k), k >= 1, at ~10^-22 precision."""
    require(k >= 1, "k must be >= 1")
    if k == 1:
        return Fraction(0), Fraction(0)
    b = k.bit_length() - 1
    m = Fraction(k, 1 << b)
    m_lo, m_hi = ln_bounds(m, 36)
    ln2_lo, ln2_hi = ln_bounds(Fraction(2, 1), 40)
    return m_lo + b * ln2_lo, m_hi + b * ln2_hi


@cache
def log2_pos_int_iv(k: int) -> tuple[Fraction, Fraction]:
    """Outward rational enclosure [lo, hi] for log_2(k), k >= 1, quantized to 10^-18."""
    require(k >= 1, "k must be >= 1")
    if k == 1:
        return Fraction(0), Fraction(0)
    b = k.bit_length() - 1
    m = Fraction(k, 1 << b)
    m_lo, m_hi = ln_bounds(m, 36)
    ln2_lo, ln2_hi = ln_bounds(Fraction(2, 1), 40)
    scale = 10**18
    q_lo = (m_lo * scale) // ln2_hi
    q_hi = (m_hi * scale) // ln2_lo + 1
    return Fraction(b) + Fraction(q_lo, scale), Fraction(b) + Fraction(q_hi, scale)


def entropy_bits_iv(weights: list[int]) -> tuple[Fraction, Fraction]:
    """Outward rational enclosure for Shannon entropy (in bits) of integer histogram weights."""
    n = sum(weights)
    require(n > 0 and all(w >= 0 for w in weights), "invalid histogram weights")
    lo, hi = log2_pos_int_iv(n)
    for w in weights:
        if w > 0:
            w_lo, w_hi = log2_pos_int_iv(w)
            p = Fraction(w, n)
            lo -= p * w_hi
            hi -= p * w_lo
    return lo, hi


def fmt_dec(val: Fraction, places: int = 10) -> str:
    """Zero-float fixed-point decimal string representation of a nonnegative Fraction."""
    require(val >= 0, "fmt_dec expects nonnegative Fraction")
    scale = 10**places
    scaled = (val.numerator * scale) // val.denominator
    whole, frac = divmod(scaled, scale)
    return f"{whole}.{frac:0{places}d}"


def pack_unsigned(digits: tuple[int, ...] | list[int], base: int) -> int:
    return sum(x * (base**i) for i, x in enumerate(digits))


def pack_mixed(digits: list[int] | tuple[int, ...], bases: list[int]) -> int:
    val = 0
    for u, b in reversed(list(zip(digits, bases, strict=True))):
        val = val * b + u
    return val


def pack_signed_separated(digits: tuple[int, ...], base: int) -> int:
    val = 0
    mul = 1
    for d in digits:
        require(2 * abs(d) < base, f"signed digit {d} exceeds half-radix {base // 2}")
        val += d * mul
        mul *= base
    return val


# ==============================================================================
# Suite 1: Theorem 7.1 (Stepped & Compressed Integer Parabolas + F_13 Refinement)
# ==============================================================================


def check_stepped_parabola_graph(n: int, p: int, k: int, enforce_window: bool = True) -> None:
    require(p > 3 and all(p % i != 0 for i in range(2, p)), "p must be prime > 3")
    if enforce_window:
        require(4**n < p < 2 * (4**n), "prime p outside (4^n, 2*4^n)")
    size = 4**n
    radix = 8 * (p + 16)
    rows: dict[int, set[int]] = defaultdict(set)
    cols: dict[int, set[int]] = defaultdict(set)
    ds: set[int] = set()
    images: list[dict[int, tuple[int, ...]]] = [{} for _ in range(5)]
    carries: dict[tuple[int, ...], set[int]] = defaultdict(set)
    cube = list(product(range(4), repeat=n))

    for u, v in product(cube, repeat=2):
        a = tuple(2 * i for i in u)
        y = tuple(j - i for i, j in zip(a, v))
        t = tuple(2 * j - i for i, j in zip(a, v))
        d = tuple(2 * i - j for i, j in zip(a, v))
        cancelled = y if k == 1 else t
        phi = ((k * pack_unsigned(v, 4) - pack_unsigned(a, 4)) ** 2) % p
        require(phi == (pack_unsigned(cancelled, 4) ** 2) % p, "cancelled base digits mismatch")
        residual: set[int] = set()
        for c in range(p):
            b = (k * c - phi) % p
            x = pack_unsigned((*a, b), radix)
            s = pack_unsigned((*v, c), radix)
            vecs = ((*a, b), (*v, c), (*y, c - b), (*t, 2 * c - b), (*d, 2 * b - c))
            scalars = (x, s, s - x, 2 * s - x, 2 * x - s)
            for table, vec, val in zip(images, vecs, scalars, strict=True):
                require(
                    pack_unsigned(vec, radix) == val and table.setdefault(val, vec) == vec,
                    "radix packing collision",
                )
            require(((2 * b - c + 2 * phi) % p) == (((2 * k - 1) * c) % p), "modular d decoder failed")
            ds.add(2 * x - s)
            rows[x].add(s)
            cols[s].add(x)
            carries[cancelled].add(k * c - b)
            residual.add(((3 - k) * c - b) % p)
        require(len(residual) == p, "non-cancelled residue not uniform mod p")

    require(max(len(s) for s in carries.values()) <= k + 1, "carry support exceeded k+1")
    total_edges = (size**2) * p
    require(len(ds) == total_edges, "difference injectivity failed on stepped parabola")
    for side in (rows, cols):
        require(len(side) == size * p and {len(v) for v in side.values()} == {size}, "biregularity failed")
    common = Counter(pair for col in cols.values() for pair in combinations(sorted(col), 2))
    require(max(common.values()) == 1, "C_4-freeness violated")
    rect_count = sum(len(r) ** 2 for r in rows.values()) + 2 * sum(m * m for m in common.values())
    require(rect_count == total_edges * (2 * size - 1), "exact cherry rectangle count failed")
    require(rect_count < 4 * (size**4), "G < 2 ln 2 rectangle bound violated")


def verify_theorem_7_1() -> None:
    # 1a. Exact finite graphs at (n=1, p=5) and (n=2, p=17) for k=1,2
    for n, p in ((1, 5), (2, 17)):
        for k in (1, 2):
            check_stepped_parabola_graph(n, p, k)

    # 1b. Stepped 4x4 digit rates and Fermat prime n=4, p=257 exact certificate (Q > 0.08 bits, G < 2 bits)
    pairs = list(product(range(0, 8, 2), range(4)))
    require(sorted(2 * a - v for a, v in pairs) == list(range(-3, 13)), "base d alphabet not injective")
    yy, tt = (Counter(k * v - a for a, v in pairs) for k in (1, 2))
    require(sorted(yy.values()) == [1] * 4 + [2] * 6, "Y multiplicity profile mismatch")
    require(sorted(tt.values()) == [1, 1, 2, 2, 3, 3, 4], "T multiplicity profile mismatch")
    log3_lo, log3_hi = log2_pos_int_iv(3)
    y0 = Fraction(13, 4)
    t0_hi = (Fraction(26) - 3 * log3_lo) / 8

    n4, p257 = 4, 257
    size4 = 4**n4
    variance = Fraction(
        sum((2 * (((v - 2 * a) ** 2) % p257) - p257) ** 2 for a, v in product(range(size4), repeat=2)),
        4 * p257 * p257 * (size4**2),
    )
    require(variance == Fraction(12256065, 135268352), "exact Fermat-257 carry variance mismatch")
    require(257**2000 > 2**16011, "log2(257) rational lower bound failed")
    q_lower_bits = 4 * n4 + Fraction(16011, 4000) - n4 * y0 - 1 + 2 * variance - (n4 * t0_hi + log3_hi) / 2
    require(q_lower_bits > Fraction(8, 100), "n=4, p=257 failed Q > 0.08 bits")

    # 1c. Balanced 62500 : 32782 : 4718 concatenation (D/M = 590564/390564 > 1.512079)
    a_cnt, b_cnt, f_cnt = 62500, 32782, 4718
    tot_n = a_cnt + b_cnt + f_cnt
    d_rate = 4 * tot_n + 2 * (a_cnt + b_cnt)
    m_rate = 2 * tot_n + 2 * (a_cnt + b_cnt)
    require(tot_n * y0 + 2 * b_cnt == m_rate and tot_n * t0_hi + 2 * a_cnt < m_rate, "62500:32782:4718 balance failed")
    require(Fraction(d_rate, m_rate) == Fraction(590564, 390564) > Fraction(1512079, 1000000), "ratio <= 1.512079")

    # 1d. Compressed p=5 finite collision & rectangle identity + 8x4 rational enclosure R_G^Z > 1.5337875
    p5 = 5
    words = sorted(set(permutations((0, 0, 1, 2))))
    nw = len(words)
    best_coll: tuple[int, tuple[int, ...]] | None = None
    total_coll = 0
    for coeffs in product(range(p5), repeat=4):
        hist = Counter(sum(c_i * w_i for c_i, w_i in zip(coeffs, w)) % p5 for w in words)
        coll = sum(v * v for v in hist.values())
        total_coll += coll
        if best_coll is None or coll < best_coll[0]:
            best_coll = (coll, coeffs)
    require(total_coll == (p5**4) * nw + (p5**3) * nw * (nw - 1), "mean linear-form collision identity failed")
    assert best_coll is not None
    c_min, coeffs_min = best_coll
    for k in (1, 2):
        cols_k: dict[tuple[tuple[int, ...], int], list[tuple[tuple[int, ...], int]]] = defaultdict(list)
        diffs_k: set[tuple[int, ...]] = set()
        for u_w, v_w in product(words, repeat=2):
            phi = (sum(r * (k * j - 2 * i) for r, i, j in zip(coeffs_min, u_w, v_w)) ** 2) % p5
            for c in range(p5):
                b = (k * c - phi) % p5
                cols_k[(v_w, c)].append((u_w, b))
                diffs_k.add(tuple(4 * i - j for i, j in zip(u_w, v_w)) + (2 * b - c,))
        require(len(diffs_k) == p5 * nw * nw, "compressed decoder failed injectivity")
        pair_counts = Counter(pair for col in cols_k.values() for pair in product(col, repeat=2))
        z_rect = sum(m * m for m in pair_counts.values())
        require(z_rect == p5 * (2 * c_min * nw * nw - c_min * c_min), "compressed rectangle count formula failed")
        require(z_rect <= (nw**4) * (2 + Fraction(2 * p5, nw)), "compressed G bound failed")

    u_weights = [1, 122, 1289, 3588, 3588, 1289, 122, 1]
    v_weights = [2094, 2906, 2906, 2094]
    require(sum(u_weights) == 10000 and sum(v_weights) == 10000, "8x4 weights must sum to 10000")
    ys_hist: Counter[int] = Counter()
    ts_hist: Counter[int] = Counter()
    ds_set: set[int] = set()
    for i, j in product(range(8), range(4)):
        ys_hist[j - 2 * i] += u_weights[i] * v_weights[j]
        ts_hist[2 * j - 2 * i] += u_weights[i] * v_weights[j]
        ds_set.add(4 * i - j)
    require(len(ds_set) == 32, "8x4 stepped base difference not injective")
    h_iv = entropy_bits_iv(u_weights)
    hs_iv = entropy_bits_iv(v_weights)
    ys_iv = entropy_bits_iv(list(ys_hist.values()))
    ts_iv = entropy_bits_iv(list(ts_hist.values()))
    p_lo = ys_iv[0] + ts_iv[0] - 2 * hs_iv[1]
    p_hi = ys_iv[1] + ts_iv[1] - 2 * hs_iv[0]
    require(0 < p_lo <= p_hi < h_iv[0] and h_iv[1] < hs_iv[0] and hs_iv[1] < min(ys_iv[0], ts_iv[0]), "P < h < H_* failed")
    rate_lo = Fraction(1) + h_iv[0] / (hs_iv[1] + p_hi)
    rate_hi = Fraction(1) + h_iv[1] / (hs_iv[0] + p_lo)
    require(
        Fraction(15337875, 10000000) < rate_lo <= rate_hi < Fraction(15337876, 10000000),
        "8x4 compressed rate outside (1.5337875, 1.5337876)",
    )

    # 1e. F_13 variable-row-fiber subvariety counterexample to combinatorial Z/W monotonicity
    base_edges = [(100 * i, j) for i in range(4) for j in range(6)] + [(100 * (4 + t), 6 + t) for t in range(50)]
    require(len({2 * x - s for x, s in base_edges}) == 74, "F_13 base graph not d-injective")
    cols_0: dict[int, list[int]] = defaultdict(list)
    for x, s in base_edges:
        cols_0[s].append(x)
    pairs_0 = Counter(pair for col in cols_0.values() for pair in product(col, repeat=2))
    z_0 = sum(m * m for m in pairs_0.values())
    x_0 = len({x for x, _ in base_edges})
    s_0 = len({s for _, s in base_edges})
    require((x_0, s_0, len(base_edges), z_0) == (54, 56, 74, 626), "F_13 base counts mismatch")

    p13 = 13
    lifted_edges: list[tuple[tuple[int, int], tuple[int, int]]] = []
    for x, s in base_edges:
        phi13 = s if s < 6 else 0
        for c_tag in (0, 6):
            b_tag = (c_tag - phi13) % p13
            lifted_edges.append(((x, b_tag), (s, c_tag)))
    require(
        len({(2 * x[0] - s[0], (2 * x[1] - s[1]) % p13) for x, s in lifted_edges}) == len(lifted_edges) == 148,
        "F_13 lifted d-injectivity failed",
    )
    cols_1: dict[tuple[int, int], list[tuple[int, int]]] = defaultdict(list)
    for x, s in lifted_edges:
        cols_1[s].append(x)
    pairs_1 = Counter(pair for col in cols_1.values() for pair in product(col, repeat=2))
    z_1 = sum(m * m for m in pairs_1.values())
    x_1 = len({x for x, _ in lifted_edges})
    s_1 = len({s for _, s in lifted_edges})
    require((x_1, s_1, len(lifted_edges), z_1) == (148, 112, 148, 292), "F_13 lifted counts mismatch")
    w_0 = Fraction(len(base_edges) ** 4, (x_0**2) * (s_0**2))
    w_1 = Fraction(len(lifted_edges) ** 4, (x_1**2) * (s_1**2))
    require(Fraction(z_1, 1) / w_1 < Fraction(z_0, 1) / w_0, "F_13 Z/W failed to drop")
    print(f"[PASS] Theorem 7.1: stepped/compressed parabolas (rate >= {fmt_dec(rate_lo, 7)}) & F_13 Z/W drop")


# ==============================================================================
# Suite 2: Theorem 7.2 (One-Corner Parity, Transfer Reconstruction & [2m+3]x[2])
# ==============================================================================


def check_parity_bridge(pairs: list[tuple[int, int]], slope_coeff: int = 2) -> set[int]:
    bases = [2 * q * r for q, r in pairs]
    n_mod = prod(bases)
    x_tuples = list(product(*(range(r) for _, r in pairs)))
    x_packed = {u: pack_mixed([q * z for (q, _), z in zip(pairs, u)], bases) for u in x_tuples}
    seen: dict[tuple[int, tuple[int, ...]], tuple[tuple[int, ...], int]] = {}
    for u, v in product(x_tuples, repeat=2):
        w = (slope_coeff * x_packed[v] - x_packed[u]) % n_mod
        for j in range(len(pairs)):
            key = (w, u[:j])
            val = (v[:j], u[j] % 2)
            require(seen.setdefault(key, val) == val, "carry-chain parity recovery failed")
    radices: set[int] = set()
    for q, r in pairs:
        y_hist = Counter(s - q * i for i in range(r) for s in range(2 * q))
        require(Counter(y_hist.values()) == {1: 2 * q, 2: q * (r - 1)}, "stepped Y collision profile mismatch")
        k = r // 2
        require((r**r) > (2 ** (r - 1)) * (k**k) * ((r - k) ** (r - k)), "per-digit parity cost not positive")
        radices.add(2 * q * r)
    return radices


def verify_theorem_7_2(four_block_sign: int = 1) -> None:
    # 2a. Stepped parity recovery across bases 8, 12, 20, 24, 32 and mixed radices
    seen_bases: set[int] = set()
    for pair in ((1, 4), (1, 6), (2, 5), (2, 6), (2, 8)):
        seen_bases.update(check_parity_bridge([pair, pair]))
    require(seen_bases == {8, 12, 20, 24, 32}, "missing stepped radix")
    check_parity_bridge([(2, 5), (3, 3), (1, 4)])
    require((5**5) ** 20 > (2**97) * ((4 * 27) ** 20), "base-20 > 17/100 bit bound failed")

    # 2b. Four-block reconstruction bijection & transfer loss inequalities
    seen_blocks: dict[tuple[int, int, tuple[int, int, int]], tuple[int, int]] = {}
    for a, b, c, f in product(range(-4, 5), repeat=4):
        outs = (a + c + f, b + four_block_sign * c, b + f)
        require(outs[0] - outs[1] - outs[2] == a - 2 * b, "four-block A - 2B identity failed")
        require(seen_blocks.setdefault((a, b, outs), (c, f)) == (c, f), "four-block (C, F) retention failed")
    for j in range(1, 9):
        n = 4**j
        require(3 + 12 * n + 12 * n * n <= 26 * n * n, "first transfer coefficient check failed")
        require(n * n + 9 * (n // 4) + 6 * n * n <= 12 * n * n, "lemma transfer coefficient check failed")

    # 2c. [2m+3] x [2] iid binary residue family (m=1..4) and exact m=1 one-corner splice
    m1_data: tuple[Counter[int], Counter[int], dict[int, tuple[int, int]]] | None = None
    for m in range(1, 5):
        r = 2 * m + 3
        b = 2 * r
        cap_r = b**m
        weights = [r - 1 if i % 2 == 0 else r + 1 for i in range(r)]
        require(sum(weights) == r * r - 1, "parity-balanced digit weights sum mismatch")
        x_dist: Counter[int] = Counter()
        s_dist: Counter[int] = Counter()
        for digs in product(range(r), repeat=m):
            x_dist[pack_mixed(digs, [b] * m)] += prod(weights[i] for i in digs)
        for digs in product(range(2), repeat=m):
            s_dist[pack_mixed(digs, [b] * m)] += 1
        for dist in (x_dist, s_dist):
            low = Counter()
            for val, wt in dist.items():
                low[val % (2**m)] += wt
            require(len(low) == 2**m and len(set(low.values())) == 1, "low m binary digits not iid uniform")
        d_map = {2 * x - s: (x, s) for x, s in product(x_dist, s_dist)}
        require(len(d_map) == len({i % cap_r for i in d_map}) == cap_r, "d not injective mod Q^m")
        require(2 * (r - 1) > r + 2, "D - M positivity inequality failed")
        require(3 * (((r + 2) * ((r + 1) ** 2) * r) ** m) < 256 * ((r - 1) ** (4 * m)), "K_type^(1) < 8 bits failed")
        if m == 1:
            m1_data = (x_dist, s_dist, d_map)

    assert m1_data is not None
    x1, s1, lookup1 = m1_data
    left: dict[int, Counter[int]] = defaultdict(Counter)
    right: dict[int, Counter[tuple[int, int]]] = defaultdict(Counter)
    for u, v, s in product(x1, x1, s1):
        w = 2 * v - u
        wt = x1[u] * x1[v] * s1[s]
        left[w][s - u] += wt
        right[w][(2 * s - u, s - v)] += wt
    z_tot = (sum(x1.values()) ** 2) * sum(s1.values())
    edges_true: Counter[tuple[int, int]] = Counter()
    y_true: Counter[int] = Counter()
    t_true: Counter[int] = Counter()
    denom_edge = sum(x1.values()) * sum(s1.values())
    for u, s in product(x1, s1):
        mass = Fraction(x1[u] * s1[s], denom_edge)
        edges_true[(u, s)] += mass
        y_true[s - u] += mass
        t_true[2 * s - u] += mass
    e11: Counter[tuple[int, int]] = Counter()
    e21: Counter[tuple[int, int]] = Counter()
    mt: Counter[int] = Counter()
    ma: Counter[int] = Counter()
    mb: Counter[int] = Counter()
    for w, law_a in left.items():
        tot_w = sum(law_a.values())
        require(tot_w == sum(right[w].values()), "splice marginal on W mismatched")
        for a, (t_v, b_v) in product(law_a, right[w]):
            require(t_v - 2 * b_v == w, "W = T - 2B identity failed in splice")
            mass = Fraction(law_a[a] * right[w][(t_v, b_v)], z_tot * tot_w)
            x2_rec, s_rec = lookup1[w - a]
            e11[(s_rec - a, s_rec)] += mass
            e21[(x2_rec, s_rec)] += mass
            mt[t_v] += mass
            ma[a] += mass
            mb[b_v] += mass
    require(e11 == edges_true and e21 == edges_true and mt == t_true and ma == y_true and mb == y_true, "splice failed")
    print("[PASS] Theorem 7.2: stepped parity bridges, 4-block transfer & [2m+3]x[2] one-corner splice")


# ==============================================================================
# Suite 3: Proposition 7.3 (Single-Fiber Decoded-Triple Sifting Realization E_sift)
# ==============================================================================


def check_sifted_fiber_realization(L: int, keep_w1_in_s1: bool = True) -> None:
    require(L >= 2, "L must be >= 2")
    N = L**4
    base = 64 * L
    tau_s, tau_b, tau_c = 1, 2, 10
    c_val = pack_signed_separated((0, 0, 0, 0, 0, tau_c), base)
    b_fiber = [pack_signed_separated((u0, 0, 0, 0, 0, tau_b), base) for u0 in range(L)]
    require(len(set(b_fiber)) == L, "B_c cardinality != L")

    e_set: set[tuple[int, int]] = set()
    t_common: list[int] = []
    for w1, w2, w3, w4 in product(range(L), repeat=4):
        x2 = pack_signed_separated((0, w1, w2, 0, w4, 0), base)
        s1_d1 = w1 if keep_w1_in_s1 else 0
        s1 = pack_signed_separated((0, s1_d1, 0, w3, -w4, tau_s), base)
        e_set.add((x2, s1))
        t_common.append((2 * x2 - s1) + c_val)
        for b in b_fiber:
            x1 = s1 - c_val + 2 * b
            s2 = x2 + b
            e_set.add((x1, s1))
            e_set.add((x2, s2))
            e_set.add((x1, s2))

    diffs = [2 * x - s for x, s in e_set]
    require(len(set(diffs)) == len(e_set) == (L**5) + 3 * (L**4), "E_sift d-injectivity or size failed")
    proj_x = {x for x, _ in e_set}
    proj_y = {s - x for x, s in e_set}
    proj_s = {s for _, s in e_set}
    proj_t = {2 * s - x for x, s in e_set}
    require(len(proj_x) == N + L**3 and len(proj_s) == N + L**3, "|X| or |S| != N + L^3")
    require(len(proj_y) == N + (L**3) + 2 * L, "|Y| != N + L^3 + 2*L (w1 cancellation failed)")
    require(len(proj_t) == 4 * N, "|T| != 4*N")
    require(len(set(t_common)) == N, "|T_common| != N")

    d_lookup = {2 * x - s: (x, s) for x, s in e_set}
    b0 = b_fiber[0]
    for t_val in t_common:
        x2_0, s1_0 = d_lookup[t_val - c_val]
        d11_0 = 2 * (s1_0 - c_val + 2 * b0) - s1_0
        d12_0 = 2 * (s1_0 - c_val + 2 * b0) - (x2_0 + b0)
        d21_0 = 2 * x2_0 - s1_0
        d22_0 = 2 * x2_0 - (x2_0 + b0)
        for b in b_fiber:
            h = b - b0
            a = c_val - 2 * b
            x2, s1 = d_lookup[t_val - a - 2 * b]
            x1 = s1 - a
            s2 = x2 + b
            require((x1, s1) in e_set and (x1, s2) in e_set and (x2, s1) in e_set and (x2, s2) in e_set, "missing corner")
            require(x1 != x2 and s1 != s2 and 2 * s2 - x1 == t_val, "degenerate or mismatched T_12")
            require(
                (2 * x1 - s1 - d11_0, 2 * x1 - s2 - d12_0, 2 * x2 - s1 - d21_0, 2 * x2 - s2 - d22_0)
                == (4 * h, 3 * h, 0, -h),
                "(4h, 3h, 0, -h) displacement law failed",
            )


def verify_proposition_7_3() -> None:
    for L in (2, 3, 4, 5):
        check_sifted_fiber_realization(L)
    print("[PASS] Proposition 7.3: single-fiber decoded-triple sifting realization E_sift (L=2..5, N up to 625)")


# ==============================================================================
# Suite 4: Proposition 7.4 (4-Slope Shared-Hash Variance Cap) & 107-Flat Primal
# ==============================================================================


def check_four_slope_variance_cap(claimed_cap: Fraction = Fraction(1, 4)) -> None:
    # 1. Exact sum-of-squares algebraic identity:
    #    4*(a*b - w^2) + a*(1 - a - 4*b - 4*w) + (a + 2*w)^2 == a
    grid = [Fraction(i, 6) for i in range(-9, 10)]
    for a in [Fraction(i, 6) for i in range(7)]:
        for b in [Fraction(i, 6) for i in range(7)]:
            for w in grid:
                lhs = 4 * (a * b - w * w) + a * (1 - a - 4 * b - 4 * w) + (a + 2 * w) ** 2
                require(lhs == a, "sum-of-squares variance identity failed")
                if a + 4 * b + 4 * w <= 1:
                    require(a * b - w * w <= claimed_cap, "variance determinant exceeded claimed cap")

    # 2. Exact attainment on 3b (3/4 at (1, 1, -1/2)) vs 3c (1/4 at (1, 1/2, -1/2))
    a3, b3, w3 = Fraction(1), Fraction(1), Fraction(-1, 2)
    require(a3 <= 1 and b3 <= 1 and a3 + b3 + 2 * w3 <= 1 and a3 * b3 - w3 * w3 == Fraction(3, 4), "3b optimum failed")
    require(a3 + 4 * b3 + 4 * w3 == 3, "3b optimum must violate 4th-slope variance cap")

    a4, b4, w4 = Fraction(1), Fraction(1, 2), Fraction(-1, 2)
    require(
        a4 <= 1 and b4 <= 1 and a4 + b4 + 2 * w4 <= 1 and a4 + 4 * b4 + 4 * w4 <= 1 and a4 * b4 - w4 * w4 == Fraction(1, 4),
        "3c optimum failed",
    )

    # 3. Uniqueness of moduli q >= 2 where X - Y is proportional mod q to one of {X, Y, X+Y, X+2Y}
    admissible_q: list[int] = []
    for q in range(2, 60):
        ok = False
        for coeff_x, coeff_y in ((1, 0), (0, 1), (1, 1), (1, 2)):
            if any((lam * coeff_x - 1) % q == 0 and (lam * coeff_y + 1) % q == 0 for lam in range(q)):
                ok = True
        if ok:
            admissible_q.append(q)
    require(admissible_q == [2, 3], f"unexpected admissible moduli: {admissible_q}")

    # 4. Outward rational interval enclosures for 3b rate (log2(2*sqrt(3))) and 3c mod-3 rate (2 - ln 2 / ln 3)
    log3_lo, log3_hi = log2_pos_int_iv(3)
    rate_3b_lo = Fraction(1) + log3_lo / 2
    rate_3b_hi = Fraction(1) + log3_hi / 2
    require(
        Fraction(17924812503, 10**10) < rate_3b_lo <= rate_3b_hi < Fraction(17924812504, 10**10),
        "3b rate outside enclosure",
    )
    ln2_lo, ln2_hi = ln_bounds(Fraction(2, 1), 40)
    ln3_lo, ln3_hi = ln_pos_int_iv(3)
    rate_3c_lo = Fraction(2) - ln2_hi / ln3_lo
    rate_3c_hi = Fraction(2) - ln2_lo / ln3_hi
    require(
        Fraction(1369070246, 10**9) < rate_3c_lo <= rate_3c_hi < Fraction(1369070247, 10**9) < Fraction(3, 2),
        "3c mod-3 wide-Gaussian rate outside enclosure",
    )


def verify_107_flat_rectangle_primal() -> None:
    vecs = [tuple(int(i == j) for j in range(4)) for i in range(4)]
    vecs += [(1, -1, 0, 0), (0, 0, 1, -1)]
    for a, b in ((-1, 1), (-1, 2), (2, -1)):
        for i, j in product(range(2), repeat=2):
            vecs.append(tuple(a * x + b * y for x, y in zip(vecs[i], vecs[j + 2])))

    def reduce_row(v: tuple[int, ...], basis: list[tuple[int, ...]]) -> tuple[int, ...]:
        for row in basis:
            idx = next(k for k in range(4) if row[k])
            v = tuple(row[idx] * x - v[idx] * y for x, y in zip(v, row))
        return v

    def close(indices: tuple[int, ...] | frozenset[int] | set[int]) -> frozenset[int]:
        basis: list[tuple[int, ...]] = []
        for idx in sorted(indices):
            row = reduce_row(vecs[idx], basis)
            if any(row):
                basis.append(row)
        flat = frozenset(idx for idx, v in enumerate(vecs) if not any(reduce_row(v, basis)))
        more: set[int] = set()
        for idx in flat:
            if idx >= 14:
                more.update(((idx - 14) // 2, 2 + (idx % 2)))
        return close(flat | more) if (more - flat) else flat

    def rep(flat: frozenset[int]) -> tuple[int, ...]:
        def swap(idx: int, a: int, b: int) -> int:
            if idx < 2:
                return idx ^ a
            if idx < 4:
                return idx ^ b
            if idx < 6:
                return idx
            return 6 + ((idx - 6) ^ (2 * a + b))

        return min(tuple(sorted(swap(idx, a, b) for idx in flat)) for a, b in product(range(2), repeat=2))

    flats = {close(c): k for k in range(4, -1, -1) for c in combinations(range(18), k)}
    orbits = sorted(set(map(rep, flats)), key=lambda r: (flats[frozenset(r)], r))
    z_vals = [
        0, 4, 7, 4, 5, 5, 4, 4, 12, 10, 8, 10, 11, 11, 8, 8, 8, 8, 8, 8, 8, 7,
        8, 7, 8, 7, 8, 8, 8, 8, 8, 10, 11, 10, 12, 10, 11, 10, 12, 10, 9, 10, 10, 12,
    ]
    require(len(flats) == 107 and len(orbits) == len(z_vals) == 44, "107-flat / 44-orbit count mismatch")
    h_map = {f: z_vals[orbits.index(rep(f))] for f in flats}
    for f, g in product(flats, repeat=2):
        if f <= g:
            require(h_map[f] <= h_map[g], "107-flat monotonicity failed")
        require(h_map[f] + h_map[g] >= h_map[f & g] + h_map[close(f | g)], "107-flat submodularity failed")

    def h(*idx: int) -> int:
        return h_map[close(idx)]

    require([h(i) for i in range(18)] == [4] * 4 + [5] * 2 + [4] * 8 + [7] * 4, "single-form quarter-bit ranks failed")
    require(h(0, 1) == 8 and h(2, 3) == 8, "independent rectangle side ranks failed")
    for i, j in product(range(2), repeat=2):
        require(h(i, j + 2) == 7 and h(10 + 2 * i + j, 6 + 2 * i + (1 - j), 6 + 2 * (1 - i) + j) == 12, "corner decode failed")


def verify_proposition_7_4() -> None:
    check_four_slope_variance_cap()
    verify_107_flat_rectangle_primal()
    print("[PASS] Proposition 7.4: 4-slope shared-hash variance cap (<= 1.369070247) & 107-flat 7/4 primal")


# ==============================================================================
# Suite 5: Theorem 7.5 (Arithmetic Entropy Body U_Z, 15-Vertex Cube & Proper
#          Shadows, Single/Pairwise Dual-Weight Floors, Exact Finite Balancing)
# ==============================================================================

W_STAR_73X75 = (
    Fraction("0.437657727194554280664241462969369085218634377088657729609416102851116527297144"),
    Fraction("0.567962654558584917548197095439502186169396389292909182654773591140895454492024"),
    Fraction("0.417401296717554119630287572961152066977235245744096575569092585569199874185339"),
    Fraction("0.251872532836422912374164674056753985140737404606239672536402592576428564440351"),
)


def check_parity_four_faces_and_cube(omit_y_x_coeff: int = 2) -> None:
    # 1. Asymmetric weighted parity-unique zero-sum family in Z^3:
    #    {(0, 0, 0): 1, (1, 0, -1): 2, (0, 1, -1): 4}.
    #    Before cyclic symmetrization, A, B, A+B have distinct histograms {0:5,1:2}, {0:3,1:4}, {0:1,1:6}.
    base_triples = [
        (0, 0, 0, 1),
        (1, 0, -1, 2),
        (0, 1, -1, 4),
    ]
    # Verify position-wise parity uniqueness (same parity => equal coordinate):
    for pos in range(3):
        by_par: dict[int, set[int]] = defaultdict(set)
        for tr in base_triples:
            by_par[tr[pos] % 2].add(tr[pos])
        require(all(len(vals) == 1 for vals in by_par.values()), "base family violated parity uniqueness")

    # 3-fold cyclic product under (a, b, c) -> (b, c, a) packed in separated radix B_rad = 32:
    b_rad = 32
    cyc_laws: list[tuple[int, int, int, tuple[int, int, int], tuple[int, int, int]]] = []
    for t1, t2, t3 in product(base_triples, repeat=3):
        a_vec = (t1[0], t2[1], t3[2])
        b_vec = (t1[1], t2[2], t3[0])
        w = t1[3] * t2[3] * t3[3]
        a_int = sum(a_vec[j] * (b_rad**j) for j in range(3))
        b_int = sum(b_vec[j] * (b_rad**j) for j in range(3))
        cyc_laws.append((a_int, b_int, w, a_vec, b_vec))
    require(len(cyc_laws) == 27 and sum(item[2] for item in cyc_laws) == 343, "cyclic product size/mass mismatch")

    # Verify universal primitive parity injectivity on cyc_laws for all primitive (m, k) in [-6, 6]^2
    # outside {+-(1,0), +-(0,1), +-(1,1)}:
    excluded_dirs = {(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)}
    for m_c in range(-6, 7):
        for k_c in range(-6, 7):
            if (m_c == 0 and k_c == 0) or gcd(abs(m_c), abs(k_c)) != 1 or (m_c, k_c) in excluded_dirs:
                continue
            vals = {tuple(m_c * av[j] + k_c * bv[j] for j in range(3)) for _, _, _, av, bv in cyc_laws}
            require(len(vals) == 27, f"primitive form ({m_c}, {k_c}) failed parity-uniqueness injectivity")

    # Apply the 4 coordinate substitutions on Z^2 and verify:
    # - d = X - Y is strictly injective (27 distinct values),
    # - omitted projection is strictly injective (27 distinct values),
    # - all 12 inexpensive marginals (3 per witness x 4 witnesses) have support size 8 and IDENTICAL
    #   sorted mass histogram [6, 8, 15, 20, 36, 48, 90, 120] (exact finite entropy equality).
    expected_hist = [6, 8, 15, 20, 36, 48, 90, 120]
    substitutions = [
        ("W_t", 3, lambda a, b: (a, b)),
        ("W_s", 2, lambda a, b: (2 * a, b)),
        ("W_x", 0, lambda a, b: (b - a, a)),
        ("W_y", 1, lambda a, b: (omit_y_x_coeff * a, b - a)),
    ]
    for name, omit_idx, fn in substitutions:
        edges = [(fn(a, b)[0], fn(a, b)[1], w) for a, b, w, _, _ in cyc_laws]
        diffs = {x - y for x, y, _ in edges}
        require(len(diffs) == 27, f"{name}: d = X - Y not injective")
        proj_fns = (
            lambda x, y: x,
            lambda x, y: y,
            lambda x, y: x + y,
            lambda x, y: x + 2 * y,
        )
        for idx, pfn in enumerate(proj_fns):
            hist: Counter[int] = Counter()
            for x, y, w in edges:
                hist[pfn(x, y)] += w
            if idx == omit_idx:
                require(len(hist) == 27, f"{name}: designated coordinate {idx} not injective")
            else:
                require(
                    sorted(hist.values()) == expected_hist,
                    f"{name}: inexpensive coordinate {idx} histogram {sorted(hist.values())} != {expected_hist}",
                )

    # 2. Explicit Z^2 realization of all 6 pairwise (1/2, 1/2, 1, 1) permutations via (pi_1, pi_2) = (2U, 2BV):
    m_box = 5
    b_box = 8 * m_box
    pair_coeffs = ((1, 0), (0, 1), (1, 1), (1, 2))
    for i, j in combinations(range(4), 2):
        a1, b1 = pair_coeffs[i]
        a2, b2 = pair_coeffs[j]
        det = a1 * b2 - a2 * b1
        require(det in (-2, -1, 1, 2), "unexpected projection pair determinant")
        box_edges: list[tuple[int, int]] = []
        for u_val, v_val in product(range(m_box), repeat=2):
            p1 = 2 * u_val
            p2 = 2 * b_box * v_val
            num_x = b2 * p1 - b1 * p2
            num_y = -a2 * p1 + a1 * p2
            require(num_x % det == 0 and num_y % det == 0, "non-integer pairwise box solution")
            box_edges.append((num_x // det, num_y // det))
        require(len({x - y for x, y in box_edges}) == m_box * m_box, f"pair ({i},{j}): d not injective")
        projs = (
            {x for x, y in box_edges},
            {y for x, y in box_edges},
            {x + y for x, y in box_edges},
            {x + 2 * y for x, y in box_edges},
        )
        for k in range(4):
            expected_sz = m_box if k in (i, j) else m_box * m_box
            require(len(projs[k]) == expected_sz, f"pair ({i},{j}) coord {k} size {len(projs[k])} != {expected_sz}")

    # 3. Exact rational convex-hull generation of all 15 vertices of [alpha_r, 1]^4 \ {(alpha_r)^4}
    #    from (1,1,1,1), the 4 stars (0,1,1,1), the 6 pairwise boxes (1/2,1/2,1,1), and the 4 parity
    #    points (1, beta_r, beta_r, beta_r) for any 1/2 <= beta_r <= alpha_r < 2/3, plus 3D shadow check:
    alpha_r = Fraction(557886, 1000000)
    beta_r = Fraction(55, 100)
    one = Fraction(1)
    v_full = (one, one, one, one)
    stars = [tuple(Fraction(0) if k == i else one for k in range(4)) for i in range(4)]
    pair_pts: dict[tuple[int, int], tuple[Fraction, ...]] = {}
    for i, j in combinations(range(4), 2):
        pair_pts[(i, j)] = tuple(Fraction(1, 2) if k in (i, j) else one for k in range(4))
    parity_pts = [tuple(one if k == i else beta_r for k in range(4)) for i in range(4)]

    cube_15: list[tuple[Fraction, ...]] = []
    for bits in product((alpha_r, one), repeat=4):
        if bits == (alpha_r, alpha_r, alpha_r, alpha_r):
            continue
        alpha_slots = [k for k in range(4) if bits[k] == alpha_r]
        if len(alpha_slots) == 0:
            pt = v_full
        elif len(alpha_slots) == 1:
            i = alpha_slots[0]
            # (1 - alpha_r) * star_i + alpha_r * (1,1,1,1)
            w0, w1 = one - alpha_r, alpha_r
            require(w0 >= 0 and w1 >= 0 and w0 + w1 == 1, "1-slot convex weights invalid")
            pt = tuple(w0 * stars[i][k] + w1 * v_full[k] for k in range(4))
        elif len(alpha_slots) == 2:
            i, j = alpha_slots[0], alpha_slots[1]
            # 2*(1 - alpha_r) * pair_(i,j) + (2*alpha_r - 1) * (1,1,1,1)
            w0, w1 = 2 * (one - alpha_r), 2 * alpha_r - one
            require(w0 >= 0 and w1 >= 0 and w0 + w1 == 1, "2-slot convex weights invalid")
            pt = tuple(w0 * pair_pts[(i, j)][k] + w1 * v_full[k] for k in range(4))
        else:
            # 3 alpha slots: omit_i is the unique 1-slot; interpolate parity_pts[omit_i] with
            # average of the 3 stars having 1 in slot omit_i (which equals (1, 2/3, 2/3, 2/3) perm):
            omit_i = next(k for k in range(4) if bits[k] == one)
            three_star_avg = tuple(
                sum(stars[s_idx][k] for s_idx in range(4) if s_idx != omit_i) / 3 for k in range(4)
            )
            lam = (Fraction(2, 3) - alpha_r) / (Fraction(2, 3) - beta_r)
            require(Fraction(0) <= lam <= one, "3-slot convex weight outside [0, 1]")
            pt = tuple(lam * parity_pts[omit_i][k] + (one - lam) * three_star_avg[k] for k in range(4))
        require(pt == bits, f"convex generation mismatch for {bits}: got {pt}")
        cube_15.append(pt)
    require(len(cube_15) == 15, "expected 15 cube vertices")

    # Every 3-coordinate shadow contains all 8 vertices of [alpha_r, 1]^3:
    for drop_i in range(4):
        shadow_3d = {tuple(pt[k] for k in range(4) if k != drop_i) for pt in cube_15}
        require(shadow_3d == set(product((alpha_r, one), repeat=3)), f"3D shadow dropping {drop_i} missing cube vertex")


def check_dual_weight_floors_and_star_balancing(use_buggy_star_sign: bool = False) -> None:
    # 1. Outward rational enclosure for alpha = 1 / log2(2*sqrt(3)):
    log3_lo, log3_hi = log2_pos_int_iv(3)
    c3b_lo = Fraction(1) + log3_lo / 2
    c3b_hi = Fraction(1) + log3_hi / 2
    alpha_lo = Fraction(1) / c3b_hi
    alpha_hi = Fraction(1) / c3b_lo
    require(
        Fraction(557885891302, 10**12) < alpha_lo <= alpha_hi < Fraction(557885891303, 10**12) < Fraction(4, 7),
        "alpha enclosure failed",
    )

    # 2. Unconditional single-weight and pairwise floors (rho >= 4/7, C_3c <= 7/4):
    rho_min = Fraction(4, 7)
    w_bar_min_lo = (rho_min - alpha_hi) / (Fraction(1) - alpha_hi)
    w_unnorm_min_lo = (Fraction(1) - Fraction(7, 4) * alpha_hi) / (Fraction(1) - alpha_hi)
    require(w_bar_min_lo > Fraction(30631639795, 10**12), "unconditional normalized dual floor failed")
    require(w_unnorm_min_lo > Fraction(53605369642, 10**12), "unconditional unnormalized dual floor failed")
    require(2 * rho_min - 1 == Fraction(1, 7), "unconditional pairwise normalized floor != 1/7")

    # 3. Conditional floor if C_3c <= 1.674894211308:
    rho_cond = Fraction(10**12, 1674894211308)
    w_bar_cond_lo = (rho_cond - alpha_hi) / (Fraction(1) - alpha_hi)
    pair_cond_lo = 2 * rho_cond - 1
    require(w_bar_cond_lo > Fraction(88589668615, 10**12), "conditional normalized dual floor failed")
    require(pair_cond_lo > Fraction(194105267363, 10**12), "conditional pairwise floor failed")

    # 4. Exact stationary 73+75 dual vector W_STAR_73X75 normalization check:
    w_sum = sum(W_STAR_73X75)
    w_bar_star = tuple(w / w_sum for w in W_STAR_73X75)
    expected_prefixes = (
        (Fraction(261304698, 10**9), Fraction(261304700, 10**9)),
        (Fraction(339103598, 10**9), Fraction(339103600, 10**9)),
        (Fraction(249210543, 10**9), Fraction(249210545, 10**9)),
        (Fraction(150381158, 10**9), Fraction(150381160, 10**9)),
    )
    for idx, (lo, hi) in enumerate(expected_prefixes):
        require(lo < w_bar_star[idx] < hi, f"normalized w_star[{idx}] outside expected interval")
    min_single = min(w_bar_star)
    min_pair = min(w_bar_star[i] + w_bar_star[j] for i, j in combinations(range(4), 2))
    require(min_single == w_bar_star[3] > w_bar_cond_lo, "w_star minimum coordinate check failed")
    require(
        min_pair == w_bar_star[2] + w_bar_star[3] > Fraction(399591702, 10**9) > pair_cond_lo,
        "w_star minimum pair sum check failed",
    )

    # 5. Exact algebraic & integer-rounded star-compensation finite balancing checks:
    a_wit = Fraction(56, 100)  # strictly < 4/7 = 0.571428...
    d_wit = Fraction(17, 5)
    test_profiles = (
        (Fraction(7, 5), (Fraction(1), Fraction(4, 5), Fraction(9, 10), Fraction(3, 4))),
        (Fraction(33, 20), (Fraction(1), Fraction(19, 20), Fraction(1), Fraction(17, 20))),
        (Fraction(1), (Fraction(1), Fraction(1, 2), Fraction(1, 2), Fraction(1, 2))),
    )
    for d_val, h_vec in test_profiles:
        m_val = max(h_vec)
        require(d_val / m_val <= Fraction(7, 4), "invalid test profile above 7/4")
        deltas = [m_val - h for h in h_vec]
        s_val = sum(deltas)
        require(s_val > 0, "test profile must be unbalanced")
        d_ideal = d_val + s_val / (1 - a_wit)
        m_ideal = m_val + (a_wit * s_val) / (1 - a_wit)
        gain_lhs = (d_ideal / m_ideal) - (d_val / m_val)
        gain_rhs = (s_val * (1 - a_wit * (d_val / m_val))) / ((1 - a_wit) * m_val + a_wit * s_val)
        require(gain_lhs == gain_rhs and gain_rhs > 0, "ideal balancing strict-gain identity failed")

        # Finite integer-rounded amplification + constant-coordinate star repair:
        improved_at_large_n = False
        for n_amp in (1, 5, 40, 200):
            m_ints: list[int] = []
            r_defs: list[Fraction] = []
            denom = (1 - a_wit) * d_wit
            for delta_i in deltas:
                m_star = (n_amp * delta_i) / denom
                m_i = m_star.numerator // m_star.denominator
                r_i = (n_amp * delta_i) - m_i * denom
                require(Fraction(0) <= r_i < denom, "residual deficit outside [0, (1-a)D_W)")
                m_ints.append(m_i)
                r_defs.append(r_i)
            r_max = max(r_defs)
            c_stars = [r_i if use_buggy_star_sign else (r_max - r_i) for r_i in r_defs]
            require(all(Fraction(0) <= c_i < denom for c_i in c_stars), "star entropy out of bounded range")

            d_fin = n_amp * d_val + d_wit * sum(m_ints) + sum(c_stars)
            h_fin = [
                n_amp * h_vec[i]
                + m_ints[i] * d_wit
                + sum(m_ints[j] * a_wit * d_wit for j in range(4) if j != i)
                + sum(c_stars[j] for j in range(4) if j != i)
                for i in range(4)
            ]
            require(h_fin[0] == h_fin[1] == h_fin[2] == h_fin[3], "finite star balancing failed exact equality")
            if d_fin / h_fin[0] > d_val / m_val:
                improved_at_large_n = True
        require(improved_at_large_n, "amplified finite star-balanced law failed to strictly beat D/M")


def verify_theorem_7_5() -> None:
    check_parity_four_faces_and_cube()
    check_dual_weight_floors_and_star_balancing()
    print(
        "[PASS] Theorem 7.5: 4-face parity witnesses, 15-vertex cube/shadows, dual floors (>0.03063, >=1/7), & exact balancing"
    )


# ==============================================================================
# 6-Mutant Negative-Control Self-Test Suite (--selftest)
# ==============================================================================


def run_selftest() -> None:
    mutants: list[tuple[str, object]] = [
        (
            "mutant_1_parabola_bad_prime_range",
            lambda: check_stepped_parabola_graph(1, 11, 1, enforce_window=False),
        ),
        (
            "mutant_2_f13_false_zw_monotonicity",
            lambda: require(Fraction(292 * (148**2) * (112**2), 148**4) >= Fraction(626 * (54**2) * (56**2), 74**4), "Z/W"),
        ),
        (
            "mutant_3_one_corner_wrong_slope_mod8",
            lambda: check_parity_bridge([(1, 4), (1, 4)], slope_coeff=1),
        ),
        (
            "mutant_4_four_block_wrong_sign",
            lambda: verify_theorem_7_2(four_block_sign=-1),
        ),
        (
            "mutant_5_sift_uncancelled_y12",
            lambda: check_sifted_fiber_realization(3, keep_w1_in_s1=False),
        ),
        (
            "mutant_6_four_slope_tighter_variance_cap",
            lambda: check_four_slope_variance_cap(claimed_cap=Fraction(1, 5)),
        ),
        (
            "mutant_7_parity_omit_y_wrong_x_coeff",
            lambda: check_parity_four_faces_and_cube(omit_y_x_coeff=1),
        ),
        (
            "mutant_8_star_balance_unflipped_sign",
            lambda: check_dual_weight_floors_and_star_balancing(use_buggy_star_sign=True),
        ),
    ]
    killed = 0
    for name, fn in mutants:
        try:
            fn()  # type: ignore[operator]
        except AssertionError:
            killed += 1
        else:
            raise RuntimeError(f"Selftest FAILURE: injected falsehood {name} was NOT rejected!")
    require(killed == len(mutants) == 8, "selftest count mismatch")
    print(f"[PASS] Selftest killed {killed}/{len(mutants)} injected falsehood mutants.")


def main() -> None:
    verify_theorem_7_1()
    verify_theorem_7_2()
    verify_proposition_7_3()
    verify_proposition_7_4()
    verify_theorem_7_5()
    if "--selftest" in sys.argv[1:]:
        run_selftest()


if __name__ == "__main__":
    main()
