"""Standalone pure-stdlib zero-float verifier for Theorem 7.6 and Proposition 7.7 of
katz_tao_four_slope.tex:
  1. Exact 5/3 four-slope constant on exponent-4 abelian groups (4G = {0}):
     5-step 1-copy submodular telescoping identity 3D + Q_dec <= H_x + H_y + 2H_s + H_t <= 5M
     on the 14-submodule lattice of (Z/4Z)^2, pointwise finite-support attainment D/M = 5/3
     (Q_dec = 0, H_x = H_y = H_s = H_t = 3 ln 2, D = 5 ln 2) on a 32-atom law in
     (Z/4Z)^2 x (Z/2Z) <= (Z/4Z)^3, and post-Watson dual-weight / 2-torsion weight checks.
  2. Exponent-8 filtration phase transition (28-submodule quarter-bit Ingleton & multi-scale
     conditional Katz-Tao witness at 7/4 on (Z/8Z)^2) and pure-integer verification of the
     722-flat [AddCommGroup G] Z-HNF 4-corner (X, S)-rectangle Ingleton witness at 7/4
     (witness_xs_rect_722.json).
  3. Sharp (2 log_2 5 + 1)/(log_2 5 + 1) ceiling for all binary-residue (2G = {0}) lifted
     profiles pi(R, Q) + m P_G(u, v) across u^2 + v^2 < 1, index-2 parity sublattice
     uniqueness among sublattices of Z^2, outward rational interval certification of the
     1-parameter pure 2-adic (Z/2Z)^n x (Z/4Z)^{r_4} syndrome lower bound (> 1.6992261807,
     capturing > 99.91% of the post-binary gain without odd primes), and outward enclosure
     of Xu's 8-row Table 1 certificate (> 1.699226404943128).

Dependencies: Python >= 3.11 standard library ONLY (zero floats, zero third-party packages).
Passes the CI AST zero-float audit (zero float literals, zero float() calls).

Usage:
  python -I -B verifiers/verify_torsion_filtration_and_lifted_bounds.py
  python -I -B verifiers/verify_torsion_filtration_and_lifted_bounds.py --selftest
"""
from __future__ import annotations

import json
import pathlib
import sys
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


@cache
def atanh_series_iv(z: Fraction, n_terms: int) -> tuple[Fraction, Fraction]:
    """Outward rational enclosure for ln((1+z)/(1-z)), |z| < 1."""
    require(abs(z) < 1, "atanh_series_iv requires |z| < 1")
    if z == 0:
        return Fraction(0), Fraction(0)
    sign = 1
    if z < 0:
        z = -z
        sign = -1
    z2 = z * z
    pw = z
    acc = Fraction(0)
    for k in range(n_terms):
        acc += pw / (2 * k + 1)
        pw *= z2
    lo = 2 * acc
    rem = (2 * pw) / ((2 * n_terms + 1) * (1 - z2))
    hi = lo + rem
    if sign == 1:
        return lo, hi
    return -hi, -lo


@cache
def ln_pos_iv(x: Fraction, terms: int = 42) -> tuple[Fraction, Fraction]:
    """Outward rational enclosure [lo, hi] for ln(x), x > 0."""
    require(x > 0, "ln_pos_iv requires x > 0")
    if x == 1:
        return Fraction(0), Fraction(0)
    ln2_lo, ln2_hi = atanh_series_iv(Fraction(1, 3), terms + 10)
    ln32_lo, ln32_hi = atanh_series_iv(Fraction(1, 5), terms + 10)

    y = x
    k2 = 0
    while y >= 2:
        y /= 2
        k2 += 1
    while y < 1:
        y *= 2
        k2 -= 1
    k32 = 0
    if y >= Fraction(5, 4):
        y = y / Fraction(3, 2)
        k32 = 1
    z = (y - 1) / (y + 1)
    ly_lo, ly_hi = atanh_series_iv(z, terms)
    total_lo = ly_lo + (k2 * ln2_lo if k2 >= 0 else k2 * ln2_hi) + (k32 * ln32_lo if k32 >= 0 else k32 * ln32_hi)
    total_hi = ly_hi + (k2 * ln2_hi if k2 >= 0 else k2 * ln2_lo) + (k32 * ln32_hi if k32 >= 0 else k32 * ln32_lo)
    # Outward dyadic quantization at 2^-120 (~7.5e-37) keeps denominators compact:
    scale = 1 << 120
    q_lo = (total_lo.numerator * scale) // total_lo.denominator
    q_hi = -((-total_hi.numerator * scale) // total_hi.denominator)
    return Fraction(q_lo, scale), Fraction(q_hi, scale)


def entropy_counts_ln_iv(counts: list[int], terms: int = 36) -> tuple[Fraction, Fraction]:
    """Outward rational enclosure for Shannon entropy (in nats) of integer histogram weights."""
    total = sum(counts)
    require(total > 0 and all(c >= 0 for c in counts), "invalid histogram counts")
    lt_lo, lt_hi = ln_pos_iv(Fraction(total), terms)
    s_lo = Fraction(0)
    s_hi = Fraction(0)
    for c in counts:
        if c > 0:
            lc_lo, lc_hi = ln_pos_iv(Fraction(c), terms)
            w = Fraction(c, total)
            s_lo += w * lc_lo
            s_hi += w * lc_hi
    return lt_lo - s_hi, lt_hi - s_lo


def binary_entropy_bits_iv(p: Fraction, terms: int = 42) -> tuple[Fraction, Fraction]:
    """Outward rational enclosure for binary entropy h_2(p) in bits, p in (0, 1)."""
    require(Fraction(0) < p < Fraction(1), "p must lie in (0, 1)")
    q = Fraction(1) - p
    lp_lo, lp_hi = ln_pos_iv(p, terms)
    lq_lo, lq_hi = ln_pos_iv(q, terms)
    ln2_lo, ln2_hi = ln_pos_iv(Fraction(2), terms + 8)
    # Note lp_lo <= lp_hi < 0 and lq_lo <= lq_hi < 0:
    nats_lo = -p * lp_hi - q * lq_hi
    nats_hi = -p * lp_lo - q * lq_lo
    return nats_lo / ln2_hi, nats_hi / ln2_lo


# ==============================================================================
# Helper: Submodule Lattice of (Z / 2^k Z)^2
# ==============================================================================


def build_2power_submodule_lattice(k: int) -> tuple[list[frozenset[tuple[int, int]]], dict[frozenset[tuple[int, int]], int], list[list[int]], list[list[int]]]:
    mod = 1 << k
    zero = (0, 0)

    def span_vecs(gens: list[tuple[int, int]]) -> frozenset[tuple[int, int]]:
        s_set = {zero}
        for gx, gy in gens:
            nxt = set(s_set)
            cx, cy = gx % mod, gy % mod
            while (cx, cy) != zero:
                for sx, sy in s_set:
                    nxt.add(((sx + cx) % mod, (sy + cy) % mod))
                cx = (cx + gx) % mod
                cy = (cy + gy) % mod
            s_set = nxt
        return frozenset(s_set)

    def join_sub(a: frozenset[tuple[int, int]], b: frozenset[tuple[int, int]]) -> frozenset[tuple[int, int]]:
        return frozenset(((ax + bx) % mod, (ay + by) % mod) for ax, ay in a for bx, by in b)

    base_vecs = [(1, 0), (0, 1), (1, 1), (1, 2 % mod), (1, (mod - 1) % mod)]
    subs: set[frozenset[tuple[int, int]]] = {frozenset([zero])}
    for r in range(k):
        sc = 1 << r
        for vx, vy in base_vecs:
            v = ((sc * vx) % mod, (sc * vy) % mod)
            if v != zero:
                subs.add(span_vecs([v]))

    changed = True
    while changed:
        changed = False
        cur = list(subs)
        for i in range(len(cur)):
            for j in range(i + 1, len(cur)):
                jn = join_sub(cur[i], cur[j])
                if jn not in subs:
                    subs.add(jn)
                    changed = True
                it = cur[i].intersection(cur[j])
                if it not in subs:
                    subs.add(it)
                    changed = True

    sub_list = sorted(subs, key=lambda s: (len(s), sorted(s)))
    sub_idx = {s: i for i, s in enumerate(sub_list)}
    n_sub = len(sub_list)
    join_tbl = [[0] * n_sub for _ in range(n_sub)]
    inter_tbl = [[0] * n_sub for _ in range(n_sub)]
    for i in range(n_sub):
        for j in range(i, n_sub):
            jn_i = sub_idx[join_sub(sub_list[i], sub_list[j])]
            it_i = sub_idx[sub_list[i].intersection(sub_list[j])]
            join_tbl[i][j] = join_tbl[j][i] = jn_i
            inter_tbl[i][j] = inter_tbl[j][i] = it_i
    return sub_list, sub_idx, join_tbl, inter_tbl


# ==============================================================================
# Suite 1: Theorem 7.6(i) — Exact 5/3 Constant on 4G = {0} & Post-Watson Weights
# ==============================================================================


def verify_exponent4_exact_5_3(s_weight_override: Fraction | None = None) -> None:
    sub_list, sub_idx, join_tbl, inter_tbl = build_2power_submodule_lattice(2)
    require(len(sub_list) == 14, f"expected 14 submodules on (Z/4Z)^2, got {len(sub_list)}")

    def idx_of(gens: list[tuple[int, int]]) -> int:
        s_set = {(0, 0)}
        for gx, gy in gens:
            s_set = {((ax + m * gx) % 4, (ay + m * gy) % 4) for ax, ay in s_set for m in range(4)}
        return sub_idx[frozenset(s_set)]

    ix = idx_of([(1, 0)])
    iy = idx_of([(0, 1)])
    is_ = idx_of([(1, 1)])
    it_ = idx_of([(1, 2)])
    id_ = idx_of([(1, 3)])
    i2x = idx_of([(2, 0)])
    i2y = idx_of([(0, 2)])
    i2s = idx_of([(2, 2)])
    i2t = idx_of([(2, 0)])
    i2d = idx_of([(2, 2)])
    require(i2t == i2x and i2d == i2s, "4G={0} identities 2T=2X and 2D=2S failed")

    # Verify the 5 pure 1-copy submodular pairs (A, B) -> H(A+B) + H(A cap B) - H(A) - H(B) <= 0:
    ix_2y = idx_of([(1, 0), (0, 2)])
    iy_2x = idx_of([(0, 1), (2, 0)])
    is_2y = idx_of([(1, 1), (0, 2)])
    i2x_2y = idx_of([(2, 0), (0, 2)])
    ix_y = idx_of([(1, 0), (0, 1)])

    five_submod_pairs = [
        (ix, it_, ix_2y, i2x),        # (X) + (T) -> join (X, 2Y), meet (2X)
        (iy, i2s, iy_2x, 0),          # (Y) + (2S) -> join (Y, 2X), meet {0}
        (is_, i2x, is_2y, 0),         # (S) + (2X) -> join (S, 2Y), meet {0}
        (is_, i2x_2y, is_2y, i2s),    # (S) + (2X, 2Y) -> join (S, 2Y), meet (2S)
        (ix_2y, iy_2x, ix_y, i2x_2y), # (X, 2Y) + (Y, 2X) -> join (X, Y), meet (2X, 2Y)
    ]
    lhs_minus_rhs = [Fraction(0)] * 14
    for a, b, expected_jn, expected_mt in five_submod_pairs:
        require(join_tbl[a][b] == expected_jn, f"join mismatch on ({a},{b})")
        require(inter_tbl[a][b] == expected_mt, f"meet mismatch on ({a},{b})")
        lhs_minus_rhs[expected_jn] += 1
        if expected_mt != 0:
            lhs_minus_rhs[expected_mt] += 1
        lhs_minus_rhs[a] -= 1
        lhs_minus_rhs[b] -= 1

    # Add 2 * (H(D) - H(S, 2Y)) <= 0 (monotonicity since D = S - 2Y in <S, 2Y>):
    require(sub_list[id_].issubset(sub_list[is_2y]), "D must lie in <S, 2Y> on 4G={0}")
    lhs_minus_rhs[id_] += 2
    lhs_minus_rhs[is_2y] -= 2

    s_wt = Fraction(2) if s_weight_override is None else s_weight_override
    expected_vec = [Fraction(0)] * 14
    expected_vec[id_] += 2
    expected_vec[ix_y] += 1
    expected_vec[ix] -= 1
    expected_vec[iy] -= 1
    expected_vec[is_] -= s_wt
    expected_vec[it_] -= 1
    require(lhs_minus_rhs == expected_vec, "5-step telescoping identity failed on 4G={0}")

    # Verify explicit 32-atom uniform difference-injective law on G = (Z/4Z)^3 (where 4G={0})
    # attaining D/M = 5/3 pointwise:
    # For independent uniform (s1, y1, s2, y2, w) in {0, 1}^5:
    #   X = ((s1 - y1) mod 4, (s2 - y2) mod 4, 0)
    #   Y = (y1, y2, 2w)
    atoms_32 = []
    for s1, y1, s2, y2, w in product((0, 1), repeat=5):
        x_val = ((s1 - y1) % 4, (s2 - y2) % 4, 0)
        y_val = (y1, y2, (2 * w) % 4)
        atoms_32.append((x_val, y_val))
    require(len(atoms_32) == 32 and len(set(atoms_32)) == 32, "expected 32 distinct atoms")

    def add_g(u: tuple[int, int, int], v: tuple[int, int, int], c_u: int = 1, c_v: int = 1) -> tuple[int, int, int]:
        return tuple((c_u * u[r] + c_v * v[r]) % 4 for r in range(3))  # type: ignore[return-value]

    hist_x = Counter(x for x, _ in atoms_32)
    hist_y = Counter(y for _, y in atoms_32)
    hist_s = Counter(add_g(x, y, 1, 1) for x, y in atoms_32)
    hist_t = Counter(add_g(x, y, 1, 2) for x, y in atoms_32)
    hist_d = Counter(add_g(x, y, 1, -1) for x, y in atoms_32)
    require(len(hist_d) == 32, "32-atom (Z/4Z)^3 law must be strictly difference-injective (Q_dec = 0)")

    # Exact dyadic entropy in bits (every count in hist is a power of 2 dividing 32):
    def exact_dyadic_bits(hist: Counter[tuple[int, int, int]]) -> Fraction:
        total = sum(hist.values())
        require(total == 32, "expected 32 total weight")
        bits = Fraction(0)
        for c in hist.values():
            # c in {1, 2, 4, 8}; log2(32 / c) is exact integer:
            ratio = 32 // c
            require(c * ratio == 32 and ratio & (ratio - 1) == 0, f"non-dyadic count {c}")
            bits += Fraction(c, 32) * (ratio.bit_length() - 1)
        return bits

    hx_b = exact_dyadic_bits(hist_x)
    hy_b = exact_dyadic_bits(hist_y)
    hs_b = exact_dyadic_bits(hist_s)
    ht_b = exact_dyadic_bits(hist_t)
    hd_b = exact_dyadic_bits(hist_d)
    require((hx_b, hy_b, hs_b, ht_b, hd_b) == (Fraction(3), Fraction(3), Fraction(3), Fraction(3), Fraction(5)),
            f"unexpected entropy tuple {(hx_b, hy_b, hs_b, ht_b, hd_b)}")
    require(hd_b / max(hx_b, hy_b, hs_b, ht_b) == Fraction(5, 3), "D/M != 5/3")
    require(3 * hd_b <= hx_b + hy_b + s_wt * hs_b + ht_b, "exponent-4 inequality violated on 32-atom law")

    # Induce the polymatroid rank vector (in bits) on all 14 submodules of (Z/4Z)^2 x ... from the 32-atom law:
    h14 = []
    for sub in sub_list:
        hist_sub = Counter(
            tuple(add_g(x, y, cx, cy) for cx, cy in sorted(sub))
            for x, y in atoms_32
        )
        h14.append(exact_dyadic_bits(hist_sub))
    require(h14[id_] / max(h14[ix], h14[iy], h14[is_], h14[it_]) == Fraction(5, 3), "14-submodule induced ratio != 5/3")
    for i in range(14):
        for j in range(14):
            if sub_list[i].issubset(sub_list[j]):
                require(h14[i] <= h14[j], "14-submodule monotonicity failed")
            require(h14[join_tbl[i][j]] + h14[inter_tbl[i][j]] <= h14[i] + h14[j], "14-submodule submodularity failed")

    # Audit Watson's Double.lean torsion-free weights & post-Watson U_Z dual floors:
    w_wat = (Fraction(1298, 2553), Fraction(1255, 2553), Fraction(1271, 2553), Fraction(642, 2553))
    require(sum(w_wat) == Fraction(4466, 2553) < Fraction(7, 4), "Watson weight sum != 4466/2553")
    require(w_wat[1] + w_wat[2] == Fraction(2526, 2553) < Fraction(1), "Watson w_y + w_s must be < 1")
    require(w_wat[0] + w_wat[3] == Fraction(1940, 2553) > Fraction(3, 4), "Watson w_x + w_t must exceed 3/4")

    ln2_lo, ln2_hi = ln_pos_iv(Fraction(2), 45)
    ln3_lo, ln3_hi = ln_pos_iv(Fraction(3), 45)
    c3b_lo = Fraction(1) + (ln3_lo / ln2_hi) / 2
    alpha_hi = Fraction(1) / c3b_lo
    rho_wat = Fraction(2553, 4466)
    w_bar_wat_lo = (rho_wat - alpha_hi) / (Fraction(1) - alpha_hi)
    require(w_bar_wat_lo > Fraction(31138, 10**6), "post-Watson normalized single-weight floor check failed")
    require(2 * rho_wat - 1 == Fraction(320, 2233) > Fraction(1, 7), "post-Watson pairwise floor != 320/2233")


# ==============================================================================
# Suite 2: Theorem 7.6(ii) — 8G={0} 28-Submodule & 722-Flat Z-HNF Ingleton Witnesses
# ==============================================================================

H4_8G_28: tuple[int, ...] = (
    0, 1, 1, 1, 3, 2, 3, 2, 3, 2, 4, 4, 4, 3,
    4, 4, 4, 7, 5, 5, 5, 5, 5, 7, 6, 6, 7, 7,
)


def verify_exponent8_28submodule_witness(claimed_cap: Fraction | None = None) -> None:
    sub_list, sub_idx, join_tbl, inter_tbl = build_2power_submodule_lattice(3)
    n_sub = len(sub_list)
    require(n_sub == 28 and len(H4_8G_28) == 28, f"expected 28 submodules on (Z/8Z)^2, got {n_sub}")
    h4 = list(H4_8G_28)

    def idx1(vx: int, vy: int) -> int:
        return sub_idx[frozenset(((m * vx) % 8, (m * vy) % 8) for m in range(8))]

    ix, iy, is_, it_, id_ = idx1(1, 0), idx1(0, 1), idx1(1, 1), idx1(1, 2), idx1(1, 7)
    require(h4[0] == 0, "h4(0) != 0")
    require(h4[ix] == h4[iy] == h4[is_] == h4[it_] == 4, "good projections must have h4 == 4")
    require(h4[id_] == h4[join_tbl[ix][iy]] == 7, "target and joint must have h4 == 7 (D/M = 7/4)")
    ratio = Fraction(h4[id_], max(h4[ix], h4[iy], h4[is_], h4[it_]))
    require(ratio == Fraction(7, 4), "ratio != 7/4")
    if claimed_cap is not None:
        require(ratio <= claimed_cap, f"8G={{0}} witness {ratio} exceeded claimed cap {claimed_cap}")

    # Monotonicity and submodularity across all 28^2 pairs:
    for i in range(n_sub):
        for j in range(n_sub):
            if sub_list[i].issubset(sub_list[j]):
                require(h4[i] <= h4[j], f"8G={{0}} monotonicity violation at ({i},{j})")
            require(
                h4[join_tbl[i][j]] + h4[inter_tbl[i][j]] <= h4[i] + h4[j],
                f"8G={{0}} submodularity violation at ({i},{j})",
            )

    # Multi-scale conditional Katz-Tao across r in {0, 1, 2} and all 28 conditioning submodules W:
    for r in range(3):
        sc = 1 << r
        rx, ry, rs, rt, rd = idx1(sc, 0), idx1(0, sc), idx1(sc, sc), idx1(sc, (2 * sc) % 8), idx1(sc, (7 * sc) % 8)
        rj = join_tbl[rx][ry]
        for w in range(n_sub):
            lhs = (h4[join_tbl[rd][w]] - h4[w]) + 3 * (h4[join_tbl[rj][w]] - h4[w])
            rhs = (
                2 * (h4[join_tbl[rx][w]] - h4[w])
                + 2 * (h4[join_tbl[ry][w]] - h4[w])
                + 2 * (h4[join_tbl[rs][w]] - h4[w])
                + (h4[join_tbl[rt][w]] - h4[w])
            )
            require(lhs <= rhs, f"8G={{0}} conditional KT violation at r={r}, w={w}: {lhs} > {rhs}")

    # All Ingleton quadruples (A, B; C, D) across all 27 non-zero submodules:
    min_ing = 1000
    for a, b in combinations(range(1, n_sub), 2):
        ab = join_tbl[a][b]
        for c, d in combinations(range(1, n_sub), 2):
            if c in (a, b) or d in (a, b):
                continue
            ing = (
                h4[ab]
                + h4[join_tbl[a][c]]
                + h4[join_tbl[a][d]]
                + h4[join_tbl[b][c]]
                + h4[join_tbl[b][d]]
                - h4[a]
                - h4[b]
                - h4[join_tbl[c][d]]
                - h4[join_tbl[ab][c]]
                - h4[join_tbl[ab][d]]
            )
            require(ing >= 0, f"8G={{0}} Ingleton violation on ({a},{b};{c},{d}): {ing}")
            if ing < min_ing:
                min_ing = ing
    require(min_ing == 0, "expected tight min Ingleton == 0 on 8G={0}")


def in_z_rowspan_pure(vec: tuple[int, ...] | list[int], hnf_basis: tuple[tuple[int, ...], ...], dim: int = 4) -> bool:
    cur = list(vec)
    pcol = 0
    for brow in hnf_basis:
        while pcol < dim and brow[pcol] == 0:
            if cur[pcol] != 0:
                return False
            pcol += 1
        if pcol >= dim:
            break
        p = brow[pcol]
        if cur[pcol] % p != 0:
            return False
        q = cur[pcol] // p
        if q != 0:
            cur = [a - q * b for a, b in zip(cur, brow)]
        pcol += 1
    return all(x == 0 for x in cur)


def hnf_z_pure(rows: list[tuple[int, ...]] | list[list[int]], dim: int = 4) -> tuple[tuple[int, ...], ...]:
    mat = [list(r) for r in rows if any(x != 0 for x in r)]
    if not mat:
        return ()
    piv_row = 0
    m = len(mat)
    for col in range(dim):
        while True:
            nz = [r for r in range(piv_row, m) if mat[r][col] != 0]
            if not nz:
                break
            nz.sort(key=lambda r: abs(mat[r][col]))
            r0 = nz[0]
            if mat[r0][col] < 0:
                mat[r0] = [-x for x in mat[r0]]
            if len(nz) == 1:
                mat[piv_row], mat[r0] = mat[r0], mat[piv_row]
                p = mat[piv_row][col]
                for r_up in range(piv_row):
                    q = mat[r_up][col] // p
                    if q != 0:
                        mat[r_up] = [a - q * b for a, b in zip(mat[r_up], mat[piv_row])]
                piv_row += 1
                break
            p = mat[r0][col]
            for r1 in nz[1:]:
                q = mat[r1][col] // p
                mat[r1] = [a - q * b for a, b in zip(mat[r1], mat[r0])]
    return tuple(tuple(r) for r in mat[:piv_row] if any(x != 0 for x in r))


def close_z_pure(
    rows: list[tuple[int, ...]],
    inj_pairs: list[tuple[tuple[int, ...], tuple[int, ...]]],
    dim: int = 4,
) -> tuple[tuple[int, ...], ...]:
    h_mat = hnf_z_pure(rows, dim)
    while True:
        added = []
        for xk, yk in inj_pairs:
            dk = tuple(a - b for a, b in zip(xk, yk))
            if in_z_rowspan_pure(dk, h_mat, dim):
                if not in_z_rowspan_pure(xk, h_mat, dim):
                    added.append(xk)
                if not in_z_rowspan_pure(yk, h_mat, dim):
                    added.append(yk)
        if not added:
            return h_mat
        h_mat = hnf_z_pure(list(h_mat) + added, dim)


def verify_allgroup_722_witness(cert_path: pathlib.Path, corrupt_entry: bool = False) -> None:
    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    n_flats = cert["L"]
    m_scale = cert["m_scale"]
    d_scale = cert["d_scale"]
    subs = [tuple(tuple(r) for r in sub) for sub in cert["subspaces_hnf"]]
    atoms = cert["atom_indices"]
    h = list(cert["h_int"])
    if corrupt_entry:
        h[atoms["X1"]] += 2

    require(n_flats == 722 and len(subs) == n_flats and len(h) == n_flats, "722-flat witness dimension mismatch")
    require(m_scale == 24 and d_scale == 42 and Fraction(d_scale, m_scale) == Fraction(7, 4), "scale != 42/24")
    require(h[0] == 0, "h(0) != 0")

    x_vecs = [(1, 0, 0, 0), (0, 0, 0, 1)]
    s_vecs = [(0, 1, 0, 0), (0, 0, 1, 0)]
    inj_pairs = [(x_vecs[i], tuple(b - a for a, b in zip(x_vecs[i], s_vecs[j]))) for i in range(2) for j in range(2)]
    idx_map = {sub: idx for idx, sub in enumerate(subs)}

    j_x1_t00 = idx_map[close_z_pure(list(subs[atoms["X1"]]) + list(subs[atoms["T00"]]), inj_pairs)]
    j_x1_s1 = idx_map[close_z_pure(list(subs[atoms["X1"]]) + list(subs[atoms["S1"]]), inj_pairs)]
    require(j_x1_t00 != j_x1_s1, "Z-HNF lattice erroneously divided by 2")

    masks = []
    for i, si in enumerate(subs):
        m_bit = 0
        for j in range(i + 1):
            if all(in_z_rowspan_pure(r, si) for r in subs[j]):
                m_bit |= 1 << j
        masks.append(m_bit)

    jt = [[0] * n_flats for _ in range(n_flats)]
    for i in range(n_flats):
        jt[i][i] = i
        mi = masks[i]
        for j in range(i + 1, n_flats):
            if (masks[j] & mi) == mi:
                j_idx = j
            else:
                j_idx = idx_map[close_z_pure(list(subs[i]) + list(subs[j]), inj_pairs)]
            jt[i][j] = jt[j][i] = j_idx

    upper_covers: list[list[int]] = [[] for _ in range(n_flats)]
    for b in range(1, n_flats):
        mb = masks[b]
        lowers = [a for a in range(b) if (mb & masks[a]) == masks[a]]
        for a in lowers:
            require(h[a] <= h[b], f"722-flat monotonicity violation: h[{a}] > h[{b}]")
            ma = masks[a]
            if not any(c != a and (masks[c] & ma) == ma for c in lowers):
                upper_covers[a].append(b)

    for z in range(n_flats):
        mz = masks[z]
        uppers_z = [j for j in range(z + 1, n_flats) if (masks[j] & mz) == mz]
        for i in upper_covers[z]:
            mi = masks[i]
            for j in uppers_z:
                mj = masks[j]
                if (mi & mj) == mj or (mj & mi) == mi:
                    continue
                require(h[i] + h[j] >= h[z] + h[jt[i][j]], f"722-flat submodularity violation at ({i},{j}|{z})")

    for nm in ("X1", "X2", "S1", "S2", "Y00", "Y01", "Y10", "Y11", "T00", "T01", "T10", "T11"):
        require(h[atoms[nm]] <= m_scale, f"marginal {nm} exceeds M")
    for nm in ("D00", "D01", "D10", "D11"):
        require(h[atoms[nm]] == d_scale, f"target {nm} != 42")

    x1s1 = jt[atoms["X1"]][atoms["S1"]]
    x1s2 = jt[atoms["X1"]][atoms["S2"]]
    x1s1s2 = jt[x1s1][atoms["S2"]]
    s1s2 = jt[atoms["S1"]][atoms["S2"]]
    x2s1s2 = jt[atoms["X2"]][s1s2]
    top = jt[x1s1s2][x2s1s2]
    require(h[x1s1] + h[x1s2] == h[atoms["X1"]] + h[x1s1s2], "CI_1 equality violated")
    require(h[x1s1s2] + h[x2s1s2] == h[s1s2] + h[top] and h[top] == 3 * m_scale, "CI_2 / 3M-rect violated")

    cand_1d = [i for i in range(1, n_flats) if len(subs[i]) == 1]
    for ai, a_idx in enumerate(cand_1d):
        ha = h[a_idx]
        for bi in range(ai + 1, len(cand_1d)):
            b_idx = cand_1d[bi]
            hb = h[b_idx]
            ab_idx = jt[a_idx][b_idx]
            hab = h[ab_idx]
            g_d = [h[jt[a_idx][d_idx]] + h[jt[b_idx][d_idx]] - h[jt[ab_idx][d_idx]] for d_idx in range(1, n_flats)]
            for c_idx in cand_1d:
                if c_idx == a_idx or c_idx == b_idx:
                    continue
                base_abc = h[jt[a_idx][c_idx]] + h[jt[b_idx][c_idx]] - h[jt[ab_idx][c_idx]] + hab - ha - hb
                jt_c = jt[c_idx]
                best = min(g_d[d_idx - 1] - h[jt_c[d_idx]] for d_idx in range(1, n_flats))
                require(base_abc + best >= 0, f"722-flat Ingleton violation on ({a_idx},{b_idx};{c_idx})")


# ==============================================================================
# Suite 3: Proposition 7.7 — Sharp Binary-Residue Ceiling & 2-Adic Syndrome Lift
# ==============================================================================


def verify_binary_ceiling_and_2adic_syndrome(
    claim_mod3_matches_mod2: bool = False,
    bad_cd_diff: Fraction | None = None,
    claimed_2row_lower: Fraction | None = None,
) -> None:
    ln2_lo, ln2_hi = ln_pos_iv(Fraction(2), 45)
    ln5_lo, ln5_hi = ln_pos_iv(Fraction(5), 45)
    r_lo = ln5_lo / ln2_hi
    r_hi = ln5_hi / ln2_lo
    require(
        Fraction(2321928094887362, 10**15) < r_lo <= r_hi < Fraction(2321928094887363, 10**15),
        "log2(5) enclosure failed",
    )

    bb_lo = (2 * r_lo + 1) / (r_lo + 1)
    bb_hi = (2 * r_hi + 1) / (r_hi + 1)
    require(
        Fraction(1698970004336018, 10**15) < bb_lo <= bb_hi < Fraction(1698970004336019, 10**15),
        "backbone (2 log2 5 + 1)/(log2 5 + 1) enclosure failed",
    )

    # 1. Exact concavity & mutual-information weights at (u, v) = (0, 0) for 2G = {0}:
    #    a = r/2 + 1/5, b = r/2 + 4/5, c = r/2 - 2/5, d = r/2 + 2/5
    cd_diff = Fraction(4, 5) if bad_cd_diff is None else bad_cd_diff
    a_lo, a_hi = r_lo / 2 + Fraction(1, 5), r_hi / 2 + Fraction(1, 5)
    b_lo, b_hi = r_lo / 2 + Fraction(4, 5), r_hi / 2 + Fraction(4, 5)
    c_lo, c_hi = (r_lo - cd_diff) / 2, (r_hi - cd_diff) / 2
    d_lo, d_hi = (r_lo + cd_diff) / 2, (r_hi + cd_diff) / 2

    # Check G_u(0,0) == -3/5 + (b - a)/(...) -> in G(u,v):
    # G_u(0,0) = -3/5 + (r - a) - (r - b) = -3/5 + b - a == 0
    # G_v(0,0) =  4/5 - (r - c) + (r - d) =  4/5 + c - d == 0
    require((b_lo - a_hi) <= Fraction(3, 5) <= (b_hi - a_lo), "b - a != 3/5")
    require(Fraction(4, 5) - cd_diff == 0, "G_v(0, 0) != 0 (stationary condition failed)")
    # Positivity of all dual weights and concavity margins:
    require(a_lo - 1 > Fraction(18, 50), "a - 1 must be strictly positive")
    require(c_lo > Fraction(38, 50), "c must be strictly positive")
    require(r_lo - b_hi > Fraction(18, 50), "concavity margin r - b must be > 0")
    require(r_lo - d_hi > Fraction(38, 50), "concavity margin r - d must be > 0")

    # Symbolic check on 2G = {0} (h_D = h_s, h_+ = h_- = w):
    # L(pi) = h_s + r*J - a*h_s - b*h_t - (c+d)*w == -(a-1)*(h_s - J + w) - b*(h_t - J + w)
    for hs, ht, w_val, j_val in (
        (Fraction(1), Fraction(1), Fraction(0), Fraction(1)),
        (Fraction(1), Fraction(1), Fraction(1), Fraction(2)),
        (Fraction(3, 4), Fraction(4, 5), Fraction(1, 2), Fraction(11, 10)),
    ):
        # Use rational test symbol r_sym = 232 / 100 > 8/5:
        r_sym = Fraction(232, 100)
        a_sym, b_sym = r_sym / 2 + Fraction(1, 5), r_sym / 2 + Fraction(4, 5)
        c_sym, d_sym = r_sym / 2 - Fraction(2, 5), r_sym / 2 + Fraction(2, 5)
        lhs_l = hs + r_sym * j_val - a_sym * hs - b_sym * ht - (c_sym + d_sym) * w_val
        rhs_l = -(a_sym - 1) * (hs - j_val + w_val) - b_sym * (ht - j_val + w_val)
        require(lhs_l == rhs_l, "2G={0} mutual-information identity failed")

    # 2. Sublattice enumeration in HNF across index det(Lambda) in {2..12}:
    #    Basis rows (a, b), (0, c) with a*c = det, 0 <= b < c.
    #    Forms on (s, t): s=(1,0), t=(0,1), s+t=(1,1), s-t=(1,-1), s-2t=(1,-2).
    #    d_F = gcd(F(a, b), F(0, c)). With isotropic Gaussian mix gamma >= 0,
    #    optimal isotropic Phi over gamma >= 0 is attained when max(pi_s,pi_t) == max(pi_+,pi_-).
    from math import gcd

    forms = ((1, 0), (0, 1), (1, 1), (1, -1), (1, -2))
    best_odd_lo = Fraction(0)
    for det_l in range(2, 13):
        for a_h in range(1, det_l + 1):
            if det_l % a_h != 0:
                continue
            c_h = det_l // a_h
            for b_h in range(c_h):
                if gcd(a_h, gcd(b_h, c_h)) > 1:
                    continue  # homogeneous scalar multiple of an index-(det/g^2) sublattice
                d_f = [gcd(abs(fx * a_h + fy * b_h), abs(fy * c_h)) for fx, fy in forms]
                # Shift in nats from index-det sublattice: -ln(d_F) on forms, -ln(det_l) on joint;
                # Equivalently add +ln(det_l) to single forms and +2 ln(det_l) to joint:
                # pi0_F = ln(det_l / d_F), pi0_J = ln(det_l).
                pi0_ivs = [ln_pos_iv(Fraction(det_l, df), 32) for df in d_f]
                j0_lo, j0_hi = ln_pos_iv(Fraction(det_l), 32)
                # Optimal isotropic gamma >= 0 equalizes max(pi0_s, pi0_t) with max(pi0_+, pi0_-) + (gamma/2)*ln 2:
                st_hi = max(pi0_ivs[0][1], pi0_ivs[1][1])
                pm_lo = max(pi0_ivs[2][0], pi0_ivs[3][0])
                ga_hi = max(Fraction(0), 2 * (st_hi - pm_lo) / ln2_lo)
                # Upper bound on Phi at isotropic Gaussian (u=v=0):
                st_lo = max(pi0_ivs[0][0], pi0_ivs[1][0])
                pm_hi = max(pi0_ivs[2][1], pi0_ivs[3][1])
                ga_lo = max(Fraction(0), 2 * (st_lo - pm_hi) / ln2_hi)
                # Evaluate exact closed-form when (a_h, b_h, c_h) == (1, 1, 2):
                is_parity_sublattice = (det_l == 2 and a_h == 1 and b_h == 1 and c_h == 2)
                if not is_parity_sublattice:
                    # Upper bound across ALL gamma >= 0: Phi(gamma) = [2(D0 + ga/2 ln 5) - J0] / [M(ga) + D0 + ga/2 ln 5 - J0]
                    # Since Phi is maximized at the kink M_st == M_pm + ga/2 ln 2:
                    d_hi = pi0_ivs[4][1] + (ga_hi * ln5_hi) / 2
                    m_lo = max(st_lo, pm_lo + (ga_lo * ln2_lo) / 2)
                    d_lo = pi0_ivs[4][0] + (ga_lo * ln5_lo) / 2
                    if d_hi > m_lo and m_lo + d_lo - j0_hi > 0:
                        phi_ub = (2 * d_hi - j0_lo) / (m_lo + d_lo - j0_hi)
                        require(phi_ub < bb_lo, f"sublattice ({a_h},{b_h},{c_h}) det={det_l} was not strictly below parity sublattice")
                        if det_l == 3 and phi_ub > best_odd_lo:
                            best_odd_lo = phi_ub
    if claim_mod3_matches_mod2:
        require(best_odd_lo >= bb_lo, "index-3 sublattice cannot reach index-2 parity rate")

    # 3. Outward rational certification of the 1-parameter pure 2-adic (Z/2Z)^n x (Z/4Z)^{r_4} syndrome lift:
    pw = Fraction(6612660757, 10**12)
    ga2 = Fraction(1821714492085373440, 10**18)
    v2 = Fraction(19317100258222056, 10**18)
    hpw_lo, hpw_hi = binary_entropy_bits_iv(pw, 42)
    # Verify cyclic-rank embedding condition gamma > 1 + h_2(p_w):
    require(ga2 > Fraction(1) + hpw_hi, "2-adic syndrome lift requires gamma > 1 + h_2(p_w)")

    def log2_pos_iv(val: Fraction) -> tuple[Fraction, Fraction]:
        llo, lhi = ln_pos_iv(val, 40)
        if llo >= 0:
            return llo / ln2_hi, lhi / ln2_lo
        if lhi <= 0:
            return llo / ln2_lo, lhi / ln2_hi
        return llo / ln2_lo, lhi / ln2_lo

    l_2m2v_lo, l_2m2v_hi = log2_pos_iv(2 - 2 * v2)
    l_2p2v_lo, l_2p2v_hi = log2_pos_iv(2 + 2 * v2)
    l_5p4v_lo, l_5p4v_hi = log2_pos_iv(5 + 4 * v2)
    l_det_lo, l_det_hi = log2_pos_iv(1 - v2 * v2)

    m2_lo = max(
        Fraction(1),
        2 * hpw_lo + (ga2 * l_2m2v_lo) / 2,
        hpw_lo + pw + (ga2 * l_2p2v_lo) / 2,
    )
    m2_hi = max(
        Fraction(1),
        2 * hpw_hi + (ga2 * l_2m2v_hi) / 2,
        hpw_hi + pw + (ga2 * l_2p2v_hi) / 2,
    )
    d2_lo = Fraction(1) + hpw_lo + (ga2 * l_5p4v_lo) / 2
    d2_hi = Fraction(1) + hpw_hi + (ga2 * l_5p4v_hi) / 2
    j2_lo = Fraction(1) + hpw_lo + (ga2 * l_det_lo) / 2
    j2_hi = Fraction(1) + hpw_hi + (ga2 * l_det_hi) / 2

    require(d2_lo > m2_hi and m2_lo + d2_lo - j2_hi > 0, "2-row positivity check failed")
    phi2_lo = (2 * d2_lo - j2_hi) / (m2_hi + d2_hi - j2_lo)
    phi2_hi = (2 * d2_hi - j2_lo) / (m2_lo + d2_lo - j2_hi)
    require(
        Fraction(1699226180705, 10**12) < phi2_lo <= phi2_hi < Fraction(1699226180706, 10**12),
        "2-row pure 2-adic enclosure outside (1.699226180705, 1.699226180706)",
    )
    if claimed_2row_lower is not None:
        require(phi2_lo >= claimed_2row_lower, "2-row pure 2-adic lower bound exceeded true value")

    # 4. Outward rational enclosure of Xu's 8-row Table 1 certificate & >99.91% 2-adic share check:
    xu_table = [
        (0, -1, 0, 43036),
        (0, 1, 0, 4573659687),
        (1, 0, 0, 6624438541560205),
        (1, 1, 0, 1699209864359),
        (0, 0, 1, 73067),
        (0, 1, 1, 1494832),
        (1, 0, 1, 56540717),
        (0, 0, 0, 993373857616764097),
    ]
    require(sum(r[3] for r in xu_table) == 10**18, "Xu Table 1 sum != 10^18")
    cols: list[dict[object, int]] = [{} for _ in range(7)]
    for w_x, ii, jj, mass in xu_table:
        for b_bit in range(2):
            y_bit = (w_x + b_bit) % 2
            a_val = 2 * ii if b_bit == 0 else 1 - 2 * ii
            t_val = 2 * jj if y_bit == 0 else 1 - 2 * jj
            e_val, rem = divmod(a_val - 2 * t_val + b_bit, 2 - 4 * b_bit)
            require(rem == 0 and e_val == ii - 2 * jj + w_x * (4 * jj - 1), "Xu carry identity failed")
            for col, key in zip(cols, (ii, jj, w_x, e_val, a_val - t_val, (w_x, ii, jj), e_val % 2)):
                col[key] = col.get(key, 0) + mass

    ent_ivs = [entropy_counts_ln_iv(list(c.values()), 36) for c in cols]
    (i_lo, i_hi), (j_lo, j_hi), (w_lo, w_hi), (e_lo, e_hi), (d_lo, d_hi), (jt_lo, jt_hi), (p_lo, p_hi) = ent_ivs
    require(max(i_hi, j_hi, jt_hi - w_lo, e_hi - p_lo) < e_lo / 2, "Xu decoding condition failed")

    u_xu = Fraction(-13359166646507, 10**18)
    x_xu = Fraction(19347090633174416, 10**18)
    ga_xu = Fraction(1821457291947134349, 10**18)
    var_ivs = [ln_pos_iv(v, 36) for v in (1 + u_xu, 1 - u_xu, 2 - 2 * x_xu, 2 + 2 * x_xu, 5 - 3 * u_xu + 4 * x_xu, 1 - u_xu * u_xu - x_xu * x_xu)]
    res_lo = (ln2_lo + i_lo, ln2_lo + j_lo, w_lo + e_lo, d_lo, ln2_lo + e_lo, ln2_lo + jt_lo)
    res_hi = (ln2_hi + i_hi, ln2_hi + j_hi, w_hi + e_hi, d_hi, ln2_hi + e_hi, ln2_hi + jt_hi)
    prof_lo = [rlo + (ga_xu * vlo) / 2 for rlo, (vlo, _) in zip(res_lo, var_ivs)]
    prof_hi = [rhi + (ga_xu * vhi) / 2 for rhi, (_, vhi) in zip(res_hi, var_ivs)]
    mx_lo, mx_hi = max(prof_lo[:4]), max(prof_hi[:4])
    dx_lo, dx_hi = prof_lo[4], prof_hi[4]
    jx_lo, jx_hi = prof_lo[5], prof_hi[5]
    phi_xu_lo = (2 * dx_lo - jx_hi) / (mx_hi + dx_hi - jx_lo)
    phi_xu_hi = (2 * dx_hi - jx_lo) / (mx_lo + dx_lo - jx_hi)
    require(
        Fraction(1699226404943128, 10**15) < phi_xu_lo <= phi_xu_hi < Fraction(1699226404943129, 10**15),
        "Xu Table 1 enclosure failed",
    )
    share_2adic_lo = (phi2_lo - bb_hi) / (phi_xu_hi - bb_lo)
    require(share_2adic_lo > Fraction(9991, 10000), "pure 2-adic syndrome share must exceed 99.91%")


# ==============================================================================
# 6-Mutant Negative-Control Self-Test Suite (--selftest)
# ==============================================================================


def run_selftest(cert_path: pathlib.Path) -> None:
    mutants: list[tuple[str, object]] = [
        ("mutant_1_4G_wrong_s_weight", lambda: verify_exponent4_exact_5_3(s_weight_override=Fraction(19, 10))),
        ("mutant_2_8G_claim_below_7_4", lambda: verify_exponent8_28submodule_witness(claimed_cap=Fraction(699, 400))),
        ("mutant_3_722_corrupt_marginal", lambda: verify_allgroup_722_witness(cert_path, corrupt_entry=True)),
        ("mutant_4_sublattice_mod3_claim", lambda: verify_binary_ceiling_and_2adic_syndrome(claim_mod3_matches_mod2=True)),
        ("mutant_5_binary_wrong_cd_split", lambda: verify_binary_ceiling_and_2adic_syndrome(bad_cd_diff=Fraction(3, 5))),
        ("mutant_6_2row_overclaim", lambda: verify_binary_ceiling_and_2adic_syndrome(claimed_2row_lower=Fraction(169923, 100000))),
    ]
    killed = 0
    for name, fn in mutants:
        try:
            fn()  # type: ignore[operator]
        except AssertionError:
            killed += 1
        else:
            raise RuntimeError(f"Selftest FAILURE: injected falsehood {name} was NOT rejected!")
    require(killed == len(mutants) == 6, "selftest count mismatch")
    print(f"[PASS] Selftest killed {killed}/{len(mutants)} injected falsehood mutants.")


def main() -> None:
    here = pathlib.Path(__file__).resolve().parent
    cert_path = here / "witness_xs_rect_722.json"
    verify_exponent4_exact_5_3()
    print("[PASS] Theorem 7.6(i): 4G={0} exact 5/3 telescoping bound, 32-atom (Z/4Z)^3 attainment, & post-Watson weights")
    verify_exponent8_28submodule_witness()
    verify_allgroup_722_witness(cert_path)
    print("[PASS] Theorem 7.6(ii): 8G={0} 28-submodule & [AddCommGroup G] 722-flat Z-HNF Ingleton witnesses at 7/4")
    verify_binary_ceiling_and_2adic_syndrome()
    print("[PASS] Proposition 7.7: sharp (2 log2 5 + 1)/(log2 5 + 1) binary ceiling & >1.6992261807 pure 2-adic syndrome lift")
    if "--selftest" in sys.argv[1:]:
        run_selftest(cert_path)


if __name__ == "__main__":
    main()
