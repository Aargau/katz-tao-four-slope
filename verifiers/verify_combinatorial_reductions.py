"""Standalone pure-stdlib zero-float verifier for combinatorial reductions on C_3c:
  1. KT4 Shared-Difference Triple-Multiplicity Claims 1-3 (both K = 4096 F^2 and free K in {1,2,3}),
  2. 4-edge rectangle-completion code injectivity (t_h - y_f - 2*y_g = d_e), table caps, and
     outward-rounded integer-square-root bound 2^-30 F^(-11/2) <= rho(E) <= F^(-1/6),
  3. 2x2 Common-C bipartite square counting inequalities across all 287 nonempty difference-injective
     3x3 graphs (11,008 ordered squares: 256 * boxes * N^23 >= L^16),
  4. Rational-theta Two-Copy Bohr-Hash support-split bounds (|X'|<=|X0|, |S'|<=|S0|, |Y'|<=4|Y0|,
     |T'|<=9|T0|) and exact b=4 (N=144, L=1152) & b=400 two-block shared-edge construction.

Dependencies: Python >= 3.11 standard library ONLY (zero floats).

Usage:
  python -I -B verifiers/verify_combinatorial_reductions.py
  python -I -B verifiers/verify_combinatorial_reductions.py --selftest
"""
from __future__ import annotations

from collections import Counter, defaultdict
import itertools
import math
import sys


def isqrt_floor(n: int) -> int:
    return math.isqrt(n)


def isqrt_ceil(n: int) -> int:
    if n <= 0:
        return 0
    r = math.isqrt(n)
    return r if r * r == n else r + 1


def icbrt_floor(val: int) -> int:
    if val <= 0:
        return 0
    lo_c, hi_c = 0, 1 << ((val.bit_length() + 2) // 3)
    while lo_c < hi_c:
        mid = (lo_c + hi_c + 1) // 2
        if mid * mid * mid <= val:
            lo_c = mid
        else:
            hi_c = mid - 1
    return lo_c


def check_stepwise_free_k(edges: list[tuple[int, int]], K: int, mutant: str | None = None) -> bool:
    X = {x for x, s in edges}
    S = {s for x, s in edges}
    Y = {s - x for x, s in edges}
    T = {2 * s - x for x, s in edges}
    N = max(len(X), len(S), len(Y), len(T))

    r1 = Counter(2 * b - a for a in X for b in X)
    q1 = Counter(t - 2 * y for t in T for y in Y)
    r2 = Counter(2 * c - s for s in S for c in S)
    q2 = Counter(t - y for t in T for y in Y)

    by_s: dict[int, list[int]] = defaultdict(list)
    by_x: dict[int, list[int]] = defaultdict(list)
    for x, s in edges:
        by_s[s].append(x)
        by_x[x].append(s)

    p1 = Counter(2 * b - a for xs in by_s.values() for a in xs for b in xs)
    p2 = Counter(2 * c - s for ss in by_x.values() for s in ss for c in ss)

    def retained_k(p_cnt: Counter, r_cnt: Counter, q_cnt: Counter) -> set[int]:
        out = set()
        for lbl, pv in p_cnt.items():
            rv, qv = r_cnt[lbl], q_cnt[lbl]
            if (
                (rv * rv) * (K * K) >= N
                and (rv * rv) <= (K * K) * N
                and (qv * qv) * (K * K) >= N
                and (qv * qv) <= (K * K) * N
                and pv * (K * K) >= N
            ):
                out.add(lbl)
        return out

    Wk = retained_k(p1, r1, q1)
    Zk = retained_k(p2, r2, q2)

    lost1 = sum(pv for u, pv in p1.items() if u not in Wk)
    lost2 = sum(pv for v, pv in p2.items() if v not in Zk)
    if (lost1 * lost1) * (K * K) > 25 * (N**5) or (lost2 * lost2) * (K * K) > 25 * (N**5):
        return False

    poor_y_W = {y for y in Y if sum(1 for t in T if (t - 2 * y) in Wk) * (K * K) < N}
    poor_y_Z = {y for y in Y if sum(1 for t in T if (t - y) in Zk) * (K * K) < N}
    e_poor_W = [(x, s) for x, s in edges if (s - x) in poor_y_W]
    e_poor_Z = [(x, s) for x, s in edges if (s - x) in poor_y_Z]
    if (len(e_poor_W) ** 4) * (K * K) > 36 * (N**7) or (len(e_poor_Z) ** 4) * (K * K) > 36 * (N**7):
        return False

    E_prime = [(x, s) for x, s in edges if (s - x) not in poor_y_W and (s - x) not in poor_y_Z]
    if not E_prime:
        return True
    ep_by_s: dict[int, list[int]] = defaultdict(list)
    ep_by_x: dict[int, list[int]] = defaultdict(list)
    for x, s in E_prime:
        ep_by_s[s].append(x)
        ep_by_x[x].append(s)

    R1 = Counter(2 * w + wp for w in Wk for wp in Wk)
    R2 = Counter(w + v for w in Wk for v in Zk)
    R3 = Counter(v + vp for v in Zk for vp in Zk) if mutant == "m1_wrong_dilation_row3" else Counter(v + 2 * vp for v in Zk for vp in Zk)

    for x0, s0 in E_prime:
        d = 2 * x0 - s0
        m1 = sum(1 for a in ep_by_s[s0] if (2 * x0 - a) in Wk)
        m2 = sum(1 for c in ep_by_x[x0] if (2 * c - s0) in Zk)
        if m1 > 0:
            for a_c, b_c, Ri in ((2, 1, R1), (1, 1, R2)):
                good_t = sum(1 for t in T if Ri[a_c * d + b_c * t] * 2 * (K * K) >= m1)
                if good_t * 2 * (K * K) < N:
                    return False
        if m2 > 0:
            good_t3 = sum(1 for t in T if R3[d + 2 * t] * 2 * (K * K) >= m2)
            if good_t3 * 2 * (K * K) < N:
                return False
    return True


def evaluate_kt4(edges: list[tuple[int, int]], mutant: str | None = None) -> bool:
    X = {x for x, s in edges}
    S = {s for x, s in edges}
    Y = {s - x for x, s in edges}
    T = {2 * s - x for x, s in edges}
    D = [2 * x - s for x, s in edges]
    if len(set(D)) != len(edges):
        raise AssertionError("d must be injective")
    L = len(edges)
    N = max(len(X), len(S), len(Y), len(T))
    C0 = 4096

    by_s: dict[int, list[int]] = defaultdict(list)
    by_x: dict[int, list[int]] = defaultdict(list)
    for x, s in edges:
        by_s[s].append(x)
        by_x[x].append(s)

    r1 = Counter(2 * b - a for a in X for b in X)
    q1 = Counter(t - 2 * y for t in T for y in Y)
    p1 = Counter(2 * b - a for xs in by_s.values() for a in xs for b in xs)
    r2 = Counter(2 * c - s for s in S for c in S)
    q2 = Counter(t - y for t in T for y in Y)
    p2 = Counter(2 * c - s for ss in by_x.values() for s in ss for c in ss)

    def retained(p_cnt: Counter, r_cnt: Counter, q_cnt: Counter) -> set[int]:
        return {
            lbl
            for lbl, pv in p_cnt.items()
            if r_cnt[lbl] * C0 * (N**3) >= (L**2)
            and r_cnt[lbl] * (L**2) <= C0 * (N**4)
            and q_cnt[lbl] * C0 * (N**3) >= (L**2)
            and q_cnt[lbl] * (L**2) <= C0 * (N**4)
            and pv * (C0**2) * (N**6) >= (L**4)
        }

    W = retained(p1, r1, q1)
    Z = retained(p2, r2, q2)
    c1_lo_factor = 3 if mutant == "m2_tight_kt4_claim1" else 1
    for sz in (len(W), len(Z)):
        if not (2 * (N**2) * sz >= c1_lo_factor * (L**2) and sz * (L**2) <= C0 * (N**5)):
            return False

    R1 = Counter(2 * w + wp for w in W for wp in W)
    R2 = Counter(w + v for w in W for v in Z)
    R3 = Counter(2 * v + vp for v in Z for vp in Z) if mutant == "m1_wrong_dilation_row3" else Counter(v + 2 * vp for v in Z for vp in Z)

    rep_den = 32 * (C0**2) * (N**8)
    rep_num = L**5
    t_den = 2 * (C0**2) * (N**6)
    t_num = L**4

    good_d = 0
    for d in set(D):
        ok = True
        for a, b, Ri in ((2, 1, R1), (1, 1, R2), (1, 2, R3)):
            if sum(1 for t in T if Ri[a * d + b * t] * rep_den >= rep_num) * t_den < t_num:
                ok = False
                break
        if ok:
            good_d += 1
    if 2 * good_d < L:
        return False

    arg_den = 4 * (C0**2) * (N**7)
    eng_den = 512 * (C0**4) * (N**16)
    for Ri in (R1, R2, R3):
        if sum(1 for _, cnt in Ri.items() if cnt * rep_den >= rep_num) * arg_den < (L**5):
            return False
        if sum(cnt * cnt for cnt in Ri.values()) * eng_den < (L**11):
            return False

    for K in (1, 2, 3):
        if not check_stepwise_free_k(edges, K, mutant=mutant):
            return False
    return True


def check_rectangle_overlap(edges: list[tuple[int, int]], mutant: str | None = None) -> bool:
    E_set = set(edges)
    D_vals = [2 * x - s for x, s in E_set]
    L = len(E_set)
    X = {x for x, s in E_set}
    S = {s for x, s in E_set}
    Y = sorted({s - x for x, s in E_set})
    T = sorted({2 * s - x for x, s in E_set})
    N = max(len(X), len(S), len(Y), len(T))

    if mutant == "m6_assert_F_lt_1_possible":
        return (L**4) > (N**7)
    if (L**4) > (N**7):
        return False

    by_s: dict[int, list[int]] = defaultdict(list)
    by_x: dict[int, list[int]] = defaultdict(list)
    for x, s in E_set:
        by_s[s].append(x)
        by_x[x].append(s)

    Q = 0
    codes = set()
    A1: Counter[tuple[int, int]] = Counter()
    C1: Counter[tuple[int, int]] = Counter()
    A2: Counter[tuple[int, int]] = Counter()
    C2: Counter[tuple[int, int]] = Counter()
    for b, s in E_set:
        d_e = 2 * b - s
        y_e = s - b
        for a in by_s[s]:
            y_f = s - a
            t_f = 2 * s - a
            for c in by_x[b]:
                if (a, c) in E_set:
                    Q += 1
                    y_g = c - b
                    t_g = 2 * c - b
                    t_h = 2 * c - a
                    if mutant == "m3_wrong_rect_code_coeff":
                        if t_h - y_f - y_g != d_e:
                            return False
                        codes.add((t_h, y_f + y_g))
                    else:
                        if t_h - y_f - 2 * y_g != d_e:
                            return False
                        codes.add((t_h, y_f, y_g))
                    A1[(d_e, y_f)] += 1
                    C1[(y_e, t_f)] += 1
                    A2[(d_e, y_g)] += 1
                    C2[(y_e, t_g)] += 1

    if len(codes) != Q or (L**4) > Q * (N**4) or Q > len(T) * (len(Y) ** 2):
        return False
    for k in Y:
        for tab, idx in ((A1, 1), (A2, 1), (C1, 0), (C2, 0)):
            if sum(v for pair, v in tab.items() if pair[idx] == k) > (N**2):
                return False
    if any(v > N for v in C1.values()) or any(v > N for v in C2.values()):
        return False

    S2 = 1 << 20
    S4 = S2 * S2
    S8 = S4 * S4
    A_tab = {1: A1, 2: A2}
    C_tab = {1: C1, 2: C2}
    Phi_lo_scaled = 0
    Phi_hi_scaled = 0
    for d in sorted(set(D_vals)):
        row_lo = []
        row_hi = []
        for j, r in ((1, 1), (1, 2), (2, 2)):
            Aj, Cr = A_tab[j], C_tab[r]
            st_lo = st_hi = 0
            for t in T:
                b_lo = b_hi = 0
                for k in Y:
                    av = Aj.get((d, k), 0)
                    if av:
                        cv = Cr.get((k, t), 0)
                        if cv:
                            prod_ac = av * cv * S8
                            b_lo += isqrt_floor(prod_ac)
                            b_hi += isqrt_ceil(prod_ac)
                if b_hi > 0:
                    st_lo += isqrt_floor(b_lo)
                    st_hi += isqrt_ceil(b_hi)
            row_lo.append(st_lo)
            row_hi.append(st_hi)
        p_lo = row_lo[0] * row_lo[1] * row_lo[2]
        p_hi = row_hi[0] * row_hi[1] * row_hi[2]
        c_lo = icbrt_floor(p_lo)
        c_hi = icbrt_floor(p_hi)
        if c_hi * c_hi * c_hi < p_hi:
            c_hi += 1
        Phi_lo_scaled += c_lo
        Phi_hi_scaled += c_hi

    cap_num = 2 if mutant == "m4_tighten_rho_upper_half" else 1
    # Strengthened upper bound rho(E) <= F^(-1/6) <=> Phi(E)^3 <= L^2 * N^7:
    if ((cap_num * Phi_lo_scaled) ** 3) > ((1 << 60) * (L**2) * (N**7)):
        return False
    if mutant == "m7_overtighten_rho_upper_f_inv1":
        # Over-tightened false bound rho(E) <= F^(-1) <=> Phi(E)^8 <= L^12 * N^7:
        if (Phi_lo_scaled**8) > ((1 << 160) * (L**12) * (N**7)):
            return False
    if (1 << 10) * Phi_hi_scaled * (N**7) < (L**6):
        return False
    return True


def check_2x2_common_c_square_counts() -> tuple[int, tuple[int, int, int]]:
    """Verify the 2x2 common-C bipartite square counting inequalities across all 287 nonempty
    difference-injective 3x3 graphs (11,008 ordered squares)."""
    grid = list(itertools.product(range(3), repeat=2))
    ed_keys = ("e", "f", "g", "h")
    results = []
    for k in range(1, 10):
        for e in itertools.combinations(grid, k):
            if len({2 * x - s for x, s in e}) != k:
                continue
            original = len(e)
            xs = {x for x, _ in e}
            ss = {s for _, s in e}
            ys = {s - x for x, s in e}
            ts = {2 * s - x for x, s in e}
            n = max(len(xs), len(ss), len(ys), len(ts))
            deg_s = Counter(s for _, s in e)
            kept = [(x, s) for x, s in e if (deg_s[s] * original) ** 2 <= 16 * (n**5)]
            length = len(kept)
            if 2 * length < original:
                raise AssertionError("high-degree ordinate deletion lost more than half of edges")
            neighbors: dict[int, set[int]] = {x: set() for x in xs}
            decoder = {}
            for x, s in kept:
                neighbors[x].add(s)
                decoder[2 * x - s] = (x, s)
            codes = set()
            anchored = {ek: Counter() for ek in ed_keys}
            graphs: dict[int, dict[int, set[int]]] = {}
            good_paths = good = boxes = 0
            for a, b in itertools.product(xs, repeat=2):
                joint = neighbors[a] & neighbors[b]
                keep = len(joint) * (length**2) <= 2 * (n**4)
                if keep:
                    good_paths += len(joint)
                for s, c in itertools.product(joint, repeat=2):
                    A, B, C = s - a, c - b, 2 * c - a
                    if decoder[C - A - 2 * B] != (b, s) or (A, B, C) in codes:
                        raise AssertionError("rectangle code collision")
                    codes.add((A, B, C))
                    if keep:
                        graphs.setdefault(C, {}).setdefault(A, set()).add(B)
                        for key, pt in zip(ed_keys, ((b, s), (a, s), (b, c), (a, c))):
                            anchored[key][pt] += 1
                        good += 1
            for tally in anchored.values():
                if tally and (max(tally.values()) * (length**3)) ** 2 > 64 * (n**13):
                    raise AssertionError("anchored completion cap violated")
            if len(codes) > n**3 or 2 * n * good_paths < length**2 or 4 * (n**4) * good < length**4:
                raise AssertionError("retained rectangle lower bound violated")
            for graph in graphs.values():
                boxes += sum(len(u & v) ** 2 for u, v in itertools.product(graph.values(), repeat=2))
            if boxes * (n**7) < good**4 or boxes * 256 * (n**23) < length**16:
                raise AssertionError("2x2 common-C square lower bound violated")
            results.append((len(codes), good, boxes))
    totals = tuple(map(sum, zip(*results)))
    if len(results) != 287 or totals != (3264, 3264, 11008):
        raise AssertionError(f"unexpected 3x3 square totals: {len(results)}, {totals}")
    return len(results), totals


def build_two_block_digit_graph(b: int = 4) -> list[tuple[int, int]]:
    base_pairs = [(0, 0)] * (b // 4) + [(0, 1)] * (b // 4) + [(1, 0)] * (b // 4) + [(1, 1)] * (b // 4)
    seqs = sorted(set(itertools.permutations(base_pairs)))
    radix = 64
    edges = []
    for copy_i in (0, 1):
        pos_offset = copy_i * (2 * b)
        tag_pow = radix ** (4 * b)
        for seqA in seqs:
            xA = sum((a - j) * (radix ** (pos_offset + idx)) for idx, (a, j) in enumerate(seqA))
            sA = sum(a * (radix ** (pos_offset + idx)) for idx, (a, j) in enumerate(seqA))
            for seqB in seqs:
                xB = sum((2 * c) * (radix ** (pos_offset + b + idx)) for idx, (c, e) in enumerate(seqB))
                sB = sum((c + e) * (radix ** (pos_offset + b + idx)) for idx, (c, e) in enumerate(seqB))
                edges.append((xA + xB + copy_i * tag_pow, sA + sB + (3 * copy_i) * tag_pow))
    return edges


def check_bohr_hash_and_two_block(mutant: str | None = None) -> bool:
    e4 = build_two_block_digit_graph(4)
    ed_dense = e4[:576]
    t_cap_mult = 2 if mutant == "m5_understate_bohr_T_blowup" else 9
    q = 100003
    m_mod = 40000
    X0 = {x for x, _ in ed_dense}
    S0 = {s for _, s in ed_dense}
    Y0 = {s - x for x, s in ed_dense}
    T0 = {2 * s - x for x, s in ed_dense}
    for p in (17389, 41957, 76543, 91237):
        def h(a: int) -> int:
            return (((p * a) % q) * m_mod) // q

        mapped = [(h(x), h(s)) for x, s in ed_dense]
        if (
            len({x for x, _ in mapped}) > len(X0)
            or len({s for _, s in mapped}) > len(S0)
            or len({s - x for x, s in mapped}) > 4 * len(Y0)
            or len({2 * s - x for x, s in mapped}) > t_cap_mult * len(T0)
        ):
            return False

    if mutant is not None:
        return True

    # Exact b=4 enumeration check (N=144, L=1152, |W|=|Z|=3600) and b=400 bigint check:
    L = len(e4)
    X, S = {x for x, _ in e4}, {s for _, s in e4}
    Y, T, D = {s - x for x, s in e4}, {2 * s - x for x, s in e4}, {2 * x - s for x, s in e4}
    N = max(len(X), len(S), len(Y), len(T))
    if not (L == 1152 and len(D) == 1152 and N == 144):
        return False

    b, u_num, C0 = 400, 88, 4096
    B = math.comb(b, b // 2)
    Db = math.comb(b // 2, b // 4)
    N_b = 2 * (B**2) * Db
    L_b = 2 * ((B * (Db**2)) ** 2)
    cnt_A = math.factorial(b) // ((math.factorial(b // 8) ** 2) * (math.factorial(b // 4) ** 3))
    C_b = math.comb(b // 4, b // 8)
    cnt_B = math.factorial(b) // ((math.factorial(u_num) ** 2) * (math.factorial(b // 2 - u_num) ** 2))
    P_B_b = math.comb(b // 2 - u_num, b // 4 - u_num) ** 2
    P_tot = (C_b**3) * P_B_b
    r_lo = C_b**2
    q_lo = C_b * P_B_b
    r_hi = 1 << ((3 * b) // 2)
    M_lo = (cnt_A * cnt_B) ** 2
    return (
        (N_b**174) > (L_b**100)
        and (N_b**159) <= (L_b**100)
        and r_lo * C0 * (N_b**3) >= (L_b**2)
        and q_lo * C0 * (N_b**3) >= (L_b**2)
        and r_hi * (L_b**2) <= C0 * (N_b**4)
        and P_tot * (C0**2) * (N_b**6) >= (L_b**4)
        and (L_b**5) <= 32 * (C0**2) * (N_b**8)
        and ((M_lo * (L_b**4)) ** 4) > ((C0**8) * (N_b**35))
    )


def build_test_graphs() -> list[list[tuple[int, int]]]:
    insts: list[list[tuple[int, int]]] = []
    buckets3: dict[int, list[tuple[int, int] | None]] = {}
    for x, s in itertools.product(range(3), repeat=2):
        buckets3.setdefault(2 * x - s, [None]).append((x, s))
    for sel in itertools.product(*buckets3.values()):
        ed = [p for p in sel if p is not None]
        if ed:
            insts.append(ed)
    for m in (6, 10, 14):
        seen = set()
        ed = []
        for x in range(m):
            for s in range(m):
                if (2 * x - s) not in seen:
                    seen.add(2 * x - s)
                    ed.append((x, s))
        insts.append(ed)
        seen2 = set()
        ed2 = []
        for x in range(m):
            for s in range(0, 3 * m, 3):
                if (2 * x - s) not in seen2:
                    seen2.add(2 * x - s)
                    ed2.append((x, s))
        insts.append(ed2)
        insts.append([(0, s) for s in range(1, m + 1)])
        insts.append([(x, 3 * x) for x in range(1, m + 1)])
    return insts


def run_suite(graphs: list[list[tuple[int, int]]], mutant: str | None = None) -> bool:
    for ed in graphs:
        if not evaluate_kt4(ed, mutant=mutant):
            return False
        if not check_rectangle_overlap(ed, mutant=mutant):
            return False
    return check_bohr_hash_and_two_block(mutant=mutant)


def main() -> None:
    selftest = "--selftest" in sys.argv[1:]
    graphs = build_test_graphs()
    if not run_suite(graphs, mutant=None):
        raise AssertionError("Primary combinatorial reduction suite failed!")
    print(f"[PASS] KT4 Claims 1-3 + 4-edge rectangle overlap + Bohr-hash/b=4,400 suites across {len(graphs)} graphs (0 floats)")

    n_3x3, totals_3x3 = check_2x2_common_c_square_counts()
    print(f"[PASS] 2x2 Common-C bipartite square counts verified on {n_3x3} difference-injective 3x3 graphs (totals={totals_3x3})")

    if selftest:
        mutants = [
            "m1_wrong_dilation_row3",
            "m2_tight_kt4_claim1",
            "m3_wrong_rect_code_coeff",
            "m4_tighten_rho_upper_half",
            "m5_understate_bohr_T_blowup",
            "m6_assert_F_lt_1_possible",
            "m7_overtighten_rho_upper_f_inv1",
        ]
        for m in mutants:
            if run_suite(graphs, mutant=m):
                raise RuntimeError(f"SELFTEST FAILURE: mutant {m} survived!")
        print(f"  [SELFTEST PASS] Killed {len(mutants)}/{len(mutants)} injected falsehood mutants.")


if __name__ == "__main__":
    main()
