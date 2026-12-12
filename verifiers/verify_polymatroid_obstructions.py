"""Standalone pure-stdlib zero-float verifier for linear-representability and
polymatroid LP obstructions at 7/4 on C_3c:
  1. Characteristic-10007 halving/tripling invertibility, explicit F_10007^12 linear-subspace
     realization of the 106-flat Q-closed singleton lattice of M_4* (0 / 2,516 <=4-subset
     Q-closure failures, 0 submodularity/copy-CI violations), 201 / 203 individual unanchored
     cross-form absorptions in [-2, 2]^4, and an involution-aligned F_10007^12 realization
     absorbing both exceptional cross-forms (Delta_y, w_3) simultaneously across 4,048 <=4-subsets
     (120 decoded flats, 0 closure failures),
  2. All-k 7D Vandermonde block obstruction over F_10007 for independent copies, permutations,
     rational cross-forms, universal information inequalities, and conditional KT (14,406 cases),
  3. Exhaustive GL_2(Z) non-symmetry proof for {X, Y, X+Y, X+2Y} fixing +-(X-Y) (explaining why
     the random-selector involution of 3b fails on 3c),
  4. Explicit non-generic 20D F_10007^20 subspace representation of the 2x2 Common-C rectangle
     square at g = 0 (118 local flats, 0 errors; 203 graph parts, 0 failures; path=10, col1=10,
     col2=12; 251 remote triggers, 0 failures; 14,527 two-cell joins, 0 failures) and exact
     isolation of the 4 [1, 1, 1, 1, 2] broader conditional-KT cuts (K_g, K_f, K_*).

Dependencies: Python >= 3.11 standard library ONLY (zero floats, zero numpy/scipy).

Usage:
  python -I -B verifiers/verify_polymatroid_obstructions.py
  python -I -B verifiers/verify_polymatroid_obstructions.py --selftest
"""
from __future__ import annotations

from fractions import Fraction
from functools import lru_cache
import itertools
from math import gcd
import random
import sys

P = 10007


# ==============================================================================
# 1. F_10007^12 realization of 106-flat Q-closed M_4* + 201/203 cross-form census
# ==============================================================================
def _norm_vec(v: tuple[int, ...]) -> tuple[int, ...]:
    g = 0
    for c in v:
        g = gcd(g, abs(c))
    v = tuple(c // g for c in v)
    for c in v:
        if c != 0:
            return v if c > 0 else tuple(-c for c in v)
    return v


def _red_mod_p(rows: list[list[int]], nc: int) -> tuple[list[list[int]], int]:
    M = [list(r) for r in rows]
    r = 0
    for c in range(nc):
        piv = None
        for i in range(r, len(M)):
            if M[i][c] % P:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = pow(M[r][c] % P, -1, P)
        M[r] = [(x * inv) % P for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] % P:
                q = M[i][c] % P
                M[i] = [(x - q * y) % P for x, y in zip(M[i], M[r])]
        r += 1
    return M, r


def _bas12(rows: list[list[int]]) -> list[list[int]]:
    if not rows:
        return []
    M, r = _red_mod_p(rows, 12)
    return M[:r]


def _inter12(A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
    if not A or not B:
        return []
    if len(A) == 12:
        return B
    if len(B) == 12:
        return A
    k = len(A) + len(B)
    M = [list(a) + [int(j == i) for j in range(k)] for i, a in enumerate(A)]
    M += [list(b) + [int(j == len(A) + i) for j in range(k)] for i, b in enumerate(B)]
    R, r = _red_mod_p(M, 12)
    out = [[sum(c * a[j] for c, a in zip(row[12 : 12 + len(A)], A)) % P for j in range(12)] for row in R[r:]]
    return _bas12(out)


def _rk4_mod_p(rows: list[tuple[int, ...]] | list[list[int]]) -> tuple[int, list[list[int]]]:
    M = [[x % P for x in r] for r in rows]
    r = 0
    for c in range(4):
        piv = None
        for i in range(r, len(M)):
            if M[i][c]:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = pow(M[r][c], -1, P)
        for i in range(r + 1, len(M)):
            if M[i][c]:
                q = (M[i][c] * inv) % P
                M[i] = [(x - q * y) % P for x, y in zip(M[i], M[r])]
        r += 1
    return r, M[:r]


def verify_m4_star_linear_model_and_census(mutant: str | None = None) -> tuple[int, int, int, int]:
    # Confirm P = 10007 is odd prime with invertible 2 and 3
    if not (all(P % j != 0 for j in range(2, 101)) and all((5004 * 2 * i) % P == i for i in range(P))):
        raise AssertionError("char-10007 halving check failed")
    if (3336 * 3) % P != 1:
        raise AssertionError("char-10007 tripling inverse check failed")

    vx = {1: (1, 0, 0, 0), 2: (0, 1, 0, 0), 3: (1, 0, 1, -1), 4: (0, 1, 2, -2)}
    vy = {1: (0, 0, 1, 0), 2: (0, 0, 1, 0), 3: (0, 0, 0, 1), 4: (0, 0, 0, 1)}
    sl = {"x": (1, 0), "y": (0, 1), "s": (1, 1), "t": (1, 2), "d": (1, -1)}
    ground: list[tuple[int, ...]] = []
    name: dict[tuple[int, ...], int] = {}
    vert_forms: dict[int, list[int]] = {v: [] for v in vx}
    lab: dict[tuple[int, str], int] = {}
    for v in vx:
        for k, (a, b) in sl.items():
            f = _norm_vec(tuple(a * p_c + b * q_c for p_c, q_c in zip(vx[v], vy[v])))
            if f not in name:
                name[f] = len(ground)
                ground.append(f)
            lab[(v, k)] = name[f]
            vert_forms[v].append(name[f])

    def fcl(A_set: set[int] | frozenset[int], G_list: list[tuple[int, ...]]) -> frozenset[int]:
        A = set(A_set)
        while True:
            r, Bs = _rk4_mod_p([G_list[i] for i in A]) if A else (0, [])
            if r == 4:
                B = set(range(len(G_list)))
            else:
                B = set(A)
                if r > 0:
                    for i in range(len(G_list)):
                        if i not in B and _rk4_mod_p(Bs + [list(G_list[i])])[0] == r:
                            B.add(i)
            for v in vx:
                if lab[(v, "d")] in B:
                    B |= set(vert_forms[v])
            if B == A:
                return frozenset(A)
            A = B

    gens = {fcl({i}, ground) for i in range(len(ground))}
    F_set = set(gens) | {frozenset()}
    frontier = set(gens)
    while frontier:
        new = {fcl(a | g, ground) for a in frontier for g in gens} - F_set
        F_set |= new
        frontier = new
    L0 = sorted(F_set, key=lambda s: (len(s), sorted(s)))
    if len(L0) != 106:
        raise AssertionError(f"expected 106 Q-closed flats on M_4*, got {len(L0)}")
    # Confirm halving y1 = (t1 - x1)/2 is built into Q-closure:
    if fcl({lab[(1, "x")], lab[(1, "t")]}, ground) != fcl(set(vert_forms[1]), ground):
        raise AssertionError("halving cl(x1, t1) == z1 not built into Q-lattice")

    rng = random.Random(1)
    e12 = lambda i: [int(j == i) for j in range(12)]
    S13 = [e12(i) for i in range(4)]
    T24 = [e12(i) for i in range(4, 8)]
    A_sp = [e12(8), e12(9)]
    B_sp = [e12(10), e12(11)]

    def comb(basis: list[list[int]], k: int = 1) -> list[list[int]]:
        out = []
        for _ in range(k):
            c = [rng.randrange(1, P) for _ in basis]
            out.append([sum(ci * b[j] for ci, b in zip(c, basis)) % P for j in range(12)])
        return out

    Z12 = S13 + T24 + A_sp
    Z34 = S13 + T24 + B_sp
    Y12 = comb(S13) + comb(T24) + comb(Z12, 2)
    Y34 = comb(S13) + comb(T24) + comb(Z34, 2)
    Zs = {1: S13 + Y12, 2: T24 + Y12, 3: S13 + Y34, 4: T24 + Y34}
    U: dict[int, list[list[int]]] = {
        lab[(1, "y")]: Y12,
        lab[(3, "y")]: Y34,
        lab[(1, "s")]: S13,
        lab[(2, "t")]: T24,
    }
    for v in vx:
        for k in "xst":
            if lab[(v, k)] not in U:
                U[lab[(v, k)]] = comb(Zs[v], 4)
        U[lab[(v, "d")]] = Zs[v]

    if mutant == "m1_corrupt_m4_subspace":
        U[lab[(1, "x")]] = S13  # breaks span(X1, S1) = Z1

    UF = {G: _bas12([row for i in G for row in U[i]]) for G in L0}

    # Check all <=4-generator subsets (2,516 subsets) respect Q-closure + d-decoding:
    tot_sub = 0
    for r_sz in range(1, 5):
        for Bs in itertools.combinations(range(len(ground)), r_sz):
            tot_sub += 1
            c_flat = fcl(set(Bs), ground)
            if len(UF[c_flat]) != len(_bas12([row for i in Bs for row in U[i]])):
                raise AssertionError("Q-closure respect failure on M_4* model")

    # Check polymatroid monotonicity/submodularity, singleton=1, vertex=7/4, and copy CI residuals:
    h = {G: Fraction(len(UF[G]), 4) for G in L0}
    for i, a in enumerate(L0):
        for b in L0[i + 1 :]:
            j = fcl(a | b, ground)
            k = a & b
            if a <= b and h[a] > h[b]:
                raise AssertionError("monotonicity failure")
            if not (a <= b) and h[j] + h[k] > h[a] + h[b]:
                raise AssertionError("submodularity failure")
    z = {v: fcl(set(vert_forms[v]), ground) for v in vx}
    P12 = fcl(z[1] | z[2], ground)
    P34 = fcl(z[3] | z[4], ground)
    top = fcl(P12 | P34, ground)
    if any(h[fcl({lab[(v, k)]}, ground)] != 1 for v in vx for k in "xyst"):
        raise AssertionError("singleton entropy != 1")
    if any(h[z[v]] != Fraction(7, 4) for v in vx):
        raise AssertionError("vertex entropy != 7/4")
    if h[P12] + h[fcl({lab[(1, "y")]}, ground)] != h[z[1]] + h[z[2]]:
        raise AssertionError("copy-1 CI failure")
    if h[top] + h[fcl({lab[(1, "s")], lab[(2, "t")]}, ground)] != h[P12] + h[P34]:
        raise AssertionError("copy-2 CI failure")

    # Cross-form absorption census in [-2, 2]^4:
    nonempty_flats = [G for G in L0 if G]
    FR = {G: _rk4_mod_p([ground[i] for i in G]) for G in nonempty_flats}
    forms = sorted(
        {_norm_vec(v) for v in itertools.product(range(-2, 3), repeat=4) if any(v)} - set(name),
        key=lambda f: (max(abs(c) for c in f), f),
    )
    anchored_cnt = 0
    absorbed_cnt = 0
    unanchored_cnt = 0
    for f in forms:
        cont = [G for G in nonempty_flats if _rk4_mod_p(FR[G][1] + [list(f)])[0] == FR[G][0]]
        core = frozenset.intersection(*cont)
        anch = bool(core) and _rk4_mod_p([ground[i] for i in core] + [f])[0] == _rk4_mod_p([ground[i] for i in core])[0]
        if anch:
            anchored_cnt += 1
            continue
        unanchored_cnt += 1
        mins = [G for G in cont if not any(H < G for H in cont)]
        I_f = UF[mins[0]]
        for G in mins[1:]:
            I_f = _inter12(I_f, UF[G])
        Gl = list(ground) + [f]
        ok = True
        cs = set(cont)
        if len(I_f) < 12:
            for G in nonempty_flats:
                if G in cs:
                    continue
                c_ext = fcl(set(G) | {16}, Gl)
                old = frozenset(c_ext - {16})
                S_sp = _bas12(I_f + UF[G])
                if len(S_sp) == 12:
                    continue
                Uo = UF[old] if old in UF else _bas12([row for i in old for row in U[i]])
                if len(_bas12(S_sp + Uo)) != len(S_sp):
                    ok = False
                    break
        if ok:
            absorbed_cnt += 1
    if (len(forms), anchored_cnt, unanchored_cnt, absorbed_cnt) != (257, 54, 203, 201):
        raise AssertionError(f"unexpected census counts: {(len(forms), anchored_cnt, unanchored_cnt, absorbed_cnt)}")
    return len(L0), tot_sub, absorbed_cnt, unanchored_cnt


# ==============================================================================
# 2. All-k 7D Vandermonde block obstruction & GL_2(Z) non-symmetry vs. 3b
# ==============================================================================
def verify_7d_vandermonde_and_gl2(mutant: str | None = None) -> int:
    curve = [tuple(pow(i, j, P) for j in range(7)) for i in range(16)]
    spaces = [curve[i : i + 4] for i in range(0, 16, 4)]
    for a, b in itertools.combinations(spaces, 2):
        _, rk = _red_mod_p([list(r) for r in a + b], 7)
        if rk != 7:
            raise AssertionError("7D Vandermonde pair failed to span F_p^7")

    def direction(a: int, b: int):
        if a == b == 0:
            return "zero"
        for idx, (u, v) in enumerate(((1, 0), (0, 1), (1, 1), (1, 2))):
            if a * v == b * u:
                return idx
        return "full"

    def residual(v: tuple[int, int], given) -> int:
        kind = direction(*v)
        if kind == "zero" or given == "full" or kind == given:
            return 0
        if given == "zero":
            return 7 if kind == "full" else 4
        return 3

    kt_t_weight = 0 if mutant == "m2_drop_t_weight_in_cond_kt" else 1
    total = 0
    for x, y, u, v in itertools.product(range(-3, 4), repeat=4):
        for w in ("zero", "full", 0, 1, 2, 3):
            left = 4 * residual((x - u, y - v), w)
            right = 2 * sum(residual(z, w) for z in ((x, y), (u, v), (x + u, y + v))) + kt_t_weight * residual((x + 2 * u, y + 2 * v), w)
            if left > right:
                raise AssertionError("conditional KT failed on 7D block")
            total += 1
    if total != 14406:
        raise AssertionError(f"expected 14406 conditional-KT cases, got {total}")

    # Exhaustive GL_2(Z) check on [-4, 4]^4: prove NO GL_2(Z) matrix permutes the projective lines
    # of {(1,0), (0,1), (1,1), (1,2)} up to sign while fixing (1,-1) up to sign, except +-I!
    good_dirs = { _norm_vec(v) for v in ((1, 0), (0, 1), (1, 1), (1, 2)) }
    diff_dir = _norm_vec((1, -1))
    nontrivial_syms = []
    for a, b, c, d in itertools.product(range(-4, 5), repeat=4):
        if abs(a * d - b * c) != 1:
            continue
        if _norm_vec((a - b, c - d)) != diff_dir:
            continue
        mapped = {_norm_vec((a * u + b * v, c * u + d * v)) for u, v in ((1, 0), (0, 1), (1, 1), (1, 2))}
        if mapped == good_dirs and (a, b, c, d) not in ((1, 0, 0, 1), (-1, 0, 0, -1)):
            nontrivial_syms.append((a, b, c, d))
    if mutant == "m3_claim_3c_has_selector_involution":
        if not nontrivial_syms:
            raise AssertionError("mutated claim expected nontrivial GL_2(Z) selector involution on 3c")
    if nontrivial_syms:
        raise AssertionError(f"unexpected nontrivial GL_2(Z) symmetry on 3c: {nontrivial_syms}")
    return total


# ==============================================================================
# 3. 20D F_10007^20 subspace representation of the 2x2 Common-C rectangle square
# ==============================================================================
def _unit(n: int, i: int) -> tuple[int, ...]:
    return tuple(int(j == i) for j in range(n))


def _ax(a: tuple[int, ...], b: tuple[int, ...], t: int = -1) -> tuple[int, ...]:
    return tuple((u + t * v) % P for u, v in zip(a, b))


def _mult(a: tuple[int, ...], t: int) -> tuple[int, ...]:
    return tuple((x * t) % P for x in a)


def _reduce_vec(B, v: tuple[int, ...]) -> tuple[int, ...]:
    for i, u in B:
        if v[i]:
            v = _ax(v, u, -v[i])
    return v


def _extend(B, rows):
    for row in rows:
        v = _reduce_vec(B, row)
        if not any(v):
            continue
        i = next(j for j, x in enumerate(v) if x)
        v = _mult(v, pow(v[i], -1, P))
        B = tuple(sorted([(k, _ax(u, v, -u[i]) if u[i] else u) for k, u in B] + [(i, v)]))
    return B


def _bas(rows):
    return _extend((), rows)


def _vecs(B):
    return tuple(v for _, v in B)


def _rank(*X) -> int:
    return len(_bas(sum(X, ())))


def _span(S: dict, K):
    return _bas(v for k in K for v in S[k])


def _covers(B, X) -> bool:
    return all(not any(_reduce_vec(B, x)) for x in X)


def verify_20d_common_c_square_representation(mutant: str | None = None) -> tuple[int, int, int, int]:
    raw = [_unit(12, j) for j in range(12)]
    axes = [_unit(4, j) for j in range(4)]
    form = {k: v for k, v in zip("basc", axes)}
    model = {
        k: tuple([raw[2 * i], raw[2 * i + 1]] + [raw[8 + t] for t in ((0, 2), (1, 3), (0, 1), (2, 3))[i]])
        for i, k in enumerate("basc")
    }
    for n_i, f in enumerate("efgh"):
        i, j = n_i % 2, n_i // 2
        x = "ba"[i]
        s = "sc"[j]
        form["d" + f] = _ax(_mult(form[x], 2), form[s])
        model["d" + f] = _vecs(_span(model, (x, s)))
        for m_i, q in enumerate("yt"):
            form[q + f] = _ax(_mult(form[s], 1 + m_i), form[x])
            model[q + f] = tuple(
                _ax(raw[u], raw[8 + r], (-1) ** v)
                for u, r, v in [
                    (2 * i, 3 * j, m_i),
                    (2 * i + 1, 1 + j, m_i),
                    (4 + 2 * j, 3 * i, m_i + i),
                    (5 + 2 * j, 2 - i, m_i + i),
                ]
            )
    for name, u, v, w, t in [("u", "a", "b", "tf", "ye"), ("v", "s", "c", "tg", "ye")]:
        form[name] = _ax(_mult(form[v], 2), form[u])
        X = _span(model, [u, v])
        W = _span(model, [w, t])
        M = _bas(r + r for r in _vecs(X))
        M = _extend(M, [r + (0,) * 12 for r in _vecs(W)])
        model[name] = tuple(r[12:] for idx, r in M if idx >= 12)
    F = {k: (v,) for k, v in form.items()}
    T = model
    edges = [("ba"[n_i % 2], "y" + f, "sc"[n_i // 2], "t" + f, "d" + f) for n_i, f in enumerate("efgh")]
    inputs = ["yf", "yg", "th", "u", "v", "de"]

    def allspans(S: dict, keys):
        D = {(): ()}
        for k in keys:
            for B, sel in list(D.items()):
                D.setdefault(_extend(B, S[k]), sel + (k,))
        return D

    def close(B, S: dict):
        while True:
            old = B
            for x, _, s, _, d in edges:
                if _covers(B, S[d]):
                    B = _extend(B, S[x] + S[s])
            if B == old:
                return B

    L = allspans(F, list(F))
    flats = {}
    localmap = {B: _span(T, sel) for B, sel in L.items()}
    for B, sel in L.items():
        C = close(B, F)
        M = _span(T, sel)
        if any(_covers(C, F[k]) and not _covers(M, T[k]) for k in F):
            raise AssertionError("12D cell local closure failure")
        flats.setdefault(C, sel)
        for k in F:
            N = _extend(M, T[k])
            if not _covers(N, _vecs(localmap[_extend(B, F[k])])):
                raise AssertionError("12D cell local join failure")
        for e in edges:
            r = [len(_extend(M, T[k])) - len(M) for k in e]
            if 2 * sum(r[:3]) + r[3] < 4 * r[4]:
                raise AssertionError("12D cell local conditional-KT failure")

    def basis_change(rows):
        n = len(rows)
        X = _bas(x + _unit(n, i) for i, x in enumerate(rows))
        if [i for i, _ in X] != list(range(n)):
            raise AssertionError("singular basis_change")
        return [v[n:] for _, v in X]

    def lin(v, mat):
        a = (0,) * len(mat[0])
        for k, x in enumerate(v):
            if x:
                a = _ax(a, mat[k], x)
        return a

    def emb(v, j_idx: int):
        l = len(v) // 3
        a, b, c = v[:l], v[l : 2 * l], v[2 * l :]
        z = (0,) * l
        return (a if j_idx // 2 else z) + (b if j_idx % 2 else z) + (z if j_idx // 2 else a) + (z if j_idx % 2 else b) + c

    R = basis_change(T["yf"] + T["yg"] + T["th"])
    G = [{k: tuple(emb(lin(v, R), i) for v in vs) for k, vs in T.items()} for i in range(4)]
    SG = {}
    MG = {}
    for i in range(4):
        for k, u in zip(inputs, ((1, 0, 0), (0, 1, 0), (0, 0, 1), (0, -2, 1), (-1, 0, 1), (-1, -2, 1))):
            v = tuple(x % P for x in emb(u, i))
            if v in MG and _bas(G[i][k]) != _bas(MG[v]):
                raise AssertionError("shared input/label subspace mismatch across cells")
            SG[v] = (v,)
            MG[v] = G[i][k]
    for t in (0, 1):
        v = _ax(_unit(5, t), _unit(5, t + 2))
        SG[v] = (v,)
        MG[v] = tuple(_ax(_unit(20, 4 * t + r), _unit(20, 4 * t + 8 + r)) for r in range(4))
    parts = allspans(SG, SG)
    Pmod = {Pk: _span(MG, words) for Pk, words in parts.items()}
    if sum(_extend(Pmod[Pk], MG[k]) != Pmod[_extend(Pk, [k])] for Pk in parts for k in MG) != 0:
        raise AssertionError("20D graph join failure")

    path_rk = _rank(T["b"], T["a"], T["s"])
    col1_rk = _rank(*[G[0][k] for k in ["ye", "tf", "yg", "th"]])
    col2_rk = _rank(*[G[i][k] for i in (0, 2) for k in ["ye", "tf", "yg", "th"]])
    if mutant == "m4_tighten_col2_cap_to_11":
        if col2_rk > 11:
            raise AssertionError("mutated col2 cap 11 violated")
    if (path_rk, col1_rk, col2_rk) != (10, 10, 12):
        raise AssertionError(f"unexpected (path, col1, col2) ranks: {(path_rk, col1_rk, col2_rk)}")

    # Check broader conditional-KT family (confirming exact 4 [1,1,1,1,2] cuts):
    choices = (None, "b", "s", "ye", "te")
    Ys = set(Pmod.values())
    for j in (1, 2, 3):
        Ys.update([_extend(B, G[j][k]) for B in list(Ys) for k in choices[1:] if len(B) < 20])
        Ys.update(_span(G[j], sel) for sel in flats.values())
    cuts = {tuple((i, v) for i, v in Y if i >= 8) for Y in Ys}
    cuts.update([_extend(Y, G[0][k]) for Y in list(cuts) for k in choices[1:]])
    cuts.update(_span(G[0], sel) for sel in flats.values())
    fails = []
    for Y in cuts:
        X = {k: len(_extend(Y, G[0][k])) - len(Y) for k in G[0] if k not in ("u", "v")}
        for e in edges:
            r = [X[k] for k in e]
            if 2 * sum(r[:3]) + r[3] < 4 * r[4]:
                fails.append((e, r))
    if len(fails) != 4 or any(r != [1, 1, 1, 1, 2] for _, r in fails):
        raise AssertionError(f"expected 4 [1,1,1,1,2] broader conditional-KT cuts, got {len(fails)}")

    # Remote and two-cell join checks:
    change = basis_change(tuple(F[k][0] for k in ["c"] + inputs[:3]))
    sig = {k: lin(t[0], change) for k, t in F.items()}
    res = {}
    anchor = {}
    known = {}
    for W, sel in flats.items():
        names = tuple(k for k in F if _covers(W, F[k]))
        m = _bas(sig[k] for k in names)
        res[W] = tuple(v[1:] for i, v in m if i)
        anchor[W] = next((k for k in names if sig[k][0]), None)
        known[W] = tuple(k for k in inputs if k in names)
    hid = [W for W in flats if len(res[W]) > len(_span(F, known[W]))]
    ev = {}
    rows = {}
    zz = ["yf", "yg", "th"]
    for j in range(4):
        rows[j] = {k: emb(sig[k][1:], j) for k in inputs}
        for z in list(set(anchor.values())) + ["b", "s", "ye", "te"]:
            if z is None:
                ev[j, z] = ()
                continue
            ev[j, z] = tuple(
                (emb(_ax(sig["d" + f], sig[z], -sig["d" + f][0] * pow(sig[z][0], -1, P))[1:], j), rows[j][k])
                for f, k in zip("fgh", zz)
            )

    @lru_cache(None)
    def new_triggers(B, j_idx: int, z):
        if z is None and not any(_reduce_vec(B, rows[j_idx]["de"])):
            z = "b"
        return tuple(g for v, g in ev[j_idx, z] if any(_reduce_vec(B, g)) and not any(_reduce_vec(B, v)))

    def graph_words(B):
        return tuple(k for k in MG if not any(_reduce_vec(B, k)))

    triggers = 0
    for W in hid:
        for Pk in parts:
            if tuple(k for k in inputs if not any(_reduce_vec(Pk, rows[0][k]))) != known[W]:
                continue
            B = _extend(Pk, [emb(v, 0) for v in res[W]])
            if len(graph_words(B)) != len(graph_words(Pk)):
                raise AssertionError("graph closure inconsistency")
            for j in (1, 2, 3):
                for z in (None, "b", "s", "ye", "te"):
                    for t_w in new_triggers(B, j, z):
                        triggers += 1
                        M = _extend(Pmod[Pk], _vecs(_span(G[0], flats[W])))
                        if z:
                            M = _extend(M, G[j][z])
                        if not _covers(M, MG[t_w]):
                            raise AssertionError("remote cross-cell decoding failure")

    two_local_seen = 0
    cache_pairs = {}
    for j in (1, 2, 3):
        local = {V: _vecs(_span(G[j], flats[V])) for V in flats}
        for W in hid:
            M0 = _span(G[0], flats[W])
            for V in flats:
                B = _bas([emb(v, 0) for v in res[W]] + [emb(v, j) for v in res[V]])
                while True:
                    add = new_triggers(B, 0, anchor[W]) + new_triggers(B, j, anchor[V])
                    for t_c in (1, 2, 3):
                        if t_c != j:
                            add += new_triggers(B, t_c, None)
                    if not add:
                        break
                    B = _extend(B, add)
                if B not in cache_pairs:
                    cache_pairs[B] = graph_words(B)
                gg = cache_pairs[B]
                if not gg:
                    continue
                two_local_seen += 1
                M = _extend(M0, local[V])
                for k_w in gg:
                    if not _covers(M, MG[k_w]):
                        raise AssertionError("two-local decoding failure")
    if (len(flats), len(parts), triggers, two_local_seen) != (118, 203, 251, 14527):
        raise AssertionError(f"unexpected 20D square diagnostic counts: {(len(flats), len(parts), triggers, two_local_seen)}")
    return len(flats), len(parts), triggers, two_local_seen


def verify_m4_star_aligned_simultaneous_exceptions(mutant: str | None = None) -> tuple[int, int, int, int]:
    """Verify involution-aligned F_10007^12 realization of M_4* absorbing BOTH exceptional forms
    Delta_y = y_1 - y_3 (rank 2) and w_3 = x_1 - s_2 (rank 6) simultaneously across all 4,048
    subsets of size <= 4 (120 decoded flats, 0 closure failures)."""
    vx = {1: (1, 0, 0, 0), 2: (0, 1, 0, 0), 3: (1, 0, 1, -1), 4: (0, 1, 2, -2)}
    vy = {1: (0, 0, 1, 0), 2: (0, 0, 1, 0), 3: (0, 0, 0, 1), 4: (0, 0, 0, 1)}
    sl = {"x": (1, 0), "y": (0, 1), "s": (1, 1), "t": (1, 2), "d": (1, -1)}
    ground: list[tuple[int, ...]] = []
    name: dict[tuple[int, ...], int] = {}
    vert_forms: dict[int, list[int]] = {v: [] for v in vx}
    lab: dict[tuple[int, str], int] = {}
    for v in vx:
        for k, (a, b) in sl.items():
            f = _norm_vec(tuple(a * pc + b * qc for pc, qc in zip(vx[v], vy[v])))
            if f not in name:
                name[f] = len(ground)
                ground.append(f)
            lab[(v, k)] = name[f]
            vert_forms[v].append(name[f])

    f_dy = _norm_vec(tuple(a - b for a, b in zip(vy[1], vy[3])))
    f_w3 = _norm_vec(tuple(a - (b + c) for a, b, c in zip(vx[1], vx[2], vy[2])))
    ext_ground = list(ground) + [f_dy, f_w3]

    def fcl_list(A_set: set[int] | frozenset[int], G_list: list[tuple[int, ...]]) -> frozenset[int]:
        A = set(A_set)
        while True:
            r, Bs = _rk4_mod_p([G_list[i] for i in A]) if A else (0, [])
            if r == 4:
                B = set(range(len(G_list)))
            else:
                B = set(A)
                if r > 0:
                    for i in range(len(G_list)):
                        if i not in B and _rk4_mod_p(Bs + [list(G_list[i])])[0] == r:
                            B.add(i)
            for v in vx:
                if lab[(v, "d")] in B:
                    B |= set(vert_forms[v])
            if B == A:
                return frozenset(A)
            A = B

    rng = random.Random(7)
    e12 = lambda i: [int(j == i) for j in range(12)]
    S13 = [e12(i) for i in range(4)]
    T24 = [e12(i) for i in range(4, 8)]
    A_sp = [e12(8), e12(9)]

    def swap_ab(vec: list[int]) -> list[int]:
        if mutant == "m5_break_aligned_ab_involution":
            return list(vec)
        return vec[:8] + vec[10:12] + vec[8:10]

    def comb(basis: list[list[int]], k: int = 1) -> list[list[int]]:
        out = []
        for _ in range(k):
            c = [rng.randrange(1, P) for _ in basis]
            out.append([sum(ci * b[j] for ci, b in zip(c, basis)) % P for j in range(12)])
        return out

    Z12 = S13 + T24 + A_sp
    Y12 = comb(S13) + comb(T24) + comb(Z12, 2)
    Y34 = [swap_ab(v) for v in Y12]
    Z1 = S13 + Y12
    Z2 = T24 + Y12
    U: dict[int, list[list[int]]] = {
        lab[(1, "y")]: Y12,
        lab[(3, "y")]: Y34,
        lab[(1, "s")]: S13,
        lab[(2, "t")]: T24,
        lab[(1, "x")]: comb(Z1, 4),
        lab[(1, "t")]: comb(Z1, 4),
        lab[(2, "x")]: comb(Z2, 4),
        lab[(2, "s")]: comb(Z2, 4),
    }
    U[lab[(3, "x")]] = [swap_ab(v) for v in U[lab[(1, "x")]]]
    U[lab[(3, "t")]] = [swap_ab(v) for v in U[lab[(1, "t")]]]
    U[lab[(4, "x")]] = [swap_ab(v) for v in U[lab[(2, "x")]]]
    U[lab[(4, "s")]] = [swap_ab(v) for v in U[lab[(2, "s")]]]
    for v, Zv in [(1, Z1), (2, Z2), (3, [swap_ab(r) for r in Z1]), (4, [swap_ab(r) for r in Z2])]:
        U[lab[(v, "d")]] = Zv

    gens16 = {fcl_list({i}, ground) for i in range(16)}
    F16 = set(gens16) | {frozenset()}
    fr = set(gens16)
    while fr:
        nw = {fcl_list(a | g, ground) for a in fr for g in gens16} - F16
        F16 |= nw
        fr = nw
    UF16 = {G: _bas12([row for i in G for row in U[i]]) for G in F16}
    for idx_new, f_vec in [(16, f_dy), (17, f_w3)]:
        cont = [
            G
            for G in F16
            if G and _rk4_mod_p([ground[i] for i in G] + [list(f_vec)])[0] == _rk4_mod_p([ground[i] for i in G])[0]
        ]
        mins = [G for G in cont if not any(H < G for H in cont)]
        If = UF16[mins[0]]
        for G in mins[1:]:
            If = _inter12(If, UF16[G])
        U[idx_new] = If

    if (len(U[16]), len(U[17])) != (2, 6):
        raise AssertionError(f"unexpected (Delta_y, w_3) ranks: {(len(U[16]), len(U[17]))}")

    flats18 = set()
    tot18 = 0
    for r_sz in range(0, 5):
        for Bs in itertools.combinations(range(18), r_sz):
            tot18 += 1
            cf = fcl_list(set(Bs), ext_ground)
            flats18.add(cf)
            rk_bs = len(_bas12([row for i in Bs for row in U[i]]))
            rk_cf = len(_bas12([row for i in cf for row in U[i]]))
            if rk_bs != rk_cf:
                raise AssertionError("aligned 18-label Q-closure mismatch")
    if (tot18, len(flats18)) != (4048, 120):
        raise AssertionError(f"unexpected aligned 18-label counts: {(tot18, len(flats18))}")
    return tot18, len(flats18), len(U[16]), len(U[17])


def run_selftest() -> None:
    mutants = [
        ("m1_corrupt_m4_subspace", lambda: verify_m4_star_linear_model_and_census(mutant="m1_corrupt_m4_subspace")),
        ("m2_drop_t_weight_in_cond_kt", lambda: verify_7d_vandermonde_and_gl2(mutant="m2_drop_t_weight_in_cond_kt")),
        ("m3_claim_3c_has_selector_involution", lambda: verify_7d_vandermonde_and_gl2(mutant="m3_claim_3c_has_selector_involution")),
        ("m4_tighten_col2_cap_to_11", lambda: verify_20d_common_c_square_representation(mutant="m4_tighten_col2_cap_to_11")),
        ("m5_break_aligned_ab_involution", lambda: verify_m4_star_aligned_simultaneous_exceptions(mutant="m5_break_aligned_ab_involution")),
    ]
    for name, fn in mutants:
        killed = False
        try:
            fn()
        except AssertionError:
            killed = True
        if not killed:
            raise RuntimeError(f"SELFTEST FAILURE: mutant {name} survived!")
    print(f"  [SELFTEST PASS] Killed {len(mutants)}/{len(mutants)} injected falsehood mutants.")


def main() -> None:
    selftest = "--selftest" in sys.argv[1:]
    n_flats, n_sub, n_abs, n_unanch = verify_m4_star_linear_model_and_census()
    print(f"[PASS] F_10007^12 M_4* generic representation ({n_flats} Q-flats, 0/{n_sub} closure errs; {n_abs}/{n_unanch} unanchored cross-forms absorbed)")

    tot18, fl18, rk_dy, rk_w3 = verify_m4_star_aligned_simultaneous_exceptions()
    print(f"[PASS] F_10007^12 M_4* involution-aligned simultaneous (Delta_y, w_3) realization ({fl18} flats, 0/{tot18} closure errs; ranks=({rk_dy},{rk_w3}))")

    n_kt = verify_7d_vandermonde_and_gl2()
    print(f"[PASS] All-k 7D Vandermonde block obstruction ({n_kt}/{n_kt} conditional-KT cases) & GL_2(Z) non-symmetry vs. 3b")

    fl, gp, tr, tl = verify_20d_common_c_square_representation()
    print(f"[PASS] 20D F_10007^20 2x2 Common-C square representation ({fl} local flats, {gp} graph parts, {tr} remote triggers, {tl} two-cell joins: 0 errors; 4 [1,1,1,1,2] broader cuts isolated)")

    if selftest:
        run_selftest()


if __name__ == "__main__":
    main()
