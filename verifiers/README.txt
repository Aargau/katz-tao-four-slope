Ancillary Verification Suite for:
"The Four-Slope Katz-Tao Sum-Difference Exponent: Finite-Support Non-Attainment,
Combinatorial-Entropic Reductions, and Linear-Rank Obstructions"
Author: Justin Bronder (Corabo Inc., San Jose, CA; bronder@corabo.com)
Repository: https://github.com/Aargau/katz-tao-four-slope

Requirements
------------
- Python >= 3.11 (standard library only; zero third-party pip packages, zero floats).
- Full Lean 4.36.0 formalization of Theorem 4.1 (`KatzTaoFourSlope.lean`, 1,951 lines,
  0 sorry, 0 native_decide) is archived in `lean/` at https://github.com/Aargau/katz-tao-four-slope.

Files in anc/
-------------
- witness_z_73x75.json (sha256: 8099f6cc5766ec10...) : Exact integer weights and
  multiplicities for the 73+75-atom integer lower-bound witness (Theorem 2.2) and
  Bareiss curvature proof (Theorem 3.2).
- witness_finab_1678.json (sha256: bd451f8b76a2b4f8...) : Exact integer histograms
  for the finite-abelian lower-bound witness C_3c^all >= 1.6780073994137329 (Theorem 2.3(ii)).
- verify_lower_bounds_and_rigidity.py : Outward 2^-180 rational interval enclosures
  (including the 1.6922150216249658 13-atom KT-weighted Z^2 witness) and fraction-free
  Bareiss positive-definiteness verifier for Theorems 2.2, 2.3, 3.1, 3.2
  (4/4 injected falsehood mutants killed under --selftest).
- verify_combinatorial_reductions.py : Pure-integer checker for Theorem 4.1 (KT4 Claims 1-3),
  Theorem 4.2 & Proposition 4.3 (rational-theta Bohr-hash splits and b=4, b=400 two-block
  base-64 digit graphs), and Theorem 4.4 (4-edge rectangle overlap 2^-30 F^(-11/2) <= rho(E) <= F^(-1/6)
  and 2x2 common-C squares on 287 3x3 graphs)
  (7/7 injected falsehood mutants killed under --selftest).
- verify_polymatroid_obstructions.py : Exact echelon linear-algebra verifier over F_10007
  (106-flat M_4* model, 201/203 individual census, involution-aligned 120-flat / 4,048-subset
  simultaneous (Delta_y, w_3) realization, 7D Vandermonde blocks, and 20D frozen 2x2 square)
  and GL_2(Z) checker for Theorems 6.1, 6.2, and 6.3
  (5/5 injected falsehood mutants killed under --selftest).
- verify_structural_separations.py : Pure-stdlib zero-float verifier for Section 7:
  stepped and compressed integer parabolas resolving Open Problem (1) (R_G^Z > 1.5337875 > 3/2,
  exact Fermat-257 n=4 C_4-free certificate Q > 0.08 bits, and F_13 variable-fiber Z/W drop
  vs. universal entropic G-monotonicity; Theorem 7.1), one-corner parity bridges, 4-block
  transfer identities, and [2m+3]x[2] splices (Theorem 7.2), single-fiber decoded-triple
  sifting realizations E_sift subset Z^2 (Proposition 7.3), 4-slope shared-linear-hash
  variance cap <= 1/4 plus 107-flat 4-cycle primal at 7/4 (Proposition 7.4), and 4-face
  parity-uniqueness witnesses, 15-vertex cube/proper-shadow inclusions, single/pairwise
  optimal dual-weight floors (> 0.030631, >= 1/7), and exact finite star balancing on U_Z
  (Theorem 7.5)
  (8/8 injected falsehood mutants killed under --selftest).
- replay_pinho_2026c.py : Independent clean-room zero-float second-party replay of Pinho
  [Pin2026c] 71+71-atom certificate (5/5 injected falsehood mutants killed under --selftest).

Reproduction Commands (from parent of anc/ or verifiers/)
---------------------------------------------------------
python -I -B anc/verify_lower_bounds_and_rigidity.py
python -I -B anc/verify_combinatorial_reductions.py
python -I -B anc/verify_polymatroid_obstructions.py
python -I -B anc/verify_structural_separations.py

# Optional 24-mutant self-tests (4/4 + 7/7 + 5/5 + 8/8):
python -I -B anc/verify_lower_bounds_and_rigidity.py --selftest
python -I -B anc/verify_combinatorial_reductions.py --selftest
python -I -B anc/verify_polymatroid_obstructions.py --selftest
python -I -B anc/verify_structural_separations.py --selftest
