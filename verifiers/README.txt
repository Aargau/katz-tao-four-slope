Ancillary Verification Suite for:
"The Four-Slope Katz-Tao Sum-Difference Exponent: Stationary Constructions,
Combinatorial and Entropic Reductions, and Linear-Representability Obstructions"
Author: Justin Bronder (Corabo Inc., San Jose, CA; bronder@corabo.com)
Repository: https://github.com/Aargau/katz-tao-four-slope

Requirements
------------
- Python >= 3.11 (standard library only; zero third-party pip packages, zero floats).
- Full Lean 4.36.0 formalization of Theorem 4.1 (`KatzTaoFourSlope.lean`, 1,951 lines,
  0 sorry, 0 native_decide) is archived in `lean/` at https://github.com/Aargau/katz-tao-four-slope.

Files in anc/
-------------
- witness_z_73x75.json : Exact integer weights and multiplicities for the 73+75-atom
  integer lower-bound witness (Theorem 2.2) and Bareiss curvature proof (Theorem 3.2).
- witness_finab_1678.json : Exact integer histograms for the finite-abelian torsion
  separation witness C_3c^all >= 1.6780073994137329 (Theorem 2.3(ii)).
- verify_lower_bounds_and_rigidity.py : Outward 2^-180 rational interval enclosures
  and fraction-free Bareiss positive-definiteness verifier for Theorems 2.2, 2.3, 3.1, 3.2
  (4/4 injected falsehood mutants killed under --selftest).
- verify_combinatorial_reductions.py : Pure-integer checker for Theorem 4.1 (KT4 Claims 1-3),
  Theorem 4.2 (rational-theta Bohr-hash splits and b=4, b=400 two-block digit graphs), and
  Theorem 4.3 (4-edge rectangle overlap and 2x2 common-C squares on 287 3x3 graphs)
  (6/6 injected falsehood mutants killed under --selftest).
- verify_polymatroid_obstructions.py : Exact echelon linear-algebra verifier over F_10007
  and GL_2(Z) checker for Theorems 6.1, 6.2, and 6.3
  (4/4 injected falsehood mutants killed under --selftest).

Reproduction Commands (from parent of anc/ or verifiers/)
--------------------------------------------------------
python -I -B anc/verify_lower_bounds_and_rigidity.py --selftest
python -I -B anc/verify_combinatorial_reductions.py --selftest
python -I -B anc/verify_polymatroid_obstructions.py --selftest
