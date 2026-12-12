# The Four-Slope Katz–Tao Sum–Difference Exponent: Stationary Constructions, Combinatorial and Entropic Reductions, and Linear-Representability Obstructions

**Author:** Justin Bronder (Corabo Inc., San Jose, CA · `bronder@corabo.com` · ORCID [`0009-0006-0452-8314`](https://orcid.org/0009-0006-0452-8314))  
**Manuscript:** [`paper/katz_tao_four_slope.pdf`](paper/katz_tao_four_slope.pdf) ([`paper/katz_tao_four_slope.tex`](paper/katz_tao_four_slope.tex))

Companion Lean 4.36.0 formalization, exact rational witness certificates, and zero-float pure-stdlib Python verifiers for the four-slope Katz–Tao sum–difference constant $C_{3c} = \mathrm{SD}(\{0,1,2,\infty\}; -1)$ (`teorth/optimizationproblems` Problem `3c`).

## Main Verified Results

1. **Stationary Constructions, Torsion Separation, Non-Attainment, and Product Curvature (`Sections 2–3`):**
   - **Lemma 2.1 (Difference-injective sufficiency):** Both $C_{3c}$ and $C_{3c}^{\mathrm{all}}$ coincide with the corresponding suprema restricted to difference-injective finitely supported laws ($Q_{\mathrm{dec}}(Z) = 0$).
   - **Theorem 2.2 (`73+75`-atom $\mathbb{Z}$ lower bound):** Outward $2^{-180}$ rational intervals certify
     $$1.67489421130711623021689080542677732350600341673185 \;\le\; \frac{D(\widetilde{Z})}{M(\widetilde{Z})} \;\le\; 1.67489421130711623021689080542677732350600341673195,$$
     strictly improving Jaswal/Toledo (`1.674894211307116228764343...`, by `+1.4525e-18`) and Pinho (`1.674894211307116230216890805426777323505996016...`, by `+7.4002e-42`).
   - **Theorem 2.3 (Finite-abelian separation & weight floors):** $C_{3c}^{\mathrm{all}} \ge 1.6780073994137329$ on $(\mathbb{Z}/35\mathbb{Z} \oplus \mathbb{Z}/2\mathbb{Z})^{29909} \oplus (\mathbb{Z}/31\mathbb{Z})^{13489}$; every all-group weighted inequality obeys $w_y + w_s \ge 1$ (whereas stationary $\mathbb{Z}$ weights have $w_y^* + w_s^* \approx 0.98536395 < 1$), and normalized Katz–Tao weights $\lambda_{\mathrm{KT}} = (2/7,2/7,2/7,1/7)$ satisfy $\sup_{\mathbb{Z}^2} D/(\lambda_{\mathrm{KT}}\cdot H) \ge 1.691349883220$.
   - **Proposition 2.4 (Two-stage chain-rule identity):** When $Q_{\mathrm{dec}}(Z_1) = 0$, fixed-price reduced cost under one-way conditioning satisfies $R_w(Z_1, Z_2) \le R_w(Z_1) + \max_{z_1} R_w(Z_2 \mid Z_1 = z_1)$.
   - **Theorem 3.1 (Finite-support non-attainment):** Every finitely supported $\mathbb{Z}^2$-valued random pair with $1 < D/M \le 1.707036313$ admits a strict improvement by another finitely supported $\mathbb{Z}^2$-valued random pair (enlarging the support).
   - **Theorem 3.2 (All-$k$ product $\chi^2$ curvature rigidity):** Exact fraction-free Bareiss elimination (`73/73` and `75/75` positive pivots) certifies a dimension-independent spectral gap $\delta = 1/256$ and $R_{w^*}(Q) \le k \cdot 10^{-48} - \frac{1}{1024}\chi^2(Q \Vert P)$ on the fixed support of every $k$-fold product $P$ ($k \ge 1$) of our $73$- and $75$-atom factors for $\|dQ/dP - 1\|_\infty \le 1/1024$.

2. **Combinatorial and Entropic Upper-Bound Reductions (`Sections 4–5`):**
   - **Theorem 4.1 (`KT4` shared-difference triple multiplicity, Lean 4 verified):** Formalized in `lean/Dec2026Bounds/KatzTaoFourSlope.lean` (`kt4_claim1`, `kt4_claim2`, `kt4_claim3`, `kt4_claim3_nat`, `0 sorry`, `0 native_decide`, standard axioms only).
   - **Theorem 4.2 (Two-copy Bohr-hash dissociation):** Eliminates near-endpoint one-dimensional $M_i$-support bounds in $F \le N^\kappa$ as circular at $\kappa = 1/100$ (for $0 \le q \le 25.5$) and refutes $\min_i M_i \le C K^2 N^{7/4-\eta}$ unconditionally for $\kappa > 0.07511$.
   - **Theorem 4.3 (Four-edge rectangle overlap & $2 \times 2$ common-$C$ squares):** Establishes the injective code $t_h - y_f - 2y_g = d_e$, tensor-multiplicative overlap bounds $F^{-11/2} \le \rho(E) \le 1$, and $2 \times 2$ common-$C$ square counts $\sum_C \#K_{2,2}(C) \ge N^{5-16\gamma}/256$.
   - **Proposition 5.1 & Theorem 5.2 (Subgroup bounds & reversible self-glue cycle inequality):** Sharp subgroup ceilings $3/2$ (all abelian $G$) and $4/3$ ($G[2]=\{0\}$); all-group cycle bound $4D + 3Q_{\mathrm{dec}} + I_{\mathrm{self}} \le 7M$, whose zero-glue slice ($I_{\mathrm{self}} = 0$) is capped at $3/2$ and approached asymptotically ($D/M = 3/2$, $I_{\mathrm{self}}/M = 1/(2q) \to 0$) on the affine-plane incidence family $Z_q$.

3. **Linear-Representability Obstructions at $7/4$ (`Section 6`):**
   - **Theorems 6.1–6.3:** Explicit $\mathbb{F}_{10007}$ linear-subspace representations realizing the 106-flat $\mathbb{Q}$-closed lattice of $M_4^*$ in dimension $12$ (absorbing `201/203` unanchored cross-forms in `[-2,2]^4` individually and demonstrating scale invariance of doubling/tripling), all-$k$ independent copies with scalar conditional KT in $7k$-dimensional Vandermonde blocks (plus $\mathrm{GL}_2(\mathbb{Z})$ non-symmetry vs. $C_{3b}$), and the frozen $2 \times 2$ common-$C$ rectangle-square relaxation in dimension $20$ (isolating four `(1,1,1,1,2)` broader conditional-KT cuts: one at $K_g$, one at $K_f$, and two at $K_*$).

## Quick Reproduction

Requirements: Python `>= 3.11` (standard library only; zero third-party packages, zero floats) and Lean `v4.36.0` (`elan` / `lake`).

```bash
# 1. Lean 4.36.0 formalization and axiom audit
cd lean && lake exe cache get && lake build Dec2026Bounds Verify && cd ..

# 2. Pure-stdlib zero-float verifiers + 14-mutant injection self-tests
python -I -B verifiers/verify_lower_bounds_and_rigidity.py --selftest
python -I -B verifiers/verify_combinatorial_reductions.py --selftest
python -I -B verifiers/verify_polymatroid_obstructions.py --selftest
```

## License

Apache License 2.0 (`LICENSE`).
