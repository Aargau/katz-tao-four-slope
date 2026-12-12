# The Four-Slope Katz–Tao Sum–Difference Exponent: Finite-Support Non-Attainment, Combinatorial-Entropic Reductions, and Linear-Rank Obstructions

**Author:** Justin Bronder (Corabo Inc., San Jose, CA · `bronder@corabo.com` · ORCID [`0009-0006-0452-8314`](https://orcid.org/0009-0006-0452-8314))  
**Manuscript:** [`paper/katz_tao_four_slope.pdf`](paper/katz_tao_four_slope.pdf) ([`paper/katz_tao_four_slope.tex`](paper/katz_tao_four_slope.tex))

Companion Lean 4.36.0 formalization, exact rational witness certificates, and zero-float pure-stdlib Python verifiers for the four-slope Katz–Tao sum–difference constant $C_{3c} = \mathrm{SD}(\{0,1,2,\infty\}; -1)$ (`teorth/optimizationproblems` Problem `3c`).

**Notation:** For a finitely supported random pair $Z = (X,Y)$ in a discrete abelian group $G$, write the four good projections $(\pi_x, \pi_y, \pi_s, \pi_t)(Z) = (X, Y, X+Y, X+2Y)$, marginal entropies $H_\pi = H(\pi(Z))$ ($\ln$ base), $M(Z) = \max_\pi H_\pi$, target difference entropy $D(Z) = H(X-Y)$, difference-decoding loss $Q_{\mathrm{dec}}(Z) = H(Z \mid X-Y)$, weighted reduced cost $R_w(Z) = D(Z) - \sum_\pi w_\pi H_\pi(Z)$ ($w \in [0,\infty)^4$), torsion-free constant $C_{3c} = \sup_{Z\text{ on }\mathbb{Z}^2,\,M(Z)>0} D(Z)/M(Z)$, and all-group constant $C_{3c}^{\mathrm{all}} = \sup_{G,\,Z\text{ on }G^2,\,M(Z)>0} D(Z)/M(Z)$. For finite nonempty difference-injective graphs $E \subset \mathbb{Z}^2$ in $(x,s) = (X, X+Y)$ coordinates ($d(x,s) = 2x-s$), write $L = |E|$, $N = \max(|\mathcal{X}|,|\mathcal{S}|,|\mathcal{Y}|,|\mathcal{T}|)$, $F = N^{7/4}/L \ge 1$, and $K = 4096 F^2$.

## Main Verified Results

1. **Support-Enlarging Non-Attainment, Stationary Constructions, Product Curvature, and Torsion Lower Bounds & Weight Floors (`Sections 2–3`):**
   - **Lemma 2.1 (Difference-injective sufficiency):** The suprema of $D(Z)/M(Z)$ over finitely supported laws with $M(Z) > 0$ and $Q_{\mathrm{dec}}(Z) = 0$, taken on $\mathbb{Z}^2$ and over all discrete abelian groups, equal $C_{3c}$ and $C_{3c}^{\mathrm{all}}$ respectively.
   - **Theorem 2.2 (`73+75`-atom $\mathbb{Z}$ lower bound):** Extending Pinho's $71+71$-atom laws by $\pm(26,-10)$ and $\pm(22,-14),\pm(22,-16)$, outward $2^{-180}$ rational intervals (`witness_z_73x75.json`, SHA-256 prefix `0a6415c377324252`) certify
     $$1.67489421130711623021689080542677732350600341673185 \;\le\; \frac{D(\widetilde{Z})}{M(\widetilde{Z})} \;\le\; 1.67489421130711623021689080542677732350600341673195,$$
     strictly improving Jaswal/Toledo (`1.67489421130711622876434373706`, by $\approx +1.4525 \times 10^{-18}$) and Pinho (`1.6748942113071162302168908054267773235059960164986`, by $\approx +7.4002 \times 10^{-42}$).
   - **Theorem 2.3 (Finite-abelian witness & weighted floors):** $C_{3c}^{\mathrm{all}} \ge 1.6780073994137329$ on $(\mathbb{Z}/35\mathbb{Z} \oplus \mathbb{Z}/2\mathbb{Z})^{29909} \oplus (\mathbb{Z}/31\mathbb{Z})^{13489}$ (`witness_finab_1678.json`, SHA-256 prefix `8660f6917214a4f8`); every weighted inequality valid across all finite abelian groups obeys $w_y + w_s \ge 1$ (whereas rationalized stationary $\mathbb{Z}$ weights have $w_y^* + w_s^* \approx 0.98536395 < 1$), and normalized Katz–Tao weights $\lambda_{\mathrm{KT}} = (2/7,2/7,2/7,1/7)$ satisfy $\sup_{Z\text{ on }\mathbb{Z}^2,\,M(Z)>0} D(Z)/(\lambda_{\mathrm{KT}}\cdot H(Z)) > 1.6922150216249658$.
   - **Proposition 2.4 (Two-stage chain-rule identity):** For jointly distributed finitely supported stages on $G_1^2 \times G_2^2$, $w \in [0,\infty)^4$, and $Q_{\mathrm{dec}}(Z_1) = 0$, fixed-price reduced cost under one-way conditioning satisfies $R_w(Z_1, Z_2) \le R_w(Z_1) + \max_{z_1 \in \operatorname{supp}(Z_1)} R_w(Z_2 \mid Z_1 = z_1)$.
   - **Theorem 3.1 (Finite-support non-attainment):** Every finitely supported $\mathbb{Z}^2$-valued random pair with $1 < D/M \le 1.707036313$ admits a strict improvement by another finitely supported $\mathbb{Z}^2$-valued random pair (enlarging the support).
   - **Theorem 3.2 (All-$k$ product $\chi^2$ curvature rigidity):** Exact fraction-free Bareiss elimination (`73/73` and `75/75` positive pivots) certifies a dimension-independent Hessian spectral gap $\delta = 1/256$ and $R_{w^*}(Q) \le k \cdot 10^{-48} - \frac{1}{1024}\chi^2(Q \Vert P)$ on the fixed support $\Omega = \operatorname{supp}(P)$ of every $k$-fold product $P$ ($k \ge 1$) of our $73$- and $75$-atom factors whenever $\|dQ/dP - 1\|_\infty \le 1/1024$.

2. **Four-Corner Combinatorial & Entropic Reductions, Overlap Equivalence, and Non-Attainment at $7/4$ (`Sections 4–5`):**
   - **Theorem 4.1 (`KT4` shared-difference triple multiplicity, Lean 4 verified):** Formalized in `lean/Dec2026Bounds/KatzTaoFourSlope.lean` (`kt4_claim1`, `kt4_claim2`, `kt4_claim3`, `kt4_claim3_nat`, `0 sorry`, `0 native_decide`, standard axioms only), proving that at least $L/2$ differences $d$ admit, separately in each row, at least $N/(2K^2)$ shifts $t \in \mathcal{T}$ with $R_1(2d+t), R_2(d+t), R_3(d+2t) \ge L/(32NK^2)$.
   - **Theorem 4.2 & Proposition 4.3 (Bohr-hash & deterministic base-$64$ dissociations):** Proves conditional circularity of $\min_i M_i \le C K^q N^{7/4-\eta}$ in $F \le N^{1/100}$ ($0 \le q \le 25.5$, given any seed with $L_0 > N_0^{1.74}$) and unconditionally refutes $\min_i M_i \le C K^2 N^{7/4-\eta}$ in every window $F \le N^\kappa$ with $\kappa > 0.07511$, accompanied by a deterministic two-block base-$64$ family attaining $F \asymp N^{0.15+o(1)}$ and $M_i = N^{3.39364682\dots+o(1)}$ ($i \in \{1,2,3\}$).
   - **Theorem 4.4 (Four-edge rectangle overlap equivalence & $2 \times 2$ common-$C$ squares):** Establishes the injective code $t_h - y_f - 2y_g = d_e$, tensor-multiplicative bounds $F^{-11/2} \le \rho(E) \le F^{-1/6}$ (so $\exists\, C_0,\sigma > 0\ \forall E : \rho(E) \le C_0 N^{-\sigma}$ over finite nonempty difference-injective $E \subset \mathbb{Z}^2$ is quantitatively equivalent to $C_{3c} < 7/4$), and, for $N > 1$ after ordinate pruning with $L' = N^{7/4-\gamma} \ge L/2$, ordered $2 \times 2$ common-$C$ square counts $\sum_C \#K_{2,2}(C) \ge N^{5-16\gamma}/256$ (degenerate repeats included).
   - **Proposition 5.1 & Theorem 5.2 (Subgroup ceilings & four-corner cycle inequality):** Sharp ceilings $3/2$ (all abelian $G$) and $4/3$ ($G[2]=\{0\}$) for uniform laws on cosets of finite nontrivial subgroups of $G^2$; refined all-group weighted bound $4D + 3Q_{\mathrm{dec}} + \max(I_{s\text{-}x\text{-}s}, I_{x\text{-}s\text{-}x}) \le 2H_x + 2H_y + 2H_s + H_t \le 7M$, proving that *no* finitely supported law with $M > 0$ in *any* discrete abelian group attains $D/M = 7/4$, while on the exact zero-glue slice ($I_{\mathrm{self}} = 0$) every finitely supported law with $M > 0$ in *any* discrete abelian group satisfies $D/M < 3/2$ strictly, and across finite abelian groups the affine-plane incidence family $Z_q$ satisfies $D/M = 3/2$ with $I_{\mathrm{self}}/M = 1/(2q) \to 0$.

3. **Linear-Rank Obstructions at $7/4$ (`Section 6`):**
   - **Theorems 6.1–6.3:** Explicit $\mathbb{F}_{10007}$ linear-subspace representations realizing the 106-flat $\mathbb{Q}$-closed lattice of $M_4^*$ in dimension $12$ (`201/203` individual unanchored cross-form absorptions on seed `1`, plus simultaneous $(\Delta_y, w_3)$ absorption across all `4,048` subsets of size $\le 4$, including $\emptyset$, / `120` flats on the $(A,B)$-swap involution-aligned draw of seed `7`), all-$k$ independent copies in $7k$-dimensional Vandermonde blocks satisfying all universal homogeneous information inequalities, $\mathbb{F}_{10007}$-linear-rank inequalities (including Ingleton), and scalar conditional KT for formal scalar rational linear forms (plus $\mathrm{GL}_2(\mathbb{Q})$ non-symmetry vs. $C_{3b}$), and the frozen $2 \times 2$ common-$C$ rectangle-square relaxation in dimension $20$ (`0` in-family violations across `175,136` formal choices / `21,307` global spans, isolating four `(1,1,1,1,2)` target-cell intersection–edge cuts $(K_g, g_{11}), (K_f, f_{11}), (K_*, f_{11}), (K_*, g_{11})$ arising from `25` distinct global decoded conditioning spans / `48` span–edge pairs).

## Quick Reproduction

Requirements: Python `>= 3.11` (standard library only; zero third-party packages, zero floats) and Lean `v4.36.0` (`elan` / `lake`).

```bash
# 1. Lean 4.36.0 formalization and axiom audit
cd lean && lake exe cache get && lake build Dec2026Bounds Verify && cd ..

# 2. Pure-stdlib zero-float proof verifiers
python -I -B verifiers/verify_lower_bounds_and_rigidity.py
python -I -B verifiers/verify_combinatorial_reductions.py
python -I -B verifiers/verify_polymatroid_obstructions.py

# 3. 16-mutant falsehood injection self-tests (4/4 + 7/7 + 5/5 killed)
python -I -B verifiers/verify_lower_bounds_and_rigidity.py --selftest
python -I -B verifiers/verify_combinatorial_reductions.py --selftest
python -I -B verifiers/verify_polymatroid_obstructions.py --selftest
```

## License

Apache License 2.0 (`LICENSE`).
