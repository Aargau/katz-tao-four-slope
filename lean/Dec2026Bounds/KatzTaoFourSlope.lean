import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Katz–Tao Four-Slope Common-Edge Multiplicity & Energy Theorem (`KT4`)

Machine-checked Lean 4 formalization of all three claims of `KT4-blind-review.md`
(`SHA-256: 28c65be321b9d446dad86ce7b644e5c84a330052c6e8fc261a896755f381de2e`):

For every finite nonempty `E ⊆ ℤ × ℤ` on which `d(x, s) = 2x - s` is injective, with
`L = |E|`, `N = max(|X|, |S|, |Y|, |T|)`, `F = N^(7/4) / L`, `K = 4096 * F^2`, and
path-popular retained sets `W` (Family 1, `u = 2b - a` on equal `s`) and `Z` (Family 2,
`v = 2c - s` on equal `x`):

1. **Claim 1 (`kt4_claim1`):**
   `L^2 / (2 * N^2) ≤ |W| ≤ K * N^(3/2)` and `L^2 / (2 * N^2) ≤ |Z| ≤ K * N^(3/2)`.
2. **Claim 2 (`kt4_claim2`):**
   There exists a subset `D_good ⊆ D` with `|D_good| ≥ L / 2` such that for every `d ∈ D_good`:
   - at least `N / (2 * K^2)` shifts `t ∈ T` satisfy `R₁(2d + t) ≥ L / (32 * N * K^2)`,
   - at least `N / (2 * K^2)` shifts `t ∈ T` satisfy `R₂(d + t) ≥ L / (32 * N * K^2)`,
   - at least `N / (2 * K^2)` shifts `t ∈ T` satisfy `R₃(d + 2t) ≥ L / (32 * N * K^2)`.
3. **Claim 3 (`kt4_claim3` & `kt4_claim3_nat`):**
   For each representation function `R₁` (`2W + W`), `R₂` (`W + Z`), `R₃` (`Z + 2Z`),
   at least `L / (4 * K^2)` distinct integers `z` satisfy `Rᵢ(z) ≥ L / (32 * N * K^2)`,
   and `∑ z, Rᵢ(z)^2 ≥ L^3 / (512 * N^2 * K^4)` (with pure-natural polynomial corollary
   `L^11 ≤ 512 * 4096^4 * N^16 * ∑ z, Rᵢ(z)^2`).

Zero `sorry`, zero `native_decide`, standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace Dec2026Bounds.KatzTaoFourSlope

open scoped BigOperators

/-! ## Section 1: Coordinates, Projections, Paths, Marginals, and Retained Sets -/

def coordX (e : ℤ × ℤ) : ℤ := e.1
def coordS (e : ℤ × ℤ) : ℤ := e.2
def coordY (e : ℤ × ℤ) : ℤ := e.2 - e.1
def coordT (e : ℤ × ℤ) : ℤ := 2 * e.2 - e.1
def coordD (e : ℤ × ℤ) : ℤ := 2 * e.1 - e.2

def suppX (E : Finset (ℤ × ℤ)) : Finset ℤ := E.image coordX
def suppS (E : Finset (ℤ × ℤ)) : Finset ℤ := E.image coordS
def suppY (E : Finset (ℤ × ℤ)) : Finset ℤ := E.image coordY
def suppT (E : Finset (ℤ × ℤ)) : Finset ℤ := E.image coordT
def suppD (E : Finset (ℤ × ℤ)) : Finset ℤ := E.image coordD

def cardL (E : Finset (ℤ × ℤ)) : ℕ := E.card

def maxN (E : Finset (ℤ × ℤ)) : ℕ :=
  max (max (suppX E).card (suppS E).card) (max (suppY E).card (suppT E).card)

def paths1 (A : Finset (ℤ × ℤ)) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (A ×ˢ A).filter (fun pq => pq.1.2 = pq.2.2)

def paths2 (A : Finset (ℤ × ℤ)) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (A ×ˢ A).filter (fun pq => pq.1.1 = pq.2.1)

def label1 (pq : (ℤ × ℤ) × (ℤ × ℤ)) : ℤ := 2 * pq.2.1 - pq.1.1
def label2 (pq : (ℤ × ℤ) × (ℤ × ℤ)) : ℤ := 2 * pq.2.2 - pq.1.2

def pathCount1 (E : Finset (ℤ × ℤ)) (u : ℤ) : ℕ :=
  ((paths1 E).filter (fun pq => label1 pq = u)).card

def pathCount2 (E : Finset (ℤ × ℤ)) (v : ℤ) : ℕ :=
  ((paths2 E).filter (fun pq => label2 pq = v)).card

def margR1 (E : Finset (ℤ × ℤ)) (u : ℤ) : ℕ :=
  ((suppX E ×ˢ suppX E).filter (fun ab => 2 * ab.2 - ab.1 = u)).card

def margQ1 (E : Finset (ℤ × ℤ)) (u : ℤ) : ℕ :=
  ((suppT E ×ˢ suppY E).filter (fun ty => ty.1 - 2 * ty.2 = u)).card

def margR2 (E : Finset (ℤ × ℤ)) (v : ℤ) : ℕ :=
  ((suppS E ×ˢ suppS E).filter (fun sc => 2 * sc.2 - sc.1 = v)).card

def margQ2 (E : Finset (ℤ × ℤ)) (v : ℤ) : ℕ :=
  ((suppT E ×ˢ suppY E).filter (fun ty => ty.1 - ty.2 = v)).card

noncomputable section

def paramF (E : Finset (ℤ × ℤ)) : ℝ :=
  (maxN E : ℝ) ^ ((7 : ℝ) / 4) / (cardL E : ℝ)

def paramK (E : Finset (ℤ × ℤ)) : ℝ :=
  4096 * (paramF E) ^ 2

/-- Retained labels `W` for Family 1 (`r, q ∈ [√N / K, K √N]` and `P ≥ N / K^2`). -/
def retainedW (E : Finset (ℤ × ℤ)) : Finset ℤ :=
  ((paths1 E).image label1).filter (fun u =>
    Real.sqrt (maxN E) / paramK E ≤ (margR1 E u : ℝ) ∧
    (margR1 E u : ℝ) ≤ paramK E * Real.sqrt (maxN E) ∧
    Real.sqrt (maxN E) / paramK E ≤ (margQ1 E u : ℝ) ∧
    (margQ1 E u : ℝ) ≤ paramK E * Real.sqrt (maxN E) ∧
    (maxN E : ℝ) / (paramK E) ^ 2 ≤ (pathCount1 E u : ℝ))

/-- Retained labels `Z` for Family 2 (`r, q ∈ [√N / K, K √N]` and `P ≥ N / K^2`). -/
def retainedZ (E : Finset (ℤ × ℤ)) : Finset ℤ :=
  ((paths2 E).image label2).filter (fun v =>
    Real.sqrt (maxN E) / paramK E ≤ (margR2 E v : ℝ) ∧
    (margR2 E v : ℝ) ≤ paramK E * Real.sqrt (maxN E) ∧
    Real.sqrt (maxN E) / paramK E ≤ (margQ2 E v : ℝ) ∧
    (margQ2 E v : ℝ) ≤ paramK E * Real.sqrt (maxN E) ∧
    (maxN E : ℝ) / (paramK E) ^ 2 ≤ (pathCount2 E v : ℝ))

/-- Ordered-pair representation functions `R₁(2W + W)`, `R₂(W + Z)`, `R₃(Z + 2Z)`. -/
def rep1 (W : Finset ℤ) (z : ℤ) : ℕ :=
  ((W ×ˢ W).filter (fun ww => 2 * ww.1 + ww.2 = z)).card

def rep2 (W Z : Finset ℤ) (z : ℤ) : ℕ :=
  ((W ×ˢ Z).filter (fun wv => wv.1 + wv.2 = z)).card

def rep3 (Z : Finset ℤ) (z : ℤ) : ℕ :=
  ((Z ×ˢ Z).filter (fun vv => vv.1 + 2 * vv.2 = z)).card

/-- Explicit finite supports of `R₁`, `R₂`, `R₃`. -/
def suppRep1 (W : Finset ℤ) : Finset ℤ := (W ×ˢ W).image (fun ww => 2 * ww.1 + ww.2)
def suppRep2 (W Z : Finset ℤ) : Finset ℤ := (W ×ˢ Z).image (fun wv => wv.1 + wv.2)
def suppRep3 (Z : Finset ℤ) : Finset ℤ := (Z ×ˢ Z).image (fun vv => vv.1 + 2 * vv.2)

/-! ## Section 2: Elementary Finite Cauchy–Schwarz & Partition Lemmas -/

/-- Elementary Cauchy–Schwarz over any `Finset`: `(∑ x ∈ S, f x)^2 ≤ S.card * ∑ x ∈ S, (f x)^2`. -/
lemma sq_sum_le_card_mul_sum_sq {α : Type*} (S : Finset α) (f : α → ℝ) :
    (∑ x ∈ S, f x) ^ 2 ≤ (S.card : ℝ) * ∑ x ∈ S, (f x) ^ 2 := by
  have hnonneg : (0 : ℝ) ≤ ∑ x ∈ S, ∑ y ∈ S, (f x - f y) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hexpand :
      ∑ x ∈ S, ∑ y ∈ S, (f x - f y) ^ 2 =
        2 * ((S.card : ℝ) * ∑ x ∈ S, (f x) ^ 2 - (∑ x ∈ S, f x) ^ 2) := by
    have h1 : ∀ x ∈ S,
        ∑ y ∈ S, (f x - f y) ^ 2 =
          (S.card : ℝ) * (f x) ^ 2 - 2 * f x * (∑ y ∈ S, f y) + ∑ y ∈ S, (f y) ^ 2 := by
      intro x _
      calc
        ∑ y ∈ S, (f x - f y) ^ 2
            = ∑ y ∈ S, ((f x) ^ 2 - 2 * f x * f y + (f y) ^ 2) := by
                refine Finset.sum_congr rfl (fun y _ => ?_); ring
        _ = (∑ _y ∈ S, (f x) ^ 2) - (∑ y ∈ S, 2 * f x * f y) + ∑ y ∈ S, (f y) ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (S.card : ℝ) * (f x) ^ 2 - 2 * f x * (∑ y ∈ S, f y) + ∑ y ∈ S, (f y) ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hmid : ∑ x ∈ S, 2 * f x * (∑ y ∈ S, f y) = 2 * (∑ x ∈ S, f x) ^ 2 := by
      calc
        ∑ x ∈ S, 2 * f x * (∑ y ∈ S, f y)
            = ∑ x ∈ S, (2 * ∑ y ∈ S, f y) * f x := by
                refine Finset.sum_congr rfl (fun x _ => ?_); ring
        _ = (2 * ∑ y ∈ S, f y) * ∑ x ∈ S, f x := by rw [← Finset.mul_sum]
        _ = 2 * (∑ x ∈ S, f x) ^ 2 := by ring
    rw [hmid]
    ring
  linarith

/-- Partitioning a `Finset` by `φ : α → β`: `A.card = ∑ b ∈ A.image φ, (A.filter (φ · = b)).card`. -/
lemma card_eq_sum_card_fiber {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (φ : α → β) :
    A.card = ∑ b ∈ A.image φ, (A.filter (fun a => φ a = b)).card := by
  rw [← Finset.card_biUnion]
  · congr 1
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
    constructor
    · intro ha
      exact ⟨φ a, ⟨a, ha, rfl⟩, ha, rfl⟩
    · rintro ⟨_, _, ha, _⟩
      exact ha
  · intro b₁ _ b₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    rw [Finset.mem_filter] at ha₁ ha₂
    exact hne (ha₁.2.symm.trans ha₂.2)

/-- Summing fiber sizes over ANY `Finset` `B` is at most `A.card`. -/
lemma sum_card_fiber_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (φ : α → β) (B : Finset β) :
    ∑ b ∈ B, (A.filter (fun a => φ a = b)).card ≤ A.card := by
  rw [← Finset.card_biUnion]
  · refine Finset.card_le_card (fun a ha => ?_)
    simp only [Finset.mem_biUnion, Finset.mem_filter] at ha
    rcases ha with ⟨_, _, haA, _⟩
    exact haA
  · intro b₁ _ b₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    rw [Finset.mem_filter] at ha₁ ha₂
    exact hne (ha₁.2.symm.trans ha₂.2)

/-- Equal-fiber ordered-pair count equals `∑ z ∈ A.image π, fiber(z)^2`. -/
lemma card_eq_fiber_pairs {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (π : α → β) :
    ((A ×ˢ A).filter (fun pq => π pq.1 = π pq.2)).card =
      ∑ z ∈ A.image π, ((A.filter (fun a => π a = z)).card) ^ 2 := by
  rw [card_eq_sum_card_fiber ((A ×ˢ A).filter (fun pq => π pq.1 = π pq.2)) (fun pq => π pq.1)]
  have himg :
      (((A ×ˢ A).filter (fun pq => π pq.1 = π pq.2)).image (fun pq => π pq.1)) = A.image π := by
    ext z
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨p, _⟩, ⟨⟨hp, _⟩, _⟩, rfl⟩
      exact ⟨p, hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p, p), ⟨⟨hp, hp⟩, rfl⟩, rfl⟩
  rw [himg]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  have hfib :
      (((A ×ˢ A).filter (fun pq => π pq.1 = π pq.2)).filter (fun pq => π pq.1 = z)) =
        (A.filter (fun a => π a = z)) ×ˢ (A.filter (fun a => π a = z)) := by
    ext ⟨p, q⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨hp, hq⟩, hpq⟩, hpz⟩
      exact ⟨⟨hp, hpz⟩, ⟨hq, hpq.symm.trans hpz⟩⟩
    · rintro ⟨⟨hp, hpz⟩, ⟨hq, hqz⟩⟩
      exact ⟨⟨⟨hp, hq⟩, hpz.trans hqz.symm⟩, hpz⟩
  rw [hfib, Finset.card_product, sq]

/-- Degree Cauchy–Schwarz: `(A.card : ℝ)^2 ≤ (A.image π).card * ((A ×ˢ A).filter (π ·.1 = π ·.2)).card`. -/
lemma degree_cauchy (A : Finset (ℤ × ℤ)) (π : ℤ × ℤ → ℤ) :
    (A.card : ℝ) ^ 2 ≤
      ((A.image π).card : ℝ) * (((A ×ˢ A).filter (fun pq => π pq.1 = π pq.2)).card : ℝ) := by
  have hsum : (A.card : ℝ) = ∑ z ∈ A.image π, ((A.filter (fun a => π a = z)).card : ℝ) := by
    exact_mod_cast card_eq_sum_card_fiber A π
  have hpairs :
      (((A ×ˢ A).filter (fun pq => π pq.1 = π pq.2)).card : ℝ) =
        ∑ z ∈ A.image π, ((A.filter (fun a => π a = z)).card : ℝ) ^ 2 := by
    exact_mod_cast card_eq_fiber_pairs A π
  rw [hsum, hpairs]
  exact sq_sum_le_card_mul_sum_sq (A.image π) (fun z => ((A.filter (fun a => π a = z)).card : ℝ))

/-- Bipartite product relation count Row/Column Fubini. -/
lemma card_filter_product_fst {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (P : α → β → Prop) [DecidableRel P] :
    ((A ×ˢ B).filter (fun ab => P ab.1 ab.2)).card =
      ∑ a ∈ A, (B.filter (fun b => P a b)).card := by
  rw [card_eq_sum_card_fiber ((A ×ˢ B).filter (fun ab => P ab.1 ab.2)) Prod.fst]
  have hSub : (((A ×ˢ B).filter (fun ab => P ab.1 ab.2)).image Prod.fst) ⊆ A := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨ab, hab, rfl⟩
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hab).1).1
  have hZero : ∀ a ∈ A, a ∉ (((A ×ˢ B).filter (fun ab => P ab.1 ab.2)).image Prod.fst) →
      (((A ×ˢ B).filter (fun ab => P ab.1 ab.2)).filter (fun ab => ab.1 = a)).card = 0 := by
    intro a _ haNot
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ab hab hEq
    exact haNot (Finset.mem_image.mpr ⟨ab, hab, hEq⟩)
  rw [Finset.sum_subset hSub hZero]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  have hBij : (((A ×ˢ B).filter (fun ab => P ab.1 ab.2)).filter (fun ab => ab.1 = a)) =
      (B.filter (fun b => P a b)).image (fun b => (a, b)) := by
    ext ⟨a', b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨_, hb⟩, hp⟩, rfl⟩
      exact ⟨b, ⟨hb, hp⟩, rfl, rfl⟩
    · rintro ⟨b', ⟨hb', hp⟩, rfl, rfl⟩
      exact ⟨⟨⟨ha, hb'⟩, hp⟩, rfl⟩
  rw [hBij, Finset.card_image_of_injective]
  intro b₁ b₂ h
  exact (Prod.mk.inj h).2

lemma card_filter_product_snd {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (P : α → β → Prop) [DecidableRel P] :
    ((A ×ˢ B).filter (fun ab => P ab.1 ab.2)).card =
      ∑ b ∈ B, (A.filter (fun a => P a b)).card := by
  rw [card_eq_sum_card_fiber ((A ×ˢ B).filter (fun ab => P ab.1 ab.2)) Prod.snd]
  have hSub : (((A ×ˢ B).filter (fun ab => P ab.1 ab.2)).image Prod.snd) ⊆ B := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨ab, hab, rfl⟩
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hab).1).2
  have hZero : ∀ b ∈ B, b ∉ (((A ×ˢ B).filter (fun ab => P ab.1 ab.2)).image Prod.snd) →
      (((A ×ˢ B).filter (fun ab => P ab.1 ab.2)).filter (fun ab => ab.2 = b)).card = 0 := by
    intro b _ hbNot
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ab hab hEq
    exact hbNot (Finset.mem_image.mpr ⟨ab, hab, hEq⟩)
  rw [Finset.sum_subset hSub hZero]
  refine Finset.sum_congr rfl (fun b hb => ?_)
  have hBij : (((A ×ˢ B).filter (fun ab => P ab.1 ab.2)).filter (fun ab => ab.2 = b)) =
      (A.filter (fun a => P a b)).image (fun a => (a, b)) := by
    ext ⟨a, b'⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨ha, _⟩, hp⟩, rfl⟩
      exact ⟨a, ⟨ha, hp⟩, rfl, rfl⟩
    · rintro ⟨a', ⟨ha', hp⟩, rfl, rfl⟩
      exact ⟨⟨⟨ha', hb⟩, hp⟩, rfl⟩
  rw [hBij, Finset.card_image_of_injective]
  intro a₁ a₂ h
  exact (Prod.mk.inj h).1

/-! ## Section 3: Positivity, Support Bounds, and Exact `paramK` Reduction -/

lemma cardL_pos {E : Finset (ℤ × ℤ)} (hE : E.Nonempty) : 0 < cardL E :=
  hE.card_pos

lemma suppX_card_le_maxN (E : Finset (ℤ × ℤ)) : (suppX E).card ≤ maxN E :=
  le_trans (le_max_left _ _) (le_max_left _ _)

lemma suppS_card_le_maxN (E : Finset (ℤ × ℤ)) : (suppS E).card ≤ maxN E :=
  le_trans (le_max_right _ _) (le_max_left _ _)

lemma suppY_card_le_maxN (E : Finset (ℤ × ℤ)) : (suppY E).card ≤ maxN E :=
  le_trans (le_max_left _ _) (le_max_right _ _)

lemma suppT_card_le_maxN (E : Finset (ℤ × ℤ)) : (suppT E).card ≤ maxN E :=
  le_trans (le_max_right _ _) (le_max_right _ _)

lemma maxN_pos {E : Finset (ℤ × ℤ)} (hE : E.Nonempty) : 0 < maxN E :=
  lt_of_lt_of_le (hE.image coordX).card_pos (suppX_card_le_maxN E)

lemma suppD_card_eq_cardL {E : Finset (ℤ × ℤ)}
    (hInj : Set.InjOn coordD (E : Set (ℤ × ℤ))) :
    (suppD E).card = cardL E :=
  Finset.card_image_of_injOn hInj

lemma paramK_eq {E : Finset (ℤ × ℤ)} (hE : E.Nonempty) :
    paramK E = 4096 * ((maxN E : ℝ) ^ 3 * Real.sqrt (maxN E)) / (cardL E : ℝ) ^ 2 := by
  unfold paramK paramF
  have hN : (0 : ℝ) < (maxN E : ℝ) := Nat.cast_pos.mpr (maxN_pos hE)
  rw [div_pow, ← mul_div_assoc]
  congr 2
  rw [sq, ← Real.rpow_add hN]
  have hexp : (7 : ℝ) / 4 + 7 / 4 = (3 : ℝ) + (1 : ℝ) / 2 := by norm_num
  rw [hexp, Real.rpow_add hN]
  have h3 : (maxN E : ℝ) ^ (3 : ℝ) = (maxN E : ℝ) ^ (3 : ℕ) := by
    exact_mod_cast Real.rpow_natCast (maxN E : ℝ) 3
  rw [h3, ← Real.sqrt_eq_rpow]

lemma paramK_pos {E : Finset (ℤ × ℤ)} (hE : E.Nonempty) : 0 < paramK E := by
  rw [paramK_eq hE]
  have hN : (0 : ℝ) < (maxN E : ℝ) := Nat.cast_pos.mpr (maxN_pos hE)
  have hL : (0 : ℝ) < (cardL E : ℝ) := Nat.cast_pos.mpr (cardL_pos hE)
  positivity

/-! ## Section 4: Path Caps (`P ≤ min(N, r * q)`), Marginal Mass Bounds, and `L^2 ≤ N * paths` -/

lemma cardL_sq_le_maxN_mul_paths1 {E A : Finset (ℤ × ℤ)} (hAE : A ⊆ E) :
    (A.card : ℝ) ^ 2 ≤ (maxN E : ℝ) * ((paths1 A).card : ℝ) := by
  have hdc := degree_cauchy A coordS
  have himg : (A.image coordS).card ≤ maxN E :=
    le_trans (Finset.card_le_card (Finset.image_subset_image hAE)) (suppS_card_le_maxN E)
  have himgR : ((A.image coordS).card : ℝ) ≤ (maxN E : ℝ) := Nat.cast_le.mpr himg
  have hnonneg : (0 : ℝ) ≤ ((paths1 A).card : ℝ) := Nat.cast_nonneg _
  exact le_trans hdc (mul_le_mul_of_nonneg_right himgR hnonneg)

lemma cardL_sq_le_maxN_mul_paths2 {E A : Finset (ℤ × ℤ)} (hAE : A ⊆ E) :
    (A.card : ℝ) ^ 2 ≤ (maxN E : ℝ) * ((paths2 A).card : ℝ) := by
  have hdc := degree_cauchy A coordX
  have himg : (A.image coordX).card ≤ maxN E :=
    le_trans (Finset.card_le_card (Finset.image_subset_image hAE)) (suppX_card_le_maxN E)
  have himgR : ((A.image coordX).card : ℝ) ≤ (maxN E : ℝ) := Nat.cast_le.mpr himg
  have hnonneg : (0 : ℝ) ≤ ((paths2 A).card : ℝ) := Nat.cast_nonneg _
  exact le_trans hdc (mul_le_mul_of_nonneg_right himgR hnonneg)

lemma pathCount1_le_maxN {E : Finset (ℤ × ℤ)}
    (hInj : Set.InjOn coordD (E : Set (ℤ × ℤ))) (u : ℤ) :
    pathCount1 E u ≤ maxN E := by
  refine le_trans ?_ (suppY_card_le_maxN E)
  unfold pathCount1
  refine Finset.card_le_card_of_injOn (fun pq => coordY pq.1) ?_ ?_
  · intro pq hpq
    rw [Finset.mem_coe] at hpq ⊢
    rcases Finset.mem_filter.mp hpq with ⟨hpq1, _⟩
    rcases Finset.mem_filter.mp hpq1 with ⟨hpqP, _⟩
    exact Finset.mem_image_of_mem coordY (Finset.mem_product.mp hpqP).1
  · intro pq₁ hpq₁ pq₂ hpq₂ hEq
    rw [Finset.mem_coe] at hpq₁ hpq₂
    rcases pq₁ with ⟨⟨a₁, s₁⟩, ⟨b₁, s₁'⟩⟩
    rcases pq₂ with ⟨⟨a₂, s₂⟩, ⟨b₂, s₂'⟩⟩
    rcases Finset.mem_filter.mp hpq₁ with ⟨h1p, h1l⟩
    rcases Finset.mem_filter.mp hpq₂ with ⟨h2p, h2l⟩
    rcases Finset.mem_filter.mp h1p with ⟨h1prod, hs₁⟩
    rcases Finset.mem_filter.mp h2p with ⟨h2prod, hs₂⟩
    rcases Finset.mem_product.mp h1prod with ⟨_, hb₁E⟩
    rcases Finset.mem_product.mp h2prod with ⟨_, hb₂E⟩
    unfold label1 at h1l h2l
    unfold coordY at hEq
    dsimp at hs₁ hs₂ h1l h2l hEq
    have hd : coordD (b₁, s₁') = coordD (b₂, s₂') := by
      unfold coordD; dsimp; linarith
    have hbEq : (b₁, s₁') = (b₂, s₂') := hInj hb₁E hb₂E hd
    have hb : b₁ = b₂ := (Prod.mk.inj hbEq).1
    have hs' : s₁' = s₂' := (Prod.mk.inj hbEq).2
    have ha : a₁ = a₂ := by linarith
    have hs : s₁ = s₂ := by linarith
    exact Prod.ext (Prod.ext ha hs) hbEq

lemma pathCount2_le_maxN {E : Finset (ℤ × ℤ)}
    (hInj : Set.InjOn coordD (E : Set (ℤ × ℤ))) (v : ℤ) :
    pathCount2 E v ≤ maxN E := by
  refine le_trans ?_ (suppY_card_le_maxN E)
  unfold pathCount2
  refine Finset.card_le_card_of_injOn (fun pq => coordY pq.2) ?_ ?_
  · intro pq hpq
    rw [Finset.mem_coe] at hpq ⊢
    rcases Finset.mem_filter.mp hpq with ⟨hpq2, _⟩
    rcases Finset.mem_filter.mp hpq2 with ⟨hpqP, _⟩
    exact Finset.mem_image_of_mem coordY (Finset.mem_product.mp hpqP).2
  · intro pq₁ hpq₁ pq₂ hpq₂ hEq
    rw [Finset.mem_coe] at hpq₁ hpq₂
    rcases pq₁ with ⟨⟨x₁, s₁⟩, ⟨x₁', c₁⟩⟩
    rcases pq₂ with ⟨⟨x₂, s₂⟩, ⟨x₂', c₂⟩⟩
    rcases Finset.mem_filter.mp hpq₁ with ⟨h1p, h1l⟩
    rcases Finset.mem_filter.mp hpq₂ with ⟨h2p, h2l⟩
    rcases Finset.mem_filter.mp h1p with ⟨h1prod, hx₁⟩
    rcases Finset.mem_filter.mp h2p with ⟨h2prod, hx₂⟩
    rcases Finset.mem_product.mp h1prod with ⟨hx₁E, _⟩
    rcases Finset.mem_product.mp h2prod with ⟨hx₂E, _⟩
    unfold label2 at h1l h2l
    unfold coordY at hEq
    dsimp at hx₁ hx₂ h1l h2l hEq
    have hd : coordD (x₁, s₁) = coordD (x₂, s₂) := by
      unfold coordD; dsimp; linarith
    have hxEq : (x₁, s₁) = (x₂, s₂) := hInj hx₁E hx₂E hd
    have hx : x₁ = x₂ := (Prod.mk.inj hxEq).1
    have hs : s₁ = s₂ := (Prod.mk.inj hxEq).2
    have hx' : x₁' = x₂' := by linarith
    have hc : c₁ = c₂ := by linarith
    exact Prod.ext hxEq (Prod.ext hx' hc)

lemma pathCount1_le_marg (E : Finset (ℤ × ℤ)) (u : ℤ) :
    pathCount1 E u ≤ margR1 E u * margQ1 E u := by
  unfold pathCount1 margR1 margQ1
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn
    (fun pq => ((pq.1.1, pq.2.1), (coordT pq.1, coordY pq.2))) ?_ ?_
  · intro pq hpq
    rw [Finset.mem_coe] at hpq ⊢
    rcases pq with ⟨⟨a, s⟩, ⟨b, s'⟩⟩
    rcases Finset.mem_filter.mp hpq with ⟨hpq1, hl⟩
    rcases Finset.mem_filter.mp hpq1 with ⟨hpqP, hsEq⟩
    rcases Finset.mem_product.mp hpqP with ⟨haE, hbE⟩
    unfold label1 at hl
    dsimp at hsEq hl ⊢
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨(Finset.mem_image_of_mem coordX haE : a ∈ suppX E),
       (Finset.mem_image_of_mem coordX hbE : b ∈ suppX E)⟩, hl⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem coordT haE, Finset.mem_image_of_mem coordY hbE⟩, ?_⟩⟩
    unfold coordT coordY; dsimp; linarith
  · intro pq₁ hpq₁ pq₂ hpq₂ hEq
    rw [Finset.mem_coe] at hpq₁ hpq₂
    rcases pq₁ with ⟨⟨a₁, s₁⟩, ⟨b₁, s₁'⟩⟩
    rcases pq₂ with ⟨⟨a₂, s₂⟩, ⟨b₂, s₂'⟩⟩
    have hs1 : s₁ = s₁' := (Finset.mem_filter.mp (Finset.mem_filter.mp hpq₁).1).2
    have hs2 : s₂ = s₂' := (Finset.mem_filter.mp (Finset.mem_filter.mp hpq₂).1).2
    simp only [Prod.mk.injEq, coordT, coordY] at hEq
    have ha : a₁ = a₂ := hEq.1.1
    have hb : b₁ = b₂ := hEq.1.2
    have hs' : s₁' = s₂' := by linarith [hEq.2.2, hb]
    have hs : s₁ = s₂ := by linarith
    exact Prod.ext (Prod.ext ha hs) (Prod.ext hb hs')

lemma pathCount2_le_marg (E : Finset (ℤ × ℤ)) (v : ℤ) :
    pathCount2 E v ≤ margR2 E v * margQ2 E v := by
  unfold pathCount2 margR2 margQ2
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn
    (fun pq => ((pq.1.2, pq.2.2), (coordT pq.2, coordY pq.1))) ?_ ?_
  · intro pq hpq
    rw [Finset.mem_coe] at hpq ⊢
    rcases pq with ⟨⟨x, s⟩, ⟨x', c⟩⟩
    rcases Finset.mem_filter.mp hpq with ⟨hpq2, hl⟩
    rcases Finset.mem_filter.mp hpq2 with ⟨hpqP, hxEq⟩
    rcases Finset.mem_product.mp hpqP with ⟨hsE, hcE⟩
    unfold label2 at hl
    dsimp at hxEq hl ⊢
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨(Finset.mem_image_of_mem coordS hsE : s ∈ suppS E),
       (Finset.mem_image_of_mem coordS hcE : c ∈ suppS E)⟩, hl⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem coordT hcE, Finset.mem_image_of_mem coordY hsE⟩, ?_⟩⟩
    unfold coordT coordY; dsimp; linarith
  · intro pq₁ hpq₁ pq₂ hpq₂ hEq
    rw [Finset.mem_coe] at hpq₁ hpq₂
    rcases pq₁ with ⟨⟨x₁, s₁⟩, ⟨x₁', c₁⟩⟩
    rcases pq₂ with ⟨⟨x₂, s₂⟩, ⟨x₂', c₂⟩⟩
    have hx1 : x₁ = x₁' := (Finset.mem_filter.mp (Finset.mem_filter.mp hpq₁).1).2
    have hx2 : x₂ = x₂' := (Finset.mem_filter.mp (Finset.mem_filter.mp hpq₂).1).2
    simp only [Prod.mk.injEq, coordT, coordY] at hEq
    have hs : s₁ = s₂ := hEq.1.1
    have hc : c₁ = c₂ := hEq.1.2
    have hx : x₁ = x₂ := by linarith [hEq.2.2, hs]
    have hx' : x₁' = x₂' := by linarith
    exact Prod.ext (Prod.ext hx hs) (Prod.ext hx' hc)

lemma sum_margR1_le (E : Finset (ℤ × ℤ)) (B : Finset ℤ) :
    ∑ u ∈ B, margR1 E u ≤ (maxN E) ^ 2 := by
  calc
    ∑ u ∈ B, margR1 E u
        ≤ (suppX E ×ˢ suppX E).card := sum_card_fiber_le (suppX E ×ˢ suppX E) (fun ab => 2 * ab.2 - ab.1) B
    _ = (suppX E).card * (suppX E).card := Finset.card_product _ _
    _ ≤ maxN E * maxN E := Nat.mul_le_mul (suppX_card_le_maxN E) (suppX_card_le_maxN E)
    _ = (maxN E) ^ 2 := (sq _).symm

lemma sum_margQ1_le (E : Finset (ℤ × ℤ)) (B : Finset ℤ) :
    ∑ u ∈ B, margQ1 E u ≤ (maxN E) ^ 2 := by
  calc
    ∑ u ∈ B, margQ1 E u
        ≤ (suppT E ×ˢ suppY E).card := sum_card_fiber_le (suppT E ×ˢ suppY E) (fun ty => ty.1 - 2 * ty.2) B
    _ = (suppT E).card * (suppY E).card := Finset.card_product _ _
    _ ≤ maxN E * maxN E := Nat.mul_le_mul (suppT_card_le_maxN E) (suppY_card_le_maxN E)
    _ = (maxN E) ^ 2 := (sq _).symm

lemma sum_margR2_le (E : Finset (ℤ × ℤ)) (B : Finset ℤ) :
    ∑ v ∈ B, margR2 E v ≤ (maxN E) ^ 2 := by
  calc
    ∑ v ∈ B, margR2 E v
        ≤ (suppS E ×ˢ suppS E).card := sum_card_fiber_le (suppS E ×ˢ suppS E) (fun sc => 2 * sc.2 - sc.1) B
    _ = (suppS E).card * (suppS E).card := Finset.card_product _ _
    _ ≤ maxN E * maxN E := Nat.mul_le_mul (suppS_card_le_maxN E) (suppS_card_le_maxN E)
    _ = (maxN E) ^ 2 := (sq _).symm

lemma sum_margQ2_le (E : Finset (ℤ × ℤ)) (B : Finset ℤ) :
    ∑ v ∈ B, margQ2 E v ≤ (maxN E) ^ 2 := by
  calc
    ∑ v ∈ B, margQ2 E v
        ≤ (suppT E ×ˢ suppY E).card := sum_card_fiber_le (suppT E ×ˢ suppY E) (fun ty => ty.1 - ty.2) B
    _ = (suppT E).card * (suppY E).card := Finset.card_product _ _
    _ ≤ maxN E * maxN E := Nat.mul_le_mul (suppT_card_le_maxN E) (suppY_card_le_maxN E)
    _ = (maxN E) ^ 2 := (sq _).symm

/-! ## Section 5: Generic 5-Tail Path-Loss Lemma & Proof of Claim 1 -/

lemma card_eq_card_filter_add_not {α : Type*} (S : Finset α) (p : α → Prop) [DecidablePred p] :
    S.card = (S.filter p).card + (S.filter (fun x => ¬ p x)).card := by
  have h := Finset.sum_filter_add_sum_filter_not S p (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
  exact h.symm

lemma sum_le_add_of_subset_union {α : Type*} [DecidableEq α]
    {A B₁ B₂ : Finset α} (hsub : A ⊆ B₁ ∪ B₂) {g : α → ℝ} (hg : ∀ x, 0 ≤ g x) :
    ∑ x ∈ A, g x ≤ (∑ x ∈ B₁, g x) + ∑ x ∈ B₂, g x := by
  have hSplit : ∑ x ∈ (B₁ ∪ B₂) \ B₁, g x + ∑ x ∈ B₁, g x = ∑ x ∈ B₁ ∪ B₂, g x :=
    Finset.sum_sdiff (Finset.subset_union_left (s₁ := B₁) (s₂ := B₂))
  have hSub2 : (B₁ ∪ B₂) \ B₁ ⊆ B₂ := by
    intro x hx
    rcases Finset.mem_sdiff.mp hx with ⟨hU, hNot1⟩
    rcases Finset.mem_union.mp hU with h1 | h2
    · exact (hNot1 h1).elim
    · exact h2
  have h1 : ∑ x ∈ A, g x ≤ ∑ x ∈ B₁ ∪ B₂, g x :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hg x)
  have h2 : ∑ x ∈ (B₁ ∪ B₂) \ B₁, g x ≤ ∑ x ∈ B₂, g x :=
    Finset.sum_le_sum_of_subset_of_nonneg hSub2 (fun x _ _ => hg x)
  linarith

lemma scale_div_paramK {E : Finset (ℤ × ℤ)} (hE : E.Nonempty) :
    ((maxN E : ℝ) ^ 2 * Real.sqrt (maxN E)) / paramK E =
      (cardL E : ℝ) ^ 2 / (4096 * (maxN E : ℝ)) := by
  rw [paramK_eq hE]
  have hN : (0 : ℝ) < (maxN E : ℝ) := Nat.cast_pos.mpr (maxN_pos hE)
  have hL : (0 : ℝ) < (cardL E : ℝ) := Nat.cast_pos.mpr (cardL_pos hE)
  have hsq : Real.sqrt (maxN E) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hN)
  field_simp

lemma generic_five_tail_and_upper
    (U : Finset ℤ) (N : ℕ) (K : ℝ) (P r q : ℤ → ℕ)
    (hN : 0 < N) (hK : 0 < K)
    (hPN : ∀ u ∈ U, P u ≤ N)
    (hPrq : ∀ u ∈ U, P u ≤ r u * q u)
    (hrSum : ∀ B : Finset ℤ, ∑ u ∈ B, r u ≤ N ^ 2)
    (hqSum : ∀ B : Finset ℤ, ∑ u ∈ B, q u ≤ N ^ 2) :
    let Ret := U.filter (fun u =>
      Real.sqrt N / K ≤ (r u : ℝ) ∧
      (r u : ℝ) ≤ K * Real.sqrt N ∧
      Real.sqrt N / K ≤ (q u : ℝ) ∧
      (q u : ℝ) ≤ K * Real.sqrt N ∧
      (N : ℝ) / K ^ 2 ≤ (P u : ℝ))
    (Ret.card : ℝ) ≤ K * (N : ℝ) * Real.sqrt N ∧
    (∑ u ∈ U.filter (fun u => u ∉ Ret), (P u : ℝ)) ≤
      5 * ((N : ℝ) ^ 2 * Real.sqrt N) / K := by
  classical
  intro Ret
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsqN : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr hNR
  have hsqEq : Real.sqrt N * Real.sqrt N = (N : ℝ) := Real.mul_self_sqrt (le_of_lt hNR)
  let Win := U.filter (fun u =>
    Real.sqrt N / K ≤ (r u : ℝ) ∧
    (r u : ℝ) ≤ K * Real.sqrt N ∧
    Real.sqrt N / K ≤ (q u : ℝ) ∧
    (q u : ℝ) ≤ K * Real.sqrt N)
  have hWinCard : (Win.card : ℝ) ≤ K * (N : ℝ) * Real.sqrt N := by
    have h1 : (Win.card : ℝ) * (Real.sqrt N / K) ≤ ∑ u ∈ Win, (r u : ℝ) := by
      calc
        (Win.card : ℝ) * (Real.sqrt N / K)
            = ∑ _u ∈ Win, (Real.sqrt N / K) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ u ∈ Win, (r u : ℝ) :=
              Finset.sum_le_sum (fun u hu => (Finset.mem_filter.mp hu).2.1)
    have h2 : ∑ u ∈ Win, (r u : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast hrSum Win
    have h3 : (Win.card : ℝ) * (Real.sqrt N / K) ≤ (N : ℝ) ^ 2 := le_trans h1 h2
    have hmul : (Win.card : ℝ) * (Real.sqrt N / K) * (K * Real.sqrt N) ≤
        (N : ℝ) ^ 2 * (K * Real.sqrt N) :=
      mul_le_mul_of_nonneg_right h3 (by positivity)
    have hsimp : (Win.card : ℝ) * (Real.sqrt N / K) * (K * Real.sqrt N) =
        (Win.card : ℝ) * (N : ℝ) := by
      have hK0 : K ≠ 0 := ne_of_gt hK
      calc
        (Win.card : ℝ) * (Real.sqrt N / K) * (K * Real.sqrt N)
            = (Win.card : ℝ) * ((Real.sqrt N / K) * K) * Real.sqrt N := by ring
        _ = (Win.card : ℝ) * Real.sqrt N * Real.sqrt N := by rw [div_mul_cancel₀ _ hK0]
        _ = (Win.card : ℝ) * (Real.sqrt N * Real.sqrt N) := by ring
        _ = (Win.card : ℝ) * (N : ℝ) := by rw [hsqEq]
    rw [hsimp] at hmul
    have hrhs : (N : ℝ) ^ 2 * (K * Real.sqrt N) = (K * (N : ℝ) * Real.sqrt N) * (N : ℝ) := by ring
    rw [hrhs] at hmul
    exact le_of_mul_le_mul_right hmul hNR
  have hRetSub : Ret ⊆ Win := by
    intro u hu
    simp only [Ret, Win, Finset.mem_filter] at hu ⊢
    exact ⟨hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2.1⟩
  have hRetCard : (Ret.card : ℝ) ≤ K * (N : ℝ) * Real.sqrt N :=
    le_trans (Nat.cast_le.mpr (Finset.card_le_card hRetSub)) hWinCard
  refine ⟨hRetCard, ?_⟩
  let T₁ := U.filter (fun u => K * Real.sqrt N < (r u : ℝ))
  let T₂ := U.filter (fun u => K * Real.sqrt N < (q u : ℝ))
  let T₃ := U.filter (fun u => (r u : ℝ) < Real.sqrt N / K)
  let T₄ := U.filter (fun u => (q u : ℝ) < Real.sqrt N / K)
  let T₅ := Win.filter (fun u => (P u : ℝ) < (N : ℝ) / K ^ 2)
  have hCover : U.filter (fun u => u ∉ Ret) ⊆ (T₁ ∪ T₂) ∪ (T₃ ∪ (T₄ ∪ T₅)) := by
    intro u hu
    simp only [Finset.mem_filter] at hu
    rcases hu with ⟨huU, huNot⟩
    simp only [Finset.mem_union, T₁, T₂, T₃, T₄, T₅, Win, Ret, Finset.mem_filter] at huNot ⊢
    by_cases hr1 : Real.sqrt N / K ≤ (r u : ℝ)
    · by_cases hr2 : (r u : ℝ) ≤ K * Real.sqrt N
      · by_cases hq1 : Real.sqrt N / K ≤ (q u : ℝ)
        · by_cases hq2 : (q u : ℝ) ≤ K * Real.sqrt N
          · right; right; right
            refine ⟨⟨huU, hr1, hr2, hq1, hq2⟩, lt_of_not_ge (fun hp => ?_)⟩
            exact huNot ⟨huU, hr1, hr2, hq1, hq2, hp⟩
          · left; right; exact ⟨huU, lt_of_not_ge hq2⟩
        · right; right; left; exact ⟨huU, lt_of_not_ge hq1⟩
      · left; left; exact ⟨huU, lt_of_not_ge hr2⟩
    · right; left; exact ⟨huU, lt_of_not_ge hr1⟩
  have hg0 : ∀ u : ℤ, (0 : ℝ) ≤ (P u : ℝ) := fun u => Nat.cast_nonneg _
  have hSplit :
      ∑ u ∈ U.filter (fun u => u ∉ Ret), (P u : ℝ) ≤
        (∑ u ∈ T₁, (P u : ℝ)) + (∑ u ∈ T₂, (P u : ℝ)) +
        (∑ u ∈ T₃, (P u : ℝ)) + (∑ u ∈ T₄, (P u : ℝ)) + (∑ u ∈ T₅, (P u : ℝ)) := by
    have s1 := sum_le_add_of_subset_union hCover hg0
    have s2 := sum_le_add_of_subset_union (Finset.Subset.refl (T₁ ∪ T₂)) hg0
    have s3 := sum_le_add_of_subset_union (Finset.Subset.refl (T₃ ∪ (T₄ ∪ T₅))) hg0
    have s4 := sum_le_add_of_subset_union (Finset.Subset.refl (T₄ ∪ T₅)) hg0
    linarith
  let Bnd : ℝ := ((N : ℝ) ^ 2 * Real.sqrt N) / K
  have hBndEq : Bnd * (K * Real.sqrt N) = (N : ℝ) ^ 3 := by
    dsimp [Bnd]
    have hK0 : K ≠ 0 := ne_of_gt hK
    calc
      ((N : ℝ) ^ 2 * Real.sqrt N / K) * (K * Real.sqrt N)
          = (N : ℝ) ^ 2 * Real.sqrt N * ((1 / K) * K) * Real.sqrt N := by ring
      _ = (N : ℝ) ^ 2 * (Real.sqrt N * Real.sqrt N) := by rw [one_div_mul_cancel hK0]; ring
      _ = (N : ℝ) ^ 3 := by rw [hsqEq]; ring
  have hT1 : ∑ u ∈ T₁, (P u : ℝ) ≤ Bnd := by
    have hmul : (∑ u ∈ T₁, (P u : ℝ)) * (K * Real.sqrt N) ≤ (N : ℝ) * ∑ u ∈ T₁, (r u : ℝ) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_le_sum (fun u hu => ?_)
      have hu' := Finset.mem_filter.mp hu
      exact mul_le_mul (Nat.cast_le.mpr (hPN u hu'.1)) (le_of_lt hu'.2) (by positivity) (by positivity)
    have hrB : ∑ u ∈ T₁, (r u : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast hrSum T₁
    have hmul2 : (∑ u ∈ T₁, (P u : ℝ)) * (K * Real.sqrt N) ≤ Bnd * (K * Real.sqrt N) := by
      rw [hBndEq]; nlinarith
    exact le_of_mul_le_mul_right hmul2 (by positivity)
  have hT2 : ∑ u ∈ T₂, (P u : ℝ) ≤ Bnd := by
    have hmul : (∑ u ∈ T₂, (P u : ℝ)) * (K * Real.sqrt N) ≤ (N : ℝ) * ∑ u ∈ T₂, (q u : ℝ) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_le_sum (fun u hu => ?_)
      have hu' := Finset.mem_filter.mp hu
      exact mul_le_mul (Nat.cast_le.mpr (hPN u hu'.1)) (le_of_lt hu'.2) (by positivity) (by positivity)
    have hqB : ∑ u ∈ T₂, (q u : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast hqSum T₂
    have hmul2 : (∑ u ∈ T₂, (P u : ℝ)) * (K * Real.sqrt N) ≤ Bnd * (K * Real.sqrt N) := by
      rw [hBndEq]; nlinarith
    exact le_of_mul_le_mul_right hmul2 (by positivity)
  have hT3 : ∑ u ∈ T₃, (P u : ℝ) ≤ Bnd := by
    calc
      ∑ u ∈ T₃, (P u : ℝ) ≤ ∑ u ∈ T₃, (Real.sqrt N / K) * (q u : ℝ) := by
        refine Finset.sum_le_sum (fun u hu => ?_)
        have hu' := Finset.mem_filter.mp hu
        have hp : (P u : ℝ) ≤ (r u : ℝ) * (q u : ℝ) := by exact_mod_cast hPrq u hu'.1
        exact le_trans hp (mul_le_mul_of_nonneg_right (le_of_lt hu'.2) (Nat.cast_nonneg _))
      _ = (Real.sqrt N / K) * ∑ u ∈ T₃, (q u : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ (Real.sqrt N / K) * (N : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hqSum T₃) (by positivity)
      _ = Bnd := by dsimp [Bnd]; ring
  have hT4 : ∑ u ∈ T₄, (P u : ℝ) ≤ Bnd := by
    calc
      ∑ u ∈ T₄, (P u : ℝ) ≤ ∑ u ∈ T₄, (r u : ℝ) * (Real.sqrt N / K) := by
        refine Finset.sum_le_sum (fun u hu => ?_)
        have hu' := Finset.mem_filter.mp hu
        have hp : (P u : ℝ) ≤ (r u : ℝ) * (q u : ℝ) := by exact_mod_cast hPrq u hu'.1
        exact le_trans hp (mul_le_mul_of_nonneg_left (le_of_lt hu'.2) (Nat.cast_nonneg _))
      _ = (∑ u ∈ T₄, (r u : ℝ)) * (Real.sqrt N / K) := by rw [← Finset.sum_mul]
      _ ≤ (N : ℝ) ^ 2 * (Real.sqrt N / K) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hrSum T₄) (by positivity)
      _ = Bnd := by dsimp [Bnd]; ring
  have hT5 : ∑ u ∈ T₅, (P u : ℝ) ≤ Bnd := by
    calc
      ∑ u ∈ T₅, (P u : ℝ) ≤ ∑ _u ∈ T₅, ((N : ℝ) / K ^ 2) :=
        Finset.sum_le_sum (fun u hu => le_of_lt (Finset.mem_filter.mp hu).2)
      _ = (T₅.card : ℝ) * ((N : ℝ) / K ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Win.card : ℝ) * ((N : ℝ) / K ^ 2) :=
            mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ Win))) (by positivity)
      _ ≤ (K * (N : ℝ) * Real.sqrt N) * ((N : ℝ) / K ^ 2) :=
            mul_le_mul_of_nonneg_right hWinCard (by positivity)
      _ = Bnd := by
            dsimp [Bnd]
            have hK0 : K ≠ 0 := ne_of_gt hK
            field_simp
  have hSum5 : 5 * ((N : ℝ) ^ 2 * Real.sqrt N) / K = 5 * Bnd := by dsimp [Bnd]; ring
  linarith

/-! ## Section 6: Claim 1, Lost-Path Card Bounds, and Poor-Ordinate Edge Deletion -/

lemma lostPaths1_card_le {E : Finset (ℤ × ℤ)} (hE : E.Nonempty)
    (hInj : Set.InjOn coordD (E : Set (ℤ × ℤ))) :
    (((paths1 E).filter (fun pq => label1 pq ∉ retainedW E)).card : ℝ) ≤
      5 * (cardL E : ℝ) ^ 2 / (4096 * (maxN E : ℝ)) := by
  have h5 := (generic_five_tail_and_upper
    ((paths1 E).image label1) (maxN E) (paramK E) (pathCount1 E) (margR1 E) (margQ1 E)
    (maxN_pos hE) (paramK_pos hE)
    (fun u _ => pathCount1_le_maxN hInj u)
    (fun u _ => pathCount1_le_marg E u)
    (sum_margR1_le E) (sum_margQ1_le E)).2
  let Lost := (paths1 E).filter (fun pq => label1 pq ∉ retainedW E)
  have hLostEq :
      Lost.card ≤ ∑ u ∈ ((paths1 E).image label1).filter (fun u => u ∉ retainedW E), pathCount1 E u := by
    rw [card_eq_sum_card_fiber Lost label1]
    have hSub : Lost.image label1 ⊆ ((paths1 E).image label1).filter (fun u => u ∉ retainedW E) := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨pq, hpq, rfl⟩
      rcases Finset.mem_filter.mp hpq with ⟨hpq1, hpqNot⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem label1 hpq1, hpqNot⟩
    refine le_trans (Finset.sum_le_sum (fun u _ => ?_))
      (Finset.sum_le_sum_of_subset hSub)
    unfold pathCount1
    exact Finset.card_le_card (fun pq hpq => by
      rcases Finset.mem_filter.mp hpq with ⟨hpqL, hEq⟩
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpqL).1, hEq⟩)
  have hLostEqR :
      (Lost.card : ℝ) ≤
        ∑ u ∈ ((paths1 E).image label1).filter (fun u => u ∉ retainedW E), (pathCount1 E u : ℝ) := by
    exact_mod_cast hLostEq
  have h5' :
      ∑ u ∈ ((paths1 E).image label1).filter (fun u => u ∉ retainedW E), (pathCount1 E u : ℝ) ≤
        5 * ((maxN E : ℝ) ^ 2 * Real.sqrt (maxN E)) / paramK E := by
    convert h5 using 2
    ext u
    simp only [Finset.mem_filter, retainedW]
  have hLostR : (Lost.card : ℝ) ≤
      5 * ((maxN E : ℝ) ^ 2 * Real.sqrt (maxN E)) / paramK E :=
    le_trans hLostEqR h5'
  have hScale := scale_div_paramK hE
  calc
    (Lost.card : ℝ) ≤ 5 * (((maxN E : ℝ) ^ 2 * Real.sqrt (maxN E)) / paramK E) := by
      rw [← mul_div_assoc]; exact hLostR
    _ = 5 * ((cardL E : ℝ) ^ 2 / (4096 * (maxN E : ℝ))) := by rw [hScale]
    _ = 5 * (cardL E : ℝ) ^ 2 / (4096 * (maxN E : ℝ)) := by ring

lemma lostPaths2_card_le {E : Finset (ℤ × ℤ)} (hE : E.Nonempty)
    (hInj : Set.InjOn coordD (E : Set (ℤ × ℤ))) :
    (((paths2 E).filter (fun pq => label2 pq ∉ retainedZ E)).card : ℝ) ≤
      5 * (cardL E : ℝ) ^ 2 / (4096 * (maxN E : ℝ)) := by
  have h5 := (generic_five_tail_and_upper
    ((paths2 E).image label2) (maxN E) (paramK E) (pathCount2 E) (margR2 E) (margQ2 E)
    (maxN_pos hE) (paramK_pos hE)
    (fun v _ => pathCount2_le_maxN hInj v)
    (fun v _ => pathCount2_le_marg E v)
    (sum_margR2_le E) (sum_margQ2_le E)).2
  let Lost := (paths2 E).filter (fun pq => label2 pq ∉ retainedZ E)
  have hLostEq :
      Lost.card ≤ ∑ v ∈ ((paths2 E).image label2).filter (fun v => v ∉ retainedZ E), pathCount2 E v := by
    rw [card_eq_sum_card_fiber Lost label2]
    have hSub : Lost.image label2 ⊆ ((paths2 E).image label2).filter (fun v => v ∉ retainedZ E) := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨pq, hpq, rfl⟩
      rcases Finset.mem_filter.mp hpq with ⟨hpq2, hpqNot⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem label2 hpq2, hpqNot⟩
    refine le_trans (Finset.sum_le_sum (fun v _ => ?_))
      (Finset.sum_le_sum_of_subset hSub)
    unfold pathCount2
    exact Finset.card_le_card (fun pq hpq => by
      rcases Finset.mem_filter.mp hpq with ⟨hpqL, hEq⟩
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpqL).1, hEq⟩)
  have hLostEqR :
      (Lost.card : ℝ) ≤
        ∑ v ∈ ((paths2 E).image label2).filter (fun v => v ∉ retainedZ E), (pathCount2 E v : ℝ) := by
    exact_mod_cast hLostEq
  have h5' :
      ∑ v ∈ ((paths2 E).image label2).filter (fun v => v ∉ retainedZ E), (pathCount2 E v : ℝ) ≤
        5 * ((maxN E : ℝ) ^ 2 * Real.sqrt (maxN E)) / paramK E := by
    convert h5 using 2
    ext v
    simp only [Finset.mem_filter, retainedZ]
  have hLostR : (Lost.card : ℝ) ≤
      5 * ((maxN E : ℝ) ^ 2 * Real.sqrt (maxN E)) / paramK E :=
    le_trans hLostEqR h5'
  have hScale := scale_div_paramK hE
  calc
    (Lost.card : ℝ) ≤ 5 * (((maxN E : ℝ) ^ 2 * Real.sqrt (maxN E)) / paramK E) := by
      rw [← mul_div_assoc]; exact hLostR
    _ = 5 * ((cardL E : ℝ) ^ 2 / (4096 * (maxN E : ℝ))) := by rw [hScale]
    _ = 5 * (cardL E : ℝ) ^ 2 / (4096 * (maxN E : ℝ)) := by ring

/-- **Claim 1 of `KT4-blind-review.md`:** Both retained sets `W` and `Z` have cardinality in
    `[L^2 / (2 * N^2), K * N^(3/2)]`. -/
theorem kt4_claim1 {E : Finset (ℤ × ℤ)} (hE : E.Nonempty)
    (hInj : Set.InjOn coordD (E : Set (ℤ × ℤ))) :
    (cardL E : ℝ) ^ 2 / (2 * (maxN E : ℝ) ^ 2) ≤ ((retainedW E).card : ℝ) ∧
    ((retainedW E).card : ℝ) ≤ paramK E * (maxN E : ℝ) ^ ((3 : ℝ) / 2) ∧
    (cardL E : ℝ) ^ 2 / (2 * (maxN E : ℝ) ^ 2) ≤ ((retainedZ E).card : ℝ) ∧
    ((retainedZ E).card : ℝ) ≤ paramK E * (maxN E : ℝ) ^ ((3 : ℝ) / 2) := by
  have hNR : (0 : ℝ) < (maxN E : ℝ) := Nat.cast_pos.mpr (maxN_pos hE)
  have hN32 : (maxN E : ℝ) * Real.sqrt (maxN E) = (maxN E : ℝ) ^ ((3 : ℝ) / 2) := by
    calc
      (maxN E : ℝ) * Real.sqrt (maxN E)
          = (maxN E : ℝ) ^ (1 : ℝ) * (maxN E : ℝ) ^ ((1 : ℝ) / 2) := by
              rw [Real.rpow_one, Real.sqrt_eq_rpow]
      _ = (maxN E : ℝ) ^ ((1 : ℝ) + (1 : ℝ) / 2) := (Real.rpow_add hNR _ _).symm
      _ = (maxN E : ℝ) ^ ((3 : ℝ) / 2) := by norm_num
  have hWUp0 := (generic_five_tail_and_upper
    ((paths1 E).image label1) (maxN E) (paramK E) (pathCount1 E) (margR1 E) (margQ1 E)
    (maxN_pos hE) (paramK_pos hE)
    (fun u _ => pathCount1_le_maxN hInj u)
    (fun u _ => pathCount1_le_marg E u)
    (sum_margR1_le E) (sum_margQ1_le E)).1
  have hWUp : ((retainedW E).card : ℝ) ≤ paramK E * (maxN E : ℝ) ^ ((3 : ℝ) / 2) := by
    calc
      ((retainedW E).card : ℝ) ≤ paramK E * (maxN E : ℝ) * Real.sqrt (maxN E) := hWUp0
      _ = paramK E * ((maxN E : ℝ) * Real.sqrt (maxN E)) := by ring
      _ = paramK E * (maxN E : ℝ) ^ ((3 : ℝ) / 2) := by rw [hN32]
  have hZUp0 := (generic_five_tail_and_upper
    ((paths2 E).image label2) (maxN E) (paramK E) (pathCount2 E) (margR2 E) (margQ2 E)
    (maxN_pos hE) (paramK_pos hE)
    (fun v _ => pathCount2_le_maxN hInj v)
    (fun v _ => pathCount2_le_marg E v)
    (sum_margR2_le E) (sum_margQ2_le E)).1
  have hZUp : ((retainedZ E).card : ℝ) ≤ paramK E * (maxN E : ℝ) ^ ((3 : ℝ) / 2) := by
    calc
      ((retainedZ E).card : ℝ) ≤ paramK E * (maxN E : ℝ) * Real.sqrt (maxN E) := hZUp0
      _ = paramK E * ((maxN E : ℝ) * Real.sqrt (maxN E)) := by ring
      _ = paramK E * (maxN E : ℝ) ^ ((3 : ℝ) / 2) := by rw [hN32]
  have hWLo : (cardL E : ℝ) ^ 2 / (2 * (maxN E : ℝ) ^ 2) ≤ ((retainedW E).card : ℝ) := by
    let Keep1 := (paths1 E).filter (fun pq => label1 pq ∈ retainedW E)
    let Lost1 := (paths1 E).filter (fun pq => label1 pq ∉ retainedW E)
    have hPart : (paths1 E).card = Keep1.card + Lost1.card :=
      card_eq_card_filter_add_not (paths1 E) (fun pq => label1 pq ∈ retainedW E)
    have hKeepLe : Keep1.card ≤ (retainedW E).card * maxN E := by
      calc
        Keep1.card ≤ ∑ u ∈ retainedW E, (Keep1.filter (fun pq => label1 pq = u)).card := by
          rw [card_eq_sum_card_fiber Keep1 label1]
          refine Finset.sum_le_sum_of_subset (fun u hu => ?_)
          rcases Finset.mem_image.mp hu with ⟨pq, hpq, rfl⟩
          exact (Finset.mem_filter.mp hpq).2
        _ ≤ ∑ u ∈ retainedW E, pathCount1 E u := by
              refine Finset.sum_le_sum (fun u _ => Finset.card_le_card (fun pq hpq => ?_))
              rcases Finset.mem_filter.mp hpq with ⟨hpqK, hEq⟩
              exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpqK).1, hEq⟩
        _ ≤ ∑ _u ∈ retainedW E, maxN E :=
              Finset.sum_le_sum (fun u _ => pathCount1_le_maxN hInj u)
        _ = (retainedW E).card * maxN E := by rw [Finset.sum_const, smul_eq_mul]
    have hCauchy := cardL_sq_le_maxN_mul_paths1 (Finset.Subset.refl E)
    have hLost := lostPaths1_card_le hE hInj
    have hPartR : ((paths1 E).card : ℝ) = (Keep1.card : ℝ) + (Lost1.card : ℝ) := by
      exact_mod_cast hPart
    have hKeepR : (Keep1.card : ℝ) ≤ ((retainedW E).card : ℝ) * (maxN E : ℝ) := by
      exact_mod_cast hKeepLe
    have hMulLost : (maxN E : ℝ) * (Lost1.card : ℝ) ≤ (5 / 4096) * (cardL E : ℝ) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hLost (le_of_lt hNR)
      have hsimp : (maxN E : ℝ) * (5 * (cardL E : ℝ) ^ 2 / (4096 * (maxN E : ℝ))) =
          (5 / 4096) * (cardL E : ℝ) ^ 2 := by
        have hN0 : (maxN E : ℝ) ≠ 0 := ne_of_gt hNR
        field_simp
      linarith
    have hMain : (cardL E : ℝ) ^ 2 ≤ 2 * (maxN E : ℝ) ^ 2 * ((retainedW E).card : ℝ) := by
      unfold cardL at *
      nlinarith
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hZLo : (cardL E : ℝ) ^ 2 / (2 * (maxN E : ℝ) ^ 2) ≤ ((retainedZ E).card : ℝ) := by
    let Keep2 := (paths2 E).filter (fun pq => label2 pq ∈ retainedZ E)
    let Lost2 := (paths2 E).filter (fun pq => label2 pq ∉ retainedZ E)
    have hPart : (paths2 E).card = Keep2.card + Lost2.card :=
      card_eq_card_filter_add_not (paths2 E) (fun pq => label2 pq ∈ retainedZ E)
    have hKeepLe : Keep2.card ≤ (retainedZ E).card * maxN E := by
      calc
        Keep2.card ≤ ∑ v ∈ retainedZ E, (Keep2.filter (fun pq => label2 pq = v)).card := by
          rw [card_eq_sum_card_fiber Keep2 label2]
          refine Finset.sum_le_sum_of_subset (fun v hv => ?_)
          rcases Finset.mem_image.mp hv with ⟨pq, hpq, rfl⟩
          exact (Finset.mem_filter.mp hpq).2
        _ ≤ ∑ v ∈ retainedZ E, pathCount2 E v := by
              refine Finset.sum_le_sum (fun v _ => Finset.card_le_card (fun pq hpq => ?_))
              rcases Finset.mem_filter.mp hpq with ⟨hpqK, hEq⟩
              exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpqK).1, hEq⟩
        _ ≤ ∑ _v ∈ retainedZ E, maxN E :=
              Finset.sum_le_sum (fun v _ => pathCount2_le_maxN hInj v)
        _ = (retainedZ E).card * maxN E := by rw [Finset.sum_const, smul_eq_mul]
    have hCauchy := cardL_sq_le_maxN_mul_paths2 (Finset.Subset.refl E)
    have hLost := lostPaths2_card_le hE hInj
    have hPartR : ((paths2 E).card : ℝ) = (Keep2.card : ℝ) + (Lost2.card : ℝ) := by
      exact_mod_cast hPart
    have hKeepR : (Keep2.card : ℝ) ≤ ((retainedZ E).card : ℝ) * (maxN E : ℝ) := by
      exact_mod_cast hKeepLe
    have hMulLost : (maxN E : ℝ) * (Lost2.card : ℝ) ≤ (5 / 4096) * (cardL E : ℝ) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hLost (le_of_lt hNR)
      have hsimp : (maxN E : ℝ) * (5 * (cardL E : ℝ) ^ 2 / (4096 * (maxN E : ℝ))) =
          (5 / 4096) * (cardL E : ℝ) ^ 2 := by
        have hN0 : (maxN E : ℝ) ≠ 0 := ne_of_gt hNR
        field_simp
      linarith
    have hMain : (cardL E : ℝ) ^ 2 ≤ 2 * (maxN E : ℝ) ^ 2 * ((retainedZ E).card : ℝ) := by
      unfold cardL at *
      nlinarith
    rw [div_le_iff₀ (by positivity)]
    linarith
  exact ⟨hWLo, hWUp, hZLo, hZUp⟩

/-! ## Section 7: Poor-Ordinate Deletion, Common Good Edges, & Claims 2–3 -/

def poorOrdW (E : Finset (ℤ × ℤ)) : Finset ℤ :=
  (suppY E).filter (fun y =>
    (((suppT E).filter (fun t => t - 2 * y ∈ retainedW E)).card : ℝ) <
      (maxN E : ℝ) / (paramK E) ^ 2)

def poorOrdZ (E : Finset (ℤ × ℤ)) : Finset ℤ :=
  (suppY E).filter (fun y =>
    (((suppT E).filter (fun t => t - y ∈ retainedZ E)).card : ℝ) <
      (maxN E : ℝ) / (paramK E) ^ 2)

def poorEdgesW (E : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  E.filter (fun e => coordY e ∈ poorOrdW E)

def poorEdgesZ (E : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  E.filter (fun e => coordY e ∈ poorOrdZ E)

lemma poorEdgesW_card_le {E : Finset (ℤ × ℤ)} (hE : E.Nonempty)
    (hInj : Set.InjOn coordD (E : Set (ℤ × ℤ))) :
    ((poorEdgesW E).card : ℝ) ≤ (3 / 64) * (cardL E : ℝ) := by
  have hNR : (0 : ℝ) < (maxN E : ℝ) := Nat.cast_pos.mpr (maxN_pos hE)
  have hLR : (0 : ℝ) < (cardL E : ℝ) := Nat.cast_pos.mpr (cardL_pos hE)
  have hKP : 0 < paramK E := paramK_pos hE
  let A := poorEdgesW E
  let Keep := (paths1 A).filter (fun pq => label1 pq ∈ retainedW E)
  let Drop := (paths1 A).filter (fun pq => label1 pq ∉ retainedW E)
  have hPart : (paths1 A).card = Keep.card + Drop.card :=
    card_eq_card_filter_add_not (paths1 A) (fun pq => label1 pq ∈ retainedW E)
  have hDropSub : Drop ⊆ (paths1 E).filter (fun pq => label1 pq ∉ retainedW E) := by
    intro pq hpq
    rcases Finset.mem_filter.mp hpq with ⟨hpqA, hNot⟩
    rcases Finset.mem_filter.mp hpqA with ⟨hpqProd, hEq⟩
    rcases Finset.mem_product.mp hpqProd with ⟨h1, h2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp h1).1, (Finset.mem_filter.mp h2).1⟩, hEq⟩, hNot⟩
  have hDropLe : (Drop.card : ℝ) ≤ 5 * (cardL E : ℝ) ^ 2 / (4096 * (maxN E : ℝ)) :=
    le_trans (Nat.cast_le.mpr (Finset.card_le_card hDropSub)) (lostPaths1_card_le hE hInj)
  let Pairs := (suppT E ×ˢ poorOrdW E).filter (fun ty => ty.1 - 2 * ty.2 ∈ retainedW E)
  have hPairsCard : (Pairs.card : ℝ) ≤ (maxN E : ℝ) ^ 2 / (paramK E) ^ 2 := by
    have hEq := card_filter_product_snd (suppT E) (poorOrdW E) (fun t y => t - 2 * y ∈ retainedW E)
    have hEqR : (Pairs.card : ℝ) =
        ∑ y ∈ poorOrdW E, (((suppT E).filter (fun t => t - 2 * y ∈ retainedW E)).card : ℝ) := by
      exact_mod_cast hEq
    rw [hEqR]
    calc
      ∑ y ∈ poorOrdW E, (((suppT E).filter (fun t => t - 2 * y ∈ retainedW E)).card : ℝ)
          ≤ ∑ _y ∈ poorOrdW E, ((maxN E : ℝ) / (paramK E) ^ 2) :=
            Finset.sum_le_sum (fun y hy => le_of_lt (Finset.mem_filter.mp hy).2)
      _ = ((poorOrdW E).card : ℝ) * ((maxN E : ℝ) / (paramK E) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (maxN E : ℝ) * ((maxN E : ℝ) / (paramK E) ^ 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact Nat.cast_le.mpr (le_trans (Finset.card_le_card (Finset.filter_subset _ _))
              (suppY_card_le_maxN E))
      _ = (maxN E : ℝ) ^ 2 / (paramK E) ^ 2 := by ring
  let φ : (ℤ × ℤ) × (ℤ × ℤ) → ℤ × ℤ := fun pq => (coordT pq.1, coordY pq.2)
  have hKeepLe : (Keep.card : ℝ) ≤ (cardL E : ℝ) ^ 2 / (4096 * (maxN E : ℝ)) := by
    have hFib : Keep.card ≤ ∑ ty ∈ Pairs, (Keep.filter (fun pq => φ pq = ty)).card := by
      rw [card_eq_sum_card_fiber Keep φ]
      refine Finset.sum_le_sum_of_subset (fun ty hty => ?_)
      rcases Finset.mem_image.mp hty with ⟨pq, hpq, rfl⟩
      rcases Finset.mem_filter.mp hpq with ⟨hpqA, hRet⟩
      rcases Finset.mem_filter.mp hpqA with ⟨hpqProd, hEqS⟩
      rcases Finset.mem_product.mp hpqProd with ⟨hp1, hp2⟩
      have he1E : pq.1 ∈ E := (Finset.mem_filter.mp hp1).1
      have hy2P : coordY pq.2 ∈ poorOrdW E := (Finset.mem_filter.mp hp2).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_image_of_mem coordT he1E, hy2P⟩, ?_⟩
      have hId : coordT pq.1 - 2 * coordY pq.2 = label1 pq := by
        unfold coordT coordY label1; linarith [hEqS]
      rw [hId]; exact hRet
    have hEach : ∀ ty ∈ Pairs,
        ((Keep.filter (fun pq => φ pq = ty)).card : ℝ) ≤ paramK E * Real.sqrt (maxN E) := by
      intro ty hty
      have hRetU : ty.1 - 2 * ty.2 ∈ retainedW E := (Finset.mem_filter.mp hty).2
      have hMargCap : (margR1 E (ty.1 - 2 * ty.2) : ℝ) ≤ paramK E * Real.sqrt (maxN E) :=
        (Finset.mem_filter.mp hRetU).2.2.1
      refine le_trans (Nat.cast_le.mpr ?_) hMargCap
      unfold margR1
      refine Finset.card_le_card_of_injOn (fun pq => (pq.1.1, pq.2.1)) ?_ ?_
      · intro pq hpq
        rw [Finset.mem_coe] at hpq ⊢
        rcases Finset.mem_filter.mp hpq with ⟨hpqK, hφ⟩
        rcases Finset.mem_filter.mp hpqK with ⟨hpqA, _⟩
        rcases Finset.mem_filter.mp hpqA with ⟨hpqProd, hEqS⟩
        rcases Finset.mem_product.mp hpqProd with ⟨hp1, hp2⟩
        have he1E : pq.1 ∈ E := (Finset.mem_filter.mp hp1).1
        have he2E : pq.2 ∈ E := (Finset.mem_filter.mp hp2).1
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨(Finset.mem_image_of_mem coordX he1E : pq.1.1 ∈ suppX E),
           (Finset.mem_image_of_mem coordX he2E : pq.2.1 ∈ suppX E)⟩, ?_⟩
        have ht1 : coordT pq.1 = ty.1 := (Prod.mk.inj hφ).1
        have hy2 : coordY pq.2 = ty.2 := (Prod.mk.inj hφ).2
        unfold coordT at ht1
        unfold coordY at hy2
        linarith [hEqS, ht1, hy2]
      · intro pq₁ hpq₁ pq₂ hpq₂ hEqX
        simp only [Finset.mem_coe, Finset.mem_filter] at hpq₁ hpq₂
        rcases pq₁ with ⟨⟨a₁, s₁⟩, ⟨b₁, s₁'⟩⟩
        rcases pq₂ with ⟨⟨a₂, s₂⟩, ⟨b₂, s₂'⟩⟩
        have hs1 : s₁ = s₁' := (Finset.mem_filter.mp (Finset.mem_filter.mp hpq₁.1).1).2
        have hs2 : s₂ = s₂' := (Finset.mem_filter.mp (Finset.mem_filter.mp hpq₂.1).1).2
        have hy1 : s₁' - b₁ = ty.2 := (Prod.mk.inj hpq₁.2).2
        have hy2 : s₂' - b₂ = ty.2 := (Prod.mk.inj hpq₂.2).2
        have ha : a₁ = a₂ := (Prod.mk.inj hEqX).1
        have hb : b₁ = b₂ := (Prod.mk.inj hEqX).2
        have hs' : s₁' = s₂' := by linarith [hy1, hy2, hb]
        have hs : s₁ = s₂ := by linarith [hs1, hs2, hs']
        exact Prod.ext (Prod.ext ha hs) (Prod.ext hb hs')
    calc
      (Keep.card : ℝ) ≤ ∑ ty ∈ Pairs, ((Keep.filter (fun pq => φ pq = ty)).card : ℝ) := by
        exact_mod_cast hFib
      _ ≤ ∑ _ty ∈ Pairs, (paramK E * Real.sqrt (maxN E)) := Finset.sum_le_sum hEach
      _ = (Pairs.card : ℝ) * (paramK E * Real.sqrt (maxN E)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((maxN E : ℝ) ^ 2 / (paramK E) ^ 2) * (paramK E * Real.sqrt (maxN E)) :=
            mul_le_mul_of_nonneg_right hPairsCard (by positivity)
      _ = ((maxN E : ℝ) ^ 2 * Real.sqrt (maxN E)) / paramK E := by
            have hK0 : paramK E ≠ 0 := ne_of_gt hKP
            field_simp
      _ = (cardL E : ℝ) ^ 2 / (4096 * (maxN E : ℝ)) := scale_div_paramK hE
  have hCauchy : (A.card : ℝ) ^ 2 ≤ (maxN E : ℝ) * ((paths1 A).card : ℝ) :=
    cardL_sq_le_maxN_mul_paths1 (Finset.filter_subset (fun e => coordY e ∈ poorOrdW E) E)
  have hPartR : ((paths1 A).card : ℝ) = (Keep.card : ℝ) + (Drop.card : ℝ) := by
    exact_mod_cast hPart
  have hPathsLe : ((paths1 A).card : ℝ) ≤ 6 * (cardL E : ℝ) ^ 2 / (4096 * (maxN E : ℝ)) := by
    have hAdd : (cardL E : ℝ) ^ 2 / (4096 * (maxN E : ℝ)) +
        5 * (cardL E : ℝ) ^ 2 / (4096 * (maxN E : ℝ)) =
        6 * (cardL E : ℝ) ^ 2 / (4096 * (maxN E : ℝ)) := by ring
    linarith
  have hSq : (A.card : ℝ) ^ 2 ≤ ((3 / 64) * (cardL E : ℝ)) ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hPathsLe (le_of_lt hNR)
    have hsimp : (maxN E : ℝ) * (6 * (cardL E : ℝ) ^ 2 / (4096 * (maxN E : ℝ))) =
        (6 / 4096) * (cardL E : ℝ) ^ 2 := by
      have hN0 : (maxN E : ℝ) ≠ 0 := ne_of_gt hNR
      field_simp
    have h1 : (A.card : ℝ) ^ 2 ≤ (6 / 4096) * (cardL E : ℝ) ^ 2 := by linarith
    have h2 : (6 / 4096) * (cardL E : ℝ) ^ 2 ≤ ((3 / 64) * (cardL E : ℝ)) ^ 2 := by nlinarith
    exact le_trans h1 h2
  have hA0 : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
  by_contra hgt
  nlinarith

lemma poorEdgesZ_card_le {E : Finset (ℤ × ℤ)} (hE : E.Nonempty)
    (hInj : Set.InjOn coordD (E : Set (ℤ × ℤ))) :
    ((poorEdgesZ E).card : ℝ) ≤ (3 / 64) * (cardL E : ℝ) := by
  have hNR : (0 : ℝ) < (maxN E : ℝ) := Nat.cast_pos.mpr (maxN_pos hE)
  have hLR : (0 : ℝ) < (cardL E : ℝ) := Nat.cast_pos.mpr (cardL_pos hE)
  have hKP : 0 < paramK E := paramK_pos hE
  let A := poorEdgesZ E
  let Keep := (paths2 A).filter (fun pq => label2 pq ∈ retainedZ E)
  let Drop := (paths2 A).filter (fun pq => label2 pq ∉ retainedZ E)
  have hPart : (paths2 A).card = Keep.card + Drop.card :=
    card_eq_card_filter_add_not (paths2 A) (fun pq => label2 pq ∈ retainedZ E)
  have hDropSub : Drop ⊆ (paths2 E).filter (fun pq => label2 pq ∉ retainedZ E) := by
    intro pq hpq
    rcases Finset.mem_filter.mp hpq with ⟨hpqA, hNot⟩
    rcases Finset.mem_filter.mp hpqA with ⟨hpqProd, hEq⟩
    rcases Finset.mem_product.mp hpqProd with ⟨h1, h2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp h1).1, (Finset.mem_filter.mp h2).1⟩, hEq⟩, hNot⟩
  have hDropLe : (Drop.card : ℝ) ≤ 5 * (cardL E : ℝ) ^ 2 / (4096 * (maxN E : ℝ)) :=
    le_trans (Nat.cast_le.mpr (Finset.card_le_card hDropSub)) (lostPaths2_card_le hE hInj)
  let Pairs := (suppT E ×ˢ poorOrdZ E).filter (fun ty => ty.1 - ty.2 ∈ retainedZ E)
  have hPairsCard : (Pairs.card : ℝ) ≤ (maxN E : ℝ) ^ 2 / (paramK E) ^ 2 := by
    have hEq := card_filter_product_snd (suppT E) (poorOrdZ E) (fun t y => t - y ∈ retainedZ E)
    have hEqR : (Pairs.card : ℝ) =
        ∑ y ∈ poorOrdZ E, (((suppT E).filter (fun t => t - y ∈ retainedZ E)).card : ℝ) := by
      exact_mod_cast hEq
    rw [hEqR]
    calc
      ∑ y ∈ poorOrdZ E, (((suppT E).filter (fun t => t - y ∈ retainedZ E)).card : ℝ)
          ≤ ∑ _y ∈ poorOrdZ E, ((maxN E : ℝ) / (paramK E) ^ 2) :=
            Finset.sum_le_sum (fun y hy => le_of_lt (Finset.mem_filter.mp hy).2)
      _ = ((poorOrdZ E).card : ℝ) * ((maxN E : ℝ) / (paramK E) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (maxN E : ℝ) * ((maxN E : ℝ) / (paramK E) ^ 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact Nat.cast_le.mpr (le_trans (Finset.card_le_card (Finset.filter_subset _ _))
              (suppY_card_le_maxN E))
      _ = (maxN E : ℝ) ^ 2 / (paramK E) ^ 2 := by ring
  let φ : (ℤ × ℤ) × (ℤ × ℤ) → ℤ × ℤ := fun pq => (coordT pq.2, coordY pq.1)
  have hKeepLe : (Keep.card : ℝ) ≤ (cardL E : ℝ) ^ 2 / (4096 * (maxN E : ℝ)) := by
    have hFib : Keep.card ≤ ∑ ty ∈ Pairs, (Keep.filter (fun pq => φ pq = ty)).card := by
      rw [card_eq_sum_card_fiber Keep φ]
      refine Finset.sum_le_sum_of_subset (fun ty hty => ?_)
      rcases Finset.mem_image.mp hty with ⟨pq, hpq, rfl⟩
      rcases Finset.mem_filter.mp hpq with ⟨hpqA, hRet⟩
      rcases Finset.mem_filter.mp hpqA with ⟨hpqProd, hEqX⟩
      rcases Finset.mem_product.mp hpqProd with ⟨hp1, hp2⟩
      have he2E : pq.2 ∈ E := (Finset.mem_filter.mp hp2).1
      have hy1P : coordY pq.1 ∈ poorOrdZ E := (Finset.mem_filter.mp hp1).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_image_of_mem coordT he2E, hy1P⟩, ?_⟩
      have hId : coordT pq.2 - coordY pq.1 = label2 pq := by
        unfold coordT coordY label2; linarith [hEqX]
      rw [hId]; exact hRet
    have hEach : ∀ ty ∈ Pairs,
        ((Keep.filter (fun pq => φ pq = ty)).card : ℝ) ≤ paramK E * Real.sqrt (maxN E) := by
      intro ty hty
      have hRetV : ty.1 - ty.2 ∈ retainedZ E := (Finset.mem_filter.mp hty).2
      have hMargCap : (margR2 E (ty.1 - ty.2) : ℝ) ≤ paramK E * Real.sqrt (maxN E) :=
        (Finset.mem_filter.mp hRetV).2.2.1
      refine le_trans (Nat.cast_le.mpr ?_) hMargCap
      unfold margR2
      refine Finset.card_le_card_of_injOn (fun pq => (pq.1.2, pq.2.2)) ?_ ?_
      · intro pq hpq
        rw [Finset.mem_coe] at hpq ⊢
        rcases Finset.mem_filter.mp hpq with ⟨hpqK, hφ⟩
        rcases Finset.mem_filter.mp hpqK with ⟨hpqA, _⟩
        rcases Finset.mem_filter.mp hpqA with ⟨hpqProd, hEqX⟩
        rcases Finset.mem_product.mp hpqProd with ⟨hp1, hp2⟩
        have he1E : pq.1 ∈ E := (Finset.mem_filter.mp hp1).1
        have he2E : pq.2 ∈ E := (Finset.mem_filter.mp hp2).1
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨(Finset.mem_image_of_mem coordS he1E : pq.1.2 ∈ suppS E),
           (Finset.mem_image_of_mem coordS he2E : pq.2.2 ∈ suppS E)⟩, ?_⟩
        have ht2 : coordT pq.2 = ty.1 := (Prod.mk.inj hφ).1
        have hy1 : coordY pq.1 = ty.2 := (Prod.mk.inj hφ).2
        unfold coordT at ht2
        unfold coordY at hy1
        linarith [hEqX, ht2, hy1]
      · intro pq₁ hpq₁ pq₂ hpq₂ hEqS
        simp only [Finset.mem_coe, Finset.mem_filter] at hpq₁ hpq₂
        rcases pq₁ with ⟨⟨x₁, s₁⟩, ⟨x₁', c₁⟩⟩
        rcases pq₂ with ⟨⟨x₂, s₂⟩, ⟨x₂', c₂⟩⟩
        have hx1 : x₁ = x₁' := (Finset.mem_filter.mp (Finset.mem_filter.mp hpq₁.1).1).2
        have hx2 : x₂ = x₂' := (Finset.mem_filter.mp (Finset.mem_filter.mp hpq₂.1).1).2
        have hy1 : s₁ - x₁ = ty.2 := (Prod.mk.inj hpq₁.2).2
        have hy2 : s₂ - x₂ = ty.2 := (Prod.mk.inj hpq₂.2).2
        have hs : s₁ = s₂ := (Prod.mk.inj hEqS).1
        have hc : c₁ = c₂ := (Prod.mk.inj hEqS).2
        have hx : x₁ = x₂ := by linarith [hy1, hy2, hs]
        have hx' : x₁' = x₂' := by linarith [hx1, hx2, hx]
        exact Prod.ext (Prod.ext hx hs) (Prod.ext hx' hc)
    calc
      (Keep.card : ℝ) ≤ ∑ ty ∈ Pairs, ((Keep.filter (fun pq => φ pq = ty)).card : ℝ) := by
        exact_mod_cast hFib
      _ ≤ ∑ _ty ∈ Pairs, (paramK E * Real.sqrt (maxN E)) := Finset.sum_le_sum hEach
      _ = (Pairs.card : ℝ) * (paramK E * Real.sqrt (maxN E)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((maxN E : ℝ) ^ 2 / (paramK E) ^ 2) * (paramK E * Real.sqrt (maxN E)) :=
            mul_le_mul_of_nonneg_right hPairsCard (by positivity)
      _ = ((maxN E : ℝ) ^ 2 * Real.sqrt (maxN E)) / paramK E := by
            have hK0 : paramK E ≠ 0 := ne_of_gt hKP
            field_simp
      _ = (cardL E : ℝ) ^ 2 / (4096 * (maxN E : ℝ)) := scale_div_paramK hE
  have hCauchy : (A.card : ℝ) ^ 2 ≤ (maxN E : ℝ) * ((paths2 A).card : ℝ) :=
    cardL_sq_le_maxN_mul_paths2 (Finset.filter_subset (fun e => coordY e ∈ poorOrdZ E) E)
  have hPartR : ((paths2 A).card : ℝ) = (Keep.card : ℝ) + (Drop.card : ℝ) := by
    exact_mod_cast hPart
  have hPathsLe : ((paths2 A).card : ℝ) ≤ 6 * (cardL E : ℝ) ^ 2 / (4096 * (maxN E : ℝ)) := by
    have hAdd : (cardL E : ℝ) ^ 2 / (4096 * (maxN E : ℝ)) +
        5 * (cardL E : ℝ) ^ 2 / (4096 * (maxN E : ℝ)) =
        6 * (cardL E : ℝ) ^ 2 / (4096 * (maxN E : ℝ)) := by ring
    linarith
  have hSq : (A.card : ℝ) ^ 2 ≤ ((3 / 64) * (cardL E : ℝ)) ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hPathsLe (le_of_lt hNR)
    have hsimp : (maxN E : ℝ) * (6 * (cardL E : ℝ) ^ 2 / (4096 * (maxN E : ℝ))) =
        (6 / 4096) * (cardL E : ℝ) ^ 2 := by
      have hN0 : (maxN E : ℝ) ≠ 0 := ne_of_gt hNR
      field_simp
    have h1 : (A.card : ℝ) ^ 2 ≤ (6 / 4096) * (cardL E : ℝ) ^ 2 := by linarith
    have h2 : (6 / 4096) * (cardL E : ℝ) ^ 2 ≤ ((3 / 64) * (cardL E : ℝ)) ^ 2 := by nlinarith
    exact le_trans h1 h2
  have hA0 : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
  by_contra hgt
  nlinarith

def redEdges (E : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  E.filter (fun e => coordY e ∉ poorOrdW E ∧ coordY e ∉ poorOrdZ E)

def badDeg1 (E : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  (redEdges E).filter (fun e =>
    (((redEdges E).filter (fun e' => e'.2 = e.2)).card : ℝ) <
      (cardL E : ℝ) / (8 * (maxN E : ℝ)))

def badDeg2 (E : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  (redEdges E).filter (fun e =>
    (((redEdges E).filter (fun e' => e'.1 = e.1)).card : ℝ) <
      (cardL E : ℝ) / (8 * (maxN E : ℝ)))

def badLoss1 (E : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  (redEdges E).filter (fun e₂ =>
    (cardL E : ℝ) / (16 * (maxN E : ℝ)) <
      (((redEdges E).filter (fun e₁ => e₁.2 = e₂.2 ∧ label1 (e₁, e₂) ∉ retainedW E)).card : ℝ))

def badLoss2 (E : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  (redEdges E).filter (fun e₁ =>
    (cardL E : ℝ) / (16 * (maxN E : ℝ)) <
      (((redEdges E).filter (fun e₂ => e₁.1 = e₂.1 ∧ label2 (e₁, e₂) ∉ retainedZ E)).card : ℝ))

def goodEdges (E : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  (redEdges E).filter (fun e =>
    e ∉ badDeg1 E ∧ e ∉ badDeg2 E ∧ e ∉ badLoss1 E ∧ e ∉ badLoss2 E)

def goodDiffs (E : Finset (ℤ × ℤ)) : Finset ℤ :=
  (goodEdges E).image coordD

lemma goodDiffs_card_ge_half {E : Finset (ℤ × ℤ)} (hE : E.Nonempty)
    (hInj : Set.InjOn coordD (E : Set (ℤ × ℤ))) :
    goodDiffs E ⊆ suppD E ∧ (cardL E : ℝ) / 2 ≤ ((goodDiffs E).card : ℝ) := by
  have hNR : (0 : ℝ) < (maxN E : ℝ) := Nat.cast_pos.mpr (maxN_pos hE)
  have hLR : (0 : ℝ) < (cardL E : ℝ) := Nat.cast_pos.mpr (cardL_pos hE)
  have hRedSub : redEdges E ⊆ E := Finset.filter_subset _ E
  have hGoodSub : goodEdges E ⊆ E := le_trans (Finset.filter_subset _ _) hRedSub
  have hDiffSub : goodDiffs E ⊆ suppD E := Finset.image_subset_image hGoodSub
  have hDiffCard : (goodDiffs E).card = (goodEdges E).card :=
    Finset.card_image_of_injOn (hInj.mono (Finset.coe_subset.mpr hGoodSub))
  have hBD1 : ((badDeg1 E).card : ℝ) ≤ (1 / 8) * (cardL E : ℝ) := by
    have hFib : (badDeg1 E).card =
        ∑ s ∈ (badDeg1 E).image coordS, ((badDeg1 E).filter (fun e => coordS e = s)).card :=
      card_eq_sum_card_fiber (badDeg1 E) coordS
    have hFibR : ((badDeg1 E).card : ℝ) =
        ∑ s ∈ (badDeg1 E).image coordS, (((badDeg1 E).filter (fun e => coordS e = s)).card : ℝ) := by
      exact_mod_cast hFib
    rw [hFibR]
    calc
      ∑ s ∈ (badDeg1 E).image coordS, (((badDeg1 E).filter (fun e => coordS e = s)).card : ℝ)
          ≤ ∑ _s ∈ (badDeg1 E).image coordS, ((cardL E : ℝ) / (8 * (maxN E : ℝ))) := by
            refine Finset.sum_le_sum (fun s hs => ?_)
            rcases Finset.mem_image.mp hs with ⟨e₀, he₀, rfl⟩
            have hSubF : (badDeg1 E).filter (fun e => coordS e = coordS e₀) ⊆
                (redEdges E).filter (fun e' => e'.2 = e₀.2) := by
              intro e he
              rcases Finset.mem_filter.mp he with ⟨heB, hEqS⟩
              exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp heB).1, hEqS⟩
            exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hSubF))
              (le_of_lt (Finset.mem_filter.mp he₀).2)
      _ = (((badDeg1 E).image coordS).card : ℝ) * ((cardL E : ℝ) / (8 * (maxN E : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (maxN E : ℝ) * ((cardL E : ℝ) / (8 * (maxN E : ℝ))) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact Nat.cast_le.mpr (le_trans (Finset.card_le_card
              (Finset.image_subset_image (le_trans (Finset.filter_subset _ _) hRedSub)))
              (suppS_card_le_maxN E))
      _ = (1 / 8) * (cardL E : ℝ) := by
            have hN0 : (maxN E : ℝ) ≠ 0 := ne_of_gt hNR
            field_simp
  have hBD2 : ((badDeg2 E).card : ℝ) ≤ (1 / 8) * (cardL E : ℝ) := by
    have hFib : (badDeg2 E).card =
        ∑ x ∈ (badDeg2 E).image coordX, ((badDeg2 E).filter (fun e => coordX e = x)).card :=
      card_eq_sum_card_fiber (badDeg2 E) coordX
    have hFibR : ((badDeg2 E).card : ℝ) =
        ∑ x ∈ (badDeg2 E).image coordX, (((badDeg2 E).filter (fun e => coordX e = x)).card : ℝ) := by
      exact_mod_cast hFib
    rw [hFibR]
    calc
      ∑ x ∈ (badDeg2 E).image coordX, (((badDeg2 E).filter (fun e => coordX e = x)).card : ℝ)
          ≤ ∑ _x ∈ (badDeg2 E).image coordX, ((cardL E : ℝ) / (8 * (maxN E : ℝ))) := by
            refine Finset.sum_le_sum (fun x hx => ?_)
            rcases Finset.mem_image.mp hx with ⟨e₀, he₀, rfl⟩
            have hSubF : (badDeg2 E).filter (fun e => coordX e = coordX e₀) ⊆
                (redEdges E).filter (fun e' => e'.1 = e₀.1) := by
              intro e he
              rcases Finset.mem_filter.mp he with ⟨heB, hEqX⟩
              exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp heB).1, hEqX⟩
            exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hSubF))
              (le_of_lt (Finset.mem_filter.mp he₀).2)
      _ = (((badDeg2 E).image coordX).card : ℝ) * ((cardL E : ℝ) / (8 * (maxN E : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (maxN E : ℝ) * ((cardL E : ℝ) / (8 * (maxN E : ℝ))) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact Nat.cast_le.mpr (le_trans (Finset.card_le_card
              (Finset.image_subset_image (le_trans (Finset.filter_subset _ _) hRedSub)))
              (suppX_card_le_maxN E))
      _ = (1 / 8) * (cardL E : ℝ) := by
            have hN0 : (maxN E : ℝ) ≠ 0 := ne_of_gt hNR
            field_simp
  have hBL1 : ((badLoss1 E).card : ℝ) ≤ (80 / 4096) * (cardL E : ℝ) := by
    let PSet := (redEdges E ×ˢ badLoss1 E).filter
      (fun pq => pq.1.2 = pq.2.2 ∧ label1 pq ∉ retainedW E)
    have hPSub : PSet ⊆ (paths1 E).filter (fun pq => label1 pq ∉ retainedW E) := by
      intro pq hpq
      rcases Finset.mem_filter.mp hpq with ⟨hpqP, hEqS, hNot⟩
      rcases Finset.mem_product.mp hpqP with ⟨h1, h2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hRedSub h1, hRedSub (Finset.mem_filter.mp h2).1⟩, hEqS⟩, hNot⟩
    have hUp : (PSet.card : ℝ) ≤ 5 * (cardL E : ℝ) ^ 2 / (4096 * (maxN E : ℝ)) :=
      le_trans (Nat.cast_le.mpr (Finset.card_le_card hPSub)) (lostPaths1_card_le hE hInj)
    have hEq := card_filter_product_snd (redEdges E) (badLoss1 E)
      (fun e₁ e₂ => e₁.2 = e₂.2 ∧ label1 (e₁, e₂) ∉ retainedW E)
    have hEqR : (PSet.card : ℝ) =
        ∑ e₂ ∈ badLoss1 E,
          (((redEdges E).filter (fun e₁ => e₁.2 = e₂.2 ∧ label1 (e₁, e₂) ∉ retainedW E)).card : ℝ) := by
      exact_mod_cast hEq
    have hLo : ((badLoss1 E).card : ℝ) * ((cardL E : ℝ) / (16 * (maxN E : ℝ))) ≤ (PSet.card : ℝ) := by
      rw [hEqR]
      calc
        ((badLoss1 E).card : ℝ) * ((cardL E : ℝ) / (16 * (maxN E : ℝ)))
            = ∑ _e₂ ∈ badLoss1 E, ((cardL E : ℝ) / (16 * (maxN E : ℝ))) := by
                rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ e₂ ∈ badLoss1 E,
              (((redEdges E).filter (fun e₁ => e₁.2 = e₂.2 ∧ label1 (e₁, e₂) ∉ retainedW E)).card : ℝ) :=
              Finset.sum_le_sum (fun e₂ he₂ => le_of_lt (Finset.mem_filter.mp he₂).2)
    have hComb := le_trans hLo hUp
    have hMul := mul_le_mul_of_nonneg_right hComb (show (0 : ℝ) ≤ 16 * (maxN E : ℝ) by positivity)
    have hSimpL : ((badLoss1 E).card : ℝ) * ((cardL E : ℝ) / (16 * (maxN E : ℝ))) * (16 * (maxN E : ℝ)) =
        ((badLoss1 E).card : ℝ) * (cardL E : ℝ) := by
      have hN0 : (maxN E : ℝ) ≠ 0 := ne_of_gt hNR
      field_simp
    have hSimpR : (5 * (cardL E : ℝ) ^ 2 / (4096 * (maxN E : ℝ))) * (16 * (maxN E : ℝ)) =
        ((80 / 4096) * (cardL E : ℝ)) * (cardL E : ℝ) := by
      have hN0 : (maxN E : ℝ) ≠ 0 := ne_of_gt hNR
      field_simp; ring
    rw [hSimpL, hSimpR] at hMul
    exact le_of_mul_le_mul_right hMul hLR
  have hBL2 : ((badLoss2 E).card : ℝ) ≤ (80 / 4096) * (cardL E : ℝ) := by
    let PSet := (badLoss2 E ×ˢ redEdges E).filter
      (fun pq => pq.1.1 = pq.2.1 ∧ label2 pq ∉ retainedZ E)
    have hPSub : PSet ⊆ (paths2 E).filter (fun pq => label2 pq ∉ retainedZ E) := by
      intro pq hpq
      rcases Finset.mem_filter.mp hpq with ⟨hpqP, hEqX, hNot⟩
      rcases Finset.mem_product.mp hpqP with ⟨h1, h2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hRedSub (Finset.mem_filter.mp h1).1, hRedSub h2⟩, hEqX⟩, hNot⟩
    have hUp : (PSet.card : ℝ) ≤ 5 * (cardL E : ℝ) ^ 2 / (4096 * (maxN E : ℝ)) :=
      le_trans (Nat.cast_le.mpr (Finset.card_le_card hPSub)) (lostPaths2_card_le hE hInj)
    have hEq := card_filter_product_fst (badLoss2 E) (redEdges E)
      (fun e₁ e₂ => e₁.1 = e₂.1 ∧ label2 (e₁, e₂) ∉ retainedZ E)
    have hEqR : (PSet.card : ℝ) =
        ∑ e₁ ∈ badLoss2 E,
          (((redEdges E).filter (fun e₂ => e₁.1 = e₂.1 ∧ label2 (e₁, e₂) ∉ retainedZ E)).card : ℝ) := by
      exact_mod_cast hEq
    have hLo : ((badLoss2 E).card : ℝ) * ((cardL E : ℝ) / (16 * (maxN E : ℝ))) ≤ (PSet.card : ℝ) := by
      rw [hEqR]
      calc
        ((badLoss2 E).card : ℝ) * ((cardL E : ℝ) / (16 * (maxN E : ℝ)))
            = ∑ _e₁ ∈ badLoss2 E, ((cardL E : ℝ) / (16 * (maxN E : ℝ))) := by
                rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ e₁ ∈ badLoss2 E,
              (((redEdges E).filter (fun e₂ => e₁.1 = e₂.1 ∧ label2 (e₁, e₂) ∉ retainedZ E)).card : ℝ) :=
              Finset.sum_le_sum (fun e₁ he₁ => le_of_lt (Finset.mem_filter.mp he₁).2)
    have hComb := le_trans hLo hUp
    have hMul := mul_le_mul_of_nonneg_right hComb (show (0 : ℝ) ≤ 16 * (maxN E : ℝ) by positivity)
    have hSimpL : ((badLoss2 E).card : ℝ) * ((cardL E : ℝ) / (16 * (maxN E : ℝ))) * (16 * (maxN E : ℝ)) =
        ((badLoss2 E).card : ℝ) * (cardL E : ℝ) := by
      have hN0 : (maxN E : ℝ) ≠ 0 := ne_of_gt hNR
      field_simp
    have hSimpR : (5 * (cardL E : ℝ) ^ 2 / (4096 * (maxN E : ℝ))) * (16 * (maxN E : ℝ)) =
        ((80 / 4096) * (cardL E : ℝ)) * (cardL E : ℝ) := by
      have hN0 : (maxN E : ℝ) ≠ 0 := ne_of_gt hNR
      field_simp; ring
    rw [hSimpL, hSimpR] at hMul
    exact le_of_mul_le_mul_right hMul hLR
  have hCover : E ⊆ goodEdges E ∪
      (poorEdgesW E ∪ poorEdgesZ E ∪ badDeg1 E ∪ badDeg2 E ∪ badLoss1 E ∪ badLoss2 E) := by
    intro e he
    by_cases hPW : coordY e ∈ poorOrdW E
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨he, hPW⟩))))))
    · by_cases hPZ : coordY e ∈ poorOrdZ E
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨he, hPZ⟩))))))
      · have hRed : e ∈ redEdges E := Finset.mem_filter.mpr ⟨he, hPW, hPZ⟩
        by_cases hD1 : e ∈ badDeg1 E
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_right _ hD1))))
        · by_cases hD2 : e ∈ badDeg2 E
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ hD2)))
          · by_cases hL1 : e ∈ badLoss1 E
            · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _ hL1))
            · by_cases hL2 : e ∈ badLoss2 E
              · exact Finset.mem_union_right _ (Finset.mem_union_right _ hL2)
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hRed, hD1, hD2, hL1, hL2⟩)
  have hCardUnion : E.card ≤ (goodEdges E).card + (poorEdgesW E).card + (poorEdgesZ E).card +
      (badDeg1 E).card + (badDeg2 E).card + (badLoss1 E).card + (badLoss2 E).card := by
    have c0 := Finset.card_le_card hCover
    have u1 := Finset.card_union_le (goodEdges E)
      (poorEdgesW E ∪ poorEdgesZ E ∪ badDeg1 E ∪ badDeg2 E ∪ badLoss1 E ∪ badLoss2 E)
    have u2 := Finset.card_union_le
      (poorEdgesW E ∪ poorEdgesZ E ∪ badDeg1 E ∪ badDeg2 E ∪ badLoss1 E) (badLoss2 E)
    have u3 := Finset.card_union_le
      (poorEdgesW E ∪ poorEdgesZ E ∪ badDeg1 E ∪ badDeg2 E) (badLoss1 E)
    have u4 := Finset.card_union_le (poorEdgesW E ∪ poorEdgesZ E ∪ badDeg1 E) (badDeg2 E)
    have u5 := Finset.card_union_le (poorEdgesW E ∪ poorEdgesZ E) (badDeg1 E)
    have u6 := Finset.card_union_le (poorEdgesW E) (poorEdgesZ E)
    omega
  have hCardUnionR : (cardL E : ℝ) ≤ ((goodEdges E).card : ℝ) + ((poorEdgesW E).card : ℝ) +
      ((poorEdgesZ E).card : ℝ) + ((badDeg1 E).card : ℝ) + ((badDeg2 E).card : ℝ) +
      ((badLoss1 E).card : ℝ) + ((badLoss2 E).card : ℝ) := by
    unfold cardL; exact_mod_cast hCardUnion
  have hPW := poorEdgesW_card_le hE hInj
  have hPZ := poorEdgesZ_card_le hE hInj
  refine ⟨hDiffSub, ?_⟩
  rw [hDiffCard]
  linarith

/-- Polymorphic bipartite shift-averaging and energy lemma used identically for Rows 1, 2, 3. -/
lemma bipartite_shift_averaging
    (Y_part T_set : Finset ℤ) (N : ℕ) (L K : ℝ) (R : ℤ → ℕ)
    (P : ℤ → ℤ → Prop) [DecidableRel P] (zOf : ℤ → ℤ)
    (hN : 0 < N) (hL : 0 < L) (hK : 0 < K)
    (hTcard : T_set.card ≤ N)
    (hYcard : L / (16 * (N : ℝ)) ≤ (Y_part.card : ℝ))
    (hYdeg : ∀ y ∈ Y_part, (N : ℝ) / K ^ 2 ≤ ((T_set.filter (fun t => P y t)).card : ℝ))
    (hRcap : ∀ t ∈ T_set, (Y_part.filter (fun y => P y t)).card ≤ R (zOf t)) :
    (N : ℝ) / (2 * K ^ 2) ≤
      ((T_set.filter (fun t => L / (32 * (N : ℝ) * K ^ 2) ≤ (R (zOf t) : ℝ))).card : ℝ) ∧
    L ^ 2 / (256 * (N : ℝ) * K ^ 4) ≤ ∑ t ∈ T_set, (R (zOf t) : ℝ) ^ 2 := by
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let m : ℝ := (Y_part.card : ℝ)
  have hmLo : L / (16 * (N : ℝ)) ≤ m := hYcard
  have hmPos : 0 < m := lt_of_lt_of_le (by positivity) hmLo
  let Inc := (Y_part ×ˢ T_set).filter (fun yt => P yt.1 yt.2)
  have hIncRow : (Inc.card : ℝ) = ∑ y ∈ Y_part, ((T_set.filter (fun t => P y t)).card : ℝ) := by
    exact_mod_cast card_filter_product_fst Y_part T_set P
  have hIncCol : (Inc.card : ℝ) = ∑ t ∈ T_set, ((Y_part.filter (fun y => P y t)).card : ℝ) := by
    exact_mod_cast card_filter_product_snd Y_part T_set P
  have hIncLo : m * ((N : ℝ) / K ^ 2) ≤ (Inc.card : ℝ) := by
    rw [hIncRow]
    calc
      m * ((N : ℝ) / K ^ 2) = ∑ _y ∈ Y_part, ((N : ℝ) / K ^ 2) := by
        dsimp [m]; rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ Y_part, ((T_set.filter (fun t => P y t)).card : ℝ) :=
            Finset.sum_le_sum hYdeg
  let Thi := T_set.filter (fun t => m / (2 * K ^ 2) ≤ ((Y_part.filter (fun y => P y t)).card : ℝ))
  let Tlo := T_set.filter (fun t => ¬ (m / (2 * K ^ 2) ≤ ((Y_part.filter (fun y => P y t)).card : ℝ)))
  have hSplitCol :
      ∑ t ∈ T_set, ((Y_part.filter (fun y => P y t)).card : ℝ) =
        (∑ t ∈ Thi, ((Y_part.filter (fun y => P y t)).card : ℝ)) +
          ∑ t ∈ Tlo, ((Y_part.filter (fun y => P y t)).card : ℝ) := by
    exact (Finset.sum_filter_add_sum_filter_not T_set
      (fun t => m / (2 * K ^ 2) ≤ ((Y_part.filter (fun y => P y t)).card : ℝ)) _).symm
  have hHiUp : ∑ t ∈ Thi, ((Y_part.filter (fun y => P y t)).card : ℝ) ≤ (Thi.card : ℝ) * m := by
    calc
      ∑ t ∈ Thi, ((Y_part.filter (fun y => P y t)).card : ℝ) ≤ ∑ _t ∈ Thi, m := by
        refine Finset.sum_le_sum (fun t _ => ?_)
        dsimp [m]
        exact Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ Y_part))
      _ = (Thi.card : ℝ) * m := by rw [Finset.sum_const, nsmul_eq_mul]
  have hLoUp : ∑ t ∈ Tlo, ((Y_part.filter (fun y => P y t)).card : ℝ) ≤
      (N : ℝ) * (m / (2 * K ^ 2)) := by
    calc
      ∑ t ∈ Tlo, ((Y_part.filter (fun y => P y t)).card : ℝ)
          ≤ ∑ _t ∈ Tlo, (m / (2 * K ^ 2)) :=
            Finset.sum_le_sum (fun t ht => le_of_lt (lt_of_not_ge (Finset.mem_filter.mp ht).2))
      _ = (Tlo.card : ℝ) * (m / (2 * K ^ 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (m / (2 * K ^ 2)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact Nat.cast_le.mpr (le_trans (Finset.card_le_card (Finset.filter_subset _ _)) hTcard)
  have hThiCard : (N : ℝ) / (2 * K ^ 2) ≤ (Thi.card : ℝ) := by
    have h1 : ((N : ℝ) / (2 * K ^ 2)) * m ≤ (Thi.card : ℝ) * m := by
      have hId : m * ((N : ℝ) / K ^ 2) - (N : ℝ) * (m / (2 * K ^ 2)) =
          ((N : ℝ) / (2 * K ^ 2)) * m := by ring
      linarith [hIncLo, hIncCol, hSplitCol, hHiUp, hLoUp, hId]
    exact le_of_mul_le_mul_right h1 hmPos
  have hThiSub : Thi ⊆ T_set.filter (fun t => L / (32 * (N : ℝ) * K ^ 2) ≤ (R (zOf t) : ℝ)) := by
    intro t ht
    rcases Finset.mem_filter.mp ht with ⟨htT, htGe⟩
    refine Finset.mem_filter.mpr ⟨htT, ?_⟩
    have hThresh : L / (32 * (N : ℝ) * K ^ 2) ≤ m / (2 * K ^ 2) := by
      have h2K : (0 : ℝ) < 2 * K ^ 2 := by positivity
      have hEq : L / (32 * (N : ℝ) * K ^ 2) = (L / (16 * (N : ℝ))) / (2 * K ^ 2) := by ring
      rw [hEq]
      exact div_le_div_of_nonneg_right hmLo (le_of_lt h2K)
    exact le_trans hThresh (le_trans htGe (Nat.cast_le.mpr (hRcap t htT)))
  have hPart1 : (N : ℝ) / (2 * K ^ 2) ≤
      ((T_set.filter (fun t => L / (32 * (N : ℝ) * K ^ 2) ≤ (R (zOf t) : ℝ))).card : ℝ) :=
    le_trans hThiCard (Nat.cast_le.mpr (Finset.card_le_card hThiSub))
  have hPart2 : L ^ 2 / (256 * (N : ℝ) * K ^ 4) ≤ ∑ t ∈ T_set, (R (zOf t) : ℝ) ^ 2 := by
    have hSumR : (Inc.card : ℝ) ≤ ∑ t ∈ T_set, (R (zOf t) : ℝ) := by
      rw [hIncCol]
      exact Finset.sum_le_sum (fun t ht => Nat.cast_le.mpr (hRcap t ht))
    have hLoSum : L / (16 * K ^ 2) ≤ ∑ t ∈ T_set, (R (zOf t) : ℝ) := by
      have h0 : L / (16 * K ^ 2) ≤ m * ((N : ℝ) / K ^ 2) := by
        have hEq : L / (16 * K ^ 2) = (L / (16 * (N : ℝ))) * ((N : ℝ) / K ^ 2) := by
          have hN0 : (N : ℝ) ≠ 0 := ne_of_gt hNR
          field_simp
        rw [hEq]
        exact mul_le_mul_of_nonneg_right hmLo (by positivity)
      exact le_trans h0 (le_trans hIncLo hSumR)
    have hCS := sq_sum_le_card_mul_sum_sq T_set (fun t => (R (zOf t) : ℝ))
    have hSqLe : (L / (16 * K ^ 2)) ^ 2 ≤ (N : ℝ) * ∑ t ∈ T_set, (R (zOf t) : ℝ) ^ 2 := by
      have hSq1 : (L / (16 * K ^ 2)) ^ 2 ≤ (∑ t ∈ T_set, (R (zOf t) : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hLoSum 2
      have hCardR : (T_set.card : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hTcard
      have hSumSq0 : (0 : ℝ) ≤ ∑ t ∈ T_set, (R (zOf t) : ℝ) ^ 2 :=
        Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      exact le_trans hSq1 (le_trans hCS (mul_le_mul_of_nonneg_right hCardR hSumSq0))
    have hMul : (L ^ 2 / (256 * (N : ℝ) * K ^ 4)) * (N : ℝ) ≤
        (∑ t ∈ T_set, (R (zOf t) : ℝ) ^ 2) * (N : ℝ) := by
      have hId : (L ^ 2 / (256 * (N : ℝ) * K ^ 4)) * (N : ℝ) = (L / (16 * K ^ 2)) ^ 2 := by
        have hN0 : (N : ℝ) ≠ 0 := ne_of_gt hNR
        field_simp; ring
      linarith
    exact le_of_mul_le_mul_right hMul hNR
  exact ⟨hPart1, hPart2⟩

/-- Core per-good-difference simultaneous incidence & energy theorem for Rows 1, 2, 3. -/
lemma goodDiff_rows_bound {E : Finset (ℤ × ℤ)} (hE : E.Nonempty)
    {d : ℤ} (hd : d ∈ goodDiffs E) :
    let W := retainedW E
    let Z := retainedZ E
    let N := maxN E
    let L := (cardL E : ℝ)
    let K := paramK E
    ((N : ℝ) / (2 * K ^ 2) ≤
      (((suppT E).filter (fun t => L / (32 * (N : ℝ) * K ^ 2) ≤ (rep1 W (2 * d + t) : ℝ))).card : ℝ) ∧
     L ^ 2 / (256 * (N : ℝ) * K ^ 4) ≤ ∑ t ∈ suppT E, (rep1 W (2 * d + t) : ℝ) ^ 2) ∧
    ((N : ℝ) / (2 * K ^ 2) ≤
      (((suppT E).filter (fun t => L / (32 * (N : ℝ) * K ^ 2) ≤ (rep2 W Z (d + t) : ℝ))).card : ℝ) ∧
     L ^ 2 / (256 * (N : ℝ) * K ^ 4) ≤ ∑ t ∈ suppT E, (rep2 W Z (d + t) : ℝ) ^ 2) ∧
    ((N : ℝ) / (2 * K ^ 2) ≤
      (((suppT E).filter (fun t => L / (32 * (N : ℝ) * K ^ 2) ≤ (rep3 Z (d + 2 * t) : ℝ))).card : ℝ) ∧
     L ^ 2 / (256 * (N : ℝ) * K ^ 4) ≤ ∑ t ∈ suppT E, (rep3 Z (d + 2 * t) : ℝ) ^ 2) := by
  rcases Finset.mem_image.mp hd with ⟨e₀, he₀, rfl⟩
  rcases e₀ with ⟨x₀, s₀⟩
  have hGood := Finset.mem_filter.mp he₀
  have hRed := hGood.1
  have hNotD1 := hGood.2.1
  have hNotD2 := hGood.2.2.1
  have hNotL1 := hGood.2.2.2.1
  have hNotL2 := hGood.2.2.2.2
  have hDeg1 : (cardL E : ℝ) / (8 * (maxN E : ℝ)) ≤
      (((redEdges E).filter (fun e' => e'.2 = s₀)).card : ℝ) := by
    by_contra hlt
    exact hNotD1 (Finset.mem_filter.mpr ⟨hRed, lt_of_not_ge hlt⟩)
  have hDeg2 : (cardL E : ℝ) / (8 * (maxN E : ℝ)) ≤
      (((redEdges E).filter (fun e' => e'.1 = x₀)).card : ℝ) := by
    by_contra hlt
    exact hNotD2 (Finset.mem_filter.mpr ⟨hRed, lt_of_not_ge hlt⟩)
  have hLoss1 : (((redEdges E).filter
      (fun e₁ => e₁.2 = s₀ ∧ label1 (e₁, (x₀, s₀)) ∉ retainedW E)).card : ℝ) ≤
        (cardL E : ℝ) / (16 * (maxN E : ℝ)) := by
    by_contra hgt
    exact hNotL1 (Finset.mem_filter.mpr ⟨hRed, lt_of_not_ge hgt⟩)
  have hLoss2 : (((redEdges E).filter
      (fun e₂ => x₀ = e₂.1 ∧ label2 ((x₀, s₀), e₂) ∉ retainedZ E)).card : ℝ) ≤
        (cardL E : ℝ) / (16 * (maxN E : ℝ)) := by
    by_contra hgt
    exact hNotL2 (Finset.mem_filter.mpr ⟨hRed, lt_of_not_ge hgt⟩)
  -- Family 1 partner edges & ordinates
  let PartE1 := (redEdges E).filter (fun e₁ => e₁.2 = s₀ ∧ label1 (e₁, (x₀, s₀)) ∈ retainedW E)
  have hPartE1Card : (cardL E : ℝ) / (16 * (maxN E : ℝ)) ≤ (PartE1.card : ℝ) := by
    let All1 := (redEdges E).filter (fun e₁ => e₁.2 = s₀)
    have hSplit1 : All1.card =
        (All1.filter (fun e₁ => label1 (e₁, (x₀, s₀)) ∈ retainedW E)).card +
        (All1.filter (fun e₁ => label1 (e₁, (x₀, s₀)) ∉ retainedW E)).card :=
      card_eq_card_filter_add_not All1 _
    have hEqKeep : All1.filter (fun e₁ => label1 (e₁, (x₀, s₀)) ∈ retainedW E) = PartE1 := by
      ext e₁; simp [All1, PartE1, and_assoc]
    have hEqDrop : All1.filter (fun e₁ => label1 (e₁, (x₀, s₀)) ∉ retainedW E) =
        (redEdges E).filter (fun e₁ => e₁.2 = s₀ ∧ label1 (e₁, (x₀, s₀)) ∉ retainedW E) := by
      ext e₁; simp [All1, and_assoc]
    rw [hEqKeep, hEqDrop] at hSplit1
    have hSplit1R : (All1.card : ℝ) = (PartE1.card : ℝ) +
        (((redEdges E).filter (fun e₁ => e₁.2 = s₀ ∧ label1 (e₁, (x₀, s₀)) ∉ retainedW E)).card : ℝ) := by
      exact_mod_cast hSplit1
    have hArith : (cardL E : ℝ) / (8 * (maxN E : ℝ)) - (cardL E : ℝ) / (16 * (maxN E : ℝ)) =
        (cardL E : ℝ) / (16 * (maxN E : ℝ)) := by ring
    linarith
  let Y1 := PartE1.image coordY
  have hY1CardEq : Y1.card = PartE1.card := by
    refine Finset.card_image_of_injOn (fun e₁ he₁ e₂ he₂ hEqY => ?_)
    simp only [Finset.mem_coe, PartE1, Finset.mem_filter] at he₁ he₂
    rcases e₁ with ⟨a₁, s₁⟩; rcases e₂ with ⟨a₂, s₂⟩
    unfold coordY at hEqY; dsimp at he₁ he₂ hEqY
    exact Prod.ext (by linarith [he₁.2.1, he₂.2.1, hEqY]) (by linarith [he₁.2.1, he₂.2.1])
  have hY1Card : (cardL E : ℝ) / (16 * (maxN E : ℝ)) ≤ (Y1.card : ℝ) := by
    rw [hY1CardEq]; exact hPartE1Card
  have hY1Mem : ∀ y₁ ∈ Y1, coordD (x₀, s₀) + y₁ ∈ retainedW E ∧
      coordY (s₀ - y₁, s₀) ∉ poorOrdW E ∧ coordY (s₀ - y₁, s₀) ∉ poorOrdZ E ∧ y₁ ∈ suppY E := by
    intro y₁ hy₁
    rcases Finset.mem_image.mp hy₁ with ⟨⟨a, s₁⟩, he₁, rfl⟩
    rcases Finset.mem_filter.mp he₁ with ⟨he₁Red, hsEq, hLblW⟩
    dsimp at hsEq
    have hId : coordD (x₀, s₀) + coordY (a, s₁) = label1 ((a, s₁), (x₀, s₀)) := by
      unfold coordD coordY label1; dsimp; linarith [hsEq]
    have hEqPair : (s₀ - coordY (a, s₁), s₀) = (a, s₁) := by
      unfold coordY; dsimp; exact Prod.ext (by linarith [hsEq]) hsEq.symm
    rw [hId, hEqPair]
    rcases Finset.mem_filter.mp he₁Red with ⟨he₁E, hNPW, hNPZ⟩
    exact ⟨hLblW, hNPW, hNPZ, Finset.mem_image_of_mem coordY he₁E⟩
  -- Family 2 partner edges & ordinates
  let PartE2 := (redEdges E).filter (fun e₂ => x₀ = e₂.1 ∧ label2 ((x₀, s₀), e₂) ∈ retainedZ E)
  have hPartE2Card : (cardL E : ℝ) / (16 * (maxN E : ℝ)) ≤ (PartE2.card : ℝ) := by
    let All2 := (redEdges E).filter (fun e₂ => e₂.1 = x₀)
    have hSplit2 : All2.card =
        (All2.filter (fun e₂ => label2 ((x₀, s₀), e₂) ∈ retainedZ E)).card +
        (All2.filter (fun e₂ => label2 ((x₀, s₀), e₂) ∉ retainedZ E)).card :=
      card_eq_card_filter_add_not All2 _
    have hEqKeep : All2.filter (fun e₂ => label2 ((x₀, s₀), e₂) ∈ retainedZ E) = PartE2 := by
      ext e₂; simp [All2, PartE2, and_assoc, eq_comm]
    have hEqDrop : All2.filter (fun e₂ => label2 ((x₀, s₀), e₂) ∉ retainedZ E) =
        (redEdges E).filter (fun e₂ => x₀ = e₂.1 ∧ label2 ((x₀, s₀), e₂) ∉ retainedZ E) := by
      ext e₂; simp [All2, and_assoc, eq_comm]
    rw [hEqKeep, hEqDrop] at hSplit2
    have hSplit2R : (All2.card : ℝ) = (PartE2.card : ℝ) +
        (((redEdges E).filter (fun e₂ => x₀ = e₂.1 ∧ label2 ((x₀, s₀), e₂) ∉ retainedZ E)).card : ℝ) := by
      exact_mod_cast hSplit2
    have hArith : (cardL E : ℝ) / (8 * (maxN E : ℝ)) - (cardL E : ℝ) / (16 * (maxN E : ℝ)) =
        (cardL E : ℝ) / (16 * (maxN E : ℝ)) := by ring
    linarith
  let Y2 := PartE2.image coordY
  have hY2CardEq : Y2.card = PartE2.card := by
    refine Finset.card_image_of_injOn (fun e₁ he₁ e₂ he₂ hEqY => ?_)
    simp only [Finset.mem_coe, PartE2, Finset.mem_filter] at he₁ he₂
    rcases e₁ with ⟨x₁, c₁⟩; rcases e₂ with ⟨x₂, c₂⟩
    unfold coordY at hEqY; dsimp at he₁ he₂ hEqY
    exact Prod.ext (by linarith [he₁.2.1, he₂.2.1]) (by linarith [he₁.2.1, he₂.2.1, hEqY])
  have hY2Card : (cardL E : ℝ) / (16 * (maxN E : ℝ)) ≤ (Y2.card : ℝ) := by
    rw [hY2CardEq]; exact hPartE2Card
  have hY2Mem : ∀ y₂ ∈ Y2, coordD (x₀, s₀) + 2 * y₂ ∈ retainedZ E ∧
      y₂ ∉ poorOrdZ E ∧ y₂ ∈ suppY E := by
    intro y₂ hy₂
    rcases Finset.mem_image.mp hy₂ with ⟨⟨x₂, c⟩, he₂, rfl⟩
    rcases Finset.mem_filter.mp he₂ with ⟨he₂Red, hxEq, hLblZ⟩
    dsimp at hxEq
    have hId : coordD (x₀, s₀) + 2 * coordY (x₂, c) = label2 ((x₀, s₀), (x₂, c)) := by
      unfold coordD coordY label2; dsimp; linarith [hxEq]
    rw [hId]
    rcases Finset.mem_filter.mp he₂Red with ⟨he₂E, _, hNPZ⟩
    exact ⟨hLblZ, hNPZ, Finset.mem_image_of_mem coordY he₂E⟩
  -- Row 1 application
  have hRow1 := bipartite_shift_averaging Y1 (suppT E) (maxN E) (cardL E : ℝ) (paramK E)
    (rep1 (retainedW E)) (fun y₁ t => t - 2 * y₁ ∈ retainedW E)
    (fun t => 2 * coordD (x₀, s₀) + t)
    (maxN_pos hE) (Nat.cast_pos.mpr (cardL_pos hE)) (paramK_pos hE)
    (suppT_card_le_maxN E) hY1Card
    (fun y₁ hy₁ => by
      have hm := hY1Mem y₁ hy₁
      have hEqY : coordY (s₀ - y₁, s₀) = y₁ := by unfold coordY; dsimp; ring
      have hNP : y₁ ∉ poorOrdW E := by rw [← hEqY]; exact hm.2.1
      by_contra hlt
      exact hNP (Finset.mem_filter.mpr ⟨hm.2.2.2, lt_of_not_ge hlt⟩))
    (fun t _ => by
      unfold rep1
      refine Finset.card_le_card_of_injOn (fun y₁ => (coordD (x₀, s₀) + y₁, t - 2 * y₁)) ?_ ?_
      · intro y₁ hy₁
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hy₁ ⊢
        exact ⟨⟨(hY1Mem y₁ hy₁.1).1, hy₁.2⟩, by ring⟩
      · intro y₁ _ y₂ _ hEq
        have h1 := (Prod.mk.inj hEq).1
        linarith)
  -- Row 2 application
  have hRow2 := bipartite_shift_averaging Y1 (suppT E) (maxN E) (cardL E : ℝ) (paramK E)
    (rep2 (retainedW E) (retainedZ E)) (fun y₁ t => t - y₁ ∈ retainedZ E)
    (fun t => coordD (x₀, s₀) + t)
    (maxN_pos hE) (Nat.cast_pos.mpr (cardL_pos hE)) (paramK_pos hE)
    (suppT_card_le_maxN E) hY1Card
    (fun y₁ hy₁ => by
      have hm := hY1Mem y₁ hy₁
      have hEqY : coordY (s₀ - y₁, s₀) = y₁ := by unfold coordY; dsimp; ring
      have hNP : y₁ ∉ poorOrdZ E := by rw [← hEqY]; exact hm.2.2.1
      by_contra hlt
      exact hNP (Finset.mem_filter.mpr ⟨hm.2.2.2, lt_of_not_ge hlt⟩))
    (fun t _ => by
      unfold rep2
      refine Finset.card_le_card_of_injOn (fun y₁ => (coordD (x₀, s₀) + y₁, t - y₁)) ?_ ?_
      · intro y₁ hy₁
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hy₁ ⊢
        exact ⟨⟨(hY1Mem y₁ hy₁.1).1, hy₁.2⟩, by ring⟩
      · intro y₁ _ y₂ _ hEq
        have h1 := (Prod.mk.inj hEq).1
        linarith)
  -- Row 3 application
  have hRow3 := bipartite_shift_averaging Y2 (suppT E) (maxN E) (cardL E : ℝ) (paramK E)
    (rep3 (retainedZ E)) (fun y₂ t => t - y₂ ∈ retainedZ E)
    (fun t => coordD (x₀, s₀) + 2 * t)
    (maxN_pos hE) (Nat.cast_pos.mpr (cardL_pos hE)) (paramK_pos hE)
    (suppT_card_le_maxN E) hY2Card
    (fun y₂ hy₂ => by
      have hm := hY2Mem y₂ hy₂
      by_contra hlt
      exact hm.2.1 (Finset.mem_filter.mpr ⟨hm.2.2, lt_of_not_ge hlt⟩))
    (fun t _ => by
      unfold rep3
      refine Finset.card_le_card_of_injOn (fun y₂ => (coordD (x₀, s₀) + 2 * y₂, t - y₂)) ?_ ?_
      · intro y₂ hy₂
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hy₂ ⊢
        exact ⟨⟨(hY2Mem y₂ hy₂.1).1, hy₂.2⟩, by ring⟩
      · intro y₁ _ y₂ _ hEq
        have h2 := (Prod.mk.inj hEq).2
        linarith)
  exact ⟨hRow1, hRow2, hRow3⟩

/-- **Claim 2 of `KT4-blind-review.md`:** A common set `D_good ⊆ D` of at least `L / 2`
    differences simultaneously achieves `≥ N / (2 * K^2)` shifts `t ∈ T` with
    `≥ L / (32 * N * K^2)` representations across all three rows `2d + t`, `d + t`, `d + 2t`. -/
theorem kt4_claim2 {E : Finset (ℤ × ℤ)} (hE : E.Nonempty)
    (hInj : Set.InjOn coordD (E : Set (ℤ × ℤ))) :
    ∃ D_good : Finset ℤ,
      D_good ⊆ suppD E ∧
      (cardL E : ℝ) / 2 ≤ (D_good.card : ℝ) ∧
      ∀ d ∈ D_good,
        (maxN E : ℝ) / (2 * (paramK E) ^ 2) ≤
          (((suppT E).filter (fun t =>
            (cardL E : ℝ) / (32 * (maxN E : ℝ) * (paramK E) ^ 2) ≤
              (rep1 (retainedW E) (2 * d + t) : ℝ))).card : ℝ) ∧
        (maxN E : ℝ) / (2 * (paramK E) ^ 2) ≤
          (((suppT E).filter (fun t =>
            (cardL E : ℝ) / (32 * (maxN E : ℝ) * (paramK E) ^ 2) ≤
              (rep2 (retainedW E) (retainedZ E) (d + t) : ℝ))).card : ℝ) ∧
        (maxN E : ℝ) / (2 * (paramK E) ^ 2) ≤
          (((suppT E).filter (fun t =>
            (cardL E : ℝ) / (32 * (maxN E : ℝ) * (paramK E) ^ 2) ≤
              (rep3 (retainedZ E) (d + 2 * t) : ℝ))).card : ℝ) := by
  refine ⟨goodDiffs E, (goodDiffs_card_ge_half hE hInj).1, (goodDiffs_card_ge_half hE hInj).2, ?_⟩
  intro d hd
  have hRows := goodDiff_rows_bound hE hd
  exact ⟨hRows.1.1, hRows.2.1.1, hRows.2.2.1⟩

/-- Generic aggregation from per-difference shift bounds to global distinct-argument and energy bounds. -/
lemma aggregate_row_to_claim3
    (D_good T_set SuppR : Finset ℤ) (N : ℕ) (L K : ℝ) (a b : ℤ) (R : ℤ → ℕ)
    (ha : a ≠ 0) (hN : 0 < N) (hL : 0 < L) (hK : 0 < K)
    (hTcard : T_set.card ≤ N)
    (hDcard : L / 2 ≤ (D_good.card : ℝ))
    (hSupp : ∀ z : ℤ, 0 < R z → z ∈ SuppR)
    (hShifts : ∀ d ∈ D_good, (N : ℝ) / (2 * K ^ 2) ≤
      ((T_set.filter (fun t => L / (32 * (N : ℝ) * K ^ 2) ≤ (R (a * d + b * t) : ℝ))).card : ℝ))
    (hEnergy : ∀ d ∈ D_good, L ^ 2 / (256 * (N : ℝ) * K ^ 4) ≤
      ∑ t ∈ T_set, (R (a * d + b * t) : ℝ) ^ 2) :
    L / (4 * K ^ 2) ≤
      ((SuppR.filter (fun z => L / (32 * (N : ℝ) * K ^ 2) ≤ (R z : ℝ))).card : ℝ) ∧
    L ^ 3 / (512 * (N : ℝ) ^ 2 * K ^ 4) ≤ ∑ z ∈ SuppR, (R z : ℝ) ^ 2 := by
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let GoodZ := SuppR.filter (fun z => L / (32 * (N : ℝ) * K ^ 2) ≤ (R z : ℝ))
  let Pairs := (D_good ×ˢ T_set).filter
    (fun dt => L / (32 * (N : ℝ) * K ^ 2) ≤ (R (a * dt.1 + b * dt.2) : ℝ))
  have hPairsRow : (Pairs.card : ℝ) =
      ∑ d ∈ D_good, ((T_set.filter (fun t => L / (32 * (N : ℝ) * K ^ 2) ≤ (R (a * d + b * t) : ℝ))).card : ℝ) := by
    rw [show Pairs.card = _ from card_filter_product_fst D_good T_set
      (fun d t => L / (32 * (N : ℝ) * K ^ 2) ≤ (R (a * d + b * t) : ℝ))]
    exact Nat.cast_sum _ _
  have hPairsCol : (Pairs.card : ℝ) =
      ∑ t ∈ T_set, ((D_good.filter (fun d => L / (32 * (N : ℝ) * K ^ 2) ≤ (R (a * d + b * t) : ℝ))).card : ℝ) := by
    rw [show Pairs.card = _ from card_filter_product_snd D_good T_set
      (fun d t => L / (32 * (N : ℝ) * K ^ 2) ≤ (R (a * d + b * t) : ℝ))]
    exact Nat.cast_sum _ _
  have hPairsLo : (L / (4 * K ^ 2)) * (N : ℝ) ≤ (Pairs.card : ℝ) := by
    rw [hPairsRow]
    calc
      (L / (4 * K ^ 2)) * (N : ℝ) = (L / 2) * ((N : ℝ) / (2 * K ^ 2)) := by ring
      _ ≤ (D_good.card : ℝ) * ((N : ℝ) / (2 * K ^ 2)) :=
            mul_le_mul_of_nonneg_right hDcard (by positivity)
      _ = ∑ _d ∈ D_good, ((N : ℝ) / (2 * K ^ 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ d ∈ D_good, ((T_set.filter
            (fun t => L / (32 * (N : ℝ) * K ^ 2) ≤ (R (a * d + b * t) : ℝ))).card : ℝ) :=
            Finset.sum_le_sum hShifts
  have hPairsUp : (Pairs.card : ℝ) ≤ (GoodZ.card : ℝ) * (N : ℝ) := by
    rw [hPairsCol]
    calc
      ∑ t ∈ T_set, ((D_good.filter
          (fun d => L / (32 * (N : ℝ) * K ^ 2) ≤ (R (a * d + b * t) : ℝ))).card : ℝ)
          ≤ ∑ _t ∈ T_set, (GoodZ.card : ℝ) := by
            refine Finset.sum_le_sum (fun t _ => Nat.cast_le.mpr ?_)
            refine Finset.card_le_card_of_injOn (fun d => a * d + b * t) ?_ ?_
            · intro d hd
              rw [Finset.mem_coe] at hd ⊢
              have hd' := Finset.mem_filter.mp hd
              have hPosR : (0 : ℝ) < (R (a * d + b * t) : ℝ) :=
                lt_of_lt_of_le (by positivity) hd'.2
              have hPosNat : 0 < R (a * d + b * t) := Nat.cast_pos.mp hPosR
              exact Finset.mem_filter.mpr ⟨hSupp _ hPosNat, hd'.2⟩
            · intro d₁ _ d₂ _ hEq
              exact mul_left_cancel₀ ha (by linarith)
      _ = (T_set.card : ℝ) * (GoodZ.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (GoodZ.card : ℝ) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hTcard) (Nat.cast_nonneg _)
      _ = (GoodZ.card : ℝ) * (N : ℝ) := by ring
  have hClaimM : L / (4 * K ^ 2) ≤ (GoodZ.card : ℝ) :=
    le_of_mul_le_mul_right (le_trans hPairsLo hPairsUp) hNR
  have hPerT : ∀ t ∈ T_set,
      ∑ d ∈ D_good, (R (a * d + b * t) : ℝ) ^ 2 ≤ ∑ z ∈ SuppR, (R z : ℝ) ^ 2 := by
    intro t _
    let Dnz := D_good.filter (fun d => 0 < R (a * d + b * t))
    have hEqNz : ∑ d ∈ D_good, (R (a * d + b * t) : ℝ) ^ 2 =
        ∑ d ∈ Dnz, (R (a * d + b * t) : ℝ) ^ 2 := by
      refine (Finset.sum_subset (Finset.filter_subset _ D_good) (fun d hd hNot => ?_)).symm
      have hz0 : R (a * d + b * t) = 0 := by
        by_contra hne
        exact hNot (Finset.mem_filter.mpr ⟨hd, Nat.pos_of_ne_zero hne⟩)
      simp [hz0]
    rw [hEqNz]
    have hImgSub : Dnz.image (fun d => a * d + b * t) ⊆ SuppR := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨d, hd, rfl⟩
      exact hSupp _ (Finset.mem_filter.mp hd).2
    have hImgSum : ∑ d ∈ Dnz, (R (a * d + b * t) : ℝ) ^ 2 =
        ∑ z ∈ Dnz.image (fun d => a * d + b * t), (R z : ℝ) ^ 2 := by
      rw [Finset.sum_image]
      intro d₁ _ d₂ _ hEq
      exact mul_left_cancel₀ ha (by linarith)
    rw [hImgSum]
    exact Finset.sum_le_sum_of_subset_of_nonneg hImgSub (fun _ _ _ => sq_nonneg _)
  have hClaimE : L ^ 3 / (512 * (N : ℝ) ^ 2 * K ^ 4) ≤ ∑ z ∈ SuppR, (R z : ℝ) ^ 2 := by
    have hDblLo : L ^ 3 / (512 * (N : ℝ) * K ^ 4) ≤
        ∑ d ∈ D_good, ∑ t ∈ T_set, (R (a * d + b * t) : ℝ) ^ 2 := by
      calc
        L ^ 3 / (512 * (N : ℝ) * K ^ 4)
            = (L / 2) * (L ^ 2 / (256 * (N : ℝ) * K ^ 4)) := by ring
        _ ≤ (D_good.card : ℝ) * (L ^ 2 / (256 * (N : ℝ) * K ^ 4)) :=
              mul_le_mul_of_nonneg_right hDcard (by positivity)
        _ = ∑ _d ∈ D_good, (L ^ 2 / (256 * (N : ℝ) * K ^ 4)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ d ∈ D_good, ∑ t ∈ T_set, (R (a * d + b * t) : ℝ) ^ 2 :=
              Finset.sum_le_sum hEnergy
    have hDblUp : ∑ d ∈ D_good, ∑ t ∈ T_set, (R (a * d + b * t) : ℝ) ^ 2 ≤
        (N : ℝ) * ∑ z ∈ SuppR, (R z : ℝ) ^ 2 := by
      rw [Finset.sum_comm]
      calc
        ∑ t ∈ T_set, ∑ d ∈ D_good, (R (a * d + b * t) : ℝ) ^ 2
            ≤ ∑ _t ∈ T_set, ∑ z ∈ SuppR, (R z : ℝ) ^ 2 := Finset.sum_le_sum hPerT
        _ = (T_set.card : ℝ) * ∑ z ∈ SuppR, (R z : ℝ) ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N : ℝ) * ∑ z ∈ SuppR, (R z : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hTcard)
                (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    have hMul : (L ^ 3 / (512 * (N : ℝ) ^ 2 * K ^ 4)) * (N : ℝ) ≤
        (∑ z ∈ SuppR, (R z : ℝ) ^ 2) * (N : ℝ) := by
      have hId : (L ^ 3 / (512 * (N : ℝ) ^ 2 * K ^ 4)) * (N : ℝ) =
          L ^ 3 / (512 * (N : ℝ) * K ^ 4) := by
        have hN0 : (N : ℝ) ≠ 0 := ne_of_gt hNR
        field_simp
      linarith [le_trans hDblLo hDblUp, hId]
    exact le_of_mul_le_mul_right hMul hNR
  exact ⟨hClaimM, hClaimE⟩

lemma mem_suppRep1_of_pos {W : Finset ℤ} {z : ℤ} (h : 0 < rep1 W z) : z ∈ suppRep1 W := by
  rcases Finset.card_pos.mp h with ⟨ww, hww⟩
  rcases Finset.mem_filter.mp hww with ⟨hProd, rfl⟩
  exact Finset.mem_image_of_mem _ hProd

lemma mem_suppRep2_of_pos {W Z : Finset ℤ} {z : ℤ} (h : 0 < rep2 W Z z) : z ∈ suppRep2 W Z := by
  rcases Finset.card_pos.mp h with ⟨wv, hwv⟩
  rcases Finset.mem_filter.mp hwv with ⟨hProd, rfl⟩
  exact Finset.mem_image_of_mem _ hProd

lemma mem_suppRep3_of_pos {Z : Finset ℤ} {z : ℤ} (h : 0 < rep3 Z z) : z ∈ suppRep3 Z := by
  rcases Finset.card_pos.mp h with ⟨vv, hvv⟩
  rcases Finset.mem_filter.mp hvv with ⟨hProd, rfl⟩
  exact Finset.mem_image_of_mem _ hProd

/-- **Claim 3 of `KT4-blind-review.md`:** Each of `R₁`, `R₂`, `R₃` has at least `L / (4 * K^2)`
    distinct high-multiplicity arguments (`≥ L / (32 * N * K^2)`) and representation energy
    `∑ z, Rᵢ(z)^2 ≥ L^3 / (512 * N^2 * K^4)`. -/
theorem kt4_claim3 {E : Finset (ℤ × ℤ)} (hE : E.Nonempty)
    (hInj : Set.InjOn coordD (E : Set (ℤ × ℤ))) :
    let W := retainedW E
    let Z := retainedZ E
    let N := maxN E
    let L := (cardL E : ℝ)
    let K := paramK E
    (L / (4 * K ^ 2) ≤
      (((suppRep1 W).filter (fun z => L / (32 * (N : ℝ) * K ^ 2) ≤ (rep1 W z : ℝ))).card : ℝ) ∧
     L ^ 3 / (512 * (N : ℝ) ^ 2 * K ^ 4) ≤ ∑ z ∈ suppRep1 W, (rep1 W z : ℝ) ^ 2) ∧
    (L / (4 * K ^ 2) ≤
      (((suppRep2 W Z).filter (fun z => L / (32 * (N : ℝ) * K ^ 2) ≤ (rep2 W Z z : ℝ))).card : ℝ) ∧
     L ^ 3 / (512 * (N : ℝ) ^ 2 * K ^ 4) ≤ ∑ z ∈ suppRep2 W Z, (rep2 W Z z : ℝ) ^ 2) ∧
    (L / (4 * K ^ 2) ≤
      (((suppRep3 Z).filter (fun z => L / (32 * (N : ℝ) * K ^ 2) ≤ (rep3 Z z : ℝ))).card : ℝ) ∧
     L ^ 3 / (512 * (N : ℝ) ^ 2 * K ^ 4) ≤ ∑ z ∈ suppRep3 Z, (rep3 Z z : ℝ) ^ 2) := by
  have hD := (goodDiffs_card_ge_half hE hInj).2
  have h1 := aggregate_row_to_claim3 (goodDiffs E) (suppT E) (suppRep1 (retainedW E))
    (maxN E) (cardL E : ℝ) (paramK E) 2 1 (rep1 (retainedW E)) (by norm_num)
    (maxN_pos hE) (Nat.cast_pos.mpr (cardL_pos hE)) (paramK_pos hE)
    (suppT_card_le_maxN E) hD (fun _ => mem_suppRep1_of_pos)
    (fun d hd => by simpa only [one_mul] using (goodDiff_rows_bound hE hd).1.1)
    (fun d hd => by simpa only [one_mul] using (goodDiff_rows_bound hE hd).1.2)
  have h2 := aggregate_row_to_claim3 (goodDiffs E) (suppT E)
    (suppRep2 (retainedW E) (retainedZ E))
    (maxN E) (cardL E : ℝ) (paramK E) 1 1 (rep2 (retainedW E) (retainedZ E)) (by norm_num)
    (maxN_pos hE) (Nat.cast_pos.mpr (cardL_pos hE)) (paramK_pos hE)
    (suppT_card_le_maxN E) hD (fun _ => mem_suppRep2_of_pos)
    (fun d hd => by simpa only [one_mul] using (goodDiff_rows_bound hE hd).2.1.1)
    (fun d hd => by simpa only [one_mul] using (goodDiff_rows_bound hE hd).2.1.2)
  have h3 := aggregate_row_to_claim3 (goodDiffs E) (suppT E) (suppRep3 (retainedZ E))
    (maxN E) (cardL E : ℝ) (paramK E) 1 2 (rep3 (retainedZ E)) (by norm_num)
    (maxN_pos hE) (Nat.cast_pos.mpr (cardL_pos hE)) (paramK_pos hE)
    (suppT_card_le_maxN E) hD (fun _ => mem_suppRep3_of_pos)
    (fun d hd => by simpa only [one_mul] using (goodDiff_rows_bound hE hd).2.2.1)
    (fun d hd => by simpa only [one_mul] using (goodDiff_rows_bound hE hd).2.2.2)
  exact ⟨h1, h2, h3⟩

/-- Pure-natural polynomial corollary eliminating `K` and all fractional powers:
    `L^11 ≤ 512 * 4096^4 * N^16 * ∑ z, Rᵢ(z)^2` for `i = 1, 2, 3`. -/
theorem kt4_claim3_nat {E : Finset (ℤ × ℤ)} (hE : E.Nonempty)
    (hInj : Set.InjOn coordD (E : Set (ℤ × ℤ))) :
    let W := retainedW E
    let Z := retainedZ E
    (cardL E) ^ 11 ≤ 512 * 4096 ^ 4 * (maxN E) ^ 16 * ∑ z ∈ suppRep1 W, (rep1 W z) ^ 2 ∧
    (cardL E) ^ 11 ≤ 512 * 4096 ^ 4 * (maxN E) ^ 16 * ∑ z ∈ suppRep2 W Z, (rep2 W Z z) ^ 2 ∧
    (cardL E) ^ 11 ≤ 512 * 4096 ^ 4 * (maxN E) ^ 16 * ∑ z ∈ suppRep3 Z, (rep3 Z z) ^ 2 := by
  have hc3 := kt4_claim3 hE hInj
  have hNR : (0 : ℝ) < (maxN E : ℝ) := Nat.cast_pos.mpr (maxN_pos hE)
  have hLR : (0 : ℝ) < (cardL E : ℝ) := Nat.cast_pos.mpr (cardL_pos hE)
  have hK4 : (paramK E) ^ 4 = 4096 ^ 4 * (maxN E : ℝ) ^ 14 / (cardL E : ℝ) ^ 8 := by
    rw [paramK_eq hE]
    have hSq : (Real.sqrt (maxN E)) ^ 4 = (maxN E : ℝ) ^ 2 := by
      have h2 : (Real.sqrt (maxN E)) ^ 2 = (maxN E : ℝ) := Real.sq_sqrt (le_of_lt hNR)
      calc
        (Real.sqrt (maxN E)) ^ 4 = ((Real.sqrt (maxN E)) ^ 2) ^ 2 := by ring
        _ = (maxN E : ℝ) ^ 2 := by rw [h2]
    rw [div_pow, mul_pow, mul_pow, hSq]
    ring
  have hLHS : (cardL E : ℝ) ^ 3 / (512 * (maxN E : ℝ) ^ 2 * (paramK E) ^ 4) =
      (cardL E : ℝ) ^ 11 / (512 * 4096 ^ 4 * (maxN E : ℝ) ^ 16) := by
    rw [hK4]
    have hN0 : (maxN E : ℝ) ≠ 0 := ne_of_gt hNR
    have hL0 : (cardL E : ℝ) ≠ 0 := ne_of_gt hLR
    field_simp
  have hDenPos : (0 : ℝ) < 512 * 4096 ^ 4 * (maxN E : ℝ) ^ 16 := by positivity
  have hConv : ∀ S : ℝ, (cardL E : ℝ) ^ 3 / (512 * (maxN E : ℝ) ^ 2 * (paramK E) ^ 4) ≤ S →
      (cardL E : ℝ) ^ 11 ≤ (512 * 4096 ^ 4 * (maxN E : ℝ) ^ 16) * S := by
    intro S hS
    rw [hLHS, div_le_iff₀ hDenPos] at hS
    linarith
  have e1 := hConv _ hc3.1.2
  have e2 := hConv _ hc3.2.1.2
  have e3 := hConv _ hc3.2.2.2
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast e1
  · exact_mod_cast e2
  · exact_mod_cast e3

end
end Dec2026Bounds.KatzTaoFourSlope
