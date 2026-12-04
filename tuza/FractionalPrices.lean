module

public import ResidualPrices
public import ResidualGraph
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section


namespace TuzaSplit.FractionalPrices

open Finset TuzaSplit.SplitResidual
open scoped Sym2

noncomputable def integerPrice {V : Type*} (z : Sym2 V → ℝ) (M : ℕ) (e : Sym2 V) : ℕ :=
  min (3*M) ⌈3*(M : ℝ)*z e⌉₊

private theorem price_sum (x y z : ℝ) (M : ℕ) (hs : 1 ≤ x+y+z) :
    3*M ≤ min (3*M) ⌈3*(M : ℝ)*x⌉₊ + min (3*M) ⌈3*(M : ℝ)*y⌉₊ +
       min (3*M) ⌈3*(M : ℝ)*z⌉₊ := by
  by_cases hx : 3*M ≤ ⌈3*(M : ℝ)*x⌉₊
  · rw [min_eq_left hx]
    omega
  by_cases hy : 3*M ≤ ⌈3*(M : ℝ)*y⌉₊
  · rw [min_eq_left hy]
    omega
  by_cases hz : 3*M ≤ ⌈3*(M : ℝ)*z⌉₊
  · rw [min_eq_left hz]
    omega
  rw [min_eq_right (le_of_not_ge hx),min_eq_right (le_of_not_ge hy),min_eq_right (le_of_not_ge hz)]
  have h1 := Nat.le_ceil (3*(M : ℝ)*x)
  have h2 := Nat.le_ceil (3*(M : ℝ)*y)
  have h3 := Nat.le_ceil (3*(M : ℝ)*z)
  exact_mod_cast (show 3*(M : ℝ) ≤
      (⌈3*(M : ℝ)*x⌉₊ : ℝ) + (⌈3*(M : ℝ)*y⌉₊ : ℝ) + (⌈3*(M : ℝ)*z⌉₊ : ℝ) by
    nlinarith [mul_nonneg (Nat.cast_nonneg M : 0 ≤ (M : ℝ)) (sub_nonneg.mpr hs)])

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Convert a real triangle cover into prices with denominator (3M).
The total cost increases by at most one unit in the numerator per edge. -/
theorem round_cover (E : Finset (Sym2 V)) (hE : E ⊆ cliqueEdges)
    (z : Sym2 V → ℝ) (M : ℕ)
    (hn : ∀ e ∈ E, 0 ≤ z e)
    (hc : ∀ T, IsPureTriangle E T → 1 ≤ ∑ e ∈ T, z e) :
    (∀ e ∈ E, integerPrice z M e ≤ 3*M) ∧
    (∀ a b c, IsPureTriangle E (pure a b c) →
      3*M ≤ integerPrice z M s(a,b) + integerPrice z M s(a,c) + integerPrice z M s(b,c)) ∧
    (∑ e ∈ E, (integerPrice z M e : ℝ)) ≤
      3*(M : ℝ)*(∑ e ∈ E, z e) + E.card := by
  classical
  refine ⟨fun _ _ => min_le_left _ _,?_,?_⟩
  · intro a b c ht
    have hnd {x y : V} (he : s(x,y) ∈ pure a b c) : x ≠ y :=
      Sym2.mk_isDiag_iff.not.mp (mem_filter.mp (hE (ht.1 he))).2
    have hab := hnd (show s(a,b) ∈ pure a b c by simp [SplitResidual.pure])
    have hac := hnd (show s(a,c) ∈ pure a b c by simp [SplitResidual.pure])
    have hbc := hnd (show s(b,c) ∈ pure a b c by simp [SplitResidual.pure])
    have h12 : s(a,b) ≠ s(a,c) := by
      intro h
      rcases (Sym2.mk_eq_mk_iff (p := (a,b)) (q := (a,c))).mp h with h' | h'
      · exact hbc (congrArg Prod.snd h')
      · exact hac (congrArg Prod.fst h')
    have h13 : s(a,b) ≠ s(b,c) := by
      intro h
      rcases (Sym2.mk_eq_mk_iff (p := (a,b)) (q := (b,c))).mp h with h' | h'
      · exact hab (congrArg Prod.fst h')
      · exact hac (congrArg Prod.fst h')
    have h23 : s(a,c) ≠ s(b,c) := by
      intro h
      rcases (Sym2.mk_eq_mk_iff (p := (a,c)) (q := (b,c))).mp h with h' | h'
      · exact hab (congrArg Prod.fst h')
      · exact hac (congrArg Prod.fst h')
    have h := hc _ ht
    simp [SplitResidual.pure,h12,h13,h23] at h
    exact price_sum (z s(a,b)) (z s(a,c)) (z s(b,c)) M (by linarith)
  · calc
      _ ≤ ∑ e ∈ E, (3*(M : ℝ)*z e+1) := by
        apply sum_le_sum
        intro e he
        have h1 : (integerPrice z M e : ℝ) ≤ (⌈3*(M : ℝ)*z e⌉₊ : ℝ) := by
          unfold integerPrice
          exact_mod_cast (min_le_right (3*M) ⌈3*(M : ℝ)*z e⌉₊)
        have h0 : 0 ≤ 3*(M : ℝ)*z e :=
          mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg M)) (hn e he)
        have h2 := Nat.ceil_lt_add_one h0
        exact h1.trans h2.le
      _ = _ := by simp [sum_add_distrib,mul_sum]

/-- A common denominator can be chosen independently of the graph and
of its real fractional cover. Half of the tolerance pays for rounding. -/
theorem rounded_gap (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, 0 < M ∧
      ∀ (E : Finset (Sym2 V)), E ⊆ cliqueEdges →
      ∀ (z : Sym2 V → ℝ) (r : ℕ), (∀ e ∈ E, 0 ≤ z e) →
      (∀ T, IsPureTriangle E T → 1 ≤ ∑ e ∈ T, z e) →
      (∑ e ∈ E, z e) ≤ (r : ℝ) + ε*(Fintype.card V : ℝ)^2/2 →
      ∃ w : Sym2 V → ℕ,
        (∀ e ∈ E, w e ≤ 3*M) ∧
        (∀ a b c, IsPureTriangle E (pure a b c) →
          3*M ≤ w s(a,b) + w s(a,c) + w s(b,c)) ∧
        (∑ e ∈ E, (w e : ℝ)) ≤ 3*(M : ℝ)*((r : ℝ) + ε*(Fintype.card V : ℝ)^2) := by
  obtain ⟨M,hM⟩ := exists_nat_gt (1/ε)
  have hM' : 1 < (M : ℝ)*ε := (div_lt_iff₀ hε).mp hM
  have hm : 0 < M := by
    have hm' : 0 < (M : ℝ) := by
      by_contra! h
      linarith [mul_nonpos_of_nonpos_of_nonneg h hε.le]
    exact_mod_cast hm'
  refine ⟨M,hm,?_⟩
  intro E hE z r hz hc hcost
  obtain ⟨h1,h2,h3⟩ := round_cover E hE z M hz hc
  refine ⟨integerPrice z M,h1,h2,?_⟩
  have he : E.card ≤ (Fintype.card V).choose 2 := by
    rw [←ResidualGraph.card_cliqueEdges]
    exact card_le_card hE
  have hE' : 2*E.card ≤ (Fintype.card V)^2 := by
    rw [Nat.choose_two_right (Fintype.card V)] at he
    have hl := Nat.mul_le_mul_left (Fintype.card V) (Nat.sub_le (Fintype.card V) 1)
    rw [←pow_two] at hl
    omega
  have he' : 2*(E.card : ℝ) ≤ (Fintype.card V : ℝ)^2 := by exact_mod_cast hE'
  have hround : (E.card : ℝ) ≤ (3*(M : ℝ))*(ε*(Fintype.card V : ℝ)^2/2) := by
    nlinarith [mul_nonneg (show 0 ≤ 3*(M : ℝ)*ε-1 by linarith)
      (sq_nonneg (Fintype.card V : ℝ))]
  calc
    _ ≤ 3*(M : ℝ)*(∑ e ∈ E, z e)+E.card := h3
    _ ≤ 3*(M : ℝ)*((r : ℝ) + ε*(Fintype.card V : ℝ)^2/2)+E.card := by gcongr
    _ ≤ _ := by linarith

#print axioms round_cover
#print axioms rounded_gap

end TuzaSplit.FractionalPrices
