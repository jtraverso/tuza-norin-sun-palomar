module

public import Mathlib.Tactic

@[expose] public section


namespace TuzaSplit.CyclicPriceProjection

open Finset

/-- The gap of one unit between the two integer thresholds
gives a deficit for the first class and a rescaling for the second. -/
theorem discretized_prices (M x y z : ℝ) (hM : 3 < M)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    let d : ℝ := (⌊M*x⌋₊ : ℝ) + ⌊M*y⌋₊ + ⌊M*z⌋₊
    (d ≤ M-4 → 1/M < 1-(x+y+z)) ∧
      (M-3 ≤ d → 1 ≤ (M/(M-3))*(x+y+z)) := by
  dsimp
  have hpos : 0 < M := by linarith
  constructor
  · intro hd
    have h1 := Nat.lt_floor_add_one (M*x)
    have h2 := Nat.lt_floor_add_one (M*y)
    have h3 := Nat.lt_floor_add_one (M*z)
    apply (div_lt_iff₀ hpos).mpr
    linarith only [h1,h2,h3,hd]
  · intro hd
    have h1 := Nat.floor_le (mul_nonneg hpos.le hx)
    have h2 := Nat.floor_le (mul_nonneg hpos.le hy)
    have h3 := Nat.floor_le (mul_nonneg hpos.le hz)
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (sub_pos.mpr hM)).mpr
    linarith only [h1,h2,h3,hd]

theorem capped_dual_bad_count {T : Type*} [DecidableEq T] (all low : Finset T)
    (hsub : low ⊆ all) (deficit : T → ℝ) (b M budget : ℝ)
    (hb : 0 < b) (hM : 0 < M) (h0 : ∀ t ∈ all, 0 ≤ deficit t)
    (hlow : ∀ t ∈ low, 1/M ≤ deficit t)
    (hcost : b*(∑ t ∈ all, deficit t) ≤ budget) :
    (low.card : ℝ) ≤ M*budget/b := by
  have hsum : (low.card : ℝ)/M ≤ ∑ t ∈ all, deficit t := by
    calc
      _ = ∑ _ ∈ low, (1 : ℝ)/M := by simp [div_eq_mul_inv]
      _ ≤ ∑ t ∈ low, deficit t := sum_le_sum hlow
      _ ≤ ∑ t ∈ all, deficit t := sum_le_sum_of_subset_of_nonneg hsub (fun t ht _ => h0 t ht)
  have hs := (div_le_iff₀ hM).mp hsum
  have ht := (mul_le_mul_of_nonneg_left hs hb.le).trans
    (show b*((∑ t ∈ all, deficit t)*M) ≤ M*budget from by
      rw [mul_comm M budget, ←mul_assoc]
      exact mul_le_mul_of_nonneg_right hcost hM.le)
  apply (le_div_iff₀ hb).mpr
  simpa only [mul_comm b (low.card : ℝ)] using ht

#print axioms discretized_prices
#print axioms capped_dual_bad_count

end TuzaSplit.CyclicPriceProjection
