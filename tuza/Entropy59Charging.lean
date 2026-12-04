module

public import EntropyLocalGain
public import Entropy93Tower

@[expose] public section


namespace TuzaSplit.Entropy93

open Finset

/-- Each surviving reference triangle can charge its three pairs. A single
normalised gain for each pair dominates all the local uses of that pair. -/
theorem simultaneous_pair_charge {T P : Type*} [Fintype T] [Fintype P]
    (mass : T → ℝ) (pair : T → Fin 3 → P) (areaMass gain : P → ℝ)
    (w localGain : T → Fin 3 → ℝ) (p before after : ℝ)
    (hm : ∀ t, 0 ≤ mass t) (hg : ∀ i, 0 ≤ gain i)
    (hlocal0 : ∀ t i, 0 ≤ localGain t i)
    (hlocal : ∀ t i, -Real.log (1-min (w t i) (3/4)) - 17/10^6 ≤ localGain t i)
    (hprod : ∀ t, (∏ i, (1-w t i)) ≤ 2501/10000)
    (hdom : ∀ t i, localGain t i ≤ gain (pair t i))
    [DecidableEq P]
    (hload : ∀ j, (∑ t, ∑ i : Fin 3, if pair t i = j then mass t else 0) ≤ areaMass j)
    (hs : (1-3/10^6)*p ≤ ∑ t, mass t)
    (henergy : (∑ j, areaMass j*gain j) ≤ after-before) :
    (1385/1000)*(1-3/10^6)*p ≤ after-before := by
  classical
  have each (t : T) : (1385/1000 : ℝ) ≤ ∑ i, gain (pair t i) :=
    (three_product_entropy_gain (w t) (localGain t) (hlocal0 t) (hlocal t) (hprod t)).le.trans
      (sum_le_sum fun i _ => hdom t i)
  calc
    _ ≤ (1385/1000)*(∑ t, mass t) := by linarith only [hs]
    _ = ∑ t, mass t*(1385/1000) := by rw [mul_comm, sum_mul]
    _ ≤ ∑ t, mass t*(∑ i, gain (pair t i)) := sum_le_sum fun t _ =>
      mul_le_mul_of_nonneg_left (each t) (hm t)
    _ = ∑ j, (∑ t, ∑ i : Fin 3, if pair t i = j then mass t else 0)*gain j := by
      simp only [sum_mul, mul_sum, ite_mul, zero_mul]
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl
      intro t _
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl
      intro i _
      simp
    _ ≤ ∑ j, areaMass j*gain j := sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hload j) (hg j)
    _ ≤ _ := henergy

/-- Under the size bounds, all 54 refinements fit the same explicit order.
Their combined gains contradict nonpositivity of the entropy potential. -/
theorem exclude_54_refinements (n : ℕ) (hn : twr 59 ≤ n) (k : ℕ → ℕ)
    (hk0 : k 0 ≤ 2^102) (hstep : ∀ i, k (i+1) ≤ 2^(2^742*(k i)^2))
    (p : ℝ) (hp : 0 < p) (φ : ℕ → ℝ) (hinit : -3*p*(249/10) < φ 0)
    (hlast : φ 54 ≤ 0)
    (hgain : ∀ i < 54, (2 : ℕ)^600 * 2^369 * (k i)^3 ≤ n →
        (1385/1000)*(1-3/10^6)*p ≤ φ (i+1)-φ i) : False := by
  have steps (i : ℕ) (hi : i ≤ 54) :
      φ 0 + i*((1385/1000)*(1-3/10^6)*p) ≤ φ i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have lt : i < 54 := by omega
      have g := hgain i lt ((count_budget_59 k hk0 hstep i lt).trans hn)
      have prev := ih lt.le
      push_cast
      linarith only [prev,g]
  have last := steps 54 (le_refl _)
  norm_num at last
  linarith

#print axioms simultaneous_pair_charge
#print axioms exclude_54_refinements

end TuzaSplit.Entropy93
