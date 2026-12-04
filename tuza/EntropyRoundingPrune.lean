module

public import CappedPackingDual
public import EntropyRoundingBudget

@[expose] public section


namespace TuzaSplit.EntropyRoundingPrune

open Finset TuzaSplit.CappedPackingDual

variable {I J Ω : Type*} [Fintype I] [Fintype J] [Fintype Ω]

/-- Deterministic pruning on a physical zero-one incidence matrix. Each
object's mass only decreases, and every surviving resource has load at
most one. A resource initially overloaded by t costs at most t in total. -/
theorem prune (A : I → J → ℝ) (hA : ∀ i j, A i j = 0 ∨ A i j = 1)
    (x : I → ℝ) (hx : 0 ≤ x) :
    ∃ y ∈ Set.Icc 0 x, (∀ j, load A y j ≤ 1) ∧
      (∑ i, x i) - (∑ j, max 0 (load A x j - 1)) ≤ ∑ i, y i := by
  obtain ⟨y,z,hy,hz,hL,he⟩ := capped_duality A hA (fun _ => 1) x (fun _ => le_rfl) hx
  refine ⟨y,hy,hL,?_⟩
  simp only [mul_one] at he
  have ht : (∑ i, x i * price A z i) = ∑ j, z j * load A x j := by
    unfold price load
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    ring
  have hl : (∑ i, x i) - (∑ j, z j * load A x j) ≤
      ∑ i, x i * max 0 (1 - price A z i) := by
    rw [← ht, ← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    calc x i - x i * price A z i = x i*(1 - price A z i) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (hx i)
  have hr : (∑ j, z j * load A x j) - (∑ j, z j) ≤ ∑ j, max 0 (load A x j - 1) := by
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro j _
    calc z j * load A x j - z j = z j * (load A x j - 1) := by ring
         _ ≤ z j * max 0 (load A x j - 1) :=
           mul_le_mul_of_nonneg_left (le_max_right _ _) (hz.1 j)
         _ ≤ 1 * max 0 (load A x j - 1) :=
           mul_le_mul_of_nonneg_right (hz.2 j) (le_max_left _ _)
         _ = _ := one_mul _
  linarith

/-- Finite one-sided second-moment estimate for a load with target at most
one. The target can depend on the outcome, e.g. it can vanish on death. -/
theorem expected_overload (π : Ω → ℝ) (hπ : 0 ≤ π) (h1 : ∑ ω, π ω = 1)
    (L ref : Ω → ℝ) (href : ∀ ω, ref ω ≤ 1) (s : ℝ) (hs : 0 < s)
    (hvar : (∑ ω, π ω * (L ω - ref ω)^2) ≤ s^2) :
    (∑ ω, π ω * max 0 (L ω - 1)) ≤ s := by
  have hpt (ω : Ω) : (2*s)*max 0 (L ω - 1) ≤ (L ω - ref ω)^2 + s^2 := by
    by_cases h : 0 ≤ L ω - 1
    · rw [max_eq_right h]
      nlinarith only [sq_nonneg (L ω - ref ω - s), mul_nonneg hs.le (sub_nonneg.mpr (href ω))]
    · rw [max_eq_left (le_of_not_ge h), mul_zero]
      positivity
  have h := sum_le_sum (s := (univ : Finset Ω)) fun ω _ =>
    mul_le_mul_of_nonneg_left (hpt ω) (hπ ω)
  have lhs : (∑ ω, π ω * (2*s * max 0 (L ω - 1))) =
      (2*s) * ∑ ω, π ω * max 0 (L ω - 1) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro ω _
    ring
  rw [lhs] at h
  simp only [mul_add, sum_add_distrib, ← sum_mul, h1, one_mul] at h
  by_contra! hn
  nlinarith only [h,hvar,mul_pos hs (sub_pos.mpr hn)]

/-- This supplies the scalar step of 'Entropy93.rounding_schedule_budget'
from the raw expected mass and a one-round second-moment estimate
at each resource. The same outcome-dependent trimmed weights meet all loads. -/
theorem expected_pruned_round (A : I → J → ℝ) (hA : ∀ i j, A i j = 0 ∨ A i j = 1)
    (π : Ω → ℝ) (hπ : 0 ≤ π) (h1 : ∑ ω, π ω = 1)
    (x : Ω → I → ℝ) (hx : ∀ ω, 0 ≤ x ω) (ref : Ω → J → ℝ)
    (href : ∀ ω j, ref ω j ≤ 1) (p W s : ℝ) (hs : 0 < s)
    (hmass : p*W ≤ ∑ ω, π ω * ∑ i, x ω i)
    (hvar : ∀ j, (∑ ω, π ω * (load A (x ω) j - ref ω j)^2) ≤ s^2) :
    ∃ y : Ω → I → ℝ, (∀ ω, y ω ∈ Set.Icc 0 (x ω) ∧ ∀ j, load A (y ω) j ≤ 1) ∧
      p*W - (Fintype.card J : ℝ)*s ≤ ∑ ω, π ω * ∑ i, y ω i := by
  classical
  choose y hy hL hcost using fun ω => prune A hA (x ω) (hx ω)
  refine ⟨y,fun ω => ⟨hy ω,hL ω⟩,?_⟩
  have htot : (∑ ω, π ω * ∑ j, max 0 (load A (x ω) j - 1)) ≤ (Fintype.card J : ℝ)*s := by
    simp only [mul_sum]
    rw [sum_comm]
    simpa using sum_le_sum (s := (univ : Finset J)) (fun j _ =>
      expected_overload π hπ h1 (fun ω => load A (x ω) j) (fun ω => ref ω j)
        (fun ω => href ω j) s hs (hvar j))
  have hh := sum_le_sum (s := (univ : Finset Ω)) fun ω _ =>
    mul_le_mul_of_nonneg_left (hcost ω) (hπ ω)
  simp only [mul_sub, sum_sub_distrib] at hh
  linarith

#print axioms expected_pruned_round

end TuzaSplit.EntropyRoundingPrune
