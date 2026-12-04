module

public import Mathlib.Topology.Sion
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Convex.Quasiconvex

@[expose] public section


/-! Finite capped packing duality with a compact price box and Sion's theorem. -/

namespace TuzaSplit.CappedPackingDual

open Finset
open scoped BigOperators

variable {I J : Type*} [Fintype I] [Fintype J]

private def dot {K : Type*} [Fintype K] (x c : K → ℝ) := ∑ i, x i * c i

private theorem dot_affine {K : Type*} [Fintype K] (x y c : K → ℝ) (a b : ℝ) :
    dot (a • x + b • y) c = a * dot x c + b * dot y c := by
  simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
    add_mul, mul_assoc, Finset.sum_add_distrib]

private theorem continuous_dot {K : Type*} [Fintype K] (c : K → ℝ) :
    Continuous (fun x : K → ℝ => dot x c) := by
  unfold dot
  fun_prop

/-- Load on a physical edge, for the zero-one incidence matrix. -/
noncomputable def load (A : I → J → ℝ) (w : I → ℝ) (j : J) := ∑ i, w i * A i j

/-- Sum of edge prices on a packing object. -/
noncomputable def price (A : I → J → ℝ) (z : J → ℝ) (i : I) := ∑ j, z j * A i j

private noncomputable def payout (A : I → J → ℝ) (d : I → ℝ) (z : J → ℝ) (w : I → ℝ) :=
  dot w d + dot z (fun j => 1 - load A w j)

private theorem payout_eq (A : I → J → ℝ) (d : I → ℝ) (z : J → ℝ) (w : I → ℝ) :
    payout A d z w = (∑ j, z j) + dot w (fun i => d i - price A z i) := by
  simp only [payout, dot, load, price, mul_sub, mul_one, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm (s := (univ : Finset J)) (t := (univ : Finset I))]
  have h : (∑ i, ∑ j, z j * (w i * A i j)) = ∑ i, ∑ j, w i * (z j * A i j) := by
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  linarith

private theorem box_convex {K : Type*} (u : K → ℝ) : Convex ℝ (Set.Icc 0 u) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  intro i
  calc a * x i + b * y i ≤ a * u i + b * u i :=
          add_le_add (mul_le_mul_of_nonneg_left (hx.2 i) ha) (mul_le_mul_of_nonneg_left (hy.2 i) hb)
       _ = u i := by rw [← add_mul, hab, one_mul]

private theorem saddle (A : I → J → ℝ) (d b : I → ℝ) (hb : 0 ≤ b) :
    ∃ z ∈ Set.Icc (0 : J → ℝ) (fun _ => 2), ∃ w ∈ Set.Icc (0 : I → ℝ) b,
      IsSaddlePointOn (Set.Icc 0 (fun _ : J => (2 : ℝ))) (Set.Icc 0 b) (payout A d) z w := by
  have hc : Convex ℝ (Set.Icc (0 : J → ℝ) (fun _ => 2)) := box_convex _
  have hd : Convex ℝ (Set.Icc (0 : I → ℝ) b) := box_convex _
  refine Sion.exists_isSaddlePointOn (f := payout A d) ⟨0, le_rfl, fun _ => by norm_num⟩ hc isCompact_Icc ?_ ?_ hd
    ⟨0, le_rfl, hb⟩ isCompact_Icc ?_ ?_
  · intro w _
    exact (continuous_const.add (continuous_dot _)).continuousOn.lowerSemicontinuousOn
  · intro w _
    apply ConvexOn.quasiconvexOn
    refine ⟨hc, ?_⟩
    intro x _ y _ a b _ _ hab
    simp only [payout, dot_affine, smul_eq_mul]
    nlinarith [congrArg (fun t : ℝ => t * dot w d) hab]
  · intro z _
    simp_rw [payout_eq]
    exact (continuous_const.add (continuous_dot _)).continuousOn.upperSemicontinuousOn
  · intro z _
    simp_rw [payout_eq]
    apply ConcaveOn.quasiconcaveOn
    refine ⟨hd, ?_⟩
    intro x _ y _ a b _ _ hab
    simp only [dot_affine, smul_eq_mul]
    nlinarith [congrArg (fun t : ℝ => t * (∑ j, z j)) hab]

private theorem dot_update {K : Type*} [Fintype K] [DecidableEq K] (x c : K → ℝ) (i : K) (v : ℝ) :
    dot (Function.update x i v) c = dot x c + (v - x i) * c i := by
  have h (j : K) : Function.update x i v j * c j =
      x j * c j + (if j = i then (v - x i) * c i else 0) := by
    by_cases hj : j = i
    · subst j
      simp
      ring
    · simp [hj]
  simp [dot, h, Finset.sum_add_distrib]

private theorem update_mem {K : Type*} [DecidableEq K] {x b : K → ℝ}
    (hx : x ∈ Set.Icc 0 b) (i : K) {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ b i) :
    Function.update x i v ∈ Set.Icc 0 b := by
  constructor <;> intro j <;> by_cases h : j = i
  · subst j; simpa using h0
  · simpa [Function.update_of_ne h] using hx.1 j
  · subst j; simpa using h1
  · simpa [Function.update_of_ne h] using hx.2 j

/-- A capped fractional packing and edge prices with equal primal and penalized dual
values. Each row is a packing object, each column is a physical unit-capacity resource.
The statement admits arbitrary object caps and nonnegative demands at most one. -/
theorem capped_duality (A : I → J → ℝ) (hA : ∀ i j, A i j = 0 ∨ A i j = 1)
    (d b : I → ℝ) (hd : ∀ i, d i ≤ 1) (hb : 0 ≤ b) :
    ∃ (w : I → ℝ) (z : J → ℝ),
      w ∈ Set.Icc 0 b ∧ z ∈ Set.Icc 0 (fun _ => 1) ∧ (∀ j, load A w j ≤ 1) ∧
      (∑ i, w i * d i) = (∑ j, z j) + ∑ i, b i * max 0 (d i - price A z i) := by
  classical
  obtain ⟨z, hz, w, hw, hs⟩ := saddle A d b hb
  have hAn (i : I) (j : J) : 0 ≤ A i j := by rcases hA i j with h|h <;> simp [h]
  have hzmove (j : J) (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 2) :
      0 ≤ (v - z j) * (1 - load A w j) := by
    have hh := hs (Function.update z j v) (update_mem hz j hv hv') w hw
    simp only [payout, dot_update] at hh
    linarith
  have hwmove (i : I) (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ b i) :
      (v - w i) * (d i - price A z i) ≤ 0 := by
    have hh := hs z hz (Function.update w i v) (update_mem hw i hv hv')
    simp only [payout_eq, dot_update] at hh
    linarith
  have hz1 (j : J) : z j ≤ 1 := by
    by_contra! hj
    have hload : load A w j = 0 := by
      apply sum_eq_zero
      intro i _
      rcases hA i j with h|h
      · simp [h]
      · have hp : z j ≤ price A z i := by
          change _ ≤ ∑ j', z j' * A i j'
          calc z j = z j * A i j := by rw [h, mul_one]
               _ ≤ _ := single_le_sum (fun j' _ => mul_nonneg (hz.1 j') (hAn i j')) (mem_univ j)
        have hneg : d i - price A z i < 0 := by linarith [hd i]
        have hwi := hwmove i 0 le_rfl (hb i)
        have hzero : w i = 0 := by
          by_contra! hne
          exact (not_lt_of_ge (show 0 ≥ (0 - w i) * (d i - price A z i) from hwi))
            (mul_pos_of_neg_of_neg (sub_neg.mpr (lt_of_le_of_ne (show (0 : ℝ) ≤ w i from hw.1 i) (Ne.symm hne))) hneg)
        simp [hzero]
    have hh := hzmove j 0 le_rfl (by norm_num)
    rw [hload] at hh
    linarith
  have hload (j : J) : load A w j ≤ 1 := by
    by_contra! hj
    exact (not_lt_of_ge (hzmove j 2 (by norm_num) le_rfl))
      (mul_neg_of_pos_of_neg (by linarith [hz1 j]) (by linarith))
  have hbudget : payout A d z w = dot w d := by
    apply le_antisymm
    · have h0 := hs 0 ⟨le_rfl, fun _ => by norm_num⟩ w hw
      simpa [payout, dot] using h0
    · change dot w d ≤ dot w d + _
      exact le_add_of_nonneg_right (sum_nonneg (fun j _ => mul_nonneg (hz.1 j) (sub_nonneg.mpr (hload j))))
  have hpen (i : I) : w i * (d i - price A z i) = b i * max 0 (d i - price A z i) := by
    by_cases h : 0 ≤ d i - price A z i
    · rw [max_eq_right h]
      have h' := hwmove i (b i) (hb i) le_rfl
      nlinarith [mul_nonneg (sub_nonneg.mpr (hw.2 i)) h]
    · rw [max_eq_left (le_of_not_ge h), mul_zero]
      have h' := hwmove i 0 le_rfl (hb i)
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (hw.1 i) (le_of_not_ge h)]
  refine ⟨w, z, hw, ⟨hz.1, hz1⟩, hload, ?_⟩
  rw [← show dot w d = ∑ i, w i * d i from rfl, ← hbudget, payout_eq]
  simp [dot, hpen]

/-- Every feasible primal vector is bounded by the penalized value at any
nonnegative physical price vector. -/
theorem weak_duality (A : I → J → ℝ) (d b : I → ℝ) {w : I → ℝ} {z : J → ℝ}
    (hw : w ∈ Set.Icc 0 b) (hz : 0 ≤ z) (hc : ∀ j, load A w j ≤ 1) :
    (∑ i, w i * d i) ≤ (∑ j, z j) + ∑ i, b i * max 0 (d i - price A z i) := by
  calc (∑ i, w i * d i) ≤ payout A d z w := le_add_of_nonneg_right
         (sum_nonneg (fun j _ => mul_nonneg (hz j) (sub_nonneg.mpr (hc j))))
       _ = _ := payout_eq _ _ _ _
       _ ≤ _ := add_le_add le_rfl (sum_le_sum (fun i _ => calc
         w i * (d i - price A z i) ≤ w i * max 0 (d i - price A z i) :=
           mul_le_mul_of_nonneg_left (le_max_right _ _) (hw.1 i)
         _ ≤ _ := mul_le_mul_of_nonneg_right (hw.2 i) (le_max_left _ _)))

/-- Ordinary demand-cover duality on nonempty objects. The artificial object cap
two is slack, so all optimal penalty terms vanish. -/
theorem demand_duality (A : I → J → ℝ) (hA : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hne : ∀ i, ∃ j, A i j = 1) (d : I → ℝ) (hd : ∀ i, d i ≤ 1) :
    ∃ (w : I → ℝ) (z : J → ℝ), 0 ≤ w ∧ z ∈ Set.Icc 0 (fun _ => 1) ∧
      (∀ j, load A w j ≤ 1) ∧ (∀ i, d i ≤ price A z i) ∧
      (∑ i, w i * d i) = ∑ j, z j := by
  classical
  obtain ⟨w, z, hw, hz, hc, he⟩ := capped_duality A hA d (fun _ => 2) hd (fun _ => by norm_num)
  have hw1 (i : I) : w i ≤ 1 := by
    obtain ⟨j, hj⟩ := hne i
    have h (i' : I) (_ : i' ∈ (univ : Finset I)) : 0 ≤ w i' * A i' j := by
      rcases hA i' j with h|h
      · simp [h]
      · simpa [h] using (show 0 ≤ w i' from hw.1 i')
    calc w i = w i * A i j := by rw [hj, mul_one]
         _ ≤ _ := single_le_sum h (mem_univ i)
         _ ≤ _ := hc j
  have hh := weak_duality A d (fun _ => 1) (w := w) (z := z) ⟨hw.1, hw1⟩ hz.1 hc
  simp only [one_mul] at hh
  simp only [← Finset.mul_sum] at he
  have htot : (∑ i, max 0 (d i - price A z i)) ≤ 0 := by linarith
  have hzero (i : I) : max 0 (d i - price A z i) = 0 := le_antisymm
    (le_trans (single_le_sum (fun i' _ => le_max_left 0 (d i' - price A z i')) (mem_univ i)) htot)
    (le_max_left _ _)
  refine ⟨w, z, hw.1, hz, hc, fun i => ?_, ?_⟩
  · have hi := le_max_right 0 (d i - price A z i)
    rw [hzero i] at hi
    linarith
  · simpa [hzero] using he

#print axioms capped_duality
#print axioms demand_duality

/-- The loss from capping is controlled by the deficits of a fixed unrestricted
packing, which may be used at all levels of the integral. -/
theorem deficit_bridge (A : I → J → ℝ) (hA : ∀ i j, A i j = 0 ∨ A i j = 1)
    (b : I → ℝ) (hb : 0 ≤ b) :
    ∃ (w : I → ℝ) (z : J → ℝ),
      w ∈ Set.Icc 0 b ∧ z ∈ Set.Icc 0 (fun _ => 1) ∧ (∀ j, load A w j ≤ 1) ∧
      (∑ i, w i) = (∑ j, z j) + ∑ i, b i * max 0 (1 - price A z i) ∧
      ∀ u : I → ℝ, 0 ≤ u → (∀ j, load A u j ≤ 1) →
        (∑ i, u i) - (∑ i, w i) ≤ ∑ i, u i * max 0 (1 - price A z i) := by
  obtain ⟨w, z, hw, hz, hc, he⟩ := capped_duality A hA (fun _ => 1) b (fun _ => le_rfl) hb
  simp only [mul_one] at he
  refine ⟨w, z, hw, hz, hc, he, ?_⟩
  intro u hu huc
  have hh := weak_duality A (fun _ => 1) u (w := u) (z := z) ⟨hu, le_rfl⟩ hz.1 huc
  simp only [mul_one] at hh
  have hn : 0 ≤ ∑ i, b i * max 0 (1 - price A z i) :=
    sum_nonneg (fun i _ => mul_nonneg (hb i) (le_max_left _ _))
  linarith

#print axioms deficit_bridge

end TuzaSplit.CappedPackingDual
