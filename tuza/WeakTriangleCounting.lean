module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Basic

@[expose] public section


namespace TuzaSplit.WeakTriangleCounting

open Finset

private theorem upper_on_cube {A : Type*} [Fintype A] (u b : A → ℝ)
    (hu0 : ∀ x, 0 ≤ u x) (hu1 : ∀ x, u x ≤ 1) :
    ∃ S : Finset A, (∑ x, u x*b x) ≤ ∑ x ∈ S, b x := by
  classical
  refine ⟨univ.filter (fun x => 0 ≤ b x), ?_⟩
  rw [sum_filter]
  apply sum_le_sum
  intro x _
  by_cases h : 0 ≤ b x
  · simpa only [ite_eq_left h, one_mul] using mul_le_mul_of_nonneg_right (hu1 x) h
  · simpa only [ite_eq_right h] using mul_nonpos_of_nonneg_of_nonpos (hu0 x) (le_of_not_ge h)

theorem cut_upper {A B : Type*} [Fintype A] [Fintype B]
    (D : A → B → ℝ) (κ : ℝ)
    (h : ∀ (S : Finset A) (T : Finset B), (∑ x ∈ S, ∑ y ∈ T, D x y) ≤ κ)
    (u : A → ℝ) (v : B → ℝ) (hu0 : ∀ x, 0 ≤ u x) (hu1 : ∀ x, u x ≤ 1)
    (hv0 : ∀ y, 0 ≤ v y) (hv1 : ∀ y, v y ≤ 1) :
    (∑ x, ∑ y, u x*v y*D x y) ≤ κ := by
  obtain ⟨S,hS⟩ := upper_on_cube u (fun x => ∑ y, v y*D x y) hu0 hu1
  obtain ⟨T,hT⟩ := upper_on_cube v (fun y => ∑ x ∈ S, D x y) hv0 hv1
  calc
    _ = ∑ x, u x*(∑ y, v y*D x y) := by simp only [mul_sum, mul_assoc]
    _ ≤ ∑ x ∈ S, ∑ y, v y*D x y := hS
    _ = ∑ y, v y*(∑ x ∈ S, D x y) := by
      rw [sum_comm]
      simp only [mul_sum]
    _ ≤ ∑ y ∈ T, ∑ x ∈ S, D x y := hT
    _ = ∑ x ∈ S, ∑ y ∈ T, D x y := sum_comm
    _ ≤ κ := h S T

/-- Cut discrepancy also bounds testing against any two factors in the unit cube. -/
theorem cut_against_weights {A B : Type*} [Fintype A] [Fintype B]
    (D : A → B → ℝ) (κ : ℝ)
    (h : ∀ (S : Finset A) (T : Finset B), |∑ x ∈ S, ∑ y ∈ T, D x y| ≤ κ)
    (u : A → ℝ) (v : B → ℝ) (hu0 : ∀ x, 0 ≤ u x) (hu1 : ∀ x, u x ≤ 1)
    (hv0 : ∀ y, 0 ≤ v y) (hv1 : ∀ y, v y ≤ 1) :
    |∑ x, ∑ y, u x*v y*D x y| ≤ κ := by
  apply abs_le.mpr
  refine ⟨?_, cut_upper D κ (fun S T => (abs_le.mp (h S T)).2) u v hu0 hu1 hv0 hv1⟩
  have hn := cut_upper (fun x y => -D x y) κ
    (fun S T => by
      simpa only [sum_neg_distrib, neg_le] using (abs_le.mp (h S T)).1)
    u v hu0 hu1 hv0 hv1
  simpa only [mul_neg, sum_neg_distrib, neg_le] using hn

def triangleSum {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (U : A → B → ℝ) (V : B → C → ℝ) (W : A → C → ℝ) : ℝ :=
  ∑ z, ∑ x, ∑ y, U x y * V y z * W x z

theorem triangle_replace_first {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (U U' : A → B → ℝ) (V : B → C → ℝ) (W : A → C → ℝ) (κ : ℝ)
    (h : ∀ (S : Finset A) (T : Finset B), |∑ x ∈ S, ∑ y ∈ T, (U x y-U' x y)| ≤ κ)
    (hv0 : ∀ y z, 0 ≤ V y z) (hv1 : ∀ y z, V y z ≤ 1)
    (hw0 : ∀ x z, 0 ≤ W x z) (hw1 : ∀ x z, W x z ≤ 1) :
    |triangleSum U V W - triangleSum U' V W| ≤ Fintype.card C * κ := by
  have hj : triangleSum U V W - triangleSum U' V W =
      ∑ z, ∑ x, ∑ y, W x z * V y z * (U x y-U' x y) := by
    simp only [triangleSum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro z _
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    ring
  rw [hj]
  calc
    _ ≤ ∑ z, |∑ x, ∑ y, W x z * V y z * (U x y-U' x y)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : C, κ := sum_le_sum fun z _ =>
      cut_against_weights (fun x y => U x y-U' x y) κ h (fun x => W x z) (fun y => V y z)
        (fun x => hw0 x z) (fun x => hw1 x z) (fun y => hv0 y z) (fun y => hv1 y z)
    _ = _ := by simp [nsmul_eq_mul]

private theorem triangle_cycle {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (U : A → B → ℝ) (V : B → C → ℝ) (W : A → C → ℝ) :
    triangleSum U V W = triangleSum V (fun z x => W x z) (fun y x => U x y) := by
  unfold triangleSum
  calc
    _ = ∑ x, ∑ y, ∑ z, U x y * V y z * W x z := sum_comm_cycle.symm
    _ = _ := by
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      apply sum_congr rfl
      intro z _
      ring

private theorem triangle_swap {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (U : A → B → ℝ) (V : B → C → ℝ) (W : A → C → ℝ) :
    triangleSum U V W = triangleSum W (fun z y => V y z) U := by
  unfold triangleSum
  calc
    _ = ∑ y, ∑ z, ∑ x, U x y * V y z * W x z := sum_comm_cycle
    _ = _ := by
      apply sum_congr rfl
      intro y _
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro z _
      ring

/-- The three weighted cut errors add to the error in triangle mass. -/
theorem triangle_counting {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (U U' : A → B → ℝ) (V V' : B → C → ℝ) (W W' : A → C → ℝ)
    (κ₁ κ₂ κ₃ : ℝ)
    (hU : ∀ (S : Finset A) (T : Finset B), |∑ x ∈ S, ∑ y ∈ T, (U x y-U' x y)| ≤ κ₁)
    (hV : ∀ (S : Finset B) (T : Finset C), |∑ y ∈ S, ∑ z ∈ T, (V y z-V' y z)| ≤ κ₂)
    (hW : ∀ (S : Finset A) (T : Finset C), |∑ x ∈ S, ∑ z ∈ T, (W x z-W' x z)| ≤ κ₃)
    (hu0 : ∀ x y, 0 ≤ U' x y) (hu1 : ∀ x y, U' x y ≤ 1)
    (hv0 : ∀ y z, 0 ≤ V y z) (hv1 : ∀ y z, V y z ≤ 1)
    (hv'0 : ∀ y z, 0 ≤ V' y z) (hv'1 : ∀ y z, V' y z ≤ 1)
    (hw0 : ∀ x z, 0 ≤ W x z) (hw1 : ∀ x z, W x z ≤ 1) :
    |triangleSum U V W - triangleSum U' V' W'| ≤
      Fintype.card C * κ₁ + Fintype.card A * κ₂ + Fintype.card B * κ₃ := by
  have h₁ := triangle_replace_first U U' V W κ₁ hU hv0 hv1 hw0 hw1
  have h₂ : |triangleSum U' V W - triangleSum U' V' W| ≤ Fintype.card A * κ₂ := by
    rw [triangle_cycle U' V W, triangle_cycle U' V' W]
    exact triangle_replace_first V V' (fun z x => W x z) (fun y x => U' x y)
      κ₂ hV (fun z x => hw0 x z) (fun z x => hw1 x z)
      (fun y x => hu0 x y) (fun y x => hu1 x y)
  have h₃ : |triangleSum U' V' W - triangleSum U' V' W'| ≤ Fintype.card B * κ₃ := by
    rw [triangle_swap U' V' W, triangle_swap U' V' W']
    exact triangle_replace_first W W' (fun z y => V' y z) U'
      κ₃ hW (fun z y => hv'0 y z) (fun z y => hv'1 y z) hu0 hu1
  have he : triangleSum U V W - triangleSum U' V' W' =
      (triangleSum U V W-triangleSum U' V W) +
      (triangleSum U' V W-triangleSum U' V' W) +
      (triangleSum U' V' W-triangleSum U' V' W') := by ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃)

#print axioms cut_against_weights
#print axioms triangle_replace_first
#print axioms triangle_counting

end TuzaSplit.WeakTriangleCounting
