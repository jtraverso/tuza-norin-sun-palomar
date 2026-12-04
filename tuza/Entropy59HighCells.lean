module

public import WeakTripartitePartition

@[expose] public section


namespace TuzaSplit.WeakCutPartition

open Finset WeakTriangleCounting

variable {A : Type*} [Fintype A]

def cyclicMass (W : Sites A → ℝ) :=
  triangleSum (fun x y => W (0,x,y)) (fun y z => W (1,y,z)) (fun x z => W (2,z,x))

noncomputable def highTriangles (W : Sites A → ℝ) (α : ℝ) : ℝ := by
  classical
  exact ∑ z, ∑ x, ∑ y, if α < W (0,x,y) ∧ α < W (1,y,z) ∧ α < W (2,z,x)
                         then (1 : ℝ) else 0

private theorem high_mass (W : Sites A → ℝ) (α : ℝ) (hα : 0 ≤ α) (hw : ∀ e, 0 ≤ W e) :
    α^3 * highTriangles W α ≤ cyclicMass W := by
  classical
  simp only [highTriangles, cyclicMass, triangleSum, mul_sum]
  apply sum_le_sum
  intro z _
  apply sum_le_sum
  intro x _
  apply sum_le_sum
  intro y _
  split
  · rename_i h
    rw [mul_one,pow_succ,sq]
    exact mul_le_mul (mul_le_mul h.1.le h.2.1.le hα (hw _)) h.2.2.le
      hα (mul_nonneg (hw _) (hw _))
  · rw [mul_zero]
    exact mul_nonneg (mul_nonneg (hw _) (hw _)) (hw _)

/-- At precision κ=α³/2^126 a single common vertex refinement makes
the triangle density of the three high-cell supports at most 2^-124. -/
theorem high_support_partition [Nonempty A] (W : Sites A → ℝ) (α : ℝ) (ha : 0 < α)
    (hw0 : ∀ e, 0 ≤ W e) (hw1 : ∀ e, W e ≤ 1)
    (rounds : ℕ) (hr : 3 ≤ (rounds : ℝ)*(α^3/2^126)^2)
    (hsmall : cyclicMass W ≤ (α^3/2^126)*(Fintype.card A : ℝ)^3) :
    ∃ t ≤ rounds, ∃ l : Fin 3 × A → Label t,
      highTriangles (blockValue W l) α ≤ (Fintype.card A : ℝ)^3/2^124 := by
  classical
  let κ := α^3/2^126
  let n : ℝ := Fintype.card A
  have hk : 0 < κ := by dsimp [κ]; positivity
  obtain ⟨t,ht,l,hb,hcut⟩ := three_pair_partition W κ hk hw0 hw1 rounds hr
  let B := blockValue W l
  have h20 (S T : Finset A) :
      |∑ x ∈ S, ∑ z ∈ T, (W (2,z,x)-B (2,z,x))| ≤ κ*n^2 := by
    rw [sum_comm]
    exact hcut 2 T S
  have count := triangle_counting (fun x y => W (0,x,y)) (fun x y => B (0,x,y))
    (fun y z => W (1,y,z)) (fun y z => B (1,y,z))
    (fun x z => W (2,z,x)) (fun x z => B (2,z,x))
    (κ*n^2) (κ*n^2) (κ*n^2) (hcut 0) (hcut 1) h20
    (fun x y => (hb (0,x,y)).1) (fun x y => (hb (0,x,y)).2)
    (fun y z => hw0 (1,y,z)) (fun y z => hw1 (1,y,z))
    (fun y z => (hb (1,y,z)).1) (fun y z => (hb (1,y,z)).2)
    (fun x z => hw0 (2,z,x)) (fun x z => hw1 (2,z,x))
  change |cyclicMass W-cyclicMass B| ≤ n*(κ*n^2)+n*(κ*n^2)+n*(κ*n^2) at count
  have cm := (abs_le.mp count).1
  change cyclicMass W ≤ κ*n^3 at hsmall
  have m := high_mass B α ha.le (fun e => (hb e).1)
  refine ⟨t,ht,l, ?_⟩
  change highTriangles B α ≤ n^3/2^124
  apply le_of_mul_le_mul_left (a := α^3) _ (by positivity)
  calc
    _ ≤ cyclicMass B := m
    _ ≤ 4*κ*n^3 := by linarith only [cm,hsmall]
    _ = _ := by dsimp [κ]; ring

#print axioms high_support_partition

end TuzaSplit.WeakCutPartition
