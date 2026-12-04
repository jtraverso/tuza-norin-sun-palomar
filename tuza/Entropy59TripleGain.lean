module

public import Entropy59Cells

@[expose] public section


namespace TuzaSplit.Entropy93

open Finset

/-- High area is measured on the very same cells that contribute the entropy. -/
noncomputable def highArea {I : Type*} [Fintype I] (a x : I → ℝ) (α : ℝ) :=
  ∑ i, if α < x i then a i else 0

private theorem highArea_eq {I : Type*} [Fintype I] (a x : I → ℝ) (α : ℝ)
    (h : ∑ i, a i = 1) : 1-(∑ i ∈ univ.filter (fun i => x i ≤ α), a i) = highArea a x α := by
  classical
  have parts : (∑ i ∈ univ.filter (fun i => x i ≤ α), a i) + highArea a x α = 1 := by
    rw [sum_filter,highArea,←sum_add_distrib,←h]
    apply sum_congr rfl
    intro i _
    by_cases hi : x i ≤ α
    · simp [hi, not_lt.mpr hi]
    · simp [hi, lt_of_not_ge hi]
  linarith only [parts]

/-- The factor needed to charge normalized entropy against the entire mass of
a parent rectangle. Zero-area and zero-density cells are allowed. -/
private theorem raw_entropy {I : Type*} [Fintype I] (a x : I → ℝ) (d : ℝ)
    (hd : 0 < d) (hm : ∑ i, a i*x i = d) :
    (∑ i, (a i*(x i/d))*Real.log (x i/d)) =
      ((∑ i, (a i*x i)*Real.log (x i))-d*Real.log d)/d := by
  apply (eq_div_iff hd.ne').mpr
  calc
    _ = ∑ i, ((a i*x i)*Real.log (x i)-(a i*x i)*Real.log d) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro i _
      by_cases hz : x i = 0
      · simp [hz]
      · rw [Real.log_div hz hd.ne']
        field_simp
    _ = _ := by rw [sum_sub_distrib,←sum_mul,hm]

/-- Local entropy gain for the three actual refined pairs. The hypotheses
use raw child densities and the raw parent means. -/
theorem actual_three_pair_gain {I : Fin 3 → Type*} [∀ j, Fintype (I j)]
    (a x : (j : Fin 3) → I j → ℝ) (d : Fin 3 → ℝ) (p : ℝ) (hp : 0 < p)
    (ha : ∀ j i, 0 ≤ a j i) (hx : ∀ j i, 0 ≤ x j i)
    (ha1 : ∀ j, ∑ i, a j i = 1) (hmean : ∀ j, ∑ i, a j i*x j i = d j)
    (hd : ∀ j, p/10^6 ≤ d j)
    (hprod : (∏ j, highArea (a j) (x j) (p/10^12)) ≤ 2501/10000) :
    1385/1000 < ∑ j, (((∑ i, (a j i*x j i)*Real.log (x j i))-
      d j*Real.log (d j))/d j) := by
  classical
  let S (j : Fin 3) := univ.filter (fun i => x j i ≤ p/10^12)
  let w (j : Fin 3) := ∑ i ∈ S j, a j i
  let y (j : Fin 3) (i : I j) := x j i / d j
  let g (j : Fin 3) := ∑ i, (a j i*y j i)*Real.log (y j i)
  have hd0 (j) : 0 < d j := (div_pos hp (by norm_num : (0:ℝ)<10^6)).trans_le (hd j)
  have hy (j i) : 0 ≤ y j i := div_nonneg (hx j i) (hd0 j).le
  have hy1 (j) : ∑ i, a j i*y j i = 1 := by
    dsimp only [y]
    rw [show (∑ i, a j i*(x j i/d j)) = (∑ i, a j i*x j i)/d j by
      simp only [←mul_div_assoc, sum_div],hmean j,div_self (hd0 j).ne']
  have hg0 (j) : 0 ≤ g j := by
    have h := entropy_of_mass (a j) (y j) 1 (ha j) (hy j) (by norm_num)
      (by rw [hy1,ha1,one_mul])
    simpa only [Real.log_one,mul_zero] using h
  have hsmall (j i) (hi : i ∈ S j) : y j i ≤ 1/10^6 := by
    apply (div_le_iff₀ (hd0 j)).mpr
    have hxi := (mem_filter.mp hi).2
    linarith only [hxi,hd j]
  have hg (j) : -Real.log (1-min (w j) (3/4)) - 17/10^6 ≤ g j :=
    entropy_of_sparse_cells (a j) (y j) (S j) (ha j) (hy j) (ha1 j) (hy1 j) (hsmall j)
  have hH (j) : 1-w j = highArea (a j) (x j) (p/10^12) :=
    highArea_eq (a j) (x j) _ (ha1 j)
  have h := three_product_entropy_gain w g hg0 hg (by simpa only [hH] using hprod)
  calc
    _ < ∑ j, g j := h
    _ = _ := sum_congr rfl fun j _ => raw_entropy (a j) (x j) (d j) (hd0 j) (hmean j)

#print axioms actual_three_pair_gain

end TuzaSplit.Entropy93
