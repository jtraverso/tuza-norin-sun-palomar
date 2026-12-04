module

public import EntropyLocalGain

@[expose] public section


namespace TuzaSplit.Entropy93

open Finset

/-- Jensen for x log x in mass notation, allowing zero area and zero mean. -/
theorem entropy_of_mass {I : Type*} [Fintype I] (a x : I → ℝ) (c : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hx : ∀ i, 0 ≤ x i) (hc : 0 ≤ c)
    (hm : (∑ i, a i*x i) = (∑ i, a i)*c) :
    (∑ i, a i)*c*Real.log c ≤ ∑ i, (a i*x i)*Real.log (x i) := by
  classical
  by_cases hz : c = 0
  · subst c
    have hi (i) : a i*x i = 0 := by
      have ub := single_le_sum (s := univ) (f := fun j => a j*x j)
        (fun j _ => mul_nonneg (ha j) (hx j)) (mem_univ i)
      rw [hm, mul_zero] at ub
      exact le_antisymm ub (mul_nonneg (ha i) (hx i))
    simp [hi]
  have cp := lt_of_le_of_ne hc (Ne.symm hz)
  have tangent (i) : x i*Real.log c+x i-c ≤ x i*Real.log (x i) := by
    by_cases he : x i = 0
    · simp [he,hc]
    have xp := lt_of_le_of_ne (hx i) (Ne.symm he)
    have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos cp xp)) xp.le
    simp only [Real.log_div hz he, mul_sub, mul_one, mul_div_cancel₀ _ he] at h
    linarith only [h]
  have all := sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (tangent i) (ha i))
  simp only [mul_sub,mul_add,← mul_assoc,sum_sub_distrib,sum_add_distrib,← sum_mul,hm] at all
  linarith only [all]

/-- The low area may cut through a cell. The two area weights sum to the
original area pointwise, so this bound concerns the actual refined matrix. -/
theorem entropy_of_low_area {I : Type*} [Fintype I] (lo hi x : I → ℝ) (c s : ℝ)
    (hl : ∀ i, 0 ≤ lo i) (hh : ∀ i, 0 ≤ hi i) (hx : ∀ i, 0 ≤ x i)
    (hc : 0 ≤ c) (hc' : c ≤ 3/4) (hs : 0 ≤ s) (hs' : s ≤ 1/10^6)
    (la : ∑ i, lo i = c) (ha : ∑ i, hi i = 1-c)
    (lm : ∑ i, lo i*x i = c*s) (hm : ∑ i, hi i*x i = 1-c*s) :
    -Real.log (1-c)-17/10^6 ≤ ∑ i, ((lo i+hi i)*x i)*Real.log (x i) := by
  have hp : 0 < 1-c := by linarith
  have hp' : 0 ≤ 1-c*s := by nlinarith [mul_le_mul_of_nonneg_left hs' hc]
  let t := (1-c*s)/(1-c)
  have ht : (1-c)*t = 1-c*s := mul_div_cancel₀ _ hp.ne'
  have jlo := entropy_of_mass lo x s hl hx hs (by rwa [la])
  have jhi := entropy_of_mass hi x t hh hx (div_nonneg hp' hp.le) (by rwa [ha,ht])
  rw [la] at jlo
  rw [ha,ht] at jhi
  have h := pair_jensen_penalty c s hc hc' hs hs'
  simp only [add_mul,sum_add_distrib]
  dsimp [t] at jhi
  linarith only [jlo,jhi,h]

#print axioms entropy_of_mass
#print axioms entropy_of_low_area

/-- The normalized entropy increment from the actual cells of a pair. All
densities here have been divided by the density of the parent rectangle. -/
theorem entropy_of_sparse_cells {I : Type*} [Fintype I] (a x : I → ℝ) (S : Finset I)
    (ha : ∀ i, 0 ≤ a i) (hx : ∀ i, 0 ≤ x i) (ha1 : ∑ i, a i = 1)
    (hm1 : ∑ i, a i*x i = 1) (hs : ∀ i ∈ S, x i ≤ 1/10^6) :
    -Real.log (1-min (∑ i ∈ S, a i) (3/4)) - 17/10^6 ≤
      ∑ i, (a i*x i)*Real.log (x i) := by
  classical
  let w := ∑ i ∈ S, a i
  let b := ∑ i ∈ S, a i*x i
  have w0 : 0 ≤ w := sum_nonneg fun i _ => ha i
  have b0 : 0 ≤ b := sum_nonneg fun i _ => mul_nonneg (ha i) (hx i)
  have bw : b ≤ w*(1/10^6) := by
    dsimp [b,w]
    rw [sum_mul]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hs i hi) (ha i)
  change -Real.log (1-min w (3/4)) - 17/10^6 ≤ _
  by_cases h : w = 0
  · have j := entropy_of_mass a x 1 ha hx (by norm_num) (by simpa [ha1] using hm1)
    norm_num [h] at j ⊢
    linarith
  let c := min w (3/4)
  let t := c/w
  let s := b/w
  have wp := lt_of_le_of_ne w0 (Ne.symm h)
  have c0 : 0 ≤ c := le_min w0 (by norm_num)
  have t0 : 0 ≤ t := div_nonneg c0 w0
  have t1 : t ≤ 1 := (div_le_one wp).mpr (min_le_left _ _)
  have s1 : s ≤ 1/10^6 := (div_le_iff₀ wp).mpr (by linarith only [bw])
  let lo (i : I) := if i ∈ S then t*a i else 0
  let hi (i : I) := a i-lo i
  have l0 (i) : 0 ≤ lo i := by dsimp [lo]; split <;> first | exact mul_nonneg t0 (ha i) | exact le_rfl
  have h0 (i) : 0 ≤ hi i := by
    dsimp [hi,lo]
    split
    · linarith only [mul_le_mul_of_nonneg_right t1 (ha i)]
    · simpa using ha i
  have la : ∑ i, lo i = c := by
    simp only [lo,← sum_filter]
    rw [show univ.filter (fun i => i ∈ S) = S by ext; simp, ← mul_sum]
    exact div_mul_cancel₀ _ h
  have lm : ∑ i, lo i*x i = c*s := by
    simp only [lo,ite_mul,zero_mul,mul_assoc,← sum_filter]
    rw [show univ.filter (fun i => i ∈ S) = S by ext; simp, ← mul_sum]
    change (c/w)*b = c*(b/w)
    ring
  have highA : ∑ i, hi i = 1-c := by simp only [hi,sum_sub_distrib,ha1,la]
  have highM : ∑ i, hi i*x i = 1-c*s := by simp only [hi,sub_mul,sum_sub_distrib,hm1,lm]
  have gain := entropy_of_low_area lo hi x c s l0 h0 hx c0 (min_le_right _ _)
    (div_nonneg b0 w0) s1 la highA lm highM
  simpa only [hi,add_sub_cancel] using gain

#print axioms entropy_of_sparse_cells

end TuzaSplit.Entropy93
