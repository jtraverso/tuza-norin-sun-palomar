module

public import Entropy93Constants
public import EntropyIteratedRounding

@[expose] public section


namespace TuzaSplit.EntropyCappedRounding

open Finset TuzaSplit.EntropyIteratedRounding

def R : ℕ := 1000 * Entropy93.scale
def T : ℕ := 20 * R * 46

private theorem gain_id (p c : ℝ) (t : ℕ) :
    (1-p)*gain p c t = c*(1-p^t) := by
  induction t with
  | zero => simp [gain]
  | succ t ih =>
    rw [gain,pow_succ]
    linear_combination p * ih

private theorem debit_le {p c δ : ℝ} (hδ : 0 ≤ δ)
    (hg : ∀ t, gain p c t ≤ 1) (t : ℕ) : debit p c δ t ≤ (t : ℝ)*δ := by
  induction t with
  | zero => simp [debit]
  | succ t ih =>
    rw [debit,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add ih (mul_le_of_le_one_left hδ (hg t))

/-- Explicit deterministic rounding at the precise cap charged in the tower. -/
theorem round_capped {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (row : I → Finset J) (hthree : ∀ i, (row i).card = 3)
    (hlin : ∀ j k, j ≠ k → (univ.filter (fun i => j ∈ row i ∧ k ∈ row i)).card ≤ 1)
    (x : I → ℝ) (hx : ∀ i, x i ∈ Set.Icc 0 (1 / ((2:ℝ)^141 * (16*T*R)^2)))
    (hload : ∀ j, (∑ i ∈ univ.filter (fun i => j ∈ row i), x i) ≤ 1) :
    ∃ P : Finset I, (P : Set I).Pairwise (fun i k => Disjoint (row i) (row k)) ∧
      (∀ i ∈ P, 0 < x i) ∧ (∑ i, x i)-(Fintype.card J : ℝ)/R ≤ P.card := by
  classical
  let θ : ℝ := 1/(20*R)
  let p := Real.exp (-θ)
  let c := θ*p^3
  let d : ℝ := 1/(16*T*R)^2
  let s : ℝ := 1/(8*T*R)
  let N : ℝ := Fintype.card J
  let W : ℝ := ∑ i, x i
  have hθ : 0 < θ := by norm_num [θ,R,Entropy93.scale]
  have hp : 0 < p := Real.exp_pos _
  have hp1 : p < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hθ)
  have hc : 0 ≤ c := mul_nonneg hθ.le (pow_nonneg hp.le _)
  have hd : d ∈ Set.Icc (0:ℝ) 1 := by norm_num [d,T,R,Entropy93.scale]
  have hs : 0 < s := by norm_num [s,T,R,Entropy93.scale]
  have herr : 2*d ≤ s^2 := by norm_num [s,d,T,R,Entropy93.scale]
  have p_power (k : ℕ) : p^k = Real.exp (-(k : ℝ)*θ) := by
    unfold p
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have pT : p^T = Real.exp (-46) := by
    rw [p_power]
    norm_num [T,θ,R,Entropy93.scale]
  have p2T : (p^2)^T = Real.exp (-92) := by
    rw [← pow_mul,p_power]
    norm_num [T,θ,R,Entropy93.scale]
  have hlo : (1:ℝ)/2^141 ≤ (p^2)^T := by
    rw [p2T,Real.exp_neg,one_div,inv_le_inv₀ (by norm_num) (Real.exp_pos _)]
    have hh := pow_le_pow_left₀ (Real.exp_nonneg 1) Real.exp_one_lt_d9.le 92
    rw [← Real.exp_nat_mul] at hh
    norm_num only [Nat.cast_ofNat,mul_one] at hh
    exact hh.trans (by norm_num)
  have hhi : p^T ≤ 1/(8*R) := by
    rw [pT,Real.exp_neg,one_div,inv_le_inv₀ (Real.exp_pos _) (by norm_num [R,Entropy93.scale])]
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (show (2:ℝ) ≤ Real.exp 1 by linarith only [Real.exp_one_gt_d9]) 46
    rw [← Real.exp_nat_mul] at hh
    norm_num only [Nat.cast_ofNat,mul_one] at hh
    exact (show (8:ℝ)*R ≤ 70368744177664 by norm_num [R,Entropy93.scale]).trans hh
  have hcap (i : I) : x i ∈ Set.Icc 0 (d*(p^2)^T) := by
    refine ⟨(hx i).1,(hx i).2.trans ?_⟩
    calc 1/((2:ℝ)^141*(16*T*R)^2) = d*(1/2^141) := by norm_num [d,T,R,Entropy93.scale]
         _ ≤ _ := mul_le_mul_of_nonneg_left hlo hd.1
  obtain ⟨P,hP,hpos,hbig⟩ := iterated row hthree θ d s
    ⟨hθ.le,by norm_num [θ,R,Entropy93.scale]⟩ hd hs herr hlin T x hcap hload
  refine ⟨P,hP,hpos,?_⟩
  change gain p c T*W - debit p c (N*s) T ≤ _ at hbig
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hW0 : 0 ≤ W := sum_nonneg (fun i _ => (hx i).1)
  have hW : W ≤ N := by
    have hi : (∑ j : J, ∑ i ∈ univ.filter (fun i => j ∈ row i), x i) = 3*W := by
      simp only [sum_filter]
      rw [sum_comm]
      simp [W,mul_sum,hthree]
    have hl := sum_le_sum (s := (univ : Finset J)) (fun j _ => hload j)
    rw [hi] at hl
    simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at hl
    change 3*W ≤ N at hl
    linarith
  have cp : p * (1+θ) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp θ) hp.le
    change p*(θ+1) ≤ p*Real.exp θ at h
    rw [show p*Real.exp θ = 1 by rw [show p=Real.exp (-θ) from rfl, ← Real.exp_add]; simp] at h
    linarith
  have hp3le : p^3 ≤ p := by
    calc p^3 = p^2*p := by ring
         _ ≤ 1*p := mul_le_mul_of_nonneg_right (pow_le_one₀ (n := 2) hp.le hp1.le) hp.le
         _ = _ := one_mul _
  have hc1 : c ≤ 1-p := by
    have h := mul_le_mul_of_nonneg_left hp3le hθ.le
    change θ*p^3 ≤ θ*p at h
    change θ*p^3 ≤ 1-p
    nlinarith only [h,cp]
  have gupper (t : ℕ) : gain p c t ≤ 1 := by
    apply (mul_le_mul_iff_right₀ (sub_pos.mpr hp1)).mp
    rw [gain_id, mul_one]
    exact (mul_le_of_le_one_right hc (by linarith only [pow_nonneg hp.le t])).trans hc1
  have dlo := debit_le (mul_nonneg hN hs.le) gupper T
  have lowθ : 1-p ≤ θ := by
    have h := Real.add_one_le_exp (-θ)
    change -θ+1 ≤ p at h
    linarith
  have hp3lower : 1-3*θ ≤ p^3 := by
    rw [p_power]
    norm_num only [Nat.cast_ofNat]
    linarith only [Real.add_one_le_exp (-(3:ℝ)*θ)]
  have glower : 1-3*θ-1/(8*R) ≤ gain p c T := by
    have hgap := mul_le_mul_of_nonneg_right lowθ (mul_nonneg (pow_nonneg hp.le 3)
      (sub_nonneg.mpr (pow_le_one₀ (n := T) hp.le hp1.le)))
    have gid := gain_id p c T
    change (1-p)*gain p c T = θ*p^3*(1-p^T) at gid
    have hh : p^3*(1-p^T) ≤ gain p c T := by
      apply (mul_le_mul_iff_right₀ (sub_pos.mpr hp1)).mp
      nlinarith only [gid,hgap]
    have hsmall : p^3*p^T ≤ 1/(8*R) := (mul_le_of_le_one_left (pow_nonneg hp.le T)
      (pow_le_one₀ (n := 3) hp.le hp1.le)).trans hhi
    nlinarith only [hp3lower,hsmall,hh]
  have hh := mul_le_mul_of_nonneg_right glower hW0
  have hR : 0 ≤ 3*θ+1/(8*R) := by norm_num [θ,R,Entropy93.scale]
  have hww := mul_le_mul_of_nonneg_left hW hR
  have arithmetic : (3*θ+1/(8*R)) + (T:ℝ)*s ≤ 1/R := by norm_num [θ,s,T,R,Entropy93.scale]
  have hnn := mul_le_mul_of_nonneg_right arithmetic hN
  change W-N/R ≤ _
  calc W-N/R = W-(1/R)*N := by ring
       _ ≤ W-((3*θ+1/(8*R))+(T:ℝ)*s)*N := sub_le_sub_left hnn W
       _ = W-(3*θ+1/(8*R))*N-(T:ℝ)*(N*s) := by ring
       _ ≤ W-(3*θ+1/(8*R))*W-(T:ℝ)*(N*s) := sub_le_sub_right (sub_le_sub_left hww W) _
       _ = (1-3*θ-1/(8*R))*W-(T:ℝ)*(N*s) := by ring
       _ ≤ gain p c T*W-debit p c (N*s) T := sub_le_sub hh dlo
       _ ≤ _ := hbig

#print axioms round_capped
end TuzaSplit.EntropyCappedRounding
