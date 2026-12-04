module

public import Entropy59Successor

@[expose] public section


namespace TuzaSplit.Entropy58Budget

open Finset Entropy93 Entropy59Successor WeakCutPartition

set_option exponentiation.threshold 4000

private noncomputable def freezeNat (n : ℕ) : ℕ :=
  Classical.choose (show ∃ v, v = n from ⟨n,rfl⟩)

/-- Worst-case class count after i applications of the physical successor. -/
noncomputable def classes : ℕ → ℕ
  | 0 => 2^102
  | i+1 => freezeNat (2^(2^742 * (classes i)^2))

theorem classes_zero : classes 0 = 2^102 := rfl
theorem classes_step (i : ℕ) : classes (i+1) = 2^(2^742 * (classes i)^2) :=
  Classical.choose_spec (show ∃ v, v = 2^(2^742 * (classes i)^2) from ⟨_,rfl⟩)
attribute [irreducible] classes

private theorem classes_mono : Monotone classes := by
  apply monotone_nat_of_le_succ
  intro i
  rw [classes_step]
  apply Nat.lt_two_pow_self.le.trans
  apply Nat.pow_le_pow_right (by decide)
  exact (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
    (Nat.le_mul_of_pos_left _ (by positivity))

/-- Stage 53 is the last input to a refinement. Stage 54 is used only to
evaluate the final potential. -/
noncomputable def cutoff : ℕ := (2^600 * 2^369) * (classes 53)^3

/-- The cyclic auxiliary has at least eighteen vertices per clique vertex. -/
noncomputable def cliqueCutoff : ℕ := (cutoff+17)/18

theorem guard : 10^6*2^41 ≤ cliqueCutoff := by
  have pos : 0 < classes 53 := (show 0 < classes 0 by rw [classes_zero]; decide).trans_le
    (classes_mono (Nat.zero_le _))
  have h : 18*(10^6*2^41) ≤ cutoff := (by decide : 18*(10^6*2^41) ≤ 2^600*2^369).trans
    (Nat.le_mul_of_pos_right _ (pow_pos pos _))
  unfold cliqueCutoff
  omega

theorem clique_le_aux : cliqueCutoff ≤ cutoff := by
  unfold cliqueCutoff
  omega

set_option exponentiation.threshold 65536 in
private theorem fifth {i : ℕ} (hi : i ≤ 65536) : 2^i ≤ twr 5 := by
  have zero : twr 0 = 1 := by unfold twr; rfl
  have four : twr 4 = 65536 := by
    rw [twr_step 3,twr_step 2,twr_step 1,twr_step 0,zero]
    decide
  rw [twr_step 4,four]
  exact Nat.pow_le_pow_right (by decide) hi

/-- The fourth-power invariant already pays the triangle-count prefactor. -/
theorem cutoff_le_tower : cutoff ≤ twr 58 := by
  have base : (classes 0)^4 ≤ twr 5 := by
    rw [classes_zero,←pow_mul]
    exact fifth (by decide)
  have factor : (4 * 2^742 : ℕ)^2 ≤ twr 5 := by
    rw [show (4 * 2^742 : ℕ)^2 = 2^1488 by decide]
    exact fifth (by decide)
  have last : (classes 53)^4 ≤ twr 58 :=
    partition_budget classes 5 (2^742) base factor (fun i => (classes_step i).le) 53
  let C : ℕ := 2^600*2^369
  have seed : C^4 ≤ twr 5 := by
    change ((2:ℕ)^600*2^369)^4 ≤ twr 5
    rw [←pow_add,←pow_mul]
    exact fifth (by decide)
  change C*(classes 53)^3 ≤ twr 58
  rcases le_total C (classes 53) with h | h
  · exact (Nat.mul_le_mul_right _ h).trans ((pow_succ' (classes 53) 3).symm.le.trans last)
  · calc
      _ ≤ C*C^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 3)
      _ = C^4 := (pow_succ' C 3).symm
      _ ≤ twr 58 := seed.trans (twr_mono (by decide))

variable {V Ω T : Type} [Fintype V] [DecidableEq V] [Fintype Ω] [DecidableEq Ω] [Fintype T]

/-- Iterate the verified successor against its explicit class counts. -/
theorem exclude_at_cutoff (D : System V Ω T) (p : ℝ) (hp : 1/(2:ℝ)^41 ≤ p)
    (hmass : ∑ t, D.weight t = p*(Fintype.card V : ℝ)^2)
    (hn : cutoff ≤ Fintype.card V) (start : State D.side)
    (hk : start.k ≤ 2^102)
    (hi : -3*(p*(Fintype.card V : ℝ)^2)*(249/10) < energy D start) : False := by
  let gain : ℝ := (1385/1000)*(1-3/10^6)*p*(Fintype.card V : ℝ)^2
  have path (i : ℕ) (h : i ≤ 54) : ∃ s : State D.side, s.k ≤ classes i ∧
      energy D start + (i:ℝ)*gain ≤ energy D s := by
    induction i with
    | zero => exact ⟨start,classes_zero ▸ hk,by simp⟩
    | succ i ih =>
      obtain ⟨s,hs,he⟩ := ih (by omega)
      have fits := (Nat.mul_le_mul_left (2^600*2^369)
        (Nat.pow_le_pow_left (hs.trans (classes_mono (show i ≤ 53 by omega))) 3)).trans hn
      obtain ⟨y,hy,hg⟩ := successor D s p hp hmass fits
      refine ⟨y,hy.trans ?_,?_⟩
      · rw [classes_step]
        exact Nat.pow_le_pow_right (by decide)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs 2))
      · change gain ≤ energy D y - energy D s at hg
        push_cast
        linarith only [he,hg]
  obtain ⟨s,_,he⟩ := path 54 (le_refl _)
  have hz : energy D s ≤ 0 := by
    apply sum_nonpos
    intro e _
    have u := mean_mem_unit (referenceLoad D.edges D.weight) (keyOf D s) ((keyOf D s) e)
      (fun _ => sum_nonneg fun t _ => sum_nonneg fun _ _ => ite_nonneg (D.nonneg t) le_rfl)
      (fun q => (D.load_eq q).trans_le (D.capacity _))
    exact mul_nonpos_of_nonneg_of_nonpos u.1 (Real.log_nonpos u.1 u.2)
  have nv : 0 < Fintype.card V := lt_of_lt_of_le (by decide : 0 < 10^6*2^41)
    (guard.trans (clique_le_aux.trans hn))
  have pp := (by positivity : (0:ℝ) < 1/2^41).trans_le hp
  have masspos : 0 < p*(Fintype.card V : ℝ)^2 := by positivity
  dsimp only [gain] at he
  norm_num at he
  linarith only [hi,he,hz,masspos]

#print axioms cutoff_le_tower
#print axioms exclude_at_cutoff

end TuzaSplit.Entropy58Budget
