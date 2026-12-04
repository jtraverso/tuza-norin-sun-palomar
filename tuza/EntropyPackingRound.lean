module

public import EntropyPhysicalMoments
public import EntropyIsolatedSelection

@[expose] public section


namespace TuzaSplit.EntropyPackingRound

open Finset TuzaSplit.CappedPackingDual TuzaSplit.EntropyRoundingPrune
open TuzaSplit.EntropyBernoulliSurvival TuzaSplit.EntropySurvivalMoments
open TuzaSplit.EntropyPhysicalMoments TuzaSplit.EntropyIsolatedSelection

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- One complete finite compensated round. The matching, surviving weights
and both expected budgets use the same outcomes of the same law. -/
theorem one_round (row : I → Finset J) (hthree : ∀ i, (row i).card = 3)
    (x : I → ℝ) (θ d s : ℝ) (hθ : θ ∈ Set.Icc 0 (1/100)) (hd : d ∈ Set.Icc 0 1)
    (hs : 0 < s) (herr : 2*d ≤ s^2) (hx : ∀ i, x i ∈ Set.Icc 0 d)
    (hload : ∀ j, (∑ i ∈ univ.filter (fun i => j ∈ row i), x i) ≤ 1)
    (hlin : ∀ j k, j ≠ k → (univ.filter (fun i => j ∈ row i ∧ k ∈ row i)).card ≤ 1) :
    let π := outcome (rates row x θ)
    let p := Real.exp (-θ)
    ∃ y : (I ⊕ J → Bool) → I → ℝ,
      (∀ m, 0 ≤ y m ∧ (∀ i, y m i ≤ x i / p^2) ∧
        (∀ j, (∑ i ∈ univ.filter (fun i => j ∈ row i), y m i) ≤ 1) ∧
        (chosen row m : Set I).Pairwise (fun i k => Disjoint (row i) (row k)) ∧
        ∀ i ∈ chosen row m, ∀ k, 0 < y m k → Disjoint (row i) (row k)) ∧
      p * (∑ i, x i) - (Fintype.card J : ℝ)*s ≤ ∑ m, π m * ∑ i, y m i ∧
      θ * p^3 * (∑ i, x i) ≤ ∑ m, π m * (chosen row m).card := by
  classical
  let π := outcome (rates row x θ)
  let p := Real.exp (-θ)
  have hp : 0 < p := Real.exp_pos _
  have hp2 : 0 < p^2 := sq_pos_of_pos hp
  let A := fun i j => if j ∈ row i then (1 : ℝ) else 0
  let H := fun j => univ.filter (fun i => j ∈ row i)
  let l := fun j => ∑ i ∈ H j, x i
  let raw := fun m i => markedMass (live row (row i)) (x i) m / p^2
  let Y := fun j m => ∑ i ∈ H j, markedMass (live row (row i)) (x i) m
  let ref := fun m j => markedMass (live row {j}) (l j) m
  obtain ⟨hπ,h1,prob⟩ := physical_survival row x θ d hθ.1 hd.1 hx hload hlin
  have hAn (i : I) (j : J) : A i j = 0 ∨ A i j = 1 := by by_cases h : j ∈ row i <;> simp [A,h]
  have hL (w : I → ℝ) (j : J) : load A w j = ∑ i ∈ H j, w i := by
    simp [A,H,load,mul_ite,sum_filter]
  have hl (j : J) : l j ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sum_nonneg (fun i _ => (hx i).1),hload j⟩
  have hraw0 (m : I ⊕ J → Bool) (i : I) : 0 ≤ raw m i := by
    apply div_nonneg _ hp2.le
    unfold markedMass
    split_ifs <;> first | exact (hx i).1 | exact le_rfl
  have href (m : I ⊕ J → Bool) (j : J) : ref m j ≤ 1 := by
    unfold ref markedMass
    split_ifs <;> first | exact (hl j).2 | norm_num
  have hpow (k : ℕ) : p^k = Real.exp (-(k : ℝ)*θ) := by
    unfold p
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hmass : p*(∑ i, x i) ≤ ∑ m, π m * ∑ i, raw m i := by
    simp only [mul_sum]
    conv_rhs => rw [sum_comm]
    apply sum_le_sum
    intro i _
    have hi := (prob (row i)).1
    rw [hthree, ← hpow] at hi
    have hi' : p^3 ≤ chance π (live row (row i)) := by
      simpa only [π,chance,live, sum_filter] using hi
    calc p*x i = p^3*(x i/p^2) := by field_simp
         _ ≤ chance π (live row (row i))*(x i/p^2) :=
           mul_le_mul_of_nonneg_right hi' (div_nonneg (hx i).1 hp2.le)
         _ = _ := by
           simp [chance,live,raw,markedMass,sum_filter,mul_ite,ite_div,sum_mul]
  have hvar (j : J) : (∑ m, π m * (load A (raw m) j - ref m j)^2) ≤ s^2 := by
    have hY (m : I ⊕ J → Bool) : (∑ i : H j, markedMass (live row (row i.val)) (x i.val) m) = Y j m :=
      Finset.sum_coe_sort (H j) (fun i => markedMass (live row (row i)) (x i) m)
    have hls : (∑ i : H j, x i.val) = l j := Finset.sum_coe_sort (H j) x
    have hm0 := (physical_link_moments row hthree x θ d hθ.1 hd.1 hx hload hlin j).2
    change expectation π (fun m => ((∑ i : H j, markedMass (live row (row i.val)) (x i.val) m) -
      markedMass (live row {j}) (p^2 * ∑ i : H j, x i.val) m)^2) ≤
      d*(∑ i : H j, x i.val)+(p^5*Real.exp (10*(θ*d))-p^5)*(∑ i : H j, x i.val)^2 at hm0
    have hf : (fun m => ((∑ i : H j, markedMass (live row (row i.val)) (x i.val) m) -
        markedMass (live row {j}) (p^2 * ∑ i : H j, x i.val) m)^2) =
        fun m => (Y j m-markedMass (live row {j}) (p^2*l j) m)^2 := by
      funext m
      rw [hY m,hls]
    rw [hf,hls] at hm0
    have hm := hm0
    have hres := rescale_budget hθ hd (hl j)
    have he (m : I ⊕ J → Bool) :
        (load A (raw m) j - ref m j)^2 =
          (Y j m - markedMass (live row {j}) (p^2*l j) m)^2 / p^4 := by
      rw [hL]
      rw [show (∑ i ∈ H j, raw m i) = Y j m / p^2 by simp only [raw,Y,sum_div]]
      unfold ref markedMass
      split_ifs <;> field_simp
      all_goals ring
    simp only [he, ← mul_div_assoc, ← sum_div]
    rw [div_le_iff₀ (pow_pos hp 4)]
    exact hm.trans ((show _ ≤ 2*d*p^4 from hres).trans (mul_le_mul_of_nonneg_right herr (pow_nonneg hp.le _)))
  obtain ⟨y,hy,hcost⟩ := expected_pruned_round A hAn π hπ h1 raw hraw0 ref href p _ s hs hmass hvar
  refine ⟨y,fun m => ⟨(hy m).1.1,?_,?_,(chosen_disjoint row m).1,?_⟩,hcost,?_⟩
  · intro i
    refine ((hy m).1.2 i).trans (div_le_div_of_nonneg_right ?_ hp2.le)
    unfold markedMass
    split_ifs <;> first | exact le_rfl | exact (hx i).1
  · intro j
    exact (hL (y m) j).symm.le.trans ((hy m).2 j)
  · intro i hi k hk
    apply (chosen_disjoint row m).2 i hi k
    have hlive : m ∈ live row (row k) := by
      by_contra! h
      have hh := (hy m).1.2 k
      simp [raw,markedMass,h] at hh
      linarith
    exact (mem_filter.mp hlive).2
  · rw [hpow]
    exact chosen_expected row hthree x θ d hθ.1 hd.1 hx hload hlin

#print axioms one_round
end TuzaSplit.EntropyPackingRound
