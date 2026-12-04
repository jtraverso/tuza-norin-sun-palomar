module

public import EntropyBernoulliSurvival

@[expose] public section


namespace TuzaSplit.EntropyIsolatedSelection

open Finset TuzaSplit.EntropyBernoulliSurvival

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Prescribe a single positive mark in B by taking the difference of two
nested empty-mark events. Both use the same Bernoulli outcome. -/
theorem one_mark (r : A → ℝ) (B : Finset A) (a : A) (ha : a ∈ B) :
    (∑ m : A → Bool, if m a = true ∧ ∀ u ∈ B.erase a, m u = false
      then outcome r m else 0) = Real.exp (-(∑ u ∈ B, r u)) * (Real.exp (r a)-1) := by
  classical
  have parts (m : A → Bool) :
      (∀ u ∈ B, m u = false) ↔ m a = false ∧ ∀ u ∈ B.erase a, m u = false := by
    refine ⟨fun h => ⟨h _ ha,fun u hu => h _ (mem_erase.mp hu).2⟩,?_⟩
    rintro ⟨h,h'⟩ u hu
    by_cases he : u=a
    · simpa [he] using h
    · exact h' u (mem_erase.mpr ⟨he,hu⟩)
  have splitmass (m : A → Bool) :
      (if m a = true ∧ ∀ u ∈ B.erase a, m u = false then outcome r m else 0) =
        (if ∀ u ∈ B.erase a, m u = false then outcome r m else 0) -
        (if ∀ u ∈ B, m u = false then outcome r m else 0) := by
    simp only [parts m]
    cases h : m a <;> by_cases he : ∀ u ∈ B.erase a, m u = false <;> simp_all
  simp only [splitmass, sum_sub_distrib, no_marks]
  have ht := sum_erase_add _ r ha
  rw [show -(∑ u ∈ B.erase a, r u) = -(∑ u ∈ B, r u) + r a by linarith, Real.exp_add]
  ring

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def touch (row : I → Finset J) (i : I) := (row i).biUnion (marksAt row)

omit [Fintype J] in
private theorem self_mem_touch (row : I → Finset J) (i : I) {v : J} (hv : v ∈ row i)
    {k : I} (hk : v ∈ row k) : Sum.inl k ∈ touch row i := by
  refine mem_biUnion.mpr ⟨v,hv,?_⟩
  change Sum.inl k ∈ (univ.filter fun t => v ∈ row t).disjSum {v}
  simpa using hk

noncomputable def chosen (row : I → Finset J) (m : I ⊕ J → Bool) := univ.filter (fun i =>
  m (Sum.inl i) = true ∧ ∀ u ∈ (touch row i).erase (Sum.inl i), m u = false)

/-- All isolated triangles are mutually disjoint and avoid every piece
retained for the next round. -/
theorem chosen_disjoint (row : I → Finset J) (m : I ⊕ J → Bool) :
    (chosen row m : Set I).Pairwise (fun i j => Disjoint (row i) (row j)) ∧
      ∀ i ∈ chosen row m, ∀ k, (∀ a ∈ touch row k, m a = false) → Disjoint (row i) (row k) := by
  constructor
  · intro i hi k hk hne
    have sumne : (Sum.inl k : I ⊕ J) ≠ Sum.inl i := fun h => hne ((Sum.inl.inj h).symm)
    have bi := (mem_filter.mp hi).2.2
    have bk := (mem_filter.mp hk).2.1
    apply disjoint_left.mpr
    intro v hv hu
    have hh := bi (.inl k) (mem_erase.mpr ⟨sumne,self_mem_touch row i hv hu⟩)
    simp [bk] at hh
  · intro i hi k hq
    apply disjoint_left.mpr
    intro v hv hu
    have hh := hq (.inl i) (self_mem_touch row k hu hv)
    have yes := (mem_filter.mp hi).2.1
    simp [yes] at hh

/-- Expected matching size in the very same product space as the compensated
survival estimates. Every selected object is an actual isolated mark. -/
theorem chosen_expected (row : I → Finset J) (hthree : ∀ i, (row i).card = 3)
    (x : I → ℝ) (θ d : ℝ) (hθ : 0 ≤ θ) (hd : 0 ≤ d) (hx : ∀ i, x i ∈ Set.Icc 0 d)
    (hload : ∀ j, (∑ i ∈ univ.filter (fun i => j ∈ row i), x i) ≤ 1)
    (hlin : ∀ j k, j ≠ k → (univ.filter (fun i => j ∈ row i ∧ k ∈ row i)).card ≤ 1) :
    θ * Real.exp (-3*θ) * (∑ i, x i) ≤
      ∑ m : I ⊕ J → Bool, outcome (rates row x θ) m * (chosen row m).card := by
  classical
  let r := rates row x θ
  obtain ⟨_,_,prob⟩ := physical_survival row x θ d hθ hd hx hload hlin
  have term (i : I) :
      θ*Real.exp (-3*θ)*x i ≤ ∑ m : I ⊕ J → Bool,
        if i ∈ chosen row m then outcome r m else 0 := by
    obtain ⟨v,hv⟩ : (row i).Nonempty := card_pos.mp (by rw [hthree]; decide)
    have hq := (prob (row i)).1
    rw [no_marks,hthree] at hq
    change Real.exp (-((3:ℕ):ℝ)*θ) ≤ Real.exp (-(∑ u ∈ touch row i, r u)) at hq
    norm_num only [Nat.cast_ofNat] at hq
    simp only [chosen, mem_filter, mem_univ, true_and]
    rw [one_mark _ _ _ (self_mem_touch row i hv hv)]
    have hri : r (.inl i) = θ*x i := rfl
    have hpos := mul_nonneg hθ (hx i).1
    calc θ*Real.exp (-3*θ)*x i = Real.exp (-3*θ)*(θ*x i) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right hq hpos
         _ ≤ _ := mul_le_mul_of_nonneg_left
           (show θ*x i ≤ Real.exp (r (.inl i))-1 by rw [hri]; linarith [Real.add_one_le_exp (θ*x i)])
           (Real.exp_nonneg _)
  have hcard (m : I ⊕ J → Bool) : ((chosen row m).card : ℝ) =
      ∑ i, if i ∈ chosen row m then (1 : ℝ) else 0 := by simp
  rw [mul_sum]
  have hh := sum_le_sum (s := (univ : Finset I)) fun i _ => term i
  refine hh.trans_eq ?_
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  rw [hcard,mul_sum]
  simp only [r,mul_ite,mul_one,mul_zero]

#print axioms chosen_disjoint
#print axioms chosen_expected
end TuzaSplit.EntropyIsolatedSelection
