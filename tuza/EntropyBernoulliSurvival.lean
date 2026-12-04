module

public import EntropyRoundingBudget
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section


namespace TuzaSplit.EntropyBernoulliSurvival

open Finset

variable {A V : Type*} [Fintype A] [DecidableEq A]

private noncomputable def coordinate (r : ℝ) (m : Bool) :=
  if m then 1 - Real.exp (-r) else Real.exp (-r)

/-- Real mass of an outcome of the independent Bernoulli marks. -/
noncomputable def outcome (r : A → ℝ) (m : A → Bool) := ∏ a, coordinate (r a) (m a)

omit [DecidableEq A] in
theorem outcome_nonnegative (r : A → ℝ) (hr : 0 ≤ r) (m : A → Bool) : 0 ≤ outcome r m := by
  apply prod_nonneg
  intro a _
  cases m a with
  | false => exact Real.exp_nonneg _
  | true => exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hr a)))

/-- An exact empty-mark probability. This normalization with S empty also
gives total probability one. -/
theorem no_marks (r : A → ℝ) (S : Finset A) :
    (∑ m : A → Bool, if ∀ a ∈ S, m a = false then outcome r m else 0) =
      Real.exp (-(∑ a ∈ S, r a)) := by
  classical
  let g := fun (a : A) (b : Bool) =>
    if a ∈ S ∧ b = true then 0 else coordinate (r a) b
  have hω (m : A → Bool) :
      (if ∀ a ∈ S, m a = false then outcome r m else 0) = ∏ a, g a (m a) := by
    by_cases h : ∀ a ∈ S, m a = false
    · rw [ite_eq_left h]
      apply prod_congr rfl
      intro a _
      have hn : ¬(a ∈ S ∧ m a = true) := fun ⟨ha,hm⟩ => by simp [h a ha] at hm
      simp [g,hn]
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨a,ha,hm⟩ := h
      have htrue : m a = true := by cases hh : m a <;> simp_all
      exact (prod_eq_zero (mem_univ a) (by simp [g,ha,htrue])).symm
  have ha (a : A) : (∑ b : Bool, g a b) = if a ∈ S then Real.exp (-r a) else 1 := by
    by_cases h : a ∈ S <;> simp [g,coordinate,h]
  simp only [hω, ← Fintype.prod_sum, ha, Finset.prod_ite_mem, univ_inter]
  rw [← Real.exp_sum, sum_neg_distrib]

theorem outcome_sum (r : A → ℝ) : ∑ m : A → Bool, outcome r m = 1 := by
  simpa using no_marks r ∅

omit [Fintype A] in
private theorem union_mass (r : A → ℝ) (hr : 0 ≤ r) (X : V → Finset A) (S : Finset V) :
    (∑ a ∈ S.biUnion X, r a) ≤ ∑ v ∈ S, ∑ a ∈ X v, r a := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert v S hv ih =>
    rw [biUnion_insert, sum_insert hv]
    have he := Finset.sum_union_inter (s₁ := X v) (s₂ := S.biUnion X) (f := r)
    have hn : 0 ≤ ∑ a ∈ X v ∩ S.biUnion X, r a := sum_nonneg (fun a _ => hr a)
    linarith

omit [Fintype A] in
private theorem pairwise_union_bounds (r : A → ℝ) (hr : 0 ≤ r) (X : V → Finset A)
    (θ γ : ℝ) (hone : ∀ v, (∑ a ∈ X v, r a) = θ)
    (hpair : ∀ v u, v ≠ u → (∑ a ∈ X v ∩ X u, r a) ≤ γ) (S : Finset V) :
    (S.card : ℝ)*θ - (S.card.choose 2 : ℝ)*γ ≤ ∑ a ∈ S.biUnion X, r a := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert v S hv ih =>
    rw [biUnion_insert, card_insert_of_notMem hv, Nat.choose_succ_succ' _ 1, Nat.choose_one_right]
    push_cast
    have he := Finset.sum_union_inter (s₁ := X v) (s₂ := S.biUnion X) (f := r)
    rw [hone, inter_biUnion] at he
    have hu := union_mass r hr (fun u => X v ∩ X u) S
    have hc : (∑ u ∈ S, ∑ a ∈ X v ∩ X u, r a) ≤ (S.card : ℝ)*γ := by
      simpa using sum_le_sum (s := S) (fun u hu => hpair v u (fun h => hv (h ▸ hu)))
    linarith only [he,hu,hc,ih]

/-- Joint survival for an arbitrary finite vertex set in a compensated
linear marking system. Every distinct pair contributes at most one share
of the rate of a common mark; there are binom(|S|,2) such pairs. -/
theorem survival_interval (r : A → ℝ) (hr : 0 ≤ r) (X : V → Finset A) (θ γ : ℝ)
    (hone : ∀ v, (∑ a ∈ X v, r a) = θ)
    (hpair : ∀ v u, v ≠ u → (∑ a ∈ X v ∩ X u, r a) ≤ γ) (S : Finset V) :
    let P := ∑ m : A → Bool, if ∀ a ∈ S.biUnion X, m a = false then outcome r m else 0
    Real.exp (-(S.card : ℝ)*θ) ≤ P ∧
      P ≤ Real.exp (-(S.card : ℝ)*θ) * Real.exp ((S.card.choose 2 : ℝ)*γ) := by
  classical
  dsimp only
  rw [no_marks, ← Real.exp_add]
  have hu := union_mass r hr X S
  simp only [hone, sum_const, nsmul_eq_mul] at hu
  have hl := pairwise_union_bounds r hr X θ γ hone hpair S
  constructor <;> apply Real.exp_le_exp.mpr <;> linarith

#print axioms survival_interval

section Physical

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

private def incident (row : I → Finset J) (j : J) := univ.filter fun i => j ∈ row i

/-- A resource tests all its incident object marks, plus one private idle mark. -/
def marksAt (row : I → Finset J) (j : J) : Finset (I ⊕ J) :=
  (incident row j).disjSum {j}

/-- The private mark exactly fills the difference between one and the resource load. -/
noncomputable def rates (row : I → Finset J) (x : I → ℝ) (θ : ℝ) : I ⊕ J → ℝ :=
  Sum.elim (fun i => θ*x i) (fun j => θ*(1-∑ i ∈ incident row j, x i))

omit [Fintype J] [DecidableEq I] in
private theorem rate_at (row : I → Finset J) (x : I → ℝ) (θ : ℝ) (j : J) :
    (∑ a ∈ marksAt row j, rates row x θ a) = θ := by
  simp only [marksAt, sum_disjSum, rates, Sum.elim_inl, Sum.elim_inr, sum_singleton, ← mul_sum]
  ring

/-- Concrete product law and joint survival estimate for a linear
hypergraph with finite, capped object weights. The estimate covers a
single resource, one triangle and the five resources of two incident triangles. -/
theorem physical_survival (row : I → Finset J) (x : I → ℝ) (θ d : ℝ)
    (hθ : 0 ≤ θ) (hd : 0 ≤ d) (hx : ∀ i, x i ∈ Set.Icc 0 d)
    (hload : ∀ j, (∑ i ∈ univ.filter (fun i => j ∈ row i), x i) ≤ 1)
    (hlin : ∀ j k, j ≠ k → (univ.filter (fun i => j ∈ row i ∧ k ∈ row i)).card ≤ 1) :
    let r := rates row x θ
    (∀ m, 0 ≤ outcome r m) ∧ (∑ m, outcome r m) = 1 ∧
    ∀ S : Finset J, let P := ∑ m : I ⊕ J → Bool,
      if ∀ a ∈ S.biUnion (marksAt row), m a = false then outcome r m else 0
      Real.exp (-(S.card : ℝ)*θ) ≤ P ∧
        P ≤ Real.exp (-(S.card : ℝ)*θ) * Real.exp ((S.card.choose 2 : ℝ)*(θ*d)) := by
  classical
  dsimp only
  have hr : 0 ≤ rates row x θ := by
    intro a
    cases a with
    | inl i => exact mul_nonneg hθ (hx i).1
    | inr j => exact mul_nonneg hθ (sub_nonneg.mpr (hload j))
  refine ⟨outcome_nonnegative _ hr, outcome_sum _, fun S => ?_⟩
  apply survival_interval _ hr _ _ _ (rate_at row x θ) _ S
  intro j k hjk
  let both := univ.filter (fun i => j ∈ row i ∧ k ∈ row i)
  have hi : marksAt row j ∩ marksAt row k = both.disjSum (∅ : Finset J) := by
    ext a
    cases a with
    | inl i => simp [marksAt, incident, both]
    | inr v =>
      simp only [mem_inter, marksAt, inr_mem_disjSum, mem_singleton, notMem_empty, iff_false]
      rintro ⟨rfl,rfl⟩
      exact hjk rfl
  rw [hi, sum_disjSum, sum_empty, add_zero]
  change (∑ i ∈ both, θ*x i) ≤ θ*d
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hθ
  calc (∑ i ∈ both, x i) ≤ ∑ _i ∈ both, d := sum_le_sum (fun i _ => (hx i).2)
       _ = (both.card : ℝ)*d := by simp
       _ ≤ 1*d := mul_le_mul_of_nonneg_right (by exact_mod_cast hlin j k hjk) hd
       _ = _ := one_mul _

#print axioms physical_survival

end Physical

end TuzaSplit.EntropyBernoulliSurvival
