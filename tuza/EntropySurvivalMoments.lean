module

public import EntropyRoundingPrune

@[expose] public section


namespace TuzaSplit.EntropySurvivalMoments

open Finset

variable {I Ω : Type*} [Fintype I] [Fintype Ω] [DecidableEq Ω]

noncomputable def expectation (π f : Ω → ℝ) := ∑ ω, π ω*f ω
noncomputable def chance (π : Ω → ℝ) (S : Finset Ω) := ∑ ω ∈ S, π ω
noncomputable def markedMass (S : Finset Ω) (c : ℝ) (ω : Ω) := if ω ∈ S then c else 0

omit [Fintype I] [DecidableEq Ω] in
private theorem expectation_sum (π : Ω → ℝ) (f : I → Ω → ℝ) [Fintype I] :
    expectation π (fun ω => ∑ i, f i ω) = ∑ i, expectation π (f i) := by
  simp only [expectation,mul_sum]
  rw [sum_comm]

private theorem expectation_mark (π : Ω → ℝ) (S : Finset Ω) (c : ℝ) :
    expectation π (markedMass S c) = chance π S * c := by
  simp [expectation, chance, markedMass, mul_ite, sum_mul]

omit [Fintype Ω] in
private theorem mark_mul (S T : Finset Ω) (c d : ℝ) (ω : Ω) :
    markedMass S c ω * markedMass T d ω = markedMass (S ∩ T) (c*d) ω := by
  by_cases hs : ω ∈ S <;> by_cases ht : ω ∈ T <;> simp [markedMass,hs,ht]

/-- Second moments for a link of a linear hypergraph. The weights stay on
actual incident objects. One- and two-object intersection probabilities
are used directly; no independence within the link is assumed. -/
theorem link_moments (π : Ω → ℝ) (hπ : 0 ≤ π) (h1 : ∑ ω, π ω = 1)
    (vertex : Finset Ω) (edge : I → Finset Ω) (hsub : ∀ i, edge i ⊆ vertex)
    (x : I → ℝ) (p d q : ℝ) (hq : 0 ≤ q) (hx : ∀ i, x i ∈ Set.Icc 0 d)
    (hv : chance π vertex = p) (hl : ∀ i, p^3 ≤ chance π (edge i))
    (hjoint : ∀ i j, i ≠ j → chance π (edge i ∩ edge j) ≤ q) :
    let l := ∑ i, x i
    let Y := fun ω => ∑ i, markedMass (edge i) (x i) ω
    p^3*l ≤ expectation π Y ∧
      expectation π (fun ω => (Y ω - markedMass vertex (p^2*l) ω)^2)
        ≤ d*l + (q - p^5)*l^2 := by
  classical
  let l := ∑ i, x i
  let Y := fun ω => ∑ i, markedMass (edge i) (x i) ω
  have hl0 : 0 ≤ l := sum_nonneg (fun i _ => (hx i).1)
  have first : p^3*l ≤ expectation π Y := by
    unfold Y l
    rw [expectation_sum, mul_sum]
    apply sum_le_sum
    intro i _
    rw [expectation_mark]
    exact mul_le_mul_of_nonneg_right (hl i) (hx i).1
  refine ⟨first,?_⟩
  have hsq : expectation π (fun ω => (Y ω)^2) ≤ q*l^2 + d*l := by
    have hexpand : (fun ω => (Y ω)^2) = fun ω =>
        ∑ i, ∑ j, markedMass (edge i ∩ edge j) (x i*x j) ω := by
      funext ω
      simp only [Y, sq, sum_mul, mul_sum, mark_mul]
      exact sum_comm
    rw [hexpand, expectation_sum]
    simp only [expectation_sum, expectation_mark]
    calc
      _ ≤ ∑ i, ∑ j, (q*(x i*x j) + (if i=j then d*x i else 0)) := by
        apply sum_le_sum
        intro i _
        apply sum_le_sum
        intro j _
        by_cases h : i=j
        · subst j
          simp only [inter_self, ite_true]
          have p1 : chance π (edge i) ≤ 1 := by
            rw [← h1]
            exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun ω _ _ => hπ ω)
          calc chance π (edge i) * (x i*x i) ≤ 1*(x i*x i) :=
                 mul_le_mul_of_nonneg_right p1 (mul_nonneg (hx i).1 (hx i).1)
               _ ≤ d*x i := by rw [one_mul]; exact mul_le_mul_of_nonneg_right (hx i).2 (hx i).1
               _ ≤ _ := le_add_of_nonneg_left (mul_nonneg hq (mul_nonneg (hx i).1 (hx i).1))
        · simp only [ite_eq_right h, add_zero]
          exact mul_le_mul_of_nonneg_right (hjoint i j h) (mul_nonneg (hx i).1 (hx j).1)
      _ = q*l^2 + d*l := by
        simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true, ← mul_sum, ← sum_mul, l, sq]
  have point (ω : Ω) : (Y ω - markedMass vertex (p^2*l) ω)^2 =
      (Y ω)^2 - 2*(p^2*l)*Y ω + markedMass vertex ((p^2*l)^2) ω := by
    by_cases h : ω ∈ vertex
    · simp [markedMass,h]; ring
    · have he : ∀ i, ω ∉ edge i := fun i hi => h (hsub i hi)
      simp [Y, markedMass,h,he]
  have hcalc : expectation π (fun ω => (Y ω - markedMass vertex (p^2*l) ω)^2) =
      expectation π (fun ω => (Y ω)^2) - 2*(p^2*l)*expectation π Y + p*((p^2*l)^2) := by
    simp_rw [point]
    unfold expectation
    simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
    have hmiddle : (∑ ω, π ω * (2*(p^2*l)*Y ω)) = 2*(p^2*l)*∑ ω, π ω*Y ω := by
      calc _ = ∑ ω, (2*(p^2*l))*(π ω*Y ω) := by
             apply sum_congr rfl
             intro ω _
             ring
           _ = _ := (Finset.mul_sum ..).symm
    rw [hmiddle, ← show expectation π (markedMass vertex ((p^2*l)^2)) =
      ∑ ω, π ω*markedMass vertex ((p^2*l)^2) ω from rfl, expectation_mark, hv]
  change expectation π (fun ω => (Y ω - markedMass vertex (p^2*l) ω)^2) ≤ _
  rw [hcalc]
  nlinarith only [hsq, mul_le_mul_of_nonneg_left first (show 0 ≤ 2*(p^2*l) by positivity)]

#print axioms link_moments
end TuzaSplit.EntropySurvivalMoments
