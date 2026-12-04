module

public import Entropy59Refinement
public import Entropy59Charging

@[expose] public section


namespace TuzaSplit.WeakCutPartition

open Finset

variable {Ω I J : Type*} [Fintype Ω] [Fintype I] [Fintype J]

noncomputable def potential (W : Ω → ℝ) (tag : Ω → I) : ℝ :=
  ∑ v, mean W tag (tag v) * Real.log (mean W tag (tag v))

noncomputable def increment (W : Ω → ℝ) (tag : Ω → J) (f : J → I) (i : I) : ℝ :=
  ∑ v ∈ fiber (f ∘ tag) i,
    (mean W tag (tag v)*Real.log (mean W tag (tag v)) -
      mean W (f ∘ tag) i*Real.log (mean W (f ∘ tag) i))

noncomputable def cellMass (W : Ω → ℝ) (tag : Ω → I) (i : I) : ℝ :=
  ∑ v ∈ fiber tag i, W v

omit [Fintype I] in
theorem increment_nonneg (W : Ω → ℝ) (h : ∀ v, 0 ≤ W v) (tag : Ω → J) (f : J → I) (i : I) :
    0 ≤ increment W tag f i := by
  rw [increment,sum_sub_distrib]
  exact sub_nonneg.mpr (refine_entropy_cell W tag f i h)

omit [Fintype J] in
theorem potential_add (W : Ω → ℝ) (tag : Ω → J) (f : J → I) :
    ∑ i, increment W tag f i = potential W tag - potential W (f ∘ tag) := by
  classical
  rw [potential,potential,←sum_sub_distrib]
  let d (v : Ω) := mean W tag (tag v)*Real.log (mean W tag (tag v)) -
    mean W (f ∘ tag) ((f ∘ tag) v)*Real.log (mean W (f ∘ tag) ((f ∘ tag) v))
  change _ = ∑ v, d v
  calc
    _ = ∑ i, ∑ v ∈ fiber (f ∘ tag) i, d v := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro v hv
      dsimp only [d]
      rw [(mem_filter.mp hv).2]
    _ = _ := sum_fiberwise_of_maps_to (fun v _ => mem_univ ((f ∘ tag) v)) _

/-- Charge all old cells against the change of one physical potential.
A zero-mass cell contributes zero to the charge. -/
theorem potential_budget (W : Ω → ℝ) (tag : Ω → J) (f : J → I) (h : ∀ v, 0 ≤ W v) :
    (∑ i, cellMass W (f ∘ tag) i * (increment W tag f i / cellMass W (f ∘ tag) i)) ≤
      potential W tag - potential W (f ∘ tag) := by
  rw [←potential_add]
  apply sum_le_sum
  intro i _
  by_cases z : cellMass W (f ∘ tag) i = 0
  · simpa [z] using increment_nonneg W h tag f i
  · exact (mul_div_cancel₀ _ z).le

#print axioms potential_add
#print axioms potential_budget

omit [Fintype I] in
/-- Joining other tests and then rebalancing can only improve the gain
already obtained by a particular test on a particular parent cell. -/
theorem gain_after_join {K : Type*} [Fintype K] (W : Ω → ℝ) (hw : ∀ v, 0 ≤ W v)
    (tag : Ω → K) (test : K → J) (parent : J → I) (i : I) :
    increment W (test ∘ tag) parent i ≤ increment W tag (parent ∘ test) i := by
  classical
  let s := fiber (parent ∘ test ∘ tag) i
  let x (v : Ω) := mean W tag (tag v) * Real.log (mean W tag (tag v))
  let y (v : Ω) := mean W (test ∘ tag) (test (tag v)) * Real.log (mean W (test ∘ tag) (test (tag v)))
  have grouped (g : Ω → ℝ) : (∑ v ∈ s, g v) =
      ∑ j : J, ∑ v ∈ s with test (tag v) = j, g v :=
    (sum_fiberwise_of_maps_to (fun v (_ : v ∈ s) => mem_univ (test (tag v))) g).symm
  have h : (∑ v ∈ s, y v) ≤ ∑ v ∈ s, x v := by
    rw [grouped,grouped x]
    apply sum_le_sum
    intro j _
    by_cases hj : parent j = i
    · have cells : s.filter (fun v => test (tag v) = j) = fiber (test ∘ tag) j := by
        ext v
        simp only [s,fiber,mem_filter,mem_univ,true_and,Function.comp_apply]
        exact ⟨And.right, fun hv => ⟨hv ▸ hj,hv⟩⟩
      rw [cells]
      calc
        _ = ∑ _v ∈ fiber (test ∘ tag) j,
            mean W (test ∘ tag) j * Real.log (mean W (test ∘ tag) j) := by
          apply sum_congr rfl
          intro v hv
          unfold y
          rw [show test (tag v) = j from (mem_filter.mp hv).2]
        _ ≤ _ := refine_entropy_cell W tag test j hw
    · have empty : s.filter (fun v => test (tag v) = j) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro v hv
        obtain ⟨hs,ht⟩ := mem_filter.mp hv
        exact hj (ht ▸ (mem_filter.mp hs).2)
      simp [empty]
  unfold increment
  rw [sum_sub_distrib,sum_sub_distrib]
  exact sub_le_sub_right h _

#print axioms gain_after_join

end TuzaSplit.WeakCutPartition
