module

public import WeakCutPartition
public import Entropy59Cells

@[expose] public section


namespace TuzaSplit.WeakCutPartition

open Finset TuzaSplit.Entropy93

variable {Ω I J : Type*} [Fintype Ω] [Fintype J]

private theorem mass_eq (W : Ω → ℝ) (l : Ω → I) (i : I) :
    ((fiber l i).card : ℝ)*mean W l i = ∑ v ∈ fiber l i, W v := by
  by_cases h : (fiber l i).card = 0
  · simp [card_eq_zero.mp h]
  · exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr h)

/-- The masses of all new cells in one old cell add to its original mass. -/
theorem refine_mass (W : Ω → ℝ) (l : Ω → J) (f : J → I) (i : I) :
    (∑ v ∈ fiber (f ∘ l) i, mean W l (l v)) = ∑ v ∈ fiber (f ∘ l) i, W v := by
  classical
  let S := fiber (f ∘ l) i
  have group (w : Ω → ℝ) : (∑ v ∈ S, w v) =
      ∑ j : J, ∑ v ∈ S with l v = j, w v :=
    (sum_fiberwise_of_maps_to (fun v (_ : v ∈ S) => mem_univ (l v)) w).symm
  rw [group,group W]
  apply sum_congr rfl
  intro j _
  by_cases h : f j = i
  · have same : S.filter (fun v => l v = j) = fiber l j := by
      ext v
      simp only [S,fiber,mem_filter,mem_univ,true_and,Function.comp_apply]
      exact ⟨And.right,fun hv => ⟨hv ▸ h,hv⟩⟩
    rw [same]
    calc
      _ = ∑ _v ∈ fiber l j, mean W l j := sum_congr rfl fun _ hv =>
        congrArg (mean W l) (mem_filter.mp hv).2
      _ = _ := by simpa only [sum_const,nsmul_eq_mul] using mass_eq W l j
  · have hz : S.filter (fun v => l v = j) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      obtain ⟨hs,hl⟩ := mem_filter.mp hv
      exact h (hl ▸ (mem_filter.mp hs).2)
    simp only [hz,sum_empty]

/-- Jensen applied to the actual common refinement on the *same* old cell. -/
theorem refine_entropy_cell (W : Ω → ℝ) (l : Ω → J) (f : J → I) (i : I)
    (h0 : ∀ v, 0 ≤ W v) :
    (∑ _v ∈ fiber (f ∘ l) i, mean W (f ∘ l) i*Real.log (mean W (f ∘ l) i)) ≤
    ∑ v ∈ fiber (f ∘ l) i, mean W l (l v)*Real.log (mean W l (l v)) := by
  classical
  let S := fiber (f ∘ l) i
  let a (v : Ω) : ℝ := if v ∈ S then 1 else 0
  let x (v : Ω) := mean W l (l v)
  let c := mean W (f ∘ l) i
  have x0 (v : Ω) : 0 ≤ x v :=
    div_nonneg (sum_nonneg fun v _ => h0 v) (Nat.cast_nonneg _)
  have c0 : 0 ≤ c := div_nonneg (sum_nonneg fun v _ => h0 v) (Nat.cast_nonneg _)
  have av (g : Ω → ℝ) : (∑ v, a v*g v) = ∑ v ∈ S, g v := by
    simp only [a,ite_mul,one_mul,zero_mul,← sum_filter]
    exact congrArg (fun s => ∑ v ∈ s, g v) (show univ.filter (fun v => v ∈ S) = S by ext; simp)
  have area : ∑ v, a v = (S.card : ℝ) := by simpa using av (fun _ => 1)
  have bal : (∑ v, a v*x v) = (∑ v, a v)*c := by
    rw [av,area]
    exact (refine_mass W l f i).trans (mass_eq W (f ∘ l) i).symm
  have e := entropy_of_mass a x c (fun v => by dsimp [a]; split <;> norm_num)
    x0 c0 bal
  simp_rw [mul_assoc] at e
  rw [av,area] at e
  simpa only [sum_const,nsmul_eq_mul,S,x,c,mul_assoc] using e

#print axioms refine_mass
#print axioms refine_entropy_cell

end TuzaSplit.WeakCutPartition
