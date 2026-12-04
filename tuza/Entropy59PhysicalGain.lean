module

public import Entropy59LocalProduct
public import Entropy59TripleGain
public import Entropy59Refinement

@[expose] public section


namespace TuzaSplit.Entropy59PhysicalGain

open Finset WeakCutPartition Entropy93 Entropy59Pruning Entropy59Pruning.WeightedTriple

variable {A : Type} [Fintype A] [Nonempty A]

noncomputable def area (_ : A × A) : ℝ := (Fintype.card A : ℝ)⁻¹ * (Fintype.card A : ℝ)⁻¹

theorem area_sum : ∑ i : A × A, area i = 1 := by
  have h : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [area,sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul]
  field_simp

noncomputable def density (W : Sites A → ℝ) (j : Fin 3) := ∑ i, area i * W (j,i)

private theorem mem_cell {U I : Type*} [Fintype U] (l : U → I) (i : I) (v : U) :
    v ∈ fiber l i ↔ l v = i := by
  classical
  exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩

omit [Nonempty A] in
private theorem mass (W : Sites A → ℝ) {t : ℕ} (l : Fin 3 × A → Label t) (j : Fin 3) :
    density (blockValue W l) j = density W j := by
  classical
  let key' := key (Prod.fst : Sites A → Fin 3) first second l
  have h := refine_mass W key' Prod.fst j
  have same : fiber (Prod.fst ∘ key') j = ({j} : Finset (Fin 3)) ×ˢ (univ : Finset (A × A)) := by
    ext ⟨b,x,y⟩
    constructor
    · intro hmem
      have hb : b = j := (mem_cell _ _ _).mp hmem
      simp [hb]
    · intro hmem
      have hb : b = j := Finset.mem_singleton.mp (Finset.mem_product.mp hmem).1
      exact (mem_cell _ _ _).mpr hb
  rw [same,sum_product,sum_product,sum_singleton,sum_singleton] at h
  simpa only [density,area,← mul_sum,blockValue] using congrArg
    (fun z : ℝ => (Fintype.card A : ℝ)⁻¹*(Fintype.card A : ℝ)⁻¹*z) h

private theorem high_product (W : Sites A → ℝ) (u : ℝ) :
    (∏ j, highArea (area (A := A)) (fun i => W (j,i)) u) = (highGraph W u).productD := by
  rw [Fin.prod_univ_three]
  unfold highArea productD leftD middleD rightD edgeDensity
  simp only [Fintype.sum_prod_type,highGraph,area,decide_eq_true_eq]
  apply congrArg₂ (· * ·)
  on_goal 1 => apply congrArg₂ (· * ·)
  all_goals
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    split <;> simp_all

/-- From a single sparse triple of actual parent classes, produce an actual
common vertex partition whose three normalized entropy gains sum to >1.385. -/
theorem physical_gain (W : Sites A → ℝ) (p : ℝ) (hp : 0 < p)
    (hw0 : ∀ e, 0 ≤ W e) (hw1 : ∀ e, W e ≤ 1)
    (hd : ∀ j, p/10^6 ≤ density W j)
    (rounds : ℕ) (hr : 3 ≤ (rounds : ℝ)*((p/10^12)^3/2^126)^2)
    (hs : cyclicMass W ≤ ((p/10^12)^3/2^126)*(Fintype.card A : ℝ)^3) :
    ∃ t ≤ rounds, ∃ l : Fin 3 × A → Label t, 1385/1000 <
      ∑ j, (((∑ i : A × A, (area i * blockValue W l (j,i)) * Real.log (blockValue W l (j,i)))
        - density W j * Real.log (density W j))/density W j) := by
  obtain ⟨t,ht,l,small⟩ := local_density_partition W (p/10^12) (by positivity)
    hw0 hw1 rounds hr hs
  refine ⟨t,ht,l,actual_three_pair_gain (fun _ => area) (fun j i => blockValue W l (j,i))
    (density W) p hp (fun _ _ => by unfold area; positivity) ?_ (fun _ => area_sum)
    (mass W l) hd ?_⟩
  · intro j i
    exact (mean_mem_unit W _ _ hw0 hw1).1
  · rwa [high_product]

#print axioms physical_gain

end TuzaSplit.Entropy59PhysicalGain
