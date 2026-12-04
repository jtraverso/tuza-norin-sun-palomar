module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section


namespace TuzaSplit.ThreeMomentCompression

open Finset

/-- Preserve three scalar moments of a probability on a finite vertex
class by reweighting at most four distinct original vertices. -/
theorem compress {V : Type*} [Fintype V] (w : V → ℝ) (mom : V → Fin 3 → ℝ)
    (hw : ∀ v, 0 ≤ w v) (hm : ∑ v, w v = 1) :
    ∃ (I : Type) (_ : Fintype I), Fintype.card I ≤ 4 ∧
      ∃ (rep : I ↪ V) (a : I → ℝ), (∀ i, 0 < a i) ∧ (∑ i, a i) = 1 ∧
        ∀ j, ∑ i, a i * mom (rep i) j = ∑ v, w v * mom v j := by
  classical
  have hh := (univ : Finset V).centerMass_mem_convexHull
    (fun v _ => hw v) (show 0 < ∑ v, w v by rw [hm]; norm_num)
    (fun v _ => Set.mem_range_self v : ∀ v ∈ univ, mom v ∈ Set.range mom)
  rw [centerMass_eq_of_sum_1 _ _ hm] at hh
  obtain ⟨I,iI,z,a,hz,hi,ha,h1,hs⟩ := eq_pos_convex_span_of_mem_convexHull hh
  let : Fintype I := iI
  have hdim : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ 3 := by
    simpa [Module.finrank_pi] using (vectorSpan ℝ (Set.range z)).finrank_le
  have hk := hi.card_le_finrank_succ.trans (Nat.add_le_add_right hdim 1)
  have hpre (i : I) : ∃ v : V, mom v = z i := hz (Set.mem_range_self i)
  choose reps hrep using hpre
  have hinj : Function.Injective reps := by
    intro i j hij
    apply hi.injective
    rw [← hrep i, ← hrep j, hij]
  refine ⟨I,iI,hk,⟨reps,hinj⟩,a,ha,h1,?_⟩
  intro j
  have hj := congrFun hs j
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.Embedding.coeFn_mk,
    hrep] using hj

#print axioms compress

end TuzaSplit.ThreeMomentCompression
