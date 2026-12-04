module

public import EntropyCappedRounding
public import Entropy59PackingLayer

@[expose] public section


namespace TuzaSplit.Entropy59PackingAlternative

open Finset TuzaSplit.Entropy93 TuzaSplit.EntropyCappedRounding TuzaSplit.Entropy59PackingLayer

/-- For a fixed physical fractional solution, either a matching pays its
entire target or its own restriction supplies a heavy price layer. -/
theorem matching_or_heavy_layer {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (row : I → Finset J) (hthree : ∀ i, (row i).card = 3)
    (hlin : ∀ j k, j ≠ k → (univ.filter (fun i => j ∈ row i ∧ k ∈ row i)).card ≤ 1)
    (n : ℝ) (hn : 0 < n) (hJ : (Fintype.card J : ℝ) ≤ n^2/2)
    (u : I → ℝ) (hu : 0 ≤ u) (hload : ∀ j, (∑ i ∈ univ.filter (fun i => j ∈ row i), u i) ≤ 1) :
    (∃ P : Finset I, (P : Set I).Pairwise (fun i k => Disjoint (row i) (row k)) ∧
      (∑ i, u i) - n^2/scale ≤ P.card) ∨
    (∃ (w : I → ℝ) (z : J → ℝ) (s : ℝ),
      w ∈ Set.Icc 0 (fun _ => 1/((2:ℝ)^141*(16*T*R)^2)) ∧
      (∀ e, (∑ i ∈ univ.filter (fun i => e ∈ row i), w i) ≤ 1) ∧
      (∑ i, w i) = (∑ e, z e)+∑ i, (1/((2:ℝ)^141*(16*T*R)^2))*max 0 (1-∑ e ∈ row i, z e) ∧
      z ∈ Set.Icc 0 (fun _ => 1) ∧ s ∈ Set.Ioc (0:ℝ) 1 ∧
      let M := ⌈3/s⌉₊
      let v := fun t => if s ≤ max 0 (1 - ∑ e ∈ row t, z e) then u t else 0
      (3*((M : ℝ)*tagFactor M)/(198*(scale : ℝ)))*n^2 < ∑ t, v t ∧
        ∀ e, (∑ t ∈ univ.filter (fun t => e ∈ row t), v t) ≤ 1) := by
  classical
  let b : ℝ := 1 / ((2:ℝ)^141 * (16*T*R)^2)
  have hb : 0 ≤ b := by unfold b; positivity
  obtain ⟨w,z,hw,hz,hl,heq,hlayer⟩ := physical_heavy_layer row hthree n b hn hb hJ
  by_cases hgap : 99/(100*(scale:ℝ))*n^2 ≤ (∑ i, u i)-∑ i, w i
  · obtain ⟨s,hs,hv⟩ := hlayer u hu hload hgap
    exact Or.inr ⟨w,z,s,hw,hl,heq,hz,hs,hv⟩
  · obtain ⟨P,hP,_,hcard⟩ := round_capped row hthree hlin w (fun i => ⟨hw.1 i,hw.2 i⟩) hl
    refine Or.inl ⟨P,hP,?_⟩
    have he : (0:ℝ) ≤ n^2 := sq_nonneg _
    norm_num [R,scale] at hgap hcard ⊢
    linarith only [hgap,hcard,hJ,he]

#print axioms matching_or_heavy_layer
end TuzaSplit.Entropy59PackingAlternative
