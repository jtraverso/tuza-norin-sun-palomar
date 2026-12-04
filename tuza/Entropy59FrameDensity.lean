module

public import Entropy59Frames

@[expose] public section


namespace TuzaSplit.Entropy59FrameDensity

open Finset Entropy59Frames Entropy59Exceptions Entropy59PhysicalGain

variable {A V : Type} [Fintype A] [Fintype V] {k m : ℕ}

/-- Enumerate the ordered parent rectangle exactly once, including its zero
load sites when counting area. -/
private theorem rectangle_sum (c : V → Fin k) {i h : Fin k}
    (a : A ≃ Cell c i) (b : A ≃ Cell c h) (W : V × V → ℝ) :
    Entropy59Exceptions.fiber (key c) W (i,h) =
      ∑ p : A × A, W ((a p.1).val,(b p.2).val) := by
  classical
  let g : A × A ↪ V × V :=
    (a.prodCongr b).toEmbedding.trans ((Function.Embedding.subtype _).prodMap (Function.Embedding.subtype _))
  have same : (univ.filter fun x => key c x = (i,h)) = univ.map g := by
    ext x
    constructor
    · intro hx
      have eq := (mem_filter.mp hx).2
      let u : Cell c i := ⟨x.1,congrArg Prod.fst eq⟩
      let v : Cell c h := ⟨x.2,congrArg Prod.snd eq⟩
      apply mem_map.mpr
      refine ⟨(a.symm u,b.symm v),mem_univ _,?_⟩
      change ((a (a.symm u)).val,(b (b.symm v)).val) = x
      rw [a.apply_symm_apply,b.apply_symm_apply]
    · intro hx
      obtain ⟨p,_,rfl⟩ := mem_map.mp hx
      exact mem_filter.mpr ⟨mem_univ _,Prod.ext (a p.1).property (b p.2).property⟩
  unfold Entropy59Exceptions.fiber
  rw [←sum_filter,same,sum_map]
  rfl

theorem frame_sum {c : V → Fin k} {side : V → Fin 3} {labels : Fin 3 → Fin k}
    (F : Frame c side m labels) (j : Fin 3) (W : V × V → ℝ) :
    Entropy59Exceptions.fiber (key c) W (parentPair labels j) =
      ∑ x, W (pointPair F j x).val := by
  by_cases hj : j = 2
  · simp only [parentPair,pointPair,ordered,ite_eq_left hj,vertex]
    rw [rectangle_sum c (F.e (j+1)) (F.e j)]
    exact ((Equiv.prodComm (Fin m) (Fin m)).sum_comp
      (fun x : Fin m × Fin m => W ((F.e (j+1) x.1).val,(F.e j x.2).val))).symm
  · simpa only [parentPair,pointPair,ordered,ite_eq_right hj,vertex] using
      rectangle_sum c (F.e j) (F.e (j+1)) W

/-- Every surviving physical triangle provides the three local density
hypotheses of physical_gain on its full parent rectangles. -/
theorem density_of_survives [NeZero m] [DecidableEq V] {T : Type*} [Fintype T]
    (tri : T → Fin 3 ↪ V) (w : T → ℝ) (c : V → Fin k) (side : V → Fin 3)
    (X : Finset V) (δ : ℝ) (t : T)
    (ht : survives tri w c X δ t)
    (labels : Fin 3 → Fin k) (hl : ∀ j, c (tri t j) = labels j)
    (F : Frame c side m labels) (U : WeakCutPartition.Sites (Fin m) → ℝ)
    (hu : ∀ j x, U (j,x) = edgeLoad tri w (pointPair F j x).val) (j : Fin 3) :
    δ ≤ density U j := by
  classical
  let q := ordered j (tri t j) (tri t (j+1))
  have diff : j ≠ j+1 := (by decide : ∀ j : Fin 3, j ≠ j+1) j
  have use : Uses tri t q := by
    by_cases hj : j=2
    · exact ⟨j+1,j,diff.symm,by simp [q,ordered,hj],by simp [q,ordered,hj]⟩
    · exact ⟨j,j+1,diff,by simp [q,ordered,hj],by simp [q,ordered,hj]⟩
  have tag : key c q = parentPair labels j := by
    by_cases hj : j=2 <;> simp [q,key,parentPair,ordered,hj,hl]
  have hs : ¬ sparse tri w c δ q := fun h => ht q use (Or.inr (Or.inr h))
  unfold sparse at hs
  rw [tag,frame_sum F,frame_sum F] at hs
  have h := le_of_not_gt hs
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  have hn : (0 : ℝ) < Fintype.card (Fin m × Fin m) := Nat.cast_pos.mpr Fintype.card_pos
  have av (x : Fin m × Fin m) : area x = 1/(Fintype.card (Fin m × Fin m) : ℝ) := by
    simp [area,Fintype.card_prod,one_div]
  unfold density
  simp_rw [av,hu]
  rw [←mul_sum,one_div,←div_eq_inv_mul]
  exact (le_div_iff₀ hn).mpr h

#print axioms density_of_survives

end TuzaSplit.Entropy59FrameDensity
