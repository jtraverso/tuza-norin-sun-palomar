module

public import Entropy59AdjustedTags
public import Entropy59ReferenceLift
public import EntropyResidualRows

@[expose] public section


namespace TuzaSplit.Entropy59LayerFamily

open Finset SimpleGraph ResidualGraph SplitResidual Entropy93
open scoped Sym2

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private theorem pure_order {E T : Finset (Sym2 V)} (h : IsPureTriangle E T) :
    ∃ a : Fin 3 ↪ V, pure (a 0) (a 1) (a 2) = T := by
  obtain ⟨_,x,y,z,hxy,hxz,hyz,rfl⟩ := h
  let a : Fin 3 → V := ![x,y,z]
  have inj : Function.Injective a := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [a,Ne.symm hxy,Ne.symm hxz,Ne.symm hyz]
  exact ⟨⟨a,inj⟩,rfl⟩

omit [Fintype V] in
private theorem pure_sum (a : Fin 3 ↪ V) {B : Type*} [AddCommMonoid B] (f : Sym2 V → B) :
    (∑ e ∈ pure (a 0) (a 1) (a 2), f e) =
      f s(a 0,a 1) + f s(a 1,a 2) + f s(a 0,a 2) := by
  have d01 := a.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have d02 := a.injective.ne (by decide : (0 : Fin 3) ≠ 2)
  have d12 := a.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  simp [SplitResidual.pure,d01,d02,d12,Ne.symm d12,add_comm,add_left_comm]

/-- Reindex a real residual layer by physical edge triangles, retaining
its entire mass, its unit capacities and all six adjusted cyclic orders. -/
theorem layer_family (E : Finset (Sym2 V)) (hn : 3 ≤ Fintype.card V)
    (z : Sym2 V → ℝ) (hz : ∀ e, 0 ≤ z e) (s : ℝ) (hs : 0 < s)
    (v : Finset V → ℝ) (hv : ∀ t, 0 ≤ v t)
    (hpos : ∀ t, 0 < v t → s + (∑ e ∈ triangleEdges t, z e) ≤ 1)
    (hl : ∀ e ∈ E, (∑ t ∈ (graph E).cliqueFinset 3, if e ∈ triangleEdges t then v t else 0) ≤ 1) :
    let M := ⌈3/s⌉₊
    let pr := fun e => ⌈(M:ℝ)*z e⌉₊
    ∃ (F : Finset (Finset (Sym2 V))) (a : Finset (Sym2 V) → Fin 3 ↪ V)
      (w : Finset (Sym2 V) → ℝ),
      (∑ T ∈ F, w T) = ∑ t ∈ (graph E).cliqueFinset 3, v t ∧
      (∀ T ∈ F, 0 ≤ w T) ∧ (∀ T ∈ F, T ⊆ E) ∧
      (∀ T ∈ F, ∀ i j : Fin 3, i ≠ j → s(a T i,a T j) ∈ T) ∧
      (∀ e : Sym2 V, (∑ T ∈ F with e ∈ T, w T) ≤ 1) ∧
      ∀ T ∈ F, ∀ σ : Equiv.Perm (Fin 3),
        adjusted T pr (M-1) s(a T (σ 0),a T (σ 1)) +
        adjusted T pr (M-1) s(a T (σ 1),a T (σ 2)) +
        adjusted T pr (M-1) s(a T (σ 0),a T (σ 2)) = M-1 := by
  classical
  intro M pr
  let H := (graph E).cliqueFinset 3
  let P := H.filter fun t => 0 < v t
  let F := P.image triangleEdges
  let w := fun T : Finset (Sym2 V) => v (T.biUnion Sym2.toFinset)
  have ww (t) (ht : t ∈ P) : w (triangleEdges t) = v t :=
    congrArg v (clique_vertices E (mem_filter.mp ht).1)
  have inj : Set.InjOn triangleEdges (P : Set (Finset V)) := by
    intro x hx y hy e
    rw [←clique_vertices E (mem_filter.mp hx).1,←clique_vertices E (mem_filter.mp hy).1,e]
  have pure' (T) (hT : T ∈ F) : IsPureTriangle E T := by
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hT
    exact triangle_of_clique E (mem_filter.mp ht).1
  let base : Fin 3 ↪ V := Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using hn))
  let a (T : Finset (Sym2 V)) := if h : T ∈ F then (pure_order (pure' T h)).choose else base
  have stated (T) (hT : T ∈ F) : pure (a T 0) (a T 1) (a T 2) = T := by
    simpa [a,hT] using (pure_order (pure' T hT)).choose_spec
  refine ⟨F,a,w,?_,fun T _ => hv _,fun T hT => (pure' T hT).1,?_,?_,?_⟩
  · rw [show F = P.image triangleEdges from rfl,sum_image inj,sum_congr rfl ww]
    rw [show P = H.filter (fun t => 0 < v t) from rfl,sum_filter]
    apply sum_congr rfl
    intro t _
    by_cases h : 0 < v t
    · simp [h]
    · simp [le_antisymm (le_of_not_gt h) (hv t)]
  · intro T hT i j ne
    have contains (b : Fin 3 ↪ V) (i j : Fin 3) (hne : i ≠ j) :
        s(b i,b j) ∈ SplitResidual.pure (b 0) (b 1) (b 2) := by
      clear * - b i j hne
      fin_cases i <;> fin_cases j <;> simp_all [SplitResidual.pure]
    simpa only [stated T hT] using contains (a T) i j ne
  · intro e
    by_cases he : e ∈ E
    · rw [sum_filter,show F = P.image triangleEdges from rfl,sum_image inj]
      calc
        _ = ∑ t ∈ P, if e ∈ triangleEdges t then v t else 0 := by
          apply sum_congr rfl
          intro t ht
          rw [ww t ht]
        _ ≤ ∑ t ∈ H, if e ∈ triangleEdges t then v t else 0 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun t _ _ => ite_nonneg (hv _) le_rfl)
        _ ≤ 1 := hl e he
    · have emp : F.filter (fun T => e ∈ T) = ∅ := eq_empty_iff_forall_notMem.mpr
        (fun T ht => he ((pure' T (mem_filter.mp ht).1).1 (mem_filter.mp ht).2))
      simp [emp]
  · intro T hT σ
    obtain ⟨t,ht,e⟩ := mem_image.mp hT
    have hpr := hpos t (mem_filter.mp ht).2
    rw [e,←stated T hT,pure_sum] at hpr
    have hM : 0 < M := Nat.ceil_pos.mpr (div_pos (by norm_num) hs)
    have hsM : 3 ≤ (M:ℝ)*s := (div_le_iff₀ hs).mp (Nat.le_ceil _)
    have hc := (ceil_price_threshold M hM s _ _ _ (hz _) (hz _) (hz _) hsM).1
      (show z s(a T 0,a T 1)+z s(a T 1,a T 2)+z s(a T 0,a T 2) ≤ 1-s by linarith only [hpr])
    have H := adjusted_for_order (a T) pr (M-1) σ
      (by rw [pure_sum]; exact hc)
    simpa only [stated T hT] using H

#print axioms layer_family

theorem layer_mass_bound (E : Finset (Sym2 V)) (hE : E ⊆ cliqueEdges)
    (v : Finset V → ℝ)
    (hl : ∀ e ∈ E, (∑ t ∈ (graph E).cliqueFinset 3, if e ∈ triangleEdges t then v t else 0) ≤ 1) :
    (∑ t ∈ (graph E).cliqueFinset 3, v t) ≤ (Fintype.card V : ℝ)^2/6 := by
  classical
  let H := (graph E).cliqueFinset 3
  have total : (∑ e ∈ E, ∑ t ∈ H, if e ∈ triangleEdges t then v t else 0) =
      3*∑ t ∈ H, v t := by
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro t ht
    have eq : E.filter (fun e => e ∈ triangleEdges t) = triangleEdges t := by
      ext e
      exact ⟨fun h => (mem_filter.mp h).2,fun he => mem_filter.mpr ⟨(triangle_of_clique E ht).1 he,he⟩⟩
    rw [←sum_filter,eq,sum_const,nsmul_eq_mul,PackingLeave.triangle_card (triangle_of_clique E ht)]
    norm_num
  have bd := sum_le_sum (s := E) hl
  change (∑ e ∈ E, ∑ t ∈ H, if e ∈ triangleEdges t then v t else 0) ≤ _ at bd
  rw [total,sum_const,nsmul_eq_mul,mul_one] at bd
  have hr := EntropyResidualRows.resources E hE
  simp only [Fintype.card_coe] at hr
  change (∑ t ∈ H, v t) ≤ _
  linarith only [hr,bd]

#print axioms layer_mass_bound

end TuzaSplit.Entropy59LayerFamily
