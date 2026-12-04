module

public import CyclicPriceAuxiliary
public import CyclicPriceDiscretization
public import ResidualGraph
public import Entropy93Prices

@[expose] public section


namespace TuzaSplit.Entropy93

open Finset SimpleGraph
open scoped Sym2
open CyclicPriceProjection ResidualGraph SplitResidual

variable {V : Type*} [Fintype V] [DecidableEq V] {L : ℕ} [NeZero L]

/-- All lifts of an unordered vertex triple into the three labeled parts. -/
private noncomputable def lifts (T : Finset V) : Finset (Finset (Fin 3 × V × ZMod L)) :=
  univ.image fun x : (Fin 3 ≃ T) × (Fin 3 → ZMod L) =>
    univ.image fun i => (i, (x.1 i).1, x.2 i)

omit [Fintype V] in
private theorem card_lifts {T : Finset V} (ht : T.card = 3) :
    (lifts (L := L) T).card ≤ 6*L^3 := by
  classical
  have he : Fin 3 ≃ T := Fintype.equivOfCardEq (by simp [ht])
  calc
    _ ≤ (univ : Finset ((Fin 3 ≃ T) × (Fin 3 → ZMod L))).card := card_image_le
    _ = _ := by simp [Fintype.card_equiv he, show (Nat.factorial 3) = 6 by decide]

/-- Each auxiliary clique has one vertex in each labeled part. Its projections
are distinct physical vertices, and their three integer prices sum to at most q. -/
private theorem inside_low_lifts
    (E : Finset (Sym2 V)) (hE : E ⊆ cliqueEdges) (price : Sym2 V → ℕ) (q : ℕ)
    (hL : 2*q < L) (low : Finset (Finset V))
    (hlow : ∀ a b c : V, (graph E).Adj a b → (graph E).Adj b c → (graph E).Adj a c →
      price s(a,b) + price s(b,c) + price s(a,c) ≤ q → {a,b,c} ∈ low) :
    (auxiliary (L := L) E price q).cliqueFinset 3 ⊆ low.biUnion (lifts (L := L)) := by
  classical
  intro U hU
  have hcl := mem_cliqueFinset_iff.mp hU
  let part (x : U) : Fin 3 := x.1.1
  have hinj : Function.Injective part := by
    intro x y h
    by_contra hne
    have ha := hcl.isClique x.2 y.2 (fun hh => hne (Subtype.ext hh))
    rcases ha with ha | ha
    · exact (ne_of_lt ha.1) h
    · exact (ne_of_lt ha.1) h.symm
  let e : U ≃ Fin 3 := Equiv.ofBijective part
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj,by simp [hcl.card_eq]⟩)
  let v (i : Fin 3) : V := (e.symm i).1.2.1
  let z (i : Fin 3) : ZMod L := (e.symm i).1.2.2
  have hpt (i : Fin 3) : (e.symm i).val = (i,v i,z i) := by
    apply Prod.ext
    · exact e.apply_symm_apply i
    · rfl
  have ha {i j : Fin 3} (hne : i ≠ j) :
      (auxiliary E price q).Adj (i,v i,z i) (j,v j,z j) := by
    rw [← hpt i, ← hpt j]
    apply hcl.isClique (e.symm i).property (e.symm j).property
    exact fun h => hne (e.symm.injective (Subtype.ext h))
  have hed {i j : Fin 3} (hne : i ≠ j) : s(v i,v j) ∈ E :=
    auxiliary_projection E price q (i,v i,z i) (j,v j,z j) (ha hne)
  have had {i j : Fin 3} (hne : i ≠ j) : (graph E).Adj (v i) (v j) :=
    ⟨hed hne,Sym2.mk_isDiag_iff.not.mp ((mem_filter.mp (hE (hed hne))).2)⟩
  have hinjv : Function.Injective v := by
    intro i j hh
    by_contra hij
    exact (had hij).ne hh
  let T := univ.image v
  have hT : T = {v 0,v 1,v 2} := by
    ext x
    simp [T,Fin.exists_fin_succ]
    exact or_congr eq_comm (or_congr eq_comm eq_comm)
  have hprice := auxiliary_triangle_price E price hL (v 0) (v 1) (v 2) (z 0) (z 1) (z 2)
    (ha (by decide)) (ha (by decide)) (ha (by decide))
  have hm : T ∈ low := hT ▸ hlow _ _ _ (had (by decide)) (had (by decide)) (had (by decide)) hprice
  let f (i : Fin 3) : T := ⟨v i,mem_image_of_mem _ (mem_univ _)⟩
  let p : Fin 3 ≃ T := Equiv.ofBijective f ⟨fun _ _ h => hinjv (congrArg Subtype.val h), by
    intro ⟨x,hx⟩
    obtain ⟨i,_,hi⟩ := mem_image.mp hx
    exact ⟨i,Subtype.ext hi⟩⟩
  apply mem_biUnion.mpr
  refine ⟨T,hm,mem_image.mpr ⟨(p,z),mem_univ _,?_⟩⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact hpt i ▸ (e.symm i).property
  · intro hx
    refine mem_image.mpr ⟨e ⟨x,hx⟩, mem_univ _,?_⟩
    change (e ⟨x,hx⟩,v (e ⟨x,hx⟩),z (e ⟨x,hx⟩)) = x
    rw [← hpt, e.symm_apply_apply]

theorem auxiliary_low_count (E : Finset (Sym2 V)) (hE : E ⊆ cliqueEdges)
    (price : Sym2 V → ℕ) (q : ℕ) (hL : 2*q < L) (low : Finset (Finset V))
    (hcard : ∀ t ∈ low, t.card = 3)
    (hlow : ∀ a b c : V, (graph E).Adj a b → (graph E).Adj b c → (graph E).Adj a c →
      price s(a,b) + price s(b,c) + price s(a,c) ≤ q → {a,b,c} ∈ low) :
    ((auxiliary (L := L) E price q).cliqueFinset 3).card ≤ low.card*(6*L^3) := by
  calc
    _ ≤ (low.biUnion (lifts (L := L))).card :=
      card_le_card (inside_low_lifts E hE price q hL low hlow)
    _ ≤ ∑ t ∈ low, (lifts (L := L) t).card := card_biUnion_le
    _ ≤ ∑ _ ∈ low, 6*L^3 := sum_le_sum (fun t ht => card_lifts (hcard t ht))
    _ = _ := by simp

/-- The auxiliary built from ceiling-discretized prices has at most
M L³ n²/b unordered triangles, using the same physical deficit cost. -/
theorem auxiliary_capped_count (E : Finset (Sym2 V)) (hE : E ⊆ cliqueEdges)
    (M : ℕ) (hM : 0 < M) (hL : 2*(M-1) < L) (z : Sym2 V → ℝ)
    (hz : ∀ e ∈ E, 0 ≤ z e) (b : ℝ) (hb : 0 < b)
    (hcost : b*(∑ t ∈ (graph E).cliqueFinset 3,
      max (1-∑ e ∈ triangleEdges t, z e) 0) ≤ (Fintype.card V : ℝ)^2/6) :
    (((auxiliary (L := L) E (fun e => ⌈(M : ℝ)*z e⌉₊) (M-1)).cliqueFinset 3).card : ℝ) ≤
      (M : ℝ)*L^3*(Fintype.card V : ℝ)^2/b := by
  classical
  let all := (graph E).cliqueFinset 3
  let d (t : Finset V) : ℝ := max (1-∑ e ∈ triangleEdges t, z e) 0
  let low := all.filter fun t => 1/(M : ℝ) ≤ d t
  let pr (e : Sym2 V) := ⌈(M : ℝ)*z e⌉₊
  have hT (t : Finset V) (ht : t ∈ low) : t.card = 3 :=
    (mem_cliqueFinset_iff.mp (mem_filter.mp ht).1).card_eq
  have hlow (a b' c : V) (hab : (graph E).Adj a b') (hbc : (graph E).Adj b' c)
      (hac : (graph E).Adj a c) (hip : pr s(a,b') + pr s(b',c) + pr s(a,c) ≤ M-1) :
      {a,b',c} ∈ low := by
    refine mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr ⟨hab,hac,hbc⟩),?_⟩
    have hprices := (ceil_price_threshold M hM 3 (z s(a,b')) (z s(b',c)) (z s(a,c))
      (hz _ hab.1) (hz _ hbc.1) (hz _ hac.1) (by
        have hr : (1 : ℝ) ≤ M := by exact_mod_cast hM
        linarith)).2 hip
    apply le_trans _ (le_max_left _ _)
    rw [triangleEdges_triple hab.ne hac.ne hbc.ne]
    have h₁ : s(a,b') ≠ s(a,c) := by simpa [Sym2.eq_iff, hab.ne, hac.ne] using hbc.ne
    have h₂ : s(a,b') ≠ s(b',c) := by simp [hab.ne, hac.ne]
    have h₃ : s(a,c) ≠ s(b',c) := by simp [hab.ne, hac.ne]
    simpa [SplitResidual.pure,h₁,h₂,h₃,add_comm,add_left_comm,add_assoc] using hprices
  have hn := auxiliary_low_count E hE pr (M-1) hL low hT hlow
  have hR : (((auxiliary (L := L) E pr (M-1)).cliqueFinset 3).card : ℝ) ≤
      (low.card : ℝ)*(6*(L : ℝ)^3) := by exact_mod_cast hn
  have hc := capped_dual_bad_count all low (filter_subset _ _) d b M
    ((Fintype.card V : ℝ)^2/6) hb (by exact_mod_cast hM)
    (fun _ _ => le_max_right _ _) (fun _ ht => (mem_filter.mp ht).2) hcost
  calc
    _ ≤ (low.card : ℝ)*(6*(L : ℝ)^3) := hR
    _ ≤ ((M : ℝ)*((Fintype.card V : ℝ)^2/6)/b)*(6*(L : ℝ)^3) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

#print axioms auxiliary_capped_count

#print axioms auxiliary_low_count

end TuzaSplit.Entropy93
