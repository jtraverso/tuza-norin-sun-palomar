module

public import DenseBipartiteLeave
public import ResidualGraph
public import Mathlib.Combinatorics.SimpleGraph.FiveWheelLike
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

@[expose] public section


namespace TuzaSplit.TriangleFreeBipartite

open Finset SimpleGraph
open TuzaSplit.SplitResidual TuzaSplit.ResidualGraph TuzaSplit.DenseBipartiteLeave
open scoped Sym2

universe u

variable {V : Type u} [DecidableEq V] [Fintype V]

omit [DecidableEq V] in
theorem mantel (G : SimpleGraph V) [DecidableRel G.Adj] (hf : G.CliqueFree 3) :
    4 * G.edgeFinset.card ≤ (Fintype.card V)^2 := by
  have h := card_edgeFinset_le_extremalNumber hf.free_top_fin
  rw [extremalNumber_top, Fintype.card_fin] at h
  change G.edgeFinset.card ≤ turanNumber (Fintype.card V) (3-1) at h
  norm_num at h
  rw [turanNumber_two] at h
  omega

omit [DecidableEq V] [Fintype V] in
theorem cut_of_bipartite (G : SimpleGraph V) (h : G.IsBipartite) :
    ∃ cut : V → Bool, ∀ ⦃x y⦄, G.Adj x y → cut x ≠ cut y := by
  classical
  obtain ⟨L,R,hLR⟩ := h.exists_isBipartiteWith
  refine ⟨fun v => decide (v ∈ L),?_⟩
  intro x y hxy h'
  have he : x ∈ L ↔ y ∈ L := decide_eq_decide.mp h'
  rcases hLR.2 hxy with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · exact Set.disjoint_left.mp hLR.1 (he.mp hx) hy
  · exact Set.disjoint_left.mp hLR.1 (he.mpr hy) hx

theorem internal_empty (G : SimpleGraph V) [DecidableRel G.Adj]
    (cut : V → Bool) (h : ∀ ⦃x y⦄, G.Adj x y → cut x ≠ cut y) :
    internal G.edgeFinset cut = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro e
  induction e using Sym2.inductionOn with
  | _ x y =>
    intro he
    obtain ⟨hab,hsame⟩ := mem_internal_pair.mp he
    exact h (mem_edgeFinset.mp hab) hsame

theorem card_induce_delete (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    (G.induce ({x}ᶜ : Set V)).edgeFinset.card + G.degree x = G.edgeFinset.card := by
  rw [card_edgeFinset_induce_compl_singleton,card_edgeFinset_deleteIncidenceSet]
  have h := card_le_card (G.incidenceFinset_subset x)
  rw [card_incidenceFinset_eq_degree] at h
  omega

/-- With a bipartition after deleting (x), either the cut extends or
the neighbours of (x) on opposite sides force a missing rectangle. -/
theorem extension_or_deficit (G : SimpleGraph V) [DecidableRel G.Adj]
    (hf : G.CliqueFree 3) (x : V) (hb : (G.induce ({x}ᶜ : Set V)).IsBipartite) :
    G.IsBipartite ∨
      4*(G.edgeFinset.card : ℤ) + 2*(Fintype.card V : ℤ) - 5 ≤ (Fintype.card V : ℤ)^2 := by
  classical
  let U := ↥({x}ᶜ : Set V)
  let H := G.induce ({x}ᶜ : Set V)
  obtain ⟨cut,hcut⟩ := cut_of_bipartite H hb
  let N : Finset U := univ.filter fun v => G.Adj x v.val
  let A := N.filter fun v => cut v = false
  let B := N.filter fun v => cut v = true
  have hcardN : N.card = G.degree x := by
    have hmap : N.map (Function.Embedding.subtype _) = G.neighborFinset x := by
      ext v
      simp only [N,mem_map,mem_filter,mem_univ,true_and,Function.Embedding.subtype_apply,
        mem_neighborFinset]
      constructor
      · rintro ⟨w,hw,rfl⟩
        exact hw
      · intro hv
        exact ⟨⟨v,fun h => hv.ne h.symm⟩,hv,rfl⟩
    rw [←card_neighborFinset_eq_degree,←hmap,card_map]
  have hab : A.card+B.card = G.degree x := by
    rw [←hcardN]
    have hB : B = N.filter (fun v => ¬cut v = false) := by
      ext v
      cases h : cut v <;> simp [B,h]
    rw [hB]
    exact card_filter_add_card_filter_not (s := N) _
  by_cases hboth : A.Nonempty ∧ B.Nonempty
  · right
    have hn : Fintype.card U + 1 = Fintype.card V := by
      have h := Fintype.card_compl_set ({x} : Set V)
      simp only [Fintype.card_unique] at h
      change Fintype.card U = Fintype.card V - 1 at h
      have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
      omega
    have hh := card_holes H.edgeFinset cut false (internal_empty H cut hcut)
    have hs := card_side_sum cut false
    have hd := card_induce_delete G x
    have hmissing : A ×ˢ B ⊆ holes H.edgeFinset cut false := by
      rintro ⟨a,b⟩ hp
      obtain ⟨ha,hb'⟩ := mem_product.mp hp
      obtain ⟨haN,ha'⟩ := mem_filter.mp ha
      obtain ⟨hbN,hb'⟩ := mem_filter.mp hb'
      have hxa := (mem_filter.mp haN).2
      have hxb := (mem_filter.mp hbN).2
      refine mem_filter.mpr ⟨mem_rectangle.mpr ⟨ha',hb'⟩,?_⟩
      intro h
      have hab' : G.Adj a.val b.val := mem_edgeFinset.mp h
      exact hf _ (is3Clique_triple_iff.mpr ⟨hxa,hxb,hab'⟩)
    have hprod := card_le_card hmissing
    rw [card_product] at hprod
    have ha : (1:ℤ) ≤ A.card := by exact_mod_cast card_pos.mpr hboth.1
    have hb' : (1:ℤ) ≤ B.card := by exact_mod_cast card_pos.mpr hboth.2
    have hgap := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb')
    have hprod' : (A.card : ℤ)*B.card ≤ (holes H.edgeFinset cut false).card := by
      exact_mod_cast hprod
    have hz : (A.card : ℤ)+(B.card : ℤ) = G.degree x := by exact_mod_cast hab
    have hh' : ((holes H.edgeFinset cut false).card : ℤ) + H.edgeFinset.card =
        ((side cut false).card : ℤ) * (side cut true).card := by exact_mod_cast hh
    have hs' : ((side cut false).card : ℤ) + (side cut true).card = (Fintype.card U : ℤ) := by
      exact_mod_cast hs
    have hd' : (H.edgeFinset.card : ℤ) + G.degree x = G.edgeFinset.card := by exact_mod_cast hd
    have hn' : (Fintype.card U : ℤ) + 1 = Fintype.card V := by exact_mod_cast hn
    have hp : 4*((side cut false).card : ℤ)*(side cut true).card ≤ (Fintype.card U : ℤ)^2 := by
      rw [←hs']
      nlinarith [sq_nonneg (((side cut false).card : ℤ)-(side cut true).card)]
    rw [←hn']
    nlinarith
  · left
    let color (v : V) : Fin 2 :=
      if hv : v = x then (if A.Nonempty then 1 else 0)
      else if cut ⟨v, (show v ∈ ({x}ᶜ : Set V) from hv)⟩ then 1 else 0
    have hspoke {v : V} (h : G.Adj x v) : color x ≠ color v := by
      have hv : v ≠ x := h.ne.symm
      have hN : (⟨v,hv⟩ : U) ∈ N := mem_filter.mpr ⟨mem_univ _,h⟩
      by_cases hAc : A.Nonempty
      · have hBc : ¬B.Nonempty := fun h => hboth ⟨hAc,h⟩
        have hv' : cut (⟨v,hv⟩ : U) = false := by
          cases hcv : cut (⟨v,hv⟩ : U)
          · rfl
          · exact (hBc ⟨_, mem_filter.mpr ⟨hN,hcv⟩⟩).elim
        simp [color,hv,hAc,hv']
      · have hv' : cut (⟨v,hv⟩ : U) = true := by
          cases hcv : cut (⟨v,hv⟩ : U)
          · exact (hAc ⟨_,mem_filter.mpr ⟨hN,hcv⟩⟩).elim
          · rfl
        simp [color,hv,hAc,hv']
    refine ⟨color,?_⟩
    intro a b h
    by_cases ha : a = x
    · subst a
      exact hspoke h
    by_cases hb' : b = x
    · subst b
      exact (hspoke h.symm).symm
    have hse := hcut (show H.Adj (⟨a,ha⟩ : U) ⟨b,hb'⟩ from h)
    cases hca : cut (⟨a,ha⟩ : U) <;> cases hcb : cut (⟨b,hb'⟩ : U) <;>
      simp [color,ha,hb',hca,hcb] at hse ⊢

/-- Mantel, vertex deletion and the formalized Andrásfai–Erdős–Sós
theorem suffice for the linear band, without constructing odd cycles. -/
theorem bipartite_of_small_deficit (G : SimpleGraph V) [DecidableRel G.Adj]
    (hf : G.CliqueFree 3)
    (hd : (Fintype.card V : ℤ)^2 - 4*(G.edgeFinset.card : ℤ) ≤ 2*(Fintype.card V : ℤ)-40) :
    G.IsBipartite := by
  classical
  have H (n : ℕ) : ∀ (W : Type u) [DecidableEq W] [Fintype W]
      (J : SimpleGraph W) [DecidableRel J.Adj], Fintype.card W = n →
      J.CliqueFree 3 →
      (n : ℤ)^2-4*(J.edgeFinset.card : ℤ) ≤ 2*(n : ℤ)-40 → J.IsBipartite := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro W _ _ J _ hW hj hbudget
      have hm := mantel J hj
      rw [hW] at hm
      have hm' : 4*(J.edgeFinset.card : ℤ) ≤ (n : ℤ)^2 := by exact_mod_cast hm
      have h20 : 20 ≤ n := by omega
      have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
      by_cases hmin : 2*n/5 < J.minDegree
      · apply colorable_of_cliqueFree_lt_minDegree (r := 2) hj
        change 2*Fintype.card W/5 < J.minDegree
        simpa [hW] using hmin
      · obtain ⟨x,hx⟩ := J.exists_minimal_degree_vertex
        have hdx : 5*J.degree x ≤ 2*n := by omega
        let U := ↥({x}ᶜ : Set W)
        let K := J.induce ({x}ᶜ : Set W)
        have hUk : Fintype.card U + 1 = n := by
          have h := Fintype.card_compl_set ({x} : Set W)
          simp only [Fintype.card_unique,hW] at h
          change Fintype.card U = n-1 at h
          omega
        have hk : K.CliqueFree 3 :=
          (cliqueFree_induce_iff J ({x}ᶜ : Set W) 3).mpr (fun _ _ ht => hj _ ht)
        have hcount := card_induce_delete J x
        have hcount' : (K.edgeFinset.card : ℤ)+J.degree x = J.edgeFinset.card := by
          exact_mod_cast hcount
        have hUk' : (Fintype.card U : ℤ)+1 = n := by exact_mod_cast hUk
        have hdx' : 5*(J.degree x : ℤ) ≤ 2*(n : ℤ) := by exact_mod_cast hdx
        have hchild : (Fintype.card U : ℤ)^2-4*(K.edgeFinset.card : ℤ) ≤
            2*(Fintype.card U : ℤ)-40 := by
          have heq : (Fintype.card U : ℤ)^2 = ((n : ℤ)-1)^2 := by
            congr 1
            omega
          rw [heq]
          nlinarith
        have hb := ih (Fintype.card U) (by omega) U K rfl hk hchild
        rcases extension_or_deficit J hj x hb with h | h
        · exact h
        · rw [hW] at h
          omega
  exact H (Fintype.card V) V G rfl hf hd

/-- The residual band linear in the number of vertices is closed outright. -/
theorem linear_residual_band {E : Finset (Sym2 V)} (hE : E ⊆ cliqueEdges)
    {Q : Finset (Finset (Sym2 V))} (hq : PurePacking E Q)
    (hm : ∀ Z, PurePacking E Z → Z.card ≤ Q.card)
    (hn : 96 ≤ Fintype.card V)
    (hsmall : 16*Q.card ≤ Fintype.card V)
    (hd : (cliqueEdges : Finset (Sym2 V)).card + 2*Q.card + 1 ≤ 2*E.card) :
    ∃ cut, (internal E cut).card ≤ Q.card := by
  classical
  let n := Fintype.card V
  let F := PackingLeave.leave E Q
  have hval : F.card + 3*Q.card = E.card := PackingLeave.card_leave hq
  have hsub : F ⊆ cliqueEdges := sdiff_subset.trans hE
  have he := edgeFinset_eq hsub
  have hg : (graph F).CliqueFree 3 := by
    intro t ht
    exact PackingLeave.no_triangle_in_leave hq hm
      (triangle_of_clique F (mem_cliqueFinset_iff.mpr ht))
  have hcl : 2*(cliqueEdges : Finset (Sym2 V)).card+n = n^2 := by
    rw [card_cliqueEdges]
    change 2*n.choose 2 + n = n^2
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self n))]
    have hn' : 1 ≤ n := le_trans (by decide : 1 ≤ 96) hn
    have hmul := congrArg (n * ·) (Nat.sub_add_cancel hn')
    simp only [Nat.mul_add,Nat.mul_one,pow_two] at *
    omega
  have hdense : 2*n^2 ≤ 8*F.card+3*n := by omega
  have hdense' : 2*(n : ℤ)^2 ≤ 8*(F.card : ℤ)+3*(n : ℤ) := by exact_mod_cast hdense
  have hn' : (96 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have hb := bipartite_of_small_deficit (graph F) hg (by
    rw [he]
    change (n : ℤ)^2-4*(F.card : ℤ) ≤ 2*(n : ℤ)-40
    linarith)
  obtain ⟨cut,hcut⟩ := cut_of_bipartite (graph F) hb
  have hfree := internal_empty (graph F) cut hcut
  rw [he] at hfree
  exact ⟨cut,bipartite_leave_paid hq hm hn hdense cut hfree⟩

#print axioms bipartite_of_small_deficit
#print axioms linear_residual_band

end TuzaSplit.TriangleFreeBipartite
