module

public import TriangleFreeBipartite

@[expose] public section


namespace TuzaSplit.DenseCore

open Finset SimpleGraph TuzaSplit.TriangleFreeBipartite
open TuzaSplit.DenseBipartiteLeave

universe u

noncomputable def deficit {V : Type u} [Fintype V] (G : SimpleGraph V) : ℤ := by
  classical
  exact (Fintype.card V : ℤ)^2 - 4*(G.edgeFinset.card : ℤ)

theorem deficit_nonneg {V : Type u} [Fintype V] (G : SimpleGraph V)
    (hf : G.CliqueFree 3) : 0 ≤ deficit G := by
  classical
  have h := mantel G hf
  have h' : 4*(G.edgeFinset.card : ℤ) ≤ (Fintype.card V : ℤ)^2 := by exact_mod_cast h
  unfold deficit
  linarith

noncomputable def CoreCondition (N : ℕ) (D : ℤ)
    {V U : Type u} [Fintype U] (G : SimpleGraph V) (f : U ↪ V) : Prop := by
  classical
  exact Fintype.card U ≤ N ∧
    2*Fintype.card U/5 < (G.comap f).minDegree ∧
    10*deficit (G.comap f) + (N : ℤ)*((N : ℤ)-Fintype.card U) ≤ 10*D

/-- A dense triangle-free graph has an induced core above the
Andrásfai–Erdős–Sós degree threshold. The inequality records the loss
at every vertex deletion against the original order. -/
theorem core_exists {V : Type u} [Fintype V] (G : SimpleGraph V)
    (hf : G.CliqueFree 3) (hn : 100 ≤ Fintype.card V)
    (hd : 1000*deficit G ≤ (Fintype.card V : ℤ)^2) :
    ∃ (U : Type u) (inst : Fintype U) (f : U ↪ V),
      @CoreCondition (Fintype.card V) (deficit G) V U inst G f := by
  classical
  let N := Fintype.card V
  let D := deficit G
  have H (m : ℕ) : ∀ (W : Type u) [Fintype W] (J : SimpleGraph W),
      Fintype.card W = m → m ≤ N → J.CliqueFree 3 →
      10*deficit J + (N : ℤ)*((N : ℤ)-m) ≤ 10*D →
      ∃ (U : Type u) (inst : Fintype U) (f : U ↪ W), @CoreCondition N D W U inst J f := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro W _ J hW hm hj hbudget
      have h0 := deficit_nonneg J hj
      have hhalf : (N : ℤ) ≤ 2*(m : ℤ) := by
        by_contra! h
        have hnI : (100 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hn
        have h1 := mul_nonneg (show 0 ≤ (N : ℤ) by omega) (show 0 ≤ (N : ℤ)-2*m by omega)
        have h2 := sq_nonneg (N : ℤ)
        have h3 : 0 < (N : ℤ)^2 := by positivity
        change 1000*D ≤ (N : ℤ)^2 at hd
        linarith
      have hnI : (100 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hn
      have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
      by_cases hmd : 2*m/5 < J.minDegree
      · refine ⟨W, inferInstance, Function.Embedding.refl W, ?_⟩
        simpa only [CoreCondition, Function.Embedding.coe_refl, comap_id, hW] using
          And.intro hm (And.intro hmd hbudget)
      · obtain ⟨x,hx⟩ := J.exists_minimal_degree_vertex
        have hx' : 5*J.degree x ≤ 2*m := by omega
        let W' := ↥({x}ᶜ : Set W)
        let J' := J.induce ({x}ᶜ : Set W)
        let j : W' ↪ W := Function.Embedding.subtype _
        have hcard : Fintype.card W'+1 = m := by
          have h := Fintype.card_compl_set ({x} : Set W)
          simp only [Fintype.card_unique,hW] at h
          change Fintype.card W' = m-1 at h
          omega
        have hj' : J'.CliqueFree 3 :=
          (cliqueFree_induce_iff J ({x}ᶜ : Set W) 3).mpr (fun _ _ ht => hj _ ht)
        have hcount : (J'.edgeFinset.card : ℤ)+J.degree x = J.edgeFinset.card := by
          exact_mod_cast card_induce_delete J x
        have hdec : 10*deficit J' + (N : ℤ) ≤ 10*deficit J := by
          have hc : (Fintype.card W' : ℤ)+1=m := by exact_mod_cast hcard
          have he : (Fintype.card W : ℤ) = m := by exact_mod_cast hW
          have hdx : 5*(J.degree x : ℤ) ≤ 2*(m : ℤ) := by exact_mod_cast hx'
          have hs : (Fintype.card W' : ℤ)^2 = ((m : ℤ)-1)^2 := by
            congr 1
            omega
          have hn4 : (N : ℤ) ≤ 4*(m : ℤ)-10 := by omega
          unfold deficit
          rw [hs,he,←hcount]
          simp only [edgeFinset_card, ←Nat.card_eq_fintype_card]
          have hcoef : 0 ≤ 20*(m : ℤ)-10-40*(J.degree x : ℤ)-(N : ℤ) := by omega
          calc
            _ = 10*((m : ℤ)^2-4*((Nat.card J'.edgeSet : ℤ)+J.degree x)) -
                (20*(m : ℤ)-10-40*(J.degree x : ℤ)-(N : ℤ)) := by ring
            _ ≤ _ := sub_le_self _ hcoef
        have hnew : 10*deficit J' + (N : ℤ)*((N : ℤ)-Fintype.card W') ≤ 10*D := by
          have hc : (Fintype.card W' : ℤ)=(m : ℤ)-1 := by omega
          rw [hc]
          linarith
        obtain ⟨U,inst,f,hf⟩ := ih (Fintype.card W') (by omega) W' J' rfl (by omega) hj' hnew
        refine ⟨U,inst,f.trans j,?_⟩
        exact hf
  exact H N V G rfl le_rfl hf (by simp [D])

/-- In the dense bipartite core, a same-side pair has at least three
separately usable centres on the opposite side. -/
theorem centers_in_core {U : Type u} [DecidableEq U] [Fintype U]
    (G : SimpleGraph U) [DecidableRel G.Adj]
    (hm : 15 ≤ Fintype.card U) (hdegree : 2*Fintype.card U/5 < G.minDegree)
    (hdense : 6*(Fintype.card U)^2 ≤ 25*G.edgeFinset.card)
    (cut : U → Bool) (hcut : ∀ ⦃x y⦄, G.Adj x y → cut x ≠ cut y)
    (a b : U) (hab : cut a = cut b) :
    3 ≤ ((G.neighborFinset a) ∩ (G.neighborFinset b)).card := by
  classical
  let m := Fintype.card U
  let L := side cut (cut a)
  let R := side cut (!(cut a))
  have h1 : L.card + R.card = m := card_side_sum cut (cut a)
  have h2 : (holes G.edgeFinset cut (cut a)).card + G.edgeFinset.card = L.card*R.card :=
    card_holes G.edgeFinset cut (cut a) (internal_empty G cut hcut)
  have hE : G.edgeFinset.card ≤ L.card*R.card := by omega
  have hsize : 5*R.card ≤ 3*m := by
    by_contra! hn
    have hn' : 3*(m : ℤ) < 5*(R.card : ℤ) := by exact_mod_cast hn
    have h1' : (L.card : ℤ)+(R.card : ℤ)=m := by exact_mod_cast h1
    have hE' : (G.edgeFinset.card : ℤ) ≤ (L.card : ℤ)*(R.card : ℤ) := by exact_mod_cast hE
    have hD' : 6*(m : ℤ)^2 ≤ 25*(G.edgeFinset.card : ℤ) := by exact_mod_cast hdense
    have h0 : 0 < (5*(R.card : ℤ)-3*m)*(5*(R.card : ℤ)-2*m) :=
      mul_pos (by omega) (by omega)
    nlinarith [congrArg (fun t : ℤ => t*(R.card : ℤ)) h1']
  have hcutN {v : U} (hv : cut v = cut a) : G.neighborFinset v ⊆ R := by
    intro x hx
    have hh := hcut ((G.mem_neighborFinset v x).mp hx)
    have hh' : cut x = !(cut a) := by
      rw [hv] at hh
      cases h1 : cut x <;> cases h2 : cut a <;> simp_all
    exact mem_filter.mpr ⟨mem_univ _,hh'⟩
  have hsub : G.neighborFinset a ∪ G.neighborFinset b ⊆ R :=
    union_subset (hcutN rfl) (hcutN hab.symm)
  have hu := card_le_card hsub
  have hc := card_union_add_card_inter (G.neighborFinset a) (G.neighborFinset b)
  rw [card_neighborFinset_eq_degree,card_neighborFinset_eq_degree] at hc
  have ha := G.minDegree_le_degree a
  have hb := G.minDegree_le_degree b
  omega

/-- The extracted induced core has a bipartition with three free
centres, and a linear bound on the exceptional vertices. -/
theorem core_has_structure {V U : Type u} [Fintype U] (G : SimpleGraph V) (f : U ↪ V)
    (N : ℕ) (D : ℤ) (hn : 100 ≤ N) (hd : 1000*D ≤ (N : ℤ)^2)
    (hf : G.CliqueFree 3) (hcore : CoreCondition N D G f) :
    ((N : ℤ)-Fintype.card U)*(N : ℤ) ≤ 10*D ∧
    ∃ cut : U → Bool,
      (∀ ⦃x y⦄, G.Adj (f x) (f y) → cut x ≠ cut y) ∧
      ∀ a b, cut a = cut b → ∀ avoid : Finset U, avoid.card ≤ 2 →
        ∃ x ∉ avoid, cut x ≠ cut a ∧ G.Adj (f a) (f x) ∧ G.Adj (f b) (f x) := by
  classical
  let H := G.comap f
  let m := Fintype.card U
  have h : m ≤ N ∧ 2*m/5 < H.minDegree ∧
      10*deficit H+(N : ℤ)*((N : ℤ)-m) ≤ 10*D := hcore
  obtain ⟨hm,hmd,hbudget⟩ := h
  have hH : H.CliqueFree 3 := hf.comap (G := G)
    ⟨(SimpleGraph.Embedding.comap f G).toHom, f.injective⟩
  have hδ := deficit_nonneg H hH
  have hn' : (100 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hn
  have hm' : (m : ℤ) ≤ (N : ℤ) := by exact_mod_cast hm
  have hN : (N : ℤ) ≤ 2*(m : ℤ) := by
    by_contra! h'
    have hs := mul_nonneg (show 0 ≤ (N : ℤ) by omega)
      (show 0 ≤ (N : ℤ)-2*(m : ℤ) by omega)
    have hp : 0 < (N : ℤ)^2 := by positivity
    linarith
  have hprod := mul_nonneg (show 0 ≤ (N : ℤ) by omega)
    (show 0 ≤ (N : ℤ)-(m : ℤ) by omega)
  have hD : deficit H ≤ D := by linarith
  have hquad : (N : ℤ)^2 ≤ 4*(m : ℤ)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ 2*(m : ℤ)-(N : ℤ) by omega)
      (show 0 ≤ 2*(m : ℤ)+(N : ℤ) by positivity)]
  have hdense : 6*m^2 ≤ 25*H.edgeFinset.card := by
    unfold deficit at hD
    have hD' : (m : ℤ)^2-4*(Nat.card H.edgeSet : ℤ) ≤ D := by
      simpa only [m, edgeFinset_card, ←Nat.card_eq_fintype_card] using hD
    exact_mod_cast (show 6*(m : ℤ)^2 ≤ 25*(H.edgeFinset.card : ℤ) by
      simp only [edgeFinset_card, ←Nat.card_eq_fintype_card]
      nlinarith [sq_nonneg (m : ℤ)])
  have hb : H.IsBipartite := colorable_of_cliqueFree_lt_minDegree (r := 2) hH (by
    change 2*m/5 < H.minDegree
    exact hmd)
  obtain ⟨cut,hcut⟩ := cut_of_bipartite H hb
  refine ⟨by linarith,cut,hcut,?_⟩
  intro a b hab S hS
  have hm15 : 15 ≤ m := by omega
  let C := H.neighborFinset a ∩ H.neighborFinset b
  have hC : 3 ≤ C.card := centers_in_core H hm15 hmd hdense cut hcut a b hab
  have hnC : (C \ S).Nonempty := by
    by_contra! h'
    have hCS : C ⊆ S := sdiff_eq_empty_iff_subset.mp h'
    have hle := card_le_card hCS
    omega
  obtain ⟨x,hx⟩ := hnC
  obtain ⟨hxC,hxS⟩ := mem_sdiff.mp hx
  obtain ⟨hxa,hxb⟩ := mem_inter.mp hxC
  have hxa' := (H.mem_neighborFinset a x).mp hxa
  exact ⟨x,hxS,(hcut hxa').symm,hxa',(H.mem_neighborFinset b x).mp hxb⟩

/-- Budget for the exceptional vertices of the degree core. The proof
uses the original order, the deficit bound from the deletion ledger,
and the number of cross holes in the new core. -/
theorem core_charge (n r a w : ℝ) (hn : 0 < n) (ha : 0 ≤ a)
    (hpack : 1000000*r ≤ n^2) (ha' : n*a ≤ 240*r)
    (hw : w^2 ≤ 6*r) : a*w+a^2 ≤ r := by
  have ha'' : a ≤ n/4000 := by
    by_contra! h
    nlinarith [mul_pos hn (show 0 < a-n/4000 by linarith)]
  have hw' : w ≤ n/400 := by
    by_contra! h
    nlinarith [mul_pos (show 0 < w-n/400 by linarith) (show 0 < w+n/400 by linarith)]
  nlinarith [mul_nonneg ha (sub_nonneg.mpr ha''), mul_nonneg ha (sub_nonneg.mpr hw'),
    mul_nonneg hn.le ha]

#print axioms core_exists
#print axioms centers_in_core
#print axioms core_has_structure
#print axioms core_charge

end TuzaSplit.DenseCore
