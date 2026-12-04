module

public import ResidualGraph

@[expose] public section


namespace TuzaSplit.VertexReservations

open Finset TuzaSplit.ResidualGraph TuzaSplit.SplitResidual
open scoped Sym2

variable {V A : Type*} [DecidableEq V] [DecidableEq A]

/-- The objects whose vertices all lie outside the deleted set. -/
def outside (F : Finset A) (vertices : A → Finset V) (D : Finset V) : Finset A :=
  F.filter fun a => Disjoint (vertices a) D

omit [DecidableEq A] in
theorem card_vertices {P : Finset A} {vertices : A → Finset V} {k : ℕ}
    (hp : (↑P : Set A).PairwiseDisjoint vertices)
    (hk : ∀ a ∈ P, (vertices a).card = k) :
    (P.biUnion vertices).card = P.card*k := by
  rw [card_biUnion hp]
  calc
    _ = ∑ _ ∈ P, k := sum_congr rfl hk
    _ = _ := by simp

/-- A maximum disjoint subfamily has a vertex set meeting every object. -/
theorem maximal_family (F : Finset A) (vertices : A → Finset V)
    (hn : ∀ a ∈ F, (vertices a).Nonempty) :
    ∃ P ⊆ F, (↑P : Set A).PairwiseDisjoint vertices ∧
      ∀ a ∈ F, ¬Disjoint (vertices a) (P.biUnion vertices) := by
  classical
  let choices := F.powerset.filter (fun P : Finset A => (↑P : Set A).PairwiseDisjoint vertices)
  have hex : choices.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_⟩⟩
    intro a ha
    exact (notMem_empty a ha).elim
  obtain ⟨P,hP,hbest⟩ := exists_max_image choices Finset.card hex
  obtain ⟨hsub,hdis⟩ := mem_filter.mp hP
  have hp : P ⊆ F := mem_powerset.mp hsub
  refine ⟨P,hp,hdis,?_⟩
  intro a ha hfree
  have sep : ∀ b ∈ P, Disjoint (vertices a) (vertices b) := by
    intro b hb
    exact hfree.mono_right (fun _ h => mem_biUnion.mpr ⟨b,hb,h⟩)
  have han : a ∉ P := by
    intro haP
    obtain ⟨x,hx⟩ := hn a ha
    exact disjoint_left.mp (sep a haP) hx hx
  have hins : insert a P ∈ choices := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset ha hp),?_⟩
    intro b hb c hc hne
    change b ∈ insert a P at hb
    change c ∈ insert a P at hc
    rcases mem_insert.mp hb with hba | hbP
    · rcases mem_insert.mp hc with hca | hcP
      · exact (hne (hba.trans hca.symm)).elim
      · exact hba ▸ sep c hcP
    · rcases mem_insert.mp hc with hca | hcP
      · exact hca ▸ (sep b hbP).symm
      · exact hdis hbP hcP hne
  have h := hbest _ hins
  rw [card_insert_of_notMem han] at h
  omega

/-- Deleting vertices costs at most their number times the maximum incidence. -/
theorem card_outside (F : Finset A) (vertices : A → Finset V) (D : Finset V) (b : ℕ)
    (hb : ∀ v ∈ D, (F.filter fun a => v ∈ vertices a).card ≤ b) :
    F.card ≤ (outside F vertices D).card + D.card*b := by
  let H := D.biUnion (fun v => F.filter fun a => v ∈ vertices a)
  have hd : D.card*b ≥ H.card := card_biUnion_le_card_mul _ _ _ hb
  have hf : F \ outside F vertices D ⊆ H := by
    intro a ha
    obtain ⟨haF,hnot⟩ := mem_sdiff.mp ha
    have h : ¬Disjoint (vertices a) D := fun h => hnot (mem_filter.mpr ⟨haF,h⟩)
    obtain ⟨v,hv,hvD⟩ := not_disjoint_iff.mp h
    exact mem_biUnion.mpr ⟨v,hvD,mem_filter.mpr ⟨haF,hv⟩⟩
  have hs : (outside F vertices D) ⊆ F := filter_subset _ _
  have htotal := card_sdiff_add_card_eq_card hs
  have hle := card_le_card hf
  omega

theorem large_disjoint_family (F : Finset A) (vertices : A → Finset V) (k b : ℕ)
    (hk : 0 < k) (huniform : ∀ a ∈ F, (vertices a).card = k)
    (hb : ∀ v, (F.filter fun a => v ∈ vertices a).card ≤ b) :
    ∃ P ⊆ F, (↑P : Set A).PairwiseDisjoint vertices ∧
      F.card ≤ P.card*k*b := by
  obtain ⟨P,hP,hd,hm⟩ := maximal_family F vertices fun a ha =>
    card_pos.mp (by rwa [huniform a ha])
  have he : outside F vertices (P.biUnion vertices) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨ha,hdis⟩ := mem_filter.mp ha
    exact hm a ha hdis
  have h := card_outside F vertices (P.biUnion vertices) b fun v _ => hb v
  rw [he,card_empty,zero_add,card_vertices hd (fun a ha => huniform a (hP ha))] at h
  exact ⟨P,hP,hd,h⟩

/-- A disjoint reservation loses at most one item per deleted vertex. -/
theorem disjoint_outside {P : Finset A} {vertices : A → Finset V}
    (hp : (↑P : Set A).PairwiseDisjoint vertices) (D : Finset V) :
    (↑(outside P vertices D) : Set A).PairwiseDisjoint vertices ∧
      P.card ≤ (outside P vertices D).card + D.card := by
  have h := card_outside P vertices D 1 (by
    intro v _
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha,hva⟩ := mem_filter.mp ha
    obtain ⟨hb,hvb⟩ := mem_filter.mp hb
    by_contra hn
    exact disjoint_left.mp (hp ha hb hn) hva hvb)
  exact ⟨fun _ ha _ hb hn => hp (filter_subset _ _ ha) (filter_subset _ _ hb) hn,
    by simpa using h⟩

variable [Fintype V]

/-- The simple edge set incident to a vertex has at most n possible other ends. -/
theorem edge_incidence (E : Finset (Sym2 V)) (hn : ∀ e ∈ E, ¬e.IsDiag) (v : V) :
    (E.filter fun e => v ∈ e.toFinset).card ≤ Fintype.card V := by
  let I := E.filter fun e => v ∈ e.toFinset
  let f (e : Sym2 V) := e.toFinset.erase v
  have hi : Set.InjOn f (↑I : Set (Sym2 V)) := by
    intro e he e' he' hh
    have h1 := (mem_filter.mp he).2
    have h2 := (mem_filter.mp he').2
    have heq : e.toFinset = e'.toFinset := by
      rw [←insert_erase h1,←insert_erase h2]
      exact congrArg (insert v) hh
    apply Sym2.ext
    intro x
    simpa only [Sym2.mem_toFinset] using
      (show x ∈ e.toFinset ↔ x ∈ e'.toFinset by rw [heq])
  have hsub : I.image f ⊆ (univ : Finset V).image (fun x => ({x} : Finset V)) := by
    intro S hS
    obtain ⟨e,he,rfl⟩ := mem_image.mp hS
    obtain ⟨heE,hv⟩ := mem_filter.mp he
    have hcard : (f e).card = 1 := by
      change (e.toFinset.erase v).card = 1
      rw [card_erase_of_mem hv,Sym2.card_toFinset_of_not_isDiag e (hn e heE)]
    obtain ⟨x,hx⟩ := card_eq_one.mp hcard
    exact mem_image.mpr ⟨x,mem_univ _,hx.symm⟩
  exact (card_image_of_injOn hi).symm.le.trans ((card_le_card hsub).trans (by
    simpa only [card_univ] using
      (card_image_le : ((univ : Finset V).image (fun x => ({x} : Finset V))).card ≤
        (univ : Finset V).card)))

theorem large_matching (E : Finset (Sym2 V)) (hn : ∀ e ∈ E, ¬e.IsDiag) :
    ∃ P ⊆ E, (↑P : Set (Sym2 V)).PairwiseDisjoint Sym2.toFinset ∧
      E.card ≤ 2*Fintype.card V*P.card := by
  obtain ⟨P,hP,hd,h⟩ := large_disjoint_family E Sym2.toFinset 2 (Fintype.card V)
    (by decide) (fun e he => Sym2.card_toFinset_of_not_isDiag e (hn e he))
    (edge_incidence E hn)
  exact ⟨P,hP,hd,by simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using h⟩

/-- The marked matching stays outside all selected four-vertex blocks. -/
theorem reserve_outside_blocks (E : Finset (Sym2 V)) (hn : ∀ e ∈ E, ¬e.IsDiag)
    (B : Finset (Finset V)) (hd : (↑B : Set (Finset V)).PairwiseDisjoint id)
    (h4 : ∀ T ∈ B, T.card = 4) :
    ∃ S ⊆ E, (↑S : Set (Sym2 V)).PairwiseDisjoint Sym2.toFinset ∧
      (∀ e ∈ S, Disjoint e.toFinset (B.biUnion id)) ∧
      E.card ≤ 2*Fintype.card V*(S.card+4*B.card) := by
  obtain ⟨P,hP,hsep,hsize⟩ := large_matching E hn
  let D := B.biUnion id
  let S := outside P Sym2.toFinset D
  obtain ⟨hs,hbudget⟩ := disjoint_outside hsep D
  have hcard : D.card = 4*B.card := (card_vertices hd h4).trans (Nat.mul_comm _ _)
  rw [hcard] at hbudget
  refine ⟨S,(filter_subset _ _).trans hP,hs,fun e he => (mem_filter.mp he).2,?_⟩
  exact hsize.trans (Nat.mul_le_mul_left _ hbudget)

/-- Edge disjoint triangles through v reserve disjoint pairs outside v. -/
theorem triple_incidence (F : Finset (Finset V)) (v : V)
    (h3 : ∀ T ∈ F, T.card = 3)
    (hp : ∀ T ∈ F, ∀ U ∈ F, T ≠ U → (T ∩ U).card ≤ 1) :
    2*(F.filter fun T => v ∈ T).card ≤ Fintype.card V := by
  let I := F.filter fun T => v ∈ T
  have hd : (↑I : Set (Finset V)).PairwiseDisjoint (fun T => T.erase v) := by
    intro T hT U hU hne
    obtain ⟨hTF,hvT⟩ := mem_filter.mp hT
    obtain ⟨hUF,hvU⟩ := mem_filter.mp hU
    apply disjoint_left.mpr
    intro w hw hw'
    have he := card_le_one.mp (hp T hTF U hUF hne)
        v (mem_inter.mpr ⟨hvT,hvU⟩) w (mem_inter.mpr ⟨mem_of_mem_erase hw,mem_of_mem_erase hw'⟩)
    exact (mem_erase.mp hw).1 he.symm
  have hcard := card_vertices hd (k := 2) (fun T hT => by
    obtain ⟨hTF,hv⟩ := mem_filter.mp hT
    rw [card_erase_of_mem hv,h3 T hTF])
  have h := card_le_univ (s := I.biUnion fun T => T.erase v)
  rw [hcard] at h
  simpa [Nat.mul_comm] using h

theorem large_triangle_reservation (F : Finset (Finset V))
    (h3 : ∀ T ∈ F, T.card = 3)
    (hp : ∀ T ∈ F, ∀ U ∈ F, T ≠ U → (T ∩ U).card ≤ 1) :
    ∃ P ⊆ F, (↑P : Set (Finset V)).PairwiseDisjoint id ∧
      2*F.card ≤ 3*Fintype.card V*P.card := by
  obtain ⟨P,hP,hd,h⟩ := large_disjoint_family F id 3 (Fintype.card V / 2)
    (by decide) h3 (fun v => by
      have h := triple_incidence F v h3 hp
      change (F.filter fun T => v ∈ T).card ≤ Fintype.card V / 2
      omega)
  refine ⟨P,hP,hd,?_⟩
  calc
    _ ≤ 2*(P.card*3*(Fintype.card V/2)) := Nat.mul_le_mul_left 2 h
    _ = P.card*3*(2*(Fintype.card V/2)) := by ring
    _ ≤ P.card*3*Fintype.card V := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

/-- The vertex descriptions of the same triangles in an edge packing. -/
theorem triples_of_packing {E : Finset (Sym2 V)} {Q : Finset (Finset (Sym2 V))}
    (hp : PurePacking E Q) :
    ∃ F : Finset (Finset V), F.card = Q.card ∧ F ⊆ (graph E).cliqueFinset 3 ∧
      ∀ T ∈ F, ∀ U ∈ F, T ≠ U → (T ∩ U).card ≤ 1 := by
  let support (T : Finset (Sym2 V)) := T.biUnion Sym2.toFinset
  have hT (T : Finset (Sym2 V)) (hT : T ∈ Q) :
      support T ∈ (graph E).cliqueFinset 3 ∧ triangleEdges (support T) = T := by
    obtain ⟨A,hA,hAT⟩ := clique_of_triangle E (hp.1 _ hT)
    have h : support T = A := by rw [←hAT]; exact clique_vertices E hA
    rw [h]
    exact ⟨hA,hAT⟩
  refine ⟨Q.image support,card_image_of_injOn ?_,?_,?_⟩
  · intro T h U h' he
    rw [←(hT T h).2, ←(hT U h').2, he]
  · intro A hA
    obtain ⟨T,hT',rfl⟩ := mem_image.mp hA
    exact (hT T hT').1
  · intro A hA B hB hne
    obtain ⟨T,hT',rfl⟩ := mem_image.mp hA
    obtain ⟨U,hU',rfl⟩ := mem_image.mp hB
    have hsep := hp.2 hT' hU' (fun h => hne (congrArg support h))
    have edge_mem {x y : V} {S : Finset V} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
        s(x,y) ∈ triangleEdges S := mem_filter.mpr
      ⟨mk_mem_sym2_iff.mpr ⟨hx,hy⟩,Sym2.mk_isDiag_iff.not.mpr hxy⟩
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hxT,hxU⟩ := mem_inter.mp hx
    obtain ⟨hyT,hyU⟩ := mem_inter.mp hy
    by_contra hxy
    have ha := edge_mem hxT hyT hxy
    have hb := edge_mem hxU hyU hxy
    rw [(hT T hT').2] at ha
    rw [(hT U hU').2] at hb
    exact disjoint_left.mp hsep ha hb

-- The price deletion costs at most one packed triangle per removed edge.
omit [Fintype V] in
theorem packing_after_edge_deletion {E : Finset (Sym2 V)} {Q : Finset (Finset (Sym2 V))}
    (hp : PurePacking E Q) (D : Finset (Sym2 V)) :
    ∃ R, PurePacking (E \ D) R ∧ Q.card ≤ R.card+D.card := by
  let R := outside Q id D
  obtain ⟨hd,hc⟩ := disjoint_outside hp.2 D
  have hr : PurePacking (E \ D) R := by
    refine ⟨?_,hd⟩
    intro T hT
    obtain ⟨hTQ,hdT⟩ := mem_filter.mp hT
    obtain ⟨he,a,b,c,hab,hac,hbc,h⟩ := hp.1 T hTQ
    exact ⟨fun e heT => mem_sdiff.mpr ⟨he heT,disjoint_left.mp hdT heT⟩,a,b,c,hab,hac,hbc,h⟩
  exact ⟨R,hr,hc⟩

theorem triangles_after_edge_deletion {E : Finset (Sym2 V)} {Q : Finset (Finset (Sym2 V))}
    (hp : PurePacking E Q) (D : Finset (Sym2 V)) :
    ∃ P ⊆ (graph (E \ D)).cliqueFinset 3, (↑P : Set (Finset V)).PairwiseDisjoint id ∧
      2*Q.card ≤ 3*Fintype.card V*P.card+2*D.card := by
  obtain ⟨R,hr,hc⟩ := packing_after_edge_deletion hp D
  obtain ⟨F,hF,htri,hedge⟩ := triples_of_packing hr
  have hcard : ∀ T ∈ F, T.card = 3 := fun _ hT => (SimpleGraph.mem_cliqueFinset_iff.mp (htri hT)).2
  obtain ⟨P,hP,hsep,hsize⟩ := large_triangle_reservation F hcard hedge
  exact ⟨P,hP.trans htri,hsep,by omega⟩

#print axioms maximal_family
#print axioms disjoint_outside
#print axioms large_matching
#print axioms reserve_outside_blocks
#print axioms large_triangle_reservation
#print axioms triangles_after_edge_deletion

end TuzaSplit.VertexReservations
