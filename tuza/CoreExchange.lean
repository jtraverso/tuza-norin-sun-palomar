module

public import PackingLeave
public import ResidualGraph

@[expose] public section


namespace TuzaSplit.CoreExchange

open Finset TuzaSplit.SplitResidual TuzaSplit.PackingLeave TuzaSplit.ResidualGraph
open scoped Sym2

variable {V : Type*} [DecidableEq V]

private theorem triple_subset {E : Finset (Sym2 V)} {a b c : V}
    (h1 : s(a,b) ∈ E) (h2 : s(a,c) ∈ E) (h3 : s(b,c) ∈ E) : pure a b c ⊆ E := by
  intro e he
  simp only [SplitResidual.pure, mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl <;> assumption

private theorem triangle_of_edges [Fintype V] {E : Finset (Sym2 V)}
    (hE : E ⊆ cliqueEdges) {a b c : V}
    (h1 : s(a,b) ∈ E) (h2 : s(a,c) ∈ E) (h3 : s(b,c) ∈ E) :
    IsPureTriangle E (pure a b c) := by
  have nd {x y : V} (h : s(x,y) ∈ E) : x ≠ y :=
    Sym2.mk_isDiag_iff.not.mp (mem_filter.mp (hE h)).2
  exact ⟨triple_subset h1 h2 h3,a,b,c,nd h1,nd h2,nd h3,rfl⟩

private theorem endpoints {a b c u v : V} (h : s(u,v) ∈ pure a b c) :
    u ∈ ({a,b,c} : Finset V) ∧ v ∈ ({a,b,c} : Finset V) := by
  have hu : u ∈ s(u,v) := by simp
  have hv : v ∈ s(u,v) := by simp
  simp only [SplitResidual.pure,mem_insert,mem_singleton] at h
  rcases h with h | h | h <;> rw [h, Sym2.mem_iff] at hu hv <;>
    simp only [mem_insert,mem_singleton] <;> tauto

private theorem disjoint_of_footprints [Fintype V] {E : Finset (Sym2 V)} (hE : E ⊆ cliqueEdges)
    {a b c d e f : V} (hP : pure a b c ⊆ E)
    (hsmall : (({a,b,c} : Finset V) ∩ {d,e,f}).card ≤ 1) :
    Disjoint (pure a b c) (pure d e f) := by
  apply disjoint_left.mpr
  intro edge he hf
  induction edge using Sym2.inductionOn with
  | _ u v =>
    have h0 := card_le_one.mp hsmall u (mem_inter.mpr ⟨(endpoints he).1,(endpoints hf).1⟩)
      v (mem_inter.mpr ⟨(endpoints he).2,(endpoints hf).2⟩)
    exact (Sym2.mk_isDiag_iff.not.mp (mem_filter.mp (hE (hP he))).2) h0

private theorem available_free {E : Finset (Sym2 V)} {Q D : Finset (Finset (Sym2 V))} :
    leave E Q ⊆ E \ used (Q \ D) := by
  intro e he
  obtain ⟨hE,hQ⟩ := mem_sdiff.mp he
  refine mem_sdiff.mpr ⟨hE,?_⟩
  intro h
  obtain ⟨T,hT,heT⟩ := mem_biUnion.mp h
  exact hQ (mem_biUnion.mpr ⟨T,sdiff_subset hT,heT⟩)

private theorem available_released {E T : Finset (Sym2 V)} {Q D : Finset (Finset (Sym2 V))}
    (hQ : PurePacking E Q) (hT : T ∈ Q) (hD : T ∈ D) : T ⊆ E \ used (Q \ D) := by
  intro e he
  refine mem_sdiff.mpr ⟨(hQ.1 T hT).1 he,?_⟩
  intro h
  obtain ⟨U,hU,heU⟩ := mem_biUnion.mp h
  obtain ⟨hUQ,hUD⟩ := mem_sdiff.mp hU
  have hne : T ≠ U := fun heq => hUD (heq ▸ hD)
  exact disjoint_left.mp (hQ.2 hT hUQ hne) he heU

private theorem add_triangle {E T : Finset (Sym2 V)} {P : Finset (Finset (Sym2 V))}
    (hp : PurePacking E P) (ht : IsPureTriangle E T) (hsep : ∀ U ∈ P, Disjoint T U) :
    PurePacking E (insert T P) ∧ (insert T P).card = P.card + 1 := by
  have hn : T ∉ P := by
    intro h
    have he := disjoint_self.mp (hsep T h)
    have hc := triangle_card ht
    simp [he] at hc
  refine ⟨⟨?_,?_⟩,card_insert_of_notMem hn⟩
  · intro U hU
    rcases mem_insert.mp hU with rfl | h
    · exact ht
    · exact hp.1 _ h
  · intro U hU W hW hw
    change Disjoint U W
    rcases mem_insert.mp hU with rfl | h <;> rcases mem_insert.mp hW with rfl | h'
    · exact (hw rfl).elim
    · exact hsep _ h'
    · exact (hsep _ h).symm
    · exact hp.2 h h' hw

private theorem empty_packing (E : Finset (Sym2 V)) : PurePacking E ∅ := by
  simp [PurePacking,Set.PairwiseDisjoint,Set.Pairwise]

/-- A core vertex is an available arm of an exceptional vertex when
the edge is free, or when a single packed piece supplies it. -/
def Arm (E : Finset (Sym2 V)) (Q : Finset (Finset (Sym2 V)))
    (side : Finset V) (x a : V) : Prop :=
  a ∈ side ∧ (s(x,a) ∈ leave E Q ∨
    ∃ c ∈ side, a ≠ c ∧ pure x a c ∈ Q)

/-- All pairs in one side can be reclosed through a free centre
on the other side after excluding any two chosen vertices. -/
def CommonCentres (H : Finset (Sym2 V)) (L R : Finset V) : Prop :=
  ∀ a ∈ L, ∀ b ∈ L, a ≠ b → ∀ S : Finset V, S.card ≤ 2 →
    ∃ t ∈ R, t ∉ S ∧ s(a,t) ∈ H ∧ s(b,t) ∈ H

theorem no_triangle_on_side {E : Finset (Sym2 V)} {Q : Finset (Finset (Sym2 V))}
    (hQ : PurePacking E Q) (hm : ∀ Z, PurePacking E Z → Z.card ≤ Q.card)
    {L R : Finset V} (hLR : Disjoint L R) (hL : CommonCentres (leave E Q) L R)
    {a b c : V} (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : pure a b c ∉ Q := by
  intro hT
  obtain ⟨u,hu,_,hau,hbu⟩ := hL a ha b hb hab ∅ (by simp)
  obtain ⟨v,hv,hvu,hav,hcv⟩ := hL a ha c hc hac {u} (by simp)
  have ne_side {p q : V} (hp : p ∈ L) (hq : q ∈ R) : p ≠ q :=
    fun he => disjoint_left.mp hLR hp (he ▸ hq)
  exact no_two_reclosures hQ hm hT hab hac hbc (ne_side ha hu) (ne_side hb hu)
    (ne_side hc hu) (ne_side ha hv) (ne_side hb hv) (ne_side hc hv)
    (by simpa using hvu) hau hbu hav hcv

variable [Fintype V]

private theorem one_donor {E : Finset (Sym2 V)} (hE : E ⊆ cliqueEdges)
    {Q : Finset (Finset (Sym2 V))} (hQ : PurePacking E Q)
    (hm : ∀ Z, PurePacking E Z → Z.card ≤ Q.card)
    {x a b d t : V}
    (hxb : s(x,b) ∈ leave E Q) (hab : s(a,b) ∈ leave E Q)
    (hd : pure x a d ∈ Q) (hat : s(a,t) ∈ leave E Q) (hdt : s(d,t) ∈ leave E Q)
    (hdx : d ≠ x) (hdb : d ≠ b) (htx : t ≠ x) (htb : t ≠ b) :
    False := by
  classical
  let D : Finset (Finset (Sym2 V)) := {pure x a d}
  let F := E \ used (Q \ D)
  have hF : F ⊆ cliqueEdges := sdiff_subset.trans hE
  have hr : pure x a d ⊆ F := available_released hQ hd (by simp [D])
  have htri : IsPureTriangle F (pure x a b) := triangle_of_edges hF
    (hr (by simp [SplitResidual.pure])) (available_free hxb) (available_free hab)
  have hrep : IsPureTriangle F (pure a d t) := triangle_of_edges hF
    (hr (by simp [SplitResidual.pure])) (available_free hat) (available_free hdt)
  have hdis : Disjoint (pure x a b) (pure a d t) := by
    apply disjoint_of_footprints hF htri.1
    apply card_le_one.mpr
    intro u hu v hv
    simp only [mem_inter,mem_insert,mem_singleton] at hu hv
    have one {w : V} (h : (w = x ∨ w = a ∨ w = b) ∧ (w = a ∨ w = d ∨ w = t)) : w = a := by
      rcases h.2 with rfl | rfl | rfl <;> aesop
    exact (one hu).trans (one hv).symm
  obtain ⟨hp,hp'⟩ := add_triangle (empty_packing F) hrep (by simp)
  obtain ⟨hf,hf'⟩ := add_triangle hp htri (by simpa using hdis)
  have h := replacement_bound hQ hm (A := D) (singleton_subset_iff.mpr hd) hf
  rw [hf',hp',card_empty] at h
  simp [D] at h

set_option maxHeartbeats 1000000 in
private theorem two_donors {E : Finset (Sym2 V)} (hE : E ⊆ cliqueEdges)
    {Q : Finset (Finset (Sym2 V))} (hQ : PurePacking E Q)
    (hm : ∀ Z, PurePacking E Z → Z.card ≤ Q.card)
    {x a b c d t u : V}
    (hab : s(a,b) ∈ leave E Q)
    (hL : pure x a c ∈ Q) (hR : pure x b d ∈ Q)
    (hat : s(a,t) ∈ leave E Q) (hct : s(c,t) ∈ leave E Q)
    (hbu : s(b,u) ∈ leave E Q) (hdu : s(d,u) ∈ leave E Q)
    (hLeft : Disjoint ({a,c,u} : Finset V) ({b,d,t} : Finset V))
    (hx : x ∉ ({a,c,u} : Finset V) ∧ x ∉ ({b,d,t} : Finset V))
    (htb : t ≠ b) (htd : t ≠ d) (hua : u ≠ a) (huc : u ≠ c) : False := by
  classical
  let D : Finset (Finset (Sym2 V)) := {pure x a c,pure x b d}
  let F := E \ used (Q \ D)
  have hF : F ⊆ cliqueEdges := sdiff_subset.trans hE
  have hRl : pure x a c ⊆ F := available_released hQ hL (by simp [D])
  have hRr : pure x b d ⊆ F := available_released hQ hR (by simp [D])
  have htri : IsPureTriangle F (pure x a b) := triangle_of_edges hF
    (hRl (by simp [SplitResidual.pure])) (hRr (by simp [SplitResidual.pure])) (available_free hab)
  have hrepL : IsPureTriangle F (pure a c t) := triangle_of_edges hF
    (hRl (by simp [SplitResidual.pure])) (available_free hat) (available_free hct)
  have hrepR : IsPureTriangle F (pure b d u) := triangle_of_edges hF
    (hRr (by simp [SplitResidual.pure])) (available_free hbu) (available_free hdu)
  have different {v w : V} (hv : v ∈ ({a,c,u} : Finset V))
      (hw : w ∈ ({b,d,t} : Finset V)) : v ≠ w := fun heq => disjoint_left.mp hLeft hv (heq ▸ hw)
  have ha_b := different (v := a) (w := b) (by simp) (by simp)
  have hc_b := different (v := c) (w := b) (by simp) (by simp)
  have ha_d := different (v := a) (w := d) (by simp) (by simp)
  have hc_d := different (v := c) (w := d) (by simp) (by simp)
  have hu_t := different (v := u) (w := t) (by simp) (by simp)
  have hxd : x ≠ d := fun heq => hx.2 (by simp [heq])
  have hxc : x ≠ c := fun heq => hx.1 (by simp [heq])
  have hxt : x ≠ t := fun heq => hx.2 (by simp [heq])
  have hxu : x ≠ u := fun heq => hx.1 (by simp [heq])
  have hSep : Disjoint (pure a c t) (pure b d u) := by
    apply disjoint_of_footprints hF hrepL.1
    apply card_le_one.mpr
    intro z hz
    simp only [mem_inter,mem_insert,mem_singleton] at hz
    rcases hz.1 with h1 | h1 | h1 <;> rcases hz.2 with h2 | h2 | h2 <;>
      exfalso <;> first
      | exact ha_b (h1.symm.trans h2)
      | exact ha_d (h1.symm.trans h2)
      | exact hua (h2.symm.trans h1)
      | exact hc_b (h1.symm.trans h2)
      | exact hc_d (h1.symm.trans h2)
      | exact huc (h2.symm.trans h1)
      | exact htb (h1.symm.trans h2)
      | exact htd (h1.symm.trans h2)
      | exact hu_t (h2.symm.trans h1)
  have hSepL : Disjoint (pure x a b) (pure a c t) := by
    apply disjoint_of_footprints hF htri.1
    apply card_le_one.mpr
    intro z hz w hw
    simp only [mem_inter,mem_insert,mem_singleton] at hz hw
    have one {v : V} (h : (v = x ∨ v = a ∨ v = b) ∧ (v = a ∨ v = c ∨ v = t)) : v = a := by
      rcases h.1 with h1 | h1 | h1 <;> rcases h.2 with h2 | h2 | h2 <;>
        first
        | exact h1
        | exact h2
        | exact (hxc (h1.symm.trans h2)).elim
        | exact (hxt (h1.symm.trans h2)).elim
        | exact (hc_b (h2.symm.trans h1)).elim
        | exact (htb (h2.symm.trans h1)).elim
    exact (one hz).trans (one hw).symm
  have hSepR : Disjoint (pure x a b) (pure b d u) := by
    apply disjoint_of_footprints hF htri.1
    apply card_le_one.mpr
    intro z hz w hw
    simp only [mem_inter,mem_insert,mem_singleton] at hz hw
    have one {v : V} (h : (v = x ∨ v = a ∨ v = b) ∧ (v = b ∨ v = d ∨ v = u)) : v = b := by
      rcases h.1 with h1 | h1 | h1 <;> rcases h.2 with h2 | h2 | h2 <;>
        first
        | exact h1
        | exact h2
        | exact (hxd (h1.symm.trans h2)).elim
        | exact (hxu (h1.symm.trans h2)).elim
        | exact (ha_d (h1.symm.trans h2)).elim
        | exact (hua (h2.symm.trans h1)).elim
    exact (one hz).trans (one hw).symm
  obtain ⟨p,p'⟩ := add_triangle (empty_packing F) hrepR (by simp)
  obtain ⟨p₁,p₁'⟩ := add_triangle p hrepL (by simpa using hSep)
  obtain ⟨p₂,p₂'⟩ := add_triangle p₁ htri (by
    intro T hT
    simp only [mem_insert,notMem_empty,or_false] at hT
    rcases hT with rfl | rfl
    · exact hSepL
    · exact hSepR)
  have hs : D ⊆ Q := by
    intro T hT
    simp only [D,mem_insert,mem_singleton] at hT
    rcases hT with rfl | rfl <;> assumption
  have h := replacement_bound hQ hm hs p₂
  have hc : D.card ≤ 2 := by exact (card_insert_le _ _).trans (by simp)
  rw [p₂',p₁',p',card_empty] at h
  omega

/-- The two enlarged neighbourhoods of each exceptional vertex
form an empty rectangle in the leave of a maximum packing. -/
theorem no_cross_edge {E : Finset (Sym2 V)} (hE : E ⊆ cliqueEdges)
    {Q : Finset (Finset (Sym2 V))} (hQ : PurePacking E Q)
    (hm : ∀ Z, PurePacking E Z → Z.card ≤ Q.card)
    {L R : Finset V} (hLR : Disjoint L R)
    (hL : CommonCentres (leave E Q) L R) (hR : CommonCentres (leave E Q) R L)
    {x a b : V} (hxL : x ∉ L) (hxR : x ∉ R)
    (ha : Arm E Q L x a) (hb : Arm E Q R x b) : s(a,b) ∉ leave E Q := by
  classical
  intro hab
  obtain ⟨haL,ha⟩ := ha
  obtain ⟨hbR,hb⟩ := hb
  rcases ha with ha | ⟨c,hcL,hac,hc⟩ <;> rcases hb with hb | ⟨d,hdR,hbd,hd⟩
  · exact no_triangle_in_leave hQ hm (triangle_of_edges (sdiff_subset.trans hE) ha hb hab)
  · obtain ⟨u,huL,hu,hub,hud⟩ := hR b hbR d hdR hbd {a} (by simp)
    exact one_donor hE hQ hm ha (by rwa [Sym2.eq_swap]) hd hub hud
      (fun heq => hxR (heq ▸ hdR)) (fun heq => disjoint_left.mp hLR haL (heq ▸ hdR))
      (fun heq => hxL (heq ▸ huL)) (by simpa using hu)
  · obtain ⟨t,htR,ht,hat,hct⟩ := hL a haL c hcL hac {b} (by simp)
    exact one_donor hE hQ hm hb hab hc hat hct
      (fun heq => hxL (heq ▸ hcL)) (fun heq => disjoint_left.mp hLR hcL (heq ▸ hbR))
      (fun heq => hxR (heq ▸ htR)) (by simpa using ht)
  · obtain ⟨t,htR,ht,hat,hct⟩ := hL a haL c hcL hac {b,d} (by
      exact (card_insert_le _ _).trans (by simp))
    obtain ⟨u,huL,hu,hbu,hdu⟩ := hR b hbR d hdR hbd {a,c} (by
      exact (card_insert_le _ _).trans (by simp))
    have hleft : ({a,c,u} : Finset V) ⊆ L := by
      intro z h
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl | rfl | rfl <;> assumption
    have hright : ({b,d,t} : Finset V) ⊆ R := by
      intro z h
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl | rfl | rfl <;> assumption
    have hnt : t ≠ b := fun h => ht (by simp [h])
    have hnt' : t ≠ d := fun h => ht (by simp [h])
    have hnu : u ≠ a := fun h => hu (by simp [h])
    have hnu' : u ≠ c := fun h => hu (by simp [h])
    exact two_donors hE hQ hm hab hc hd hat hct hbu hdu
      ((hLR.mono_left hleft).mono_right hright) ⟨fun h => hxL (hleft h),fun h => hxR (hright h)⟩
      hnt hnt' hnu hnu'

#print axioms no_cross_edge

end TuzaSplit.CoreExchange
