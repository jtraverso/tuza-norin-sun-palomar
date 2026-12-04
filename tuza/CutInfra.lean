module

public import MarkedCount
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-! Finite cuts and the interface to the two Tuza companion optima. -/

public section
namespace MarkedCut

open Finset SimpleGraph
open scoped Sym2

variable {V : Type*} [DecidableEq V] [Fintype V]

def cliqueEdges : Finset (Sym2 V) := univ.filter fun e => ¬e.IsDiag

def internal (E : Finset (Sym2 V)) (cut : V → Bool) : Finset (Sym2 V) :=
  E.filter fun e => ∀ v ∈ e.toFinset, ∀ w ∈ e.toFinset, cut v = cut w

theorem mem_internal_pair {E : Finset (Sym2 V)} {cut : V → Bool} {v w : V} :
    s(v,w) ∈ internal E cut ↔ s(v,w) ∈ E ∧ cut v = cut w := by
  simp only [internal, mem_filter, Sym2.toFinset_mk_eq, mem_insert, mem_singleton]
  refine and_congr_right fun _ => ⟨fun h => h _ (Or.inl rfl) _ (Or.inr rfl), ?_⟩
  rintro h x (rfl | rfl) y (rfl | rfl)
  all_goals first | rfl | exact h | exact h.symm

private def toggle (a : V) : (V → Bool) ≃ (V → Bool) := by
  let f (c : V → Bool) := Function.update c a (!c a)
  have h : Function.Involutive f := by
    intro c
    funext x
    by_cases h : x = a
    · subst x
      simp [f]
    · simp [f,Function.update_of_ne h]
  exact ⟨f,f,h,h⟩

private theorem equal_colours (a b : V) (hne : a ≠ b) :
    2*((univ : Finset (V → Bool)).filter (fun c => c a = c b)).card =
      Fintype.card (V → Bool) := by
  classical
  let C := (univ : Finset (V → Bool))
  let A := C.filter (fun c => c a = c b)
  let B := C.filter (fun c => ¬c a = c b)
  let f := toggle a
  have hf (c : V → Bool) : f c a = f c b ↔ ¬c a = c b := by
    change Function.update c a (!c a) a = Function.update c a (!c a) b ↔ ¬c a = c b
    rw [Function.update_self,Function.update_of_ne hne.symm]
    cases c a <;> cases c b <;> decide
  have hmap : A.map f.toEmbedding = B := by
    ext c
    constructor
    · intro hc
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hc
      have h := (mem_filter.mp hx).2
      exact mem_filter.mpr ⟨mem_univ _,fun he => (hf x).mp he h⟩
    · intro hc
      have hh := (mem_filter.mp hc).2
      have hff : f (f c) = c := f.left_inv c
      exact mem_map.mpr ⟨f c,mem_filter.mpr ⟨mem_univ _,(hf c).mpr hh⟩,hff⟩
  have he := congrArg Finset.card hmap
  rw [card_map] at he
  have h : A.card+B.card = Fintype.card (V → Bool) := by
    change A.card+B.card = C.card
    exact card_filter_add_card_filter_not (s := C) (fun c : V → Bool => c a = c b)
  change 2*A.card = _
  omega

/-- Averaging all bipartitions pays at most half the edge set. -/
theorem half_cut (E : Finset (Sym2 V)) (hE : E ⊆ cliqueEdges) :
    ∃ c : V → Bool, 2*(internal E c).card ≤ E.card := by
  classical
  let C := (univ : Finset (V → Bool))
  let mono (e : Sym2 V) (c : V → Bool) := ∀ v ∈ e.toFinset, ∀ w ∈ e.toFinset, c v = c w
  have he (e : Sym2 V) (he : e ∈ E) :
      2*(C.filter (mono e)).card = C.card := by
    induction e using Sym2.inductionOn with
    | _ a b =>
      have hne := Sym2.mk_isDiag_iff.not.mp (mem_filter.mp (hE he)).2
      have hfilter : C.filter (mono s(a,b)) = C.filter (fun c => c a = c b) := by
        ext c
        simp only [mem_filter,mono,Sym2.toFinset_mk_eq,mem_insert,mem_singleton]
        refine and_congr_right fun _ => ⟨fun h => h a (Or.inl rfl) b (Or.inr rfl),?_⟩
        rintro h v (rfl | rfl) w (rfl | rfl)
        all_goals first | rfl | exact h | exact h.symm
      rw [hfilter]
      exact equal_colours a b hne
  have hsum : 2*(∑ c ∈ C, (internal E c).card) = C.card*E.card := by
    calc
      _ = 2*(∑ c ∈ C, ∑ e ∈ E, if mono e c then (1 : ℕ) else 0) := by
        simp [internal,mono,sum_boole]
      _ = 2*(∑ e ∈ E, ∑ c ∈ C, if mono e c then (1 : ℕ) else 0) := by rw [sum_comm]
      _ = 2*(∑ e ∈ E, (C.filter (mono e)).card) := by
        apply congrArg (2*·)
        exact sum_congr rfl (fun e _ => sum_boole (R := ℕ) (mono e) C)
      _ = ∑ e ∈ E, 2*(C.filter (mono e)).card := mul_sum _ _ _
      _ = _ := by rw [sum_congr rfl he]; simp [Nat.mul_comm]
  obtain ⟨c,_,hc⟩ := exists_min_image C (fun c => (internal E c).card)
    ⟨fun _ => false,mem_univ _⟩
  have h := sum_le_sum (fun c' h => hc c' h)
  simp only [sum_const,nsmul_eq_mul] at h
  change C.card*(internal E c).card ≤ _ at h
  have h' := Nat.mul_le_mul_left 2 h
  rw [hsum] at h'
  have hm : C.card*(2*(internal E c).card) ≤ C.card*E.card := by
    simpa only [Nat.mul_left_comm] using h'
  exact ⟨c,Nat.le_of_mul_le_mul_left hm (card_pos.mpr ⟨fun _ => false,mem_univ _⟩)⟩

@[expose] def graphIndependent (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset (Sym2 V)) : Prop :=
  T ⊆ G.edgeFinset ∧
  ∀ u v w : V, G.Adj u v → G.Adj v w → G.Adj u w →
    ({s(u,v), s(v,w), s(u,w)} ∩ T).card ≤ 1

@[expose] noncomputable def alphaOne (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ := by
  classical
  exact (G.edgeFinset.powerset.filter (graphIndependent G)).sup Finset.card

@[expose] noncomputable def bipCost (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  sInf (Finset.card '' {F : Finset (Sym2 V) | F ⊆ G.edgeFinset ∧
      (G.deleteEdges (F : Set (Sym2 V))).IsBipartite})


/-- The terminal case of the marked-cut recursion. -/
theorem unmarked_cut (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ c : V → Bool, 4 * (internal G.edgeFinset c).card ≤ (Fintype.card V)^2 := by
  classical
  have sub : G.edgeFinset ⊆ cliqueEdges := fun _ he =>
    mem_filter.mpr ⟨mem_univ _, G.not_isDiag_of_mem_edgeFinset he⟩
  obtain ⟨c, hc⟩ := half_cut _ sub
  refine ⟨c, ?_⟩
  have h := G.card_edgeFinset_le_card_choose_two
  rw [Nat.choose_two_right] at h
  have hn : Fintype.card V * (Fintype.card V - 1) ≤ (Fintype.card V)^2 := by
    simpa only [pow_two] using Nat.mul_le_mul_left (Fintype.card V) (Nat.sub_le (Fintype.card V) 1)
  omega

theorem bipCost_le_internal (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) :
    bipCost G ≤ (internal G.edgeFinset c).card := by
  classical
  apply Nat.sInf_le
  refine ⟨internal G.edgeFinset c, ⟨filter_subset _ _, ?_⟩, rfl⟩
  refine ⟨Coloring.mk (fun v => if c v then (1 : Fin 2) else 0) ?_⟩
  intro x y hadj heq
  obtain ⟨hxy, hout⟩ := deleteEdges_adj.mp hadj
  apply hout
  apply mem_internal_pair.mpr
  refine ⟨mem_edgeFinset.mpr hxy, ?_⟩
  cases hx : c x <;> cases hy : c y <;> simp_all

/-- The companion's triangle condition gives the neighborhood condition of Lemma 6. -/
theorem independentMarks_of_finset (G : SimpleGraph V) [DecidableRel G.Adj]
    {T : Finset (Sym2 V)} (h : graphIndependent G T) :
    IndependentMarks G (fromEdgeSet (T : Set (Sym2 V))) := by
  have sub : fromEdgeSet (T : Set (Sym2 V)) ≤ G :=
    fun _ _ he => mem_edgeFinset.mp (h.1 he.1)
  refine ⟨sub, ?_⟩
  intro u x y hx hy hxy
  have hone := h.2 u x y (sub hx) hxy (sub hy)
  have e₁ : s(u,x) ∈ ({s(u,x),s(x,y),s(u,y)} ∩ T : Finset _) :=
    mem_inter.mpr ⟨by simp, hx.1⟩
  have e₂ : s(u,y) ∈ ({s(u,x),s(x,y),s(u,y)} ∩ T : Finset _) :=
    mem_inter.mpr ⟨by simp, hy.1⟩
  have heq := card_le_one.mp hone _ e₁ _ e₂
  exact hxy.ne ((Sym2.mkEmbedding u).injective heq)

/-- A cut bound for each marking implies the inequality between graph optima. -/
theorem graph_bound_of_marked_cuts (G : SimpleGraph V) [DecidableRel G.Adj]
    (cuts : ∀ T : Finset (Sym2 V), T ⊆ G.edgeFinset →
      IndependentMarks G (fromEdgeSet (T : Set (Sym2 V))) →
      ∃ c : V → Bool, 4 * (T.card + (internal G.edgeFinset c).card) ≤ (Fintype.card V)^2) :
    4 * (alphaOne G + bipCost G) ≤ (Fintype.card V)^2 := by
  classical
  let family := G.edgeFinset.powerset.filter (graphIndependent G)
  have hi : graphIndependent G ∅ := by simp [graphIndependent]
  have hn : family.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), hi⟩⟩
  obtain ⟨T, hT, hm⟩ := exists_mem_eq_sup family hn Finset.card
  have hiT := (mem_filter.mp hT).2
  obtain ⟨c, hc⟩ := cuts T hiT.1 (independentMarks_of_finset G hiT)
  have ha : alphaOne G = T.card := hm
  rw [ha]
  have hb := bipCost_le_internal G c
  omega

#print axioms half_cut
#print axioms unmarked_cut
#print axioms bipCost_le_internal
#print axioms independentMarks_of_finset
#print axioms graph_bound_of_marked_cuts

end MarkedCut
