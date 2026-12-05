module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Factorial.Basic
public import ResidualGraph

public section

namespace TuzaSplit.ExplicitBound

open Finset
open scoped BigOperators

/-- Distinct invariant keys make representative orbits disjoint. Equality of
the total orbit mass with the number of labeled objects then gives coverage. -/
theorem catalogue_complete_of_orbit_mass {G Key : Type*} [Fintype G] [DecidableEq G]
    (representatives : Finset G) (orbit : G → Finset G) (key : G → Key)
    (invariant : ∀ H ∈ representatives, ∀ J ∈ orbit H, key J = key H)
    (distinct : Set.InjOn key (↑representatives : Set G))
    (mass : (∑ H ∈ representatives, (orbit H).card) = Fintype.card G) :
    ∀ J : G, ∃ H ∈ representatives, J ∈ orbit H := by
  have hdis : (↑representatives : Set G).PairwiseDisjoint orbit := by
    intro H hH I hI hne
    apply disjoint_left.mpr
    intro J hJH hJI
    apply hne
    apply distinct hH hI
    exact (invariant H hH J hJH).symm.trans (invariant I hI J hJI)
  have hall : representatives.biUnion orbit = univ := by
    apply eq_univ_of_card
    rw [card_biUnion hdis, mass]
  intro J
  exact mem_biUnion.mp (hall ▸ mem_univ J)

/-- There are 36 possible edges in a labeled graph on nine vertices. -/
theorem nine_mask_card : Fintype.card (Fin 36 → Bool) = 2 ^ 36 := by
  simp

private noncomputable def graphEdgeFinsets (V : Type*) [Fintype V] [DecidableEq V] :
    SimpleGraph V ≃ Finset {e : Sym2 V // ¬ e.IsDiag} := by
  classical
  refine ⟨fun G => univ.filter (fun e => e.1 ∈ G.edgeSet),
    fun S => SimpleGraph.fromEdgeSet (Subtype.val '' (S : Set {e : Sym2 V // ¬ e.IsDiag})), ?_, ?_⟩
  · intro G
    apply SimpleGraph.edgeSet_injective
    ext e
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, _⟩
      exact (mem_filter.mp hx).2
    · intro he
      have hd := G.not_isDiag_of_mem_edgeSet he
      exact ⟨⟨⟨e, hd⟩, mem_filter.mpr ⟨mem_univ _, he⟩, rfl⟩, hd⟩
  · intro S
    ext x
    simp only [mem_filter, mem_univ, true_and, SimpleGraph.edgeSet_fromEdgeSet,
      Set.mem_sdiff, Set.mem_image, mem_coe]
    constructor
    · rintro ⟨⟨y, hy, h⟩, _⟩
      exact Subtype.ext h ▸ hy
    · intro hx
      exact ⟨⟨x, hx, rfl⟩, x.2⟩

theorem labelled_graph_count (V : Type*) [Fintype V] [DecidableEq V] :
    Fintype.card (SimpleGraph V) = 2 ^ (Fintype.card V).choose 2 := by
  rw [Fintype.card_congr (graphEdgeFinsets V), Fintype.card_finset]
  congr 1
  exact (Fintype.card_subtype (fun e : Sym2 V => ¬ e.IsDiag)).trans
    TuzaSplit.ResidualGraph.card_cliqueEdges

open SimpleGraph

private theorem deletion_iso_iff {V W : Type*} {G G' : SimpleGraph V}
    (f : G ≃g G') (v : V) (H : SimpleGraph W) :
    Nonempty (G.induce {x | x ≠ v} ≃g H) ↔
    Nonempty (G'.induce {x | x ≠ f v} ≃g H) := by
  have h : Set.BijOn f {x | x ≠ v} {x | x ≠ f v} := by
    refine ⟨fun x hx e => hx (f.injective e), f.injective.injOn, ?_⟩
    intro x hx
    obtain ⟨y, rfl⟩ := f.surjective x
    exact ⟨y, fun e => hx (congrArg f e), rfl⟩
  exact ⟨fun ⟨q⟩ => ⟨q.comp (f.induce h).symm⟩, fun ⟨q⟩ => ⟨q.comp (f.induce h)⟩⟩

/-- Multiplicity of one card type in the vertex-deletion deck. -/
noncomputable def deletionCount {V W : Type*} [Fintype V]
    (G : SimpleGraph V) (H : SimpleGraph W) : ℕ := by
  classical
  exact (univ.filter fun v => Nonempty (G.induce {x | x ≠ v} ≃g H)).card

theorem deletionCount_iso {V W : Type*} [Fintype V] {G G' : SimpleGraph V}
    (f : G ≃g G') (H : SimpleGraph W) : deletionCount G H = deletionCount G' H := by
  classical
  let a := univ.filter fun v => Nonempty (G.induce {x | x ≠ v} ≃g H)
  let b := univ.filter fun v => Nonempty (G'.induce {x | x ≠ v} ≃g H)
  have h : a.map f.toEquiv.toEmbedding = b := by
    ext w
    obtain ⟨v, rfl⟩ := f.surjective w
    change f.toEquiv.toEmbedding v ∈ a.map f.toEquiv.toEmbedding ↔ f v ∈ b
    rw [mem_map']
    simpa only [a, b, mem_filter, mem_univ, true_and] using deletion_iso_iff f v H
  change a.card = b.card
  rw [← h, card_map]

noncomputable def relabelingClass {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) : Finset (SimpleGraph V) := by
  classical
  exact univ.filter fun J => Nonempty (J ≃g H)

theorem mem_relabelingClass {V : Type*} [Fintype V] [DecidableEq V]
    {H J : SimpleGraph V} : J ∈ relabelingClass H ↔ Nonempty (J ≃g H) := by
  classical
  simp [relabelingClass]

/-- A representative list covers the labeled graphs if its deletion keys
are distinct and its verified orbit sizes sum to the size of the universe. -/
theorem graph_catalogue_complete {V W Card : Type*} [Fintype V] [DecidableEq V]
    (representatives : Finset (SimpleGraph V)) (cardType : Card → SimpleGraph W)
    (distinct : Set.InjOn (fun J i => deletionCount J (cardType i))
      (↑representatives : Set (SimpleGraph V)))
    (mass : (∑ H ∈ representatives, (relabelingClass H).card) =
      2 ^ (Fintype.card V).choose 2) :
    ∀ J : SimpleGraph V, ∃ H ∈ representatives, Nonempty (J ≃g H) := by
  classical
  have invariant H (_ : H ∈ representatives) J (hJ : J ∈ relabelingClass H) :
      (fun i => deletionCount J (cardType i)) = fun i => deletionCount H (cardType i) := by
    obtain ⟨f⟩ := mem_relabelingClass.mp hJ
    funext i
    exact deletionCount_iso f _
  intro J
  obtain ⟨H, hH, hJ⟩ := catalogue_complete_of_orbit_mass representatives relabelingClass
    (fun G i => deletionCount G (cardType i)) invariant distinct
    (mass.trans (labelled_graph_count V).symm) J
  exact ⟨H, hH, mem_relabelingClass.mp hJ⟩

def compositions : ℕ → List (List ℕ)
  | 0 => [[]]
  | n+1 => (compositions n).flatMap fun
    | [] => [[1]]
    | a :: tail => [1 :: a :: tail, (a+1) :: tail]

def cyclePartitions (n : ℕ) : List (List ℕ) :=
  (compositions n).filter fun p => (p.zip p.tail).all fun (a,b) => decide (a ≤ b)

/-- The off-diagonal double sum counts each pair of vertex cycles twice. -/
def pairCycles (p : List ℕ) : ℕ :=
  (p.map (fun a => a / 2)).sum +
    ((p.map (fun a => (p.map (Nat.gcd a)).sum)).sum - p.sum) / 2

def permutationCycleMass (p : List ℕ) : ℕ :=
  let centralizer := p.prod * (p.eraseDups.map fun l => (p.count l).factorial).prod
  p.sum.factorial / centralizer * 2 ^ pairCycles p

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
/-- The numerical evaluation of the cycle-type expression for nine positions. -/
theorem nine_cycle_mass : ((cyclePartitions 9).map permutationCycleMass).sum =
    (9 : ℕ).factorial * 274668 := by
  decide

#print axioms catalogue_complete_of_orbit_mass
#print axioms nine_mask_card
#print axioms labelled_graph_count
#print axioms deletionCount_iso
#print axioms graph_catalogue_complete
#print axioms nine_cycle_mass

end TuzaSplit.ExplicitBound

