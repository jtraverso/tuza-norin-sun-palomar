module

public import Mathlib.Tactic
public import VertexReservations

@[expose] public section


namespace TuzaSplit.BlockSavings

open Finset

/-- A marked physical edge and the absence of any triangle containing it. -/
def Bare {V : Type*} (G : SimpleGraph V) (x y : V) : Prop :=
  G.Adj x y ∧ ∀ z, ¬ (G.Adj x z ∧ G.Adj y z)

section Graph
variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

theorem disjoint_links (Q : Finset V) {x y : V} (h : Bare G x y) :
    Disjoint (Q.filter (G.Adj x)) (Q.filter (G.Adj y)) := by
  apply Finset.disjoint_left.mpr
  intro z hx hy
  exact h.2 z ⟨(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2⟩

theorem marked_link (Q : Finset V)
    (clique : ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → G.Adj a b)
    {x a : V} (ha : a ∈ Q) (h : Bare G x a) :
    Q.filter (G.Adj x) = {a} := by
  ext b
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hb, hxb⟩
    by_contra hne
    exact h.2 b ⟨hxb, clique a ha b hb (Ne.symm hne)⟩
  · rintro rfl
    exact ⟨ha, h.1⟩
end Graph

/-- The six actual extensions of the cut on the four new vertices. -/
private def halves : Finset (Finset (Fin 4)) :=
  {{0,1}, {0,2}, {0,3}, {1,2}, {1,3}, {2,3}}

def inside (A S : Finset (Fin 4)) (side : Bool) : ℕ :=
  if side then (A ∩ S).card else (A \ S).card

theorem extension_sum : ∀ (A : Finset (Fin 4)) (side : Bool),
    (∑ S ∈ halves, inside A S side) = 3*A.card := by decide

theorem single_charge : ∀ (A : Finset (Fin 4)) (marked : Bool),
    (marked = true → A.card = 1) → A.card + 2*marked.toNat ≤ 4 := by decide

/- The two old endpoints of a triangle-free marked edge have disjoint
neighbourhoods on the clique. Twice their combined expected cost is ≤6. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem pair_charge : ∀ (A B : Finset (Fin 4)) (x y : Bool), Disjoint A B →
    (x = true → A.card = 1) → (y = true → B.card = 1) →
    A.card + B.card + 2*(x.toNat+y.toNat) ≤ 6 := by decide

/-- One balanced cut of the block satisfies the joint budget, with the old colours fixed. -/
theorem choose_extension {V : Type*} [DecidableEq V] (X : Finset V)
    (P : Finset (Finset V)) (N : V → Finset (Fin 4)) (mark cut : V → Bool)
    (hP : (↑P : Set (Finset V)).PairwiseDisjoint id)
    (hpair : ∀ R ∈ P, R.card = 2 ∧ R ⊆ X)
    (hlink : ∀ R ∈ P, ∀ x ∈ R, ∀ y ∈ R, x ≠ y → Disjoint (N x) (N y))
    (hmark : ∀ v ∈ X, mark v = true → (N v).card = 1) :
    ∃ S : Finset (Fin 4), S.card = 2 ∧
      (∑ x ∈ X, inside (N x) S (cut x)) + (∑ x ∈ X, (mark x).toNat) + P.card ≤ 2*X.card := by
  let U := P.biUnion id
  let price (x : V) := (N x).card+2*(mark x).toNat
  have hUX : U ⊆ X := by
    intro x hx
    obtain ⟨R,hR,hx⟩ := mem_biUnion.mp hx
    exact (hpair R hR).2 hx
  have hU : U.card = P.card*2 :=
    VertexReservations.card_vertices hP (fun R hR => (hpair R hR).1)
  have hpriceU : (∑ x ∈ U, price x) ≤ P.card*6 := by
    rw [show U = P.biUnion id from rfl, sum_biUnion hP]
    have hcharge : ∀ R ∈ P, (∑ x ∈ R, price x) ≤ 6 := by
      intro R hR
      obtain ⟨x,y,hne,rfl⟩ := card_eq_two.mp (hpair R hR).1
      have hx : x ∈ ({x,y} : Finset V) := by simp
      have hy : y ∈ ({x,y} : Finset V) := by simp
      have h := pair_charge (N x) (N y) (mark x) (mark y) (hlink _ hR x hx y hy hne)
        (hmark x ((hpair _ hR).2 hx)) (hmark y ((hpair _ hR).2 hy))
      rw [sum_pair hne]
      change (N x).card+2*(mark x).toNat+((N y).card+2*(mark y).toNat) ≤ 6
      omega
    calc
      _ ≤ ∑ _ ∈ P, (6 : ℕ) := sum_le_sum hcharge
      _ = _ := by simp
  have hpriceX : (∑ x ∈ X \ U, price x) ≤ (X \ U).card*4 := by
    calc
      _ ≤ ∑ _ ∈ X \ U, (4 : ℕ) := sum_le_sum (fun x hx =>
        single_charge (N x) (mark x) (hmark x (sdiff_subset hx)))
      _ = _ := by simp
  have hsplit : (∑ x ∈ X \ U, price x) + (∑ x ∈ U, price x) = ∑ x ∈ X, price x :=
    sum_sdiff hUX
  have hcard := card_sdiff_add_card_eq_card hUX
  have hsum : (∑ x ∈ X, (N x).card) + 2*(∑ x ∈ X, (mark x).toNat) + 2*P.card ≤ 4*X.card := by
    have ht : (∑ x ∈ X, price x)+2*P.card ≤ 4*X.card := by omega
    simpa only [price,sum_add_distrib,←mul_sum] using ht
  let cost (S : Finset (Fin 4)) := ∑ x ∈ X, inside (N x) S (cut x)
  obtain ⟨S,hS,hmin⟩ := exists_min_image halves cost (by decide)
  have htotal : (∑ T ∈ halves, cost T) = 3*(∑ x ∈ X, (N x).card) := by
    unfold cost
    rw [sum_comm]
    simp_rw [extension_sum]
    exact (mul_sum _ _ _).symm
  have hmin' := sum_le_sum (fun T hT => hmin T hT)
  have hsix : halves.card = 6 := by decide
  rw [htotal,sum_const,nsmul_eq_mul,hsix] at hmin'
  have hsize : ∀ S ∈ halves, (S : Finset (Fin 4)).card = 2 := by decide
  refine ⟨S,hsize S hS,?_⟩
  change cost S + (∑ x ∈ X, (mark x).toNat) + P.card ≤ 2*X.card
  omega

/-- m old vertices are kept fixed throughout the induction, including the
endpoints of s protected pairs. C counts internal edges plus marked edges. -/
theorem telescope (m s p : ℕ) (C : ℕ → ℤ)
    (hbase : 4*C 0 ≤ (m : ℤ)^2)
    (hstep : ∀ i < p, C (i+1) ≤ C i + 2 + 2*((m : ℤ)+4*i) - s) :
    4*C p ≤ ((m : ℤ)+4*p)^2 - 4*p*(s+2) := by
  induction p with
  | zero => simpa using hbase
  | succ p ih =>
    have h := ih (fun i hi => hstep i (by omega))
    have last := hstep p (by omega)
    push_cast
    nlinarith

#print axioms extension_sum
#print axioms disjoint_links
#print axioms marked_link
#print axioms single_charge
#print axioms pair_charge
#print axioms choose_extension
#print axioms telescope

end TuzaSplit.BlockSavings
