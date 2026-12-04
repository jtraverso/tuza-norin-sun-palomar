module

public import CyclicPriceRemoval

@[expose] public section


namespace TuzaSplit.CyclicPriceProjection

open Finset SimpleGraph
open scoped Sym2

variable {L : ℕ} {V : Type*} [DecidableEq V]

private def forwardPrice (E : Finset (Sym2 V)) (price : Sym2 V → ℕ) (q : ℕ)
    (u v : Fin 3 × V × ZMod L) : Prop :=
  let e := s(u.2.1,v.2.1)
  let d := (v.2.2-u.2.2).val
  u.1 < v.1 ∧ e ∈ E ∧
    if u.1 = 0 ∧ v.1 = 2 then d+price e ≤ q else price e ≤ d ∧ d ≤ q

def auxiliary (E : Finset (Sym2 V)) (price : Sym2 V → ℕ) (q : ℕ) :
    SimpleGraph (Fin 3 × V × ZMod L) where
  Adj u v := forwardPrice E price q u v ∨ forwardPrice E price q v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => (lt_irrefl u.1) (h.elim And.left And.left)⟩

instance (E : Finset (Sym2 V)) (price : Sym2 V → ℕ) (q : ℕ) :
    DecidableRel (auxiliary (L := L) E price q).Adj :=
  fun a b => by unfold auxiliary forwardPrice; infer_instance

omit [DecidableEq V] in
theorem auxiliary_projection (E : Finset (Sym2 V)) (price : Sym2 V → ℕ) (q : ℕ)
    (u v : Fin 3 × V × ZMod L) (h : (auxiliary E price q).Adj u v) : s(u.2.1,v.2.1) ∈ E := by
  rcases h with h | h
  · exact h.2.1
  · rw [Sym2.eq_swap]
    exact h.2.1

theorem auxiliary_shift [Fintype V] [NeZero L] (E : Finset (Sym2 V))
    (price : Sym2 V → ℕ) {q : ℕ} (hL : 2*q < L)
    (a b c : V) (hab : s(a,b) ∈ E) (hac : s(a,c) ∈ E) (hbc : s(b,c) ∈ E)
    (h : price s(a,b)+price s(b,c)+price s(a,c) ≤ q) (t : ZMod L) :
    shifted a b c (price s(a,b)) (price s(b,c)) t ⊆ (auxiliary E price q).edgeFinset := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := shift_accepted hL h t
  intro e he
  simp only [shifted,SplitResidual.pure,mem_insert,mem_singleton] at he
  rcases he with rfl | rfl | rfl <;> apply mem_edgeFinset.mpr <;> apply Or.inl
  · exact ⟨show (0 : Fin 3) < 1 by decide,hab,by simpa using And.intro h1 h2⟩
  · exact ⟨show (0 : Fin 3) < 2 by decide,hac,by simpa using h5⟩
  · exact ⟨show (1 : Fin 3) < 2 by decide,hbc,by simpa using And.intro h3 h4⟩

omit [DecidableEq V] in
theorem auxiliary_triangle_price (E : Finset (Sym2 V)) (price : Sym2 V → ℕ)
    {q : ℕ} (hL : 2*q < L) (a b c : V) (x y z : ZMod L)
    (h1 : (auxiliary E price q).Adj (0,a,x) (1,b,y))
    (h2 : (auxiliary E price q).Adj (1,b,y) (2,c,z))
    (h3 : (auxiliary E price q).Adj (0,a,x) (2,c,z)) :
    price s(a,b)+price s(b,c)+price s(a,c) ≤ q := by
  rcases h1 with h1 | h1
  · rcases h2 with h2 | h2
    · rcases h3 with h3 | h3
      · have p1 : price s(a,b) ≤ (y-x).val ∧ (y-x).val ≤ q := by
          simpa using h1.2.2
        have p2 : price s(b,c) ≤ (z-y).val ∧ (z-y).val ≤ q := by
          simpa using h2.2.2
        have p3 : (z-x).val+price s(a,c) ≤ q := by simpa using h3.2.2
        exact accepted_price hL ⟨p1.1,p1.2,p2.1,p2.2,p3⟩
      · exact ((by decide : ¬(2 : Fin 3) < 0) h3.1).elim
    · exact ((by decide : ¬(2 : Fin 3) < 1) h2.1).elim
  · exact ((by decide : ¬(1 : Fin 3) < 0) h1.1).elim

/-- The low-price representatives are built by the auxiliary itself. -/
theorem repair_auxiliary [Fintype V] [NeZero L]
    (E : Finset (Sym2 V)) (price : Sym2 V → ℕ) {q : ℕ} (hL : 2*q < L)
    (η : ℝ) (hn : (((auxiliary (L := L) E price q).cliqueFinset 3).card : ℝ) <
      triangleRemovalBound η * (Fintype.card (Fin 3 × V × ZMod L) : ℝ)^3)
    (k : ℝ) (hk : 0 ≤ k) (z : Sym2 V → ℝ) (hz : ∀ e ∈ E, 0 ≤ z e)
    (triangles : Finset (Sym2 V) → Prop) (htri : ∀ T, triangles T → T ⊆ E)
    (hprice : ∀ T, triangles T → (1 ≤ k*(∑ e ∈ T, z e)) ∨
      ∃ a : Fin 3 ↪ V, (∀ i j : Fin 3, i ≠ j → s(a i,a j) ∈ T) ∧
      ∀ p : Equiv.Perm (Fin 3),
        price s(a (p 0),a (p 1))+price s(a (p 1),a (p 2))+price s(a (p 0),a (p 2)) ≤ q) :
    ∃ z' : Sym2 V → ℝ, (∀ e ∈ E, 0 ≤ z' e) ∧
      (∀ T, triangles T → 1 ≤ ∑ e ∈ T, z' e) ∧
      (∑ e ∈ E, z' e) <
        k*(∑ e ∈ E, z e)+η*(Fintype.card (Fin 3 × V × ZMod L) : ℝ)^2/(6*L) := by
  have hE : ∀ e ∈ (auxiliary (L := L) E price q).edgeFinset, forgetPart e ∈ E := by
    intro e
    induction e using Sym2.inductionOn with
    | _ u v =>
      intro he
      exact auxiliary_projection E price q u v (mem_edgeFinset.mp he)
  apply repair_of_triangle_count η hn E hE k hk z hz triangles htri price
  intro T hT
  rcases hprice T hT with h | ⟨a,ha,hp⟩
  · exact Or.inl h
  · refine Or.inr ⟨a,ha,?_⟩
    intro u
    have he {i j : Fin 3} (hij : i ≠ j) : s(a (u.1 i),a (u.1 j)) ∈ E :=
      htri T hT (ha _ _ (fun h => hij (u.1.injective h)))
    exact auxiliary_shift E price hL _ _ _ (he (by decide)) (he (by decide))
      (he (by decide)) (hp u.1) u.2

#print axioms auxiliary_shift
#print axioms auxiliary_triangle_price
#print axioms repair_auxiliary

end TuzaSplit.CyclicPriceProjection
