module

public import Entropy59Exceptions
public import Entropy93Lift
public import CyclicPriceAuxiliary

@[expose] public section


namespace TuzaSplit.Entropy59ReferenceLift

open Finset Entropy59Exceptions Entropy93 CyclicPriceProjection
open scoped Sym2

variable {V : Type*} {L : ℕ} [DecidableEq V]

abbrev Index (F : Finset (Finset (Sym2 V))) (L : ℕ) :=
  ↥F × (Equiv.Perm (Fin 3) × ZMod L)

/-- The first coordinate is the physical part. The other two are the
permuted original vertex and its cyclic translate by the adjusted prices. -/
def point (a : Fin 3 ↪ V) (price : Sym2 V → ℕ) (u : Equiv.Perm (Fin 3) × ZMod L) :
    Fin 3 ↪ (Fin 3 × V × ZMod L) where
  toFun i := (i,a (u.1 i),
    ![u.2, u.2 + (price s(a (u.1 0),a (u.1 1)) : ℕ),
      u.2 + (price s(a (u.1 0),a (u.1 1)) + price s(a (u.1 1),a (u.1 2)) : ℕ)] i)
  inj' _ _ h := congrArg Prod.fst h

def reference (F : Finset (Finset (Sym2 V))) (a : Finset (Sym2 V) → Fin 3 ↪ V)
    (price : Finset (Sym2 V) → Sym2 V → ℕ) (t : Index F L) :
    Fin 3 ↪ (Fin 3 × V × ZMod L) := point (a t.1) (price t.1) t.2

def weight (F : Finset (Finset (Sym2 V))) (w : Finset (Sym2 V) → ℝ)
    (t : Index F L) : ℝ := w t.1

private theorem uses_iff {B T : Type*} [DecidableEq B] (a : T → Fin 3 ↪ B) (t : T)
    (q : B × B) : Uses a t q ↔ s(q.1,q.2) ∈ SplitResidual.pure (a t 0) (a t 1) (a t 2) := by
  constructor
  · rintro ⟨i,j,hij,hi,hj⟩
    rw [← hi,← hj]
    fin_cases i <;> fin_cases j <;> simp_all [SplitResidual.pure]
  · intro h
    simp only [SplitResidual.pure,mem_insert,mem_singleton,Sym2.eq_iff] at h
    rcases h with (⟨ha,hb⟩ | ⟨ha,hb⟩) | (⟨ha,hb⟩ | ⟨ha,hb⟩) | (⟨ha,hb⟩ | ⟨ha,hb⟩)
    · exact ⟨0,1,by decide,ha.symm,hb.symm⟩
    · exact ⟨1,0,by decide,ha.symm,hb.symm⟩
    · exact ⟨0,2,by decide,ha.symm,hb.symm⟩
    · exact ⟨2,0,by decide,ha.symm,hb.symm⟩
    · exact ⟨1,2,by decide,ha.symm,hb.symm⟩
    · exact ⟨2,1,by decide,ha.symm,hb.symm⟩

theorem reference_uses (F : Finset (Finset (Sym2 V))) (a : Finset (Sym2 V) → Fin 3 ↪ V)
    (price : Finset (Sym2 V) → Sym2 V → ℕ) (t : Index F L)
    (q : (Fin 3 × V × ZMod L) × (Fin 3 × V × ZMod L)) :
    Uses (reference F a price) t q ↔ s(q.1,q.2) ∈ orderedShift (a t.1) (price t.1) t.2 := by
  rw [uses_iff]
  rfl

omit [DecidableEq V] in
theorem reference_mass [NeZero L] (F : Finset (Finset (Sym2 V))) (w : Finset (Sym2 V) → ℝ) :
    (∑ t : Index F L, weight F w t) = 6*(L:ℝ)*(∑ T ∈ F, w T) := by
  classical
  rw [Fintype.sum_prod_type]
  simp only [weight,sum_const,card_univ,Fintype.card_prod,Fintype.card_perm,Fintype.card_fin,
    ZMod.card,show Nat.factorial 3 = 6 by decide,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,
    mul_sum]
  exact sum_coe_sort F (fun T => 6*(L:ℝ)*w T)

theorem reference_load [NeZero L] (F : Finset (Finset (Sym2 V))) (w : Finset (Sym2 V) → ℝ)
    (a : Finset (Sym2 V) → Fin 3 ↪ V) (price : Finset (Sym2 V) → Sym2 V → ℕ)
    (hw : ∀ T ∈ F, 0 ≤ w T)
    (hload : ∀ e : Sym2 V, (∑ T ∈ F with e ∈ T, w T) ≤ 1)
    (hp : ∀ T ∈ F, ∀ i j : Fin 3, i ≠ j → s(a T i,a T j) ∈ T)
    (q : (Fin 3 × V × ZMod L) × (Fin 3 × V × ZMod L)) :
    edgeLoad (reference F a price) (weight F w) q ≤ 1 := by
  classical
  have H := (ordered_lift_load_unit F w a price hw hload hp s(q.1,q.2)).2
  apply le_trans (le_of_eq ?_) H
  unfold edgeLoad liftLoad
  rw [Fintype.sum_prod_type]
  simp only [reference_uses,weight]
  simp_rw [←sum_filter]
  simp
  exact sum_attach F (fun T =>
    ((univ.filter (fun u : Equiv.Perm (Fin 3) × ZMod L =>
      s(q.1,q.2) ∈ orderedShift (a T) (price T) u)).card : ℝ)*w T)

#print axioms reference_uses
#print axioms reference_mass
#print axioms reference_load

omit [DecidableEq V] in
/-- Increasing the integer prices only removes edges of the cyclic auxiliary.
This permits the displacement of each reference triangle to use its own
adjusted prices in the same ambient graph. -/
theorem auxiliary_antitone (E : Finset (Sym2 V)) (p p' : Sym2 V → ℕ) (q : ℕ)
    (hprice : ∀ e ∈ E, p e ≤ p' e) :
    auxiliary (L := L) E p' q ≤ auxiliary E p q := by
  intro u v h
  have forward (a b : Fin 3 × V × ZMod L) (h : a.1 < b.1)
      (he : s(a.2.1,b.2.1) ∈ E)
      (hd : if a.1 = 0 ∧ b.1 = 2 then (b.2.2-a.2.2).val + p' s(a.2.1,b.2.1) ≤ q
        else p' s(a.2.1,b.2.1) ≤ (b.2.2-a.2.2).val ∧ (b.2.2-a.2.2).val ≤ q) :
      (auxiliary E p q).Adj a b := by
    apply Or.inl
    refine ⟨h,he,?_⟩
    have m := hprice _ he
    by_cases hc : a.1 = 0 ∧ b.1 = 2
    · rw [ite_eq_left hc] at hd ⊢
      omega
    · rw [ite_eq_right hc] at hd ⊢
      exact ⟨m.trans hd.1,hd.2⟩
  rcases h with ⟨h,he,hd⟩ | ⟨h,he,hd⟩
  · exact forward u v h he hd
  · exact (auxiliary E p q).adj_symm (forward v u h he hd)

/-- Every vertex pair used by the reference packing is an edge of the
one common cyclic auxiliary, for triangle-dependent adjusted prices. -/
theorem reference_support [Fintype V] [NeZero L] (F : Finset (Finset (Sym2 V)))
    (a : Finset (Sym2 V) → Fin 3 ↪ V) (p : Sym2 V → ℕ)
    (adj : Finset (Sym2 V) → Sym2 V → ℕ) (E : Finset (Sym2 V)) (q : ℕ)
    (hL : 2*q < L) (hE : ∀ T ∈ F, ∀ i j : Fin 3, i ≠ j → s(a T i,a T j) ∈ E)
    (hmono : ∀ T ∈ F, ∀ e ∈ E, p e ≤ adj T e)
    (hs : ∀ T ∈ F, ∀ σ : Equiv.Perm (Fin 3),
      adj T s(a T (σ 0),a T (σ 1)) + adj T s(a T (σ 1),a T (σ 2)) +
      adj T s(a T (σ 0),a T (σ 2)) ≤ q)
    (t : Index F L) (x y)
    (hu : Uses (reference F a adj) t (x,y)) : (auxiliary E p q).Adj x y := by
  rcases t with ⟨⟨T,hT⟩,σ,b⟩
  have hm := (reference_uses F a adj (⟨⟨T,hT⟩,σ,b⟩ : Index F L) (x,y)).mp hu
  have haux := auxiliary_shift E (adj T) hL (a T (σ 0)) (a T (σ 1)) (a T (σ 2))
    (hE T hT _ _ (fun hh => (by decide : (0 : Fin 3) ≠ 1) (σ.injective hh)))
    (hE T hT _ _ (fun hh => (by decide : (0 : Fin 3) ≠ 2) (σ.injective hh)))
    (hE T hT _ _ (fun hh => (by decide : (1 : Fin 3) ≠ 2) (σ.injective hh)))
    (hs T hT σ) b
  exact auxiliary_antitone E p (adj T) q (hmono T hT) (SimpleGraph.mem_edgeFinset.mp (haux hm))

#print axioms reference_support

/-- The balancing and filtering lemmas act directly on the cyclic reference
family. The budget is expressed as a fraction of its physical total mass. -/
theorem surviving_reference_mass {I : Type*} [Fintype V] [Fintype I] [DecidableEq I]
    [NeZero L] (F : Finset (Finset (Sym2 V))) (w : Finset (Sym2 V) → ℝ)
    (a : Finset (Sym2 V) → Fin 3 ↪ V) (price : Finset (Sym2 V) → Sym2 V → ℕ)
    (old : (Fin 3 × V × ZMod L) → I)
    (hw : ∀ T ∈ F, 0 ≤ w T)
    (hload : ∀ e : Sym2 V, (∑ T ∈ F with e ∈ T, w T) ≤ 1)
    (hpoints : ∀ T ∈ F, ∀ i j : Fin 3, i ≠ j → s(a T i,a T j) ∈ T)
    (hN : 10^6*2^41 ≤ Fintype.card (Fin 3 × V × ZMod L)) (hk : 0 < Fintype.card I)
    (hp : 1/(2:ℝ)^41 ≤ 6*(L:ℝ)*(∑ T ∈ F, w T)/(Fintype.card (Fin 3 × V × ZMod L):ℝ)^2) :
    let p := 6*(L:ℝ)*(∑ T ∈ F, w T)/(Fintype.card (Fin 3 × V × ZMod L):ℝ)^2
    ∃ m : ℕ, 0 < m ∧
      Fintype.card (FoxEqualChunks.Blocks old m) + Fintype.card I < 2^63*Fintype.card I ∧
      (1-3/10^6)*(6*(L:ℝ)*(∑ T ∈ F, w T)) ≤
        ∑ t ∈ survivingSet (reference F a price) (weight F w)
          (FoxEqualChunks.label old m) (exceptionSet old m) (p/10^6), weight F w t := by
  intro p
  have hn : 0 < Fintype.card (Fin 3 × V × ZMod L) := by omega
  have hn' : (Fintype.card (Fin 3 × V × ZMod L):ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hmass : p*(Fintype.card (Fin 3 × V × ZMod L):ℝ)^2 =
      6*(L:ℝ)*(∑ T ∈ F, w T) := div_mul_cancel₀ _ (pow_ne_zero _ hn')
  have h := rebalanced_surviving_mass (reference F a price) (weight F w) old p hp hN hk
    (fun t => hw _ t.1.property) (reference_load F w a price hw hload hpoints)
    ((reference_mass (L := L) F w).trans hmass.symm)
  simpa only [mul_assoc (1-3/10^6) p,hmass] using h

#print axioms surviving_reference_mass

end TuzaSplit.Entropy59ReferenceLift
