module

public import Entropy59JointTests
public import Entropy59TagAreas

@[expose] public section


namespace TuzaSplit.Entropy59Start

open Finset WeakCutPartition FoxEqualChunks Entropy59JointTests
open Entropy59TagAreas Entropy93

set_option exponentiation.threshold 1200 in
theorem order_guard : 1500000000000 ≤ twr 59 ∧ 10^6*2^41 ≤ twr 59 := by
  have h := count_budget_59 (fun _ => 1) (by decide) (fun _ => Nat.one_le_two_pow)
    0 (by decide)
  change 2^600*2^369*1^3 ≤ twr 59 at h
  exact ⟨(by decide : 1500000000000 ≤ 2^600*2^369*1^3).trans h,
    (by decide : 10^6*2^41 ≤ 2^600*2^369*1^3).trans h⟩

private def omitted (i j : Fin 3) : Fin 3 := if i=1 then 0 else if j=2 then 1 else 2

/-- The starting partition refines precisely the part and the cyclic shift of
each vertex. Its potential dominates the already bounded initial potential. -/
theorem balanced_start {V : Type*} [Fintype V] {L M : ℕ} [NeZero L]
    (hL : L = 2*M) (hM : M < 14*scale)
    (hn : 10^6*2^41 ≤ Fintype.card (Fin 3 × V × ZMod L))
    (W : Entropy59TagAreas.Sites V L → ℝ) (hw : ∀ s, 0 ≤ W s) :
    ∃ (k m : ℕ) (X : Finset (Fin 3 × V × ZMod L)) (color : (Fin 3 × V × ZMod L) → Fin k)
      (sideOf : Fin k → Fin 3),
      Balanced k color m X ∧ k ≤ 2^102 ∧ (∀ v, sideOf (color v) = v.1) ∧
      potential W Prod.fst ≤ potential W (fun s => (color (endpoints s).1,color (endpoints s).2)) := by
  classical
  let old (v : Fin 3 × V × ZMod L) := (v.1,v.2.2)
  have pos : 0 < Fintype.card (Fin 3 × ZMod L) := Fintype.card_pos
  obtain ⟨m,hm,hch,hex,hk⟩ := rebalance59 old hn pos
  let C := Blocks old m ⊕ (Fin 3 × ZMod L)
  let k := Fintype.card C
  let c := recolor old m
  let back (a : Fin k) : Fin 3 × ZMod L := ((Fintype.equivFin C).symm a).elim Sigma.fst id
  have parent (v : Fin 3 × V × ZMod L) : back (c v) = old v := by
    simpa only [back,c,recolor,C,Equiv.symm_apply_apply] using refines old m v
  let siteColor (s : Entropy59TagAreas.Sites V L) := (c (endpoints s).1,c (endpoints s).2)
  let prior (s : Fin k × Fin k) : Fin 3 × ZMod L × ZMod L :=
    (omitted (back s.1).1 (back s.2).1,(back s.1).2,(back s.2).2)
  have comp : prior ∘ siteColor = Prod.fst := by
    funext s
    rcases s with ⟨⟨r,u,v⟩,x,y⟩
    have omit_eq := (by decide : ∀ i : Fin 3, omitted (ends i).1 (ends i).2=i) r
    simp only [Function.comp_apply,prior,siteColor,parent,old,endpoints,omit_eq]
  refine ⟨k,m,_,c,(fun a => (back a).1),balanced_label old m hm (by omega) hch hex,?_,
    (fun v => congrArg Prod.fst (parent v)),?_⟩
  · change Fintype.card C ≤ _
    rw [Fintype.card_sum]
    apply hk.le.trans
    simp only [Fintype.card_prod,Fintype.card_fin,ZMod.card,hL]
    norm_num [scale] at hM ⊢
    omega
  · change potential W Prod.fst ≤ potential W siteColor
    rw [←comp, ← sub_nonneg, ← potential_add]
    exact sum_nonneg fun i _ => increment_nonneg W hw siteColor prior i

#print axioms balanced_start

end TuzaSplit.Entropy59Start
