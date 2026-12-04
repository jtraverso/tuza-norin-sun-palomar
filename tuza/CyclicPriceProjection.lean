module

public import SplitResidual
public import Mathlib.Data.ZMod.Basic

@[expose] public section


namespace TuzaSplit.CyclicPriceProjection

open Finset
open scoped Sym2

section Projection

variable {A B I : Type*} [DecidableEq A] [DecidableEq B] [Fintype I]

def multiplicity (D : Finset A) (project : A → B) (e : B) : ℕ :=
  (D.filter fun a => project a = e).card

omit [DecidableEq A] in
theorem multiplicity_sum (D : Finset A) (project : A → B) (E : Finset B)
    (hE : ∀ a ∈ D, project a ∈ E) :
    (∑ e ∈ E, multiplicity D project e) = D.card := by
  unfold multiplicity
  rw [sum_card_fiberwise_eq_card_filter, filter_eq_self.mpr hE]

/-- A single deletion set must pay once for each disjoint representative. -/
theorem hits_multiplicity (D : Finset A) (project : A → B) (T : Finset B)
    (copy : I → Finset A) (hdis : Pairwise fun i j => Disjoint (copy i) (copy j))
    (hproj : ∀ i, ∀ a ∈ copy i, project a ∈ T)
    (hhit : ∀ i, ∃ a ∈ copy i, a ∈ D) :
    Fintype.card I ≤ ∑ e ∈ T, multiplicity D project e := by
  classical
  choose hit hhC hhD using hhit
  have hinj : Function.Injective hit := by
    intro i j he
    by_contra h
    exact Finset.disjoint_left.mp (hdis h) (hhC i) (he.symm ▸ hhC j)
  have hsub : (univ.image hit) ⊆ D.filter (fun a => project a ∈ T) := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact mem_filter.mpr ⟨hhD i,hproj i _ (hhC i)⟩
  unfold multiplicity
  rw [sum_card_fiberwise_eq_card_filter]
  have hc := card_le_card hsub
  rwa [card_image_of_injective _ hinj,card_univ] at hc

omit [DecidableEq B] in
theorem cap_keeps_cover (T : Finset B) (f : B → ℝ)
    (hpos : ∀ e ∈ T, 0 ≤ f e) (hcover : 1 ≤ ∑ e ∈ T, f e) :
    1 ≤ ∑ e ∈ T, min 1 (f e) := by
  by_cases hx : ∃ e ∈ T, 1 ≤ f e
  · obtain ⟨e,he,hf⟩ := hx
    have h := single_le_sum (f := fun e => min 1 (f e))
      (fun b hb => le_min (by norm_num) (hpos b hb)) he
    rwa [min_eq_left hf] at h
  · rw [sum_congr rfl (fun e he => min_eq_right (le_of_not_ge (fun h => hx ⟨e,he,h⟩)))]
    exact hcover

omit [DecidableEq A] in
/-- Rescaling the unpenalized prices and adding fractional deletion credits
produces a genuine cover. The projection is charged only once in total. -/
theorem repair_price (D : Finset A) (project : A → B) (E : Finset B)
    (hE : ∀ a ∈ D, project a ∈ E) (L k : ℝ) (hL : 0 < L) (hk : 0 ≤ k)
    (z : B → ℝ) (hz : ∀ e ∈ E, 0 ≤ z e)
    (triangles : Finset B → Prop)
    (htri : ∀ T, triangles T → T ⊆ E)
    (hpay : ∀ T, triangles T → (1 ≤ k*(∑ e ∈ T, z e)) ∨
      L ≤ ∑ e ∈ T, (multiplicity D project e : ℝ)) :
    ∃ z' : B → ℝ, (∀ e ∈ E, 0 ≤ z' e) ∧
      (∀ T, triangles T → 1 ≤ ∑ e ∈ T, z' e) ∧
      (∑ e ∈ E, z' e) ≤ k*(∑ e ∈ E, z e)+(D.card : ℝ)/L := by
  let f (e : B) := k*z e+(multiplicity D project e : ℝ)/L
  have hn (e : B) (he : e ∈ E) : 0 ≤ f e :=
    add_nonneg (mul_nonneg hk (hz e he)) (div_nonneg (Nat.cast_nonneg _) hL.le)
  have budget (T : Finset B) : (∑ e ∈ T, f e) =
      k*(∑ e ∈ T, z e)+(∑ e ∈ T, (multiplicity D project e : ℝ))/L := by
    simp only [f,sum_add_distrib,mul_sum,sum_div]
  refine ⟨fun e => min 1 (f e), fun e he => le_min (by norm_num) (hn e he),?_,?_⟩
  · intro T hT
    apply cap_keeps_cover T f (fun e he => hn e (htri T hT he))
    rw [budget T]
    rcases hpay T hT with hzT | hC
    · exact hzT.trans (le_add_of_nonneg_right (by positivity))
    · have h : 1 ≤ (∑ e ∈ T, (multiplicity D project e : ℝ))/L := by
        apply (le_div_iff₀ hL).mpr
        simpa using hC
      exact h.trans (le_add_of_nonneg_left
        (mul_nonneg hk (sum_nonneg (fun e he => hz e (htri T hT he)))))
  · calc
      _ ≤ ∑ e ∈ E, f e := sum_le_sum (fun _ _ => min_le_right _ _)
      _ = _ := by rw [budget E,←Nat.cast_sum,multiplicity_sum D project E hE]

end Projection

section Cyclic

variable {L : ℕ} {V : Type*} [DecidableEq V]

def accepted (q i j k : ℕ) (x y z : ZMod L) : Prop :=
  i ≤ (y-x).val ∧ (y-x).val ≤ q ∧
  j ≤ (z-y).val ∧ (z-y).val ≤ q ∧
  (z-x).val + k ≤ q

/-- No wraparound occurs in an accepted auxiliary triangle. -/
theorem accepted_price {q i j k : ℕ} (hL : 2*q < L) {x y z : ZMod L}
    (h : accepted q i j k x y z) : i+j+k ≤ q := by
  obtain ⟨hi,h1,hj,h2,h3⟩ := h
  have hlt : (y-x).val+(z-y).val < L := by omega
  have hsum : (y-x)+(z-y) = z-x := by ring
  have hval := ZMod.val_add_of_lt hlt
  rw [hsum] at hval
  omega

theorem shift_accepted {q i j k : ℕ} (hL : 2*q < L) (h : i+j+k ≤ q)
    (t : ZMod L) : accepted q i j k t (t+i) (t+(i+j : ℕ)) := by
  have hi : ((t+(i : ZMod L))-t).val = i := by
    rw [add_sub_cancel_left]
    exact ZMod.val_natCast_of_lt (by omega)
  have hj : ((t+((i+j : ℕ) : ZMod L))-(t+i)).val = j := by
    rw [Nat.cast_add,←add_assoc,add_sub_cancel_left]
    exact ZMod.val_natCast_of_lt (by omega)
  have hk : ((t+((i+j : ℕ) : ZMod L))-t).val = i+j := by
    rw [add_sub_cancel_left]
    exact ZMod.val_natCast_of_lt (by omega)
  unfold accepted
  rw [hi,hj,hk]
  exact ⟨le_rfl,by omega,le_rfl,by omega,h⟩

def shifted (a b c : V) (i j : ℕ) (t : ZMod L) :
    Finset (Sym2 (Fin 3 × V × ZMod L)) :=
  SplitResidual.pure (0,a,t) (1,b,t+i) (2,c,t+(i+j : ℕ))

def forgetPart (e : Sym2 (Fin 3 × V × ZMod L)) : Sym2 V :=
  e.map (fun x => x.2.1)

theorem shifted_disjoint (a b c : V) (i j : ℕ) :
    Pairwise (fun t u : ZMod L => Disjoint (shifted a b c i j t) (shifted a b c i j u)) := by
  intro t u hne
  refine Finset.disjoint_left.mpr ?_
  intro e ht hu
  simp only [shifted,SplitResidual.pure,mem_insert,mem_singleton] at ht hu
  rcases ht with rfl | rfl | rfl <;>
    rcases hu with h | h | h <;>
    simp [hne] at h

theorem shifted_projects (a b c : V) (i j : ℕ) (t : ZMod L) (e)
    (he : e ∈ shifted a b c i j t) : forgetPart e ∈ SplitResidual.pure a b c := by
  simp only [shifted,SplitResidual.pure,mem_insert,mem_singleton] at he
  rcases he with rfl | rfl | rfl <;> simp [forgetPart, SplitResidual.pure]

theorem cyclic_deletions_pay [NeZero L] (a b c : V) (i j : ℕ)
    (D : Finset (Sym2 (Fin 3 × V × ZMod L)))
    (hhit : ∀ t : ZMod L, ∃ e ∈ shifted a b c i j t, e ∈ D) :
    L ≤ ∑ e ∈ SplitResidual.pure a b c, multiplicity D forgetPart e := by
  have h := hits_multiplicity D forgetPart (SplitResidual.pure a b c)
    (shifted a b c i j) (shifted_disjoint a b c i j) (shifted_projects a b c i j) hhit
  simpa only [ZMod.card] using h

end Cyclic

#print axioms repair_price
#print axioms accepted_price
#print axioms shift_accepted
#print axioms cyclic_deletions_pay

end TuzaSplit.CyclicPriceProjection
