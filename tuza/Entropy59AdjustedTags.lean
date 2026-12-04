module

public import CyclicPriceOrders
public import Entropy93Prices

@[expose] public section


namespace TuzaSplit.Entropy93

open Finset
open scoped Sym2

/-- Allocate the integer slack of one triangle to a single physical edge.
The resulting tags can be used in all six orders of the same triangle. -/
noncomputable def adjusted {E : Type*} [DecidableEq E] (T : Finset E) (p : E → ℕ) (q : ℕ)
    (e : E) := p e + if h : T.Nonempty then (if e = h.choose then q-∑ f ∈ T, p f else 0) else 0

theorem adjusted_ge {E : Type*} [DecidableEq E] (T : Finset E) (p : E → ℕ) (q : ℕ) (e : E) :
    p e ≤ adjusted T p q e := by unfold adjusted; omega

theorem adjusted_total {E : Type*} [DecidableEq E] (T : Finset E) (p : E → ℕ) (q : ℕ)
    (hne : T.Nonempty) (hp : ∑ e ∈ T, p e ≤ q) : ∑ e ∈ T, adjusted T p q e = q := by
  classical
  simp only [adjusted,dite_eq_left hne,sum_add_distrib]
  simp [hne.choose_spec,hp]

set_option maxHeartbeats 1200000 in
theorem adjusted_for_order {V : Type*} [DecidableEq V] (a : Fin 3 ↪ V) (p : Sym2 V → ℕ)
    (q : ℕ) (σ : Equiv.Perm (Fin 3)) :
    let T := SplitResidual.pure (a 0) (a 1) (a 2)
    (∑ e ∈ T, p e ≤ q) →
      adjusted T p q s(a (σ 0), a (σ 1)) + adjusted T p q s(a (σ 1), a (σ 2)) +
      adjusted T p q s(a (σ 0), a (σ 2)) = q := by
  classical
  intro T h
  have distinct (i j : Fin 3) (h : i ≠ j) : a (σ i) ≠ a (σ j) := fun e => h (σ.injective (a.injective e))
  have nonempty : T.Nonempty := ⟨s(a 0,a 1),mem_insert_self _ _⟩
  have sum' := adjusted_total T p q nonempty h
  let U := SplitResidual.pure (a (σ 0)) (a (σ 1)) (a (σ 2))
  have eq : U = T := by
    have cover : ∀ i j : Fin 3, i ≠ j →
        s(a i,a j) ∈ T := by
      intro i j ne
      fin_cases i <;> fin_cases j <;> simp_all [T,SplitResidual.pure]
    apply eq_of_subset_of_card_le
    · intro e he
      rcases mem_insert.mp he with he | h'
      · exact he ▸ cover _ _ (σ.injective.ne (by decide))
      · rcases mem_insert.mp h' with he | he
        · exact he ▸ cover _ _ (σ.injective.ne (by decide))
        · exact (mem_singleton.mp he) ▸ cover _ _ (σ.injective.ne (by decide))
    · have card3 (b : Fin 3 ↪ V) : (SplitResidual.pure (b 0) (b 1) (b 2)).card = 3 := by
        have d01 := b.injective.ne (by decide : (0 : Fin 3) ≠ 1)
        have d02 := b.injective.ne (by decide : (0 : Fin 3) ≠ 2)
        have d12 := b.injective.ne (by decide : (1 : Fin 3) ≠ 2)
        simp [SplitResidual.pure,d01,d02,d12,Ne.symm d01,Ne.symm d12]
      have b := card3 (σ.toEmbedding.trans a)
      change U.card = 3 at b
      rw [b,show T.card = 3 from card3 a]
  have sumU : (∑ e ∈ U, adjusted T p q e) = q :=
    (congrArg (fun S => ∑ e ∈ S, adjusted T p q e) eq).trans sum'
  have d01 := distinct 0 1 (by decide)
  have d02 := distinct 0 2 (by decide)
  have d12 := distinct 1 2 (by decide)
  simpa [U,SplitResidual.pure,Sym2.eq_iff,d01,d02,d12,Ne.symm d01,Ne.symm d02,
    Ne.symm d12,add_comm,add_left_comm,add_assoc] using sumU

#print axioms adjusted_for_order

end TuzaSplit.Entropy93
