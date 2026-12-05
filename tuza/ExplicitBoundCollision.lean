module

public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

public section

namespace TuzaSplit.ExplicitBound

open Finset

/-- The sign of a permutation if it preserves the sample labels, and zero otherwise. -/
def preservedSign {ι A : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq A]
    (labels : ι → A) (p : Equiv.Perm ι) : ℤ :=
  if ∀ i, labels (p i) = labels i then ↑(Equiv.Perm.sign p) else 0

/-- Signed permutations preserving the labels sum to the indicator of
injectivity. Two positions with equal labels supply a sign-reversing involution. -/
theorem signed_label_sum {ι A : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq A]
    (labels : ι → A) :
    (∑ p : Equiv.Perm ι, preservedSign labels p) =
      if Function.Injective labels then 1 else 0 := by
  classical
  by_cases h : Function.Injective labels
  · rw [ite_eq_left h, sum_eq_single (1 : Equiv.Perm ι)]
    · simp [preservedSign]
    · intro p _ hp
      unfold preservedSign
      apply ite_eq_right
      intro hp'
      apply hp
      ext i
      exact h (hp' i)
    · simp
  · rw [ite_eq_right h]
    unfold Function.Injective at h
    push Not at h
    obtain ⟨a, b, hab, hne⟩ := h
    let swap := Equiv.swap a b
    let twist : Equiv.Perm (Equiv.Perm ι) :=
      ⟨(· * swap), (· * swap), by intro p; simp [swap, mul_assoc],
        by intro p; simp [swap, mul_assoc]⟩
    have hswap (i : ι) : labels (swap i) = labels i := by
      by_cases ha : i = a
      · subst i
        simpa [swap] using hab.symm
      by_cases hb : i = b
      · subst i
        simpa [swap] using hab
      simp [swap, Equiv.swap_apply_of_ne_of_ne ha hb]
    have htwist (p : Equiv.Perm ι) : preservedSign labels (twist p) = -preservedSign labels p := by
      have hpreserve : (∀ i, labels ((p * swap) i) = labels i) ↔
          ∀ i, labels (p i) = labels i := by
        constructor
        · intro hp i
          simpa [swap] using (hp (swap i)).trans (hswap i)
        · intro hp i
          exact (hp (swap i)).trans (hswap i)
      change preservedSign labels (p * swap) = -preservedSign labels p
      unfold preservedSign
      rw [if_congr hpreserve rfl rfl]
      split
      · simp [Equiv.Perm.sign_mul, swap, Equiv.Perm.sign_swap hne]
      · simp
    have hcancel : (∑ p : Equiv.Perm ι, preservedSign labels p) =
        -(∑ p : Equiv.Perm ι, preservedSign labels p) := by
      calc
        _ = ∑ p : Equiv.Perm ι, preservedSign labels (twist p) :=
          (Equiv.sum_comp twist (preservedSign labels)).symm
        _ = _ := by simp only [htwist, sum_neg_distrib]
    omega

/-- The first expansion in the collision correction applies to any statistic
on the ordered sample, in particular to its maximum packing size. -/
theorem collision_expansion {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] (statistic : (ι → A) → ℤ) :
    (∑ labels : ι → A, if Function.Injective labels then statistic labels else 0) =
      ∑ p : Equiv.Perm ι, ∑ labels : ι → A, preservedSign labels p * statistic labels := by
  classical
  rw [sum_comm]
  apply sum_congr rfl
  intro labels _
  rw [← sum_mul, signed_label_sum]
  split <;> simp

/-- Conditioning on a permutation preserving the labels is equivalent to
choosing one label independently for each of its cycles, including fixed points. -/
def cycleLabelEquiv {ι A : Type*} (p : Equiv.Perm ι) :
    {labels : ι → A // ∀ i, labels (p i) = labels i} ≃
      (Quotient (Equiv.Perm.SameCycle.setoid p) → A) :=
  ⟨fun labels => Quotient.lift labels.1 (by
      intro i j h
      obtain ⟨k, rfl⟩ := h
      symm
      exact zpow_induction_left (g := p) (P := fun q => labels.1 (q i) = labels.1 i)
        rfl (fun q hq => (labels.2 (q i)).trans hq)
        (fun q hq => ((labels.2 (p⁻¹ (q i))).symm.trans (by simpa using hq))) k),
    fun f => ⟨fun i => f (Quotient.mk (Equiv.Perm.SameCycle.setoid p) i), fun i => congrArg f (Quotient.sound
      ((Equiv.Perm.sameCycle_apply_left).mpr (Equiv.Perm.SameCycle.refl p i)))⟩,
    fun labels => Subtype.ext (funext fun _ => rfl),
    fun f => funext fun c => Quotient.inductionOn c (fun _ => rfl)⟩

/-- The contribution of an individual permutation in the collision expansion
can be computed as a sum over assignments of labels to cycles. -/
theorem collision_cycle_term {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] (p : Equiv.Perm ι)
    [Fintype (Quotient (Equiv.Perm.SameCycle.setoid p))]
    [DecidableEq (Quotient (Equiv.Perm.SameCycle.setoid p))] (statistic : (ι → A) → ℤ) :
    (∑ labels : ι → A, preservedSign labels p * statistic labels) =
      (Equiv.Perm.sign p : ℤ) * ∑ f : Quotient (Equiv.Perm.SameCycle.setoid p) → A,
        statistic (fun i => f (Quotient.mk (Equiv.Perm.SameCycle.setoid p) i)) := by
  classical
  simp only [preservedSign, ite_mul, zero_mul, ← sum_filter, mul_sum]
  rw [sum_subtype (p := fun labels : ι → A => ∀ i, labels (p i) = labels i) _ (by simp)]
  exact (Equiv.sum_comp (cycleLabelEquiv (A := A) p).symm
    (fun labels => (Equiv.Perm.sign p : ℤ) * statistic labels.1)) |>.symm

/-- The event imposing equality within the cycles has exactly one free label
per cycle. This gives its probability after division by the number of samples. -/
theorem cycle_label_count {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] (p : Equiv.Perm ι)
    [Fintype (Quotient (Equiv.Perm.SameCycle.setoid p))]
    [DecidableEq (Quotient (Equiv.Perm.SameCycle.setoid p))] :
    Fintype.card {labels : ι → A // ∀ i, labels (p i) = labels i} =
      Fintype.card A ^ Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid p)) := by
  rw [Fintype.card_congr (cycleLabelEquiv (A := A) p), Fintype.card_fun]

#print axioms signed_label_sum
#print axioms collision_expansion
#print axioms collision_cycle_term
#print axioms cycle_label_count

end TuzaSplit.ExplicitBound
