module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Logic.Equiv.Sum
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Tactic.Linarith

@[expose] public section


namespace TuzaSplit.FoxEqualChunks

open Finset

variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq I]

abbrev size (old : V → I) (i : I) := Fintype.card {v // old v = i}
abbrev Blocks (old : V → I) (m : ℕ) := Σ i, Fin (size old i / m)
abbrev Exceptions (old : V → I) (m : ℕ) := Σ i, Fin (size old i % m)

private noncomputable def place (old : V → I) (m : ℕ) (i : I) :
    ((Fin (size old i / m) × Fin m) ⊕ Fin (size old i % m)) ≃ {v // old v = i} :=
  Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact Nat.div_add_mod' _ _)

/-- Each full block has exactly m physical positions and each old label
has one residual segment. The equivalence proves disjointness and exhaustion. -/
noncomputable def vertices (old : V → I) (m : ℕ) :
    ((Blocks old m × Fin m) ⊕ Exceptions old m) ≃ V :=
  ((Equiv.sumCongr (Equiv.sigmaProdDistrib _ _) (Equiv.refl _)).trans
    (Equiv.sigmaSumDistrib _ _).symm).trans
      ((Equiv.sigmaCongrRight (place old m)).trans (Equiv.sigmaFiberEquiv old))

omit [Fintype I] in
theorem old_regular (old : V → I) (m : ℕ) (B : Blocks old m) (j : Fin m) :
    old (vertices old m (.inl (B,j))) = B.1 :=
  (place old m B.1 (.inl (B.2,j))).property

omit [Fintype I] in
theorem old_exception (old : V → I) (m : ℕ) (u : Exceptions old m) :
    old (vertices old m (.inr u)) = u.1 :=
  (place old m u.1 (.inr u.2)).property

noncomputable def label (old : V → I) (m : ℕ) (v : V) : Blocks old m ⊕ I :=
  match (vertices old m).symm v with
  | .inl (B,_) => .inl B
  | .inr u => .inr u.1

omit [Fintype I] in
theorem label_regular (old : V → I) (m : ℕ) (B : Blocks old m) (j : Fin m) :
    label old m (vertices old m (.inl (B,j))) = .inl B := by
  simp [label]

omit [Fintype I] in
theorem label_exception (old : V → I) (m : ℕ) (u : Exceptions old m) :
    label old m (vertices old m (.inr u)) = .inr u.1 := by
  simp [label]

omit [Fintype I] in
theorem refines (old : V → I) (m : ℕ) (v : V) :
    (label old m v).elim Sigma.fst id = old v := by
  obtain ⟨⟨B,j⟩ | u,rfl⟩ := (vertices old m).surjective v
  · simpa only [label_regular,Sum.elim_inl] using (old_regular old m B j).symm
  · simpa only [label_exception,Sum.elim_inr,id_eq] using (old_exception old m u).symm

omit [Fintype I] in
theorem regular_fiber_size (old : V → I) (m : ℕ) (B : Blocks old m) :
    Fintype.card {v // label old m v = Sum.inl B} = m := by
  classical
  let f (j : Fin m) : {v // label old m v = Sum.inl B} :=
    ⟨vertices old m (.inl (B,j)), label_regular old m B j⟩
  have inj : Function.Injective f := by
    intro a b h
    have hv : vertices old m (.inl (B,a)) = vertices old m (.inl (B,b)) :=
      congrArg (fun z : {v // label old m v = Sum.inl B} => z.val) h
    have h' := (vertices old m).injective hv
    simpa using h'
  have surj : Function.Surjective f := by
    rintro ⟨v,h⟩
    obtain ⟨⟨B',j⟩ | u,rfl⟩ := (vertices old m).surjective v
    · rw [label_regular,Sum.inl.injEq] at h
      subst B'
      exact ⟨j,rfl⟩
    · simp only [label_exception,Sum.inr_ne_inl] at h
  simpa using (Fintype.card_congr (Equiv.ofBijective f ⟨inj,surj⟩)).symm

omit [Fintype I] in
theorem remainder_fiber_size (old : V → I) (m : ℕ) (i : I) :
    Fintype.card {v // label old m v = Sum.inr i} = size old i % m := by
  classical
  let f (j : Fin (size old i % m)) : {v // label old m v = Sum.inr i} :=
    ⟨vertices old m (.inr ⟨i,j⟩), label_exception old m ⟨i,j⟩⟩
  have inj : Function.Injective f := by
    intro a b h
    have hv : vertices old m (.inr ⟨i,a⟩) = vertices old m (.inr ⟨i,b⟩) :=
      congrArg (fun z : {v // label old m v = Sum.inr i} => z.val) h
    have h' := (vertices old m).injective hv
    simpa using h'
  have surj : Function.Surjective f := by
    rintro ⟨v,h⟩
    obtain ⟨⟨B,j⟩ | ⟨i',j⟩,rfl⟩ := (vertices old m).surjective v
    · simp only [label_regular,Sum.inl_ne_inr] at h
    · rw [label_exception,Sum.inr.injEq] at h
      change i' = i at h
      subst i'
      exact ⟨j,rfl⟩
  simpa using (Fintype.card_congr (Equiv.ofBijective f ⟨inj,surj⟩)).symm

theorem total_sizes (old : V → I) (m : ℕ) :
    Fintype.card (Blocks old m) * m + Fintype.card (Exceptions old m) = Fintype.card V := by
  have h := Fintype.card_congr (vertices old m)
  simpa only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] using h

theorem exception_bound (old : V → I) {m : ℕ} (hm : 0 < m) :
    Fintype.card (Exceptions old m) ≤ Fintype.card I * (m-1) := by
  classical
  change Fintype.card (Σ i, Fin (size old i % m)) ≤ _
  simp only [Fintype.card_sigma,Fintype.card_fin]
  calc
    _ ≤ ∑ _ : I, (m-1) := by
      apply sum_le_sum
      intro i _
      have := Nat.mod_lt (size old i) hm
      omega
    _ = _ := by simp

theorem size_times_labels (old : V → I) {m : ℕ} (hm : 0 < m) :
    Fintype.card V ≤ (Fintype.card (Blocks old m) + Fintype.card I)*m := by
  rw [← total_sizes old m, Nat.add_mul]
  exact Nat.add_le_add_left ((exception_bound old hm).trans
    (Nat.mul_le_mul_left _ (Nat.sub_le m 1))) _

/-- Integer-parameter version of the re-equilibration estimate.
Choose an inverse tolerance D. The nonempty new parts are bounded even
when all old labels are charged for their (possibly empty) remainders. -/
theorem rebalance (old : V → I) {D : ℕ} (hD : 0 < D)
    (hN : D ≤ Fintype.card V) (hk : 0 < Fintype.card I) :
    ∃ m : ℕ, 0 < m ∧ D*m ≤ Fintype.card V ∧
      D * Fintype.card (Exceptions old m) ≤ Fintype.card V ∧
      Fintype.card (Blocks old m) + Fintype.card I ≤ (2*D+1)*Fintype.card I := by
  classical
  let N := Fintype.card V
  let k := Fintype.card I
  change D ≤ N at hN
  change 0 < k at hk
  by_cases h : D*k ≤ N
  · let m := N / (D*k)
    have pos : 0 < D*k := Nat.mul_pos hD hk
    have hm : 0 < m := Nat.div_pos h pos
    have cap : D*k*m ≤ N := Nat.mul_div_le N (D*k)
    have left : D*m ≤ N :=
      (Nat.mul_le_mul_right m (Nat.le_mul_of_pos_right D hk)).trans cap
    have exc := Nat.mul_le_mul_left D (exception_bound old hm)
    have exc' : D * Fintype.card (Exceptions old m) ≤ N := by
      refine exc.trans (?_ : D * (k*(m-1)) ≤ N)
      rw [← Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ (Nat.sub_le m 1)).trans cap
    have upper : N < (2*D*k)*m := by
      have hr := Nat.mod_lt N pos
      have hd : (D*k)*m + N%(D*k) = N := Nat.div_add_mod N _
      have mul' : D*k ≤ D*k*m := Nat.le_mul_of_pos_right _ hm
      nlinarith only [hr,hd,mul']
    have total := total_sizes old m
    change _ = N at total
    have blocks : Fintype.card (Blocks old m) ≤ 2*D*k := by
      have hmul : Fintype.card (Blocks old m)*m < (2*D*k)*m := by omega
      exact (Nat.lt_of_mul_lt_mul_right hmul).le
    refine ⟨m,hm,left,exc',?_⟩
    change _ + k ≤ (2*D+1)*k
    simpa [Nat.add_mul] using Nat.add_le_add_right blocks k
  · have total := total_sizes old 1
    have ex := exception_bound old (show 0 < 1 by decide)
    have ez : Fintype.card (Exceptions old 1) = 0 := by simpa using ex
    have b : Fintype.card (Blocks old 1) = N := by simpa [ez] using total
    refine ⟨1,by decide,by simpa using hN,by simp [ez],?_⟩
    change _ + k ≤ (2*D+1)*k
    rw [b,Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add_right ((le_of_not_ge h).trans
      (Nat.mul_le_mul_right _ (by omega))) _

/-- Since the selected level satisfies p > 2^-41, this choice enforces
both exceptional and regular-size tolerances 10^-6 p N. -/
theorem rebalance59 (old : V → I)
    (hN : 10^6*2^41 ≤ Fintype.card V) (hk : 0 < Fintype.card I) :
    ∃ m : ℕ, 0 < m ∧ (10^6*2^41)*m ≤ Fintype.card V ∧
      (10^6*2^41)*Fintype.card (Exceptions old m) ≤ Fintype.card V ∧
      Fintype.card (Blocks old m) + Fintype.card I < 2^63 * Fintype.card I := by
  obtain ⟨m,hm,hm',he,hb⟩ := rebalance old (by decide : 0 < 10^6*2^41) hN hk
  exact ⟨m, hm, hm', he, hb.trans_lt (Nat.mul_lt_mul_of_pos_right (by decide) hk)⟩

#print axioms vertices
#print axioms old_regular
#print axioms old_exception
#print axioms refines
#print axioms regular_fiber_size
#print axioms remainder_fiber_size
#print axioms total_sizes
#print axioms exception_bound
#print axioms size_times_labels
#print axioms rebalance
#print axioms rebalance59

end TuzaSplit.FoxEqualChunks
