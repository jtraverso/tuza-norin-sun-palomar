module

public import Entropy59Exceptions
public import Entropy59Join

@[expose] public section


namespace TuzaSplit.Entropy59JointTests

open Finset WeakCutPartition FoxEqualChunks Entropy59Join

abbrev Triple (k : ℕ) := Fin 3 → Fin k

def others {k : ℕ} (T : Triple k) (i : Fin 3) : Fin k × Fin k := (T (i+1),T (i+2))

def restore {k : ℕ} (i : Fin 3) (a : Fin k) (u : Fin k × Fin k) : Triple k :=
  fun j => if j = i then a else if j = i+1 then u.1 else u.2

theorem restore_others {k : ℕ} (T : Triple k) (i : Fin 3) :
    restore i (T i) (others T i) = T := by
  funext j
  have choices : j = i ∨ j = i+1 ∨ j = i+2 :=
    (by decide : ∀ i j : Fin 3, j = i ∨ j = i+1 ∨ j = i+2) i j
  rcases choices with rfl | rfl | rfl
  · simp [restore]
  · have h := (by decide : ∀ i : Fin 3, i+1 ≠ i) i
    simp [restore,others,h]
  · have h := (by decide : ∀ i : Fin 3, i+2 ≠ i ∧ i+2 ≠ i+1) i
    simp [restore,others,h.1,h.2]

def pad {n t : ℕ} (l : Label n) : Label t := fun j =>
  if h : j.val < n then l ⟨j.val,h⟩ else (false,false)

def takeLabel {n t : ℕ} (h : n ≤ t) (l : Label t) : Label n :=
  fun j => l (j.castLE h)

theorem take_pad {n t : ℕ} (h : n ≤ t) (l : Label n) :
    takeLabel h (pad l) = l := by
  funext j
  simp [takeLabel,pad,j.isLt]

/-- Parameters required to apply the same construction at the next step. -/
structure Balanced {V : Type*} [Fintype V] (k : ℕ) (color : V → Fin k)
    (m : ℕ) (X : Finset V) : Prop where
  order_pos : 0 < k
  chunk_pos : 0 < m
  chunk_upper : (10^6*2^41)*m ≤ Fintype.card V
  exceptional : (10^6*2^41)*X.card ≤ Fintype.card V
  chunk_lower : Fintype.card V ≤ k*m
  fiber_upper : ∀ i, Fintype.card {v // color v = i} ≤ m
  regular : ∀ v ∉ X, Fintype.card {w // color w = color v} = m

noncomputable def recolor {V I : Type*} [Fintype V] [Fintype I] [DecidableEq I]
    (j : V → I) (m : ℕ) (v : V) := Fintype.equivFin (Blocks j m ⊕ I) (label j m v)

theorem balanced_label {V I : Type*} [Fintype V] [Fintype I] [DecidableEq I]
    (j : V → I) (m : ℕ) (hm : 0 < m) (hn : 0 < Fintype.card V)
    (hch : (10^6*2^41)*m ≤ Fintype.card V)
    (hex : (10^6*2^41)*Fintype.card (Exceptions j m) ≤ Fintype.card V) :
    Balanced _ (recolor j m) m (Entropy59Exceptions.exceptionSet j m) := by
  classical
  let C := Blocks j m ⊕ I
  let e := Fintype.equivFin C
  let c := recolor j m
  have sizes (i : C) : Fintype.card {v // c v = e i} =
      Fintype.card {v // label j m v = i} := Fintype.card_congr
      (Equiv.subtypeEquivProp (funext fun _ => propext e.injective.eq_iff))
  have total : Fintype.card V ≤ Fintype.card C*m := by
    simpa only [C,Fintype.card_sum] using size_times_labels j hm
  have pos : 0 < Fintype.card C := by
    by_contra! h
    simp [show Fintype.card C = 0 by omega] at total
    omega
  refine ⟨pos,hm,hch,by simpa [Entropy59Exceptions.exceptionSet] using hex,total,?_,?_⟩
  · intro i
    obtain ⟨B|u,rfl⟩ := e.surjective i
    · exact (sizes _).trans_le (regular_fiber_size j m B).le
    · exact (sizes _).trans_le ((remainder_fiber_size j m u).trans_le (Nat.mod_lt _ hm).le)
  · intro v hv
    obtain ⟨⟨B,h⟩|u,rfl⟩ := (vertices j m).surjective v
    · change Fintype.card {w // c w = e (label j m _)} = m
      rw [label_regular,sizes,regular_fiber_size]
    · exact (hv (mem_map.mpr ⟨u,mem_univ _,rfl⟩)).elim

/-- The local labels of all triples, including variable-length tests,
can be read back from one rebalanced partition. A side i records one
test for each ordered pair of the other classes, hence k² slots. -/
theorem joint_tests {V A : Type*} [Fintype V] {k t : ℕ}
    (old : V → Fin k) (side : V → Fin 3) (pos : V → A)
    (len : Triple k → ℕ) (hlen : ∀ T, len T ≤ t)
    (test : ∀ T, Fin 3 × A → Label (len T))
    (hk : 0 < k) (ht : t ≤ 2^740) (hn : 10^6*2^41 ≤ Fintype.card V) :
    ∃ (k' m : ℕ) (X : Finset V) (color : V → Fin k') (parent : Fin k' → Fin k)
      (readLabel : ∀ T, Fin 3 → Fin k' → Label (len T)),
      Balanced k' color m X ∧ k' ≤ 2^(2^742*k^2) ∧
      (∀ v, parent (color v) = old v) ∧
      ∀ T v, old v = T (side v) →
        readLabel T (side v) (color v) = test T (side v,pos v) := by
  classical
  let tests (v : V) (u : Fin k × Fin k) : Label t :=
    pad (test (restore (side v) (old v) u) (side v,pos v))
  let j := join old tests
  obtain ⟨m,hm,hch,hex,hs,hop,hdec⟩ := balanced_join old tests hk ht hn
  let C := Blocks j m ⊕ Entropy59Join.Joined k t
  let e := Fintype.equivFin C
  let c (v : V) := e (label j m v)
  let X := Entropy59Exceptions.exceptionSet j m
  let data (i : Fin (Fintype.card C)) : Entropy59Join.Joined k t := (e.symm i).elim Sigma.fst id
  let read (T : Triple k) (i : Fin 3) (h : Fin (Fintype.card C)) :=
    takeLabel (hlen T) ((data h).2 (others T i))
  refine ⟨Fintype.card C,m,X,c,(fun h => (data h).1),read,?_,hs,?_,?_⟩
  · exact balanced_label j m hm (by omega) hch hex
  · intro v
    simpa [data,c,j] using hop v
  · intro T v hv
    dsimp only [read]
    have hread : (data (c v)).2 (others T (side v)) = tests v (others T (side v)) := by
      simpa [c,data,j] using hdec v (others T (side v)).1 (others T (side v)).2
    rw [hread]
    unfold tests
    rw [hv,restore_others]
    exact take_pad _ _

#print axioms joint_tests

end TuzaSplit.Entropy59JointTests
