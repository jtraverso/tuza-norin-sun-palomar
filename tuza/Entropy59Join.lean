module

public import WeakTripartitePartition
public import FoxEqualChunks

@[expose] public section


namespace TuzaSplit.Entropy59Join

open WeakCutPartition FoxEqualChunks

abbrev Joined (k t : ℕ) := Fin k × ((Fin k × Fin k) → Label t)

/-- On each old class we record only the two *other* class indices.
A class on a given side participates in at most k² ordered tripartite tests. -/
def join {V : Type*} {k t : ℕ} (old : V → Fin k)
    (test : V → Fin k × Fin k → Label t) (v : V) : Joined k t := (old v, test v)

theorem join_size (k t : ℕ) : Fintype.card (Joined k t) = k * (4^t)^(k^2) := by
  simp [Joined, Label, sq]

/-- One balanced partition of the original vertices recovers the old
class and all of its local weak-partition labels by projection. -/
theorem balanced_join {V : Type*} [Fintype V] {k t : ℕ} (old : V → Fin k)
    (test : V → Fin k × Fin k → Label t) (hk : 0 < k) (ht : t ≤ 2^740)
    (hn : 10^6*2^41 ≤ Fintype.card V) :
    let j := join old test
    ∃ m : ℕ, 0 < m ∧ (10^6*2^41)*m ≤ Fintype.card V ∧
      (10^6*2^41)*Fintype.card (Exceptions j m) ≤ Fintype.card V ∧
      Fintype.card (Blocks j m ⊕ Joined k t) ≤ 2^(2^742*k^2) ∧
      (∀ v, ((label j m v).elim Sigma.fst id).1 = old v) ∧
      (∀ v b c, ((label j m v).elim Sigma.fst id).2 (b,c) = test v (b,c)) := by
  classical
  let j := join old test
  have pos : 0 < Fintype.card (Joined k t) := by rw [join_size]; positivity
  obtain ⟨m,hm,hm',he,hb⟩ := rebalance59 j hn pos
  refine ⟨m,hm,hm',he,?_,?_,?_⟩
  · rw [Fintype.card_sum]
    apply hb.le.trans
    rw [join_size, Nat.mul_comm (2^63)]
    exact common_refinement_size hk ht
  · intro v
    exact congrArg Prod.fst (refines j m v)
  · intro v b c
    exact congrArg (fun (a : Joined k t) => a.2 (b,c)) (refines j m v)

#print axioms balanced_join

end TuzaSplit.Entropy59Join
