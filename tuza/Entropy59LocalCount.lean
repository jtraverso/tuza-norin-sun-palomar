module

public import Entropy59HighCells
public import Mathlib.Combinatorics.SimpleGraph.Clique

@[expose] public section


namespace TuzaSplit.WeakCutPartition

open Finset SimpleGraph

/-- The weighted count on any three disjoint classes is bounded by the
number of unordered triangles of the ambient auxiliary. Each positive
triple can be recovered from its triangle and the three class labels. -/
theorem local_count {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : (Fin 3 × A) ↪ V) (W : Sites A → ℝ)
    (h0 : ∀ e, 0 ≤ W e) (h1 : ∀ e, W e ≤ 1)
    (hs : ∀ e, 0 < W e → G.Adj (a (first e)) (a (second e))) :
    cyclicMass W ≤ ((G.cliqueFinset 3).card : ℝ) := by
  classical
  let good (v : A × A × A) := 0 < W (0,v.2.1,v.2.2) ∧ 0 < W (1,v.2.2,v.1) ∧ 0 < W (2,v.1,v.2.1)
  let S := univ.filter good
  let tri (v : A × A × A) : Finset (Fin 3 × A) := {(0,v.2.1),(1,v.2.2),(2,v.1)}
  have inj : Function.Injective tri := by
    rintro ⟨z,x,y⟩ ⟨z',x',y'⟩ h
    have get (v : Fin 3 × A) := Finset.ext_iff.mp h v
    have hx := (get (0,x)).mp (by simp [tri])
    have hy := (get (1,y)).mp (by simp [tri])
    have hz := (get (2,z)).mp (by simp [tri])
    simp [tri] at hx hy hz
    subst_vars
    rfl
  have count : S.card ≤ (G.cliqueFinset 3).card := by
    let embed : (A × A × A) ↪ Finset V := ⟨fun v => (tri v).map a, (Finset.map_injective a).comp inj⟩
    rw [←card_map (f := embed)]
    apply card_le_card
    intro T hT
    obtain ⟨⟨z,x,y⟩,h,rfl⟩ := mem_map.mp hT
    obtain ⟨hx,hy,hz⟩ := (mem_filter.mp h).2
    have hxy := hs (0,x,y) hx
    have hyz := hs (1,y,z) hy
    have hzx := hs (2,z,x) hz
    change (({((0 : Fin 3),x),(1,y),(2,z)} : Finset _).map a) ∈ _
    simp only [map_insert,map_singleton,mem_cliqueFinset_iff,is3Clique_triple_iff]
    exact ⟨hxy,G.adj_symm hzx,hyz⟩
  calc
    _ = ∑ v : A × A × A, W (0,v.2.1,v.2.2)*W (1,v.2.2,v.1)*W (2,v.1,v.2.1) := by
      simp [cyclicMass,WeakTriangleCounting.triangleSum,Fintype.sum_prod_type]
    _ ≤ ∑ v : A × A × A, if good v then (1:ℝ) else 0 := by
      apply sum_le_sum
      intro v _
      by_cases h : good v
      · rw [ite_eq_left h]
        simpa using mul_le_mul (mul_le_mul (h1 _) (h1 _) (h0 _) zero_le_one)
          (h1 _) (h0 _) (by norm_num : (0:ℝ) ≤ 1*1)
      · rw [ite_eq_right h]
        simp only [good,not_and_or,not_lt] at h
        rcases h with h | h | h
        all_goals rw [le_antisymm h (h0 _)]; simp
    _ = (S.card : ℝ) := by rw [← sum_filter]; simp [S]
    _ ≤ _ := by exact_mod_cast count

#print axioms local_count

end TuzaSplit.WeakCutPartition
