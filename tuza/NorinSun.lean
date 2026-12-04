module

public import PivotBudget
public import Equality

public section
namespace MarkedCut

open Finset SimpleGraph
open scoped Sym2

universe u

private theorem ordered_edges {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (∑ x, ∑ y, if G.Adj x y then (1 : ℕ) else 0) = 2 * G.edgeFinset.card := by
  rw [G.two_mul_card_edgeFinset]
  calc
    _ = ∑ p : V × V, if G.Adj p.1 p.2 then (1 : ℕ) else 0 :=
      (Fintype.sum_prod_type (fun p : V × V => if G.Adj p.1 p.2 then (1 : ℕ) else 0)).symm
    _ = _ := sum_boole (R := ℕ) (fun (x, y) => G.Adj x y) univ

private theorem ordered_marked_cut {V : Type u} [Fintype V] [DecidableEq V]
    (G S : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel S.Adj] (c : V → Bool) :
    (∑ x, ∑ y, markedCutAt G S c x y) =
      2 * ((internal G.edgeFinset c).card + S.edgeFinset.card) := by
  classical
  let H : SimpleGraph V :=
    { Adj := fun x y => G.Adj x y ∧ c x = c y
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  let decH : DecidableRel H.Adj := Classical.decRel _
  have hH : H.edgeFinset = internal G.edgeFinset c := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y => rw [mem_internal_pair]; simp [H]
  have he (x y : V) : markedCutAt G S c x y =
      (@ite ℕ (H.Adj x y) (decH x y) 1 0) + (if S.Adj x y then 1 else 0) := by
    by_cases hxy : G.Adj x y <;> by_cases hc : c x = c y <;>
      simp [markedCutAt, internalAt, H, hxy, hc]
  simp only [he, sum_add_distrib, Nat.mul_add]
  rw [@ordered_edges V _ H decH, ordered_edges S, hH]

private theorem sum_free {V : Type u} [Fintype V] (p : V → Prop) [DecidablePred p]
    (f : V → V → ℕ) :
    (∑ x : {x // p x}, ∑ y : {y // p y}, f x y) =
      ∑ x, ∑ y, if p x ∧ p y then f x y else 0 := by
  let F := (univ : Finset V).filter p
  have hF (x : V) : x ∈ F ↔ p x := by simp [F]
  calc
    _ = ∑ x : {x // p x}, ∑ y ∈ F, f x y := by
      apply sum_congr rfl
      intro x _
      exact (Finset.sum_subtype F hF (f x)).symm
    _ = ∑ x ∈ F, ∑ y ∈ F, f x y :=
      (Finset.sum_subtype F hF (fun x => ∑ y ∈ F, f x y)).symm
    _ = _ := ?_
  simp only [F, sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases hx : p x
  · simp [hx]
  · simp [hx]

private theorem marked_cut_induction (n : ℕ) :
    ∀ (V : Type u) [Fintype V] (G S : SimpleGraph V)
      [DecidableRel G.Adj] [DecidableRel S.Adj],
      Fintype.card V = n → IndependentMarks G S →
      ∃ c : V → Bool, 2 * (∑ x, ∑ y, markedCutAt G S c x y) ≤ n^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ G S _ _ hn h
    classical
    by_cases hm : ∃ u v, S.Adj u v
    · obtain ⟨u, v, huv, hb⟩ := exists_pivot_budget G S h hm
      let side := pivotSide S u v
      let W := {x : V // side x = none}
      have hw : Fintype.card W < n := by
        have ht := pivot_residual_smaller S huv
        rw [← hn, Fintype.card_subtype]
        exact ht
      let Gr := G.induce (fun x => side x = none)
      let Sr := S.induce (fun x => side x = none)
      have hr : IndependentMarks Gr Sr := ⟨fun _ _ he => h.1 he, fun _ _ _ ha hb => h.2 ha hb⟩
      obtain ⟨d, hd⟩ := ih (Fintype.card W) hw W Gr Sr rfl hr
      let c (x : V) := if hx : side x = none then d ⟨x, hx⟩ else false
      have hc (x y : W) : markedCutAt Gr Sr d x y = markedCutAt G S c x y := by
        simp [markedCutAt, internalAt, Gr, Sr, c, x.property, y.property]
      have hfree : (∑ x, ∑ y, if side x = none ∧ side y = none
          then 2 * markedCutAt G S c x y else 0) ≤
          ∑ x, ∑ y, if side x = none ∧ side y = none then 1 else 0 := by
        rw [← sum_free (fun x => side x = none) (fun x y => 2 * markedCutAt G S c x y),
          ← sum_free (fun x => side x = none) (fun _ _ => 1)]
        simp only [← hc, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, mul_one]
        simpa [pow_two] using hd
      rw [← hn]
      exact pivot_lift G S side c (pivot_side_independent G S h u v) hfree hb
    · obtain ⟨c, hc⟩ := unmarked_cut G
      have hs : S.edgeFinset = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        induction e using Sym2.inductionOn with
        | _ x y => exact hm ⟨x, y, mem_edgeFinset.mp he⟩
      exact ⟨c, by simpa [ordered_marked_cut, hs, ← hn, ← Nat.mul_assoc] using hc⟩

/-- Norin–Sun, Theorem 4, inequality (3). -/
theorem norin_sun {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : 4 * (alphaOne G + bipCost G) ≤ (Fintype.card V)^2 := by
  classical
  apply graph_bound_of_marked_cuts G
  intro T hsub hm
  let S := fromEdgeSet (T : Set (Sym2 V))
  let decS : DecidableRel S.Adj := Classical.decRel _
  have hs (inst : Fintype S.edgeSet) : (@SimpleGraph.edgeFinset V S inst) = T := by
    ext e
    simp only [mem_edgeFinset, S, edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe]
    exact and_iff_left_of_imp fun he => G.not_isDiag_of_mem_edgeFinset (hsub he)
  obtain ⟨c, hc⟩ := @marked_cut_induction (Fintype.card V) V _ G S _ decS rfl hm
  refine ⟨c, ?_⟩
  rw [@ordered_marked_cut V _ _ G S _ decS c, hs] at hc
  omega

#print axioms norin_sun


/-- A join of complete balanced bipartite blocks attains the bound of Theorem 4. -/
theorem norin_sun_balanced_join {U K : Type*} [Fintype U] [DecidableEq U] [DecidableEq K]
    (block : U → K) :
    4 * (alphaOne (balancedJoin block) + bipCost (balancedJoin block)) =
      (Fintype.card (U × Bool))^2 :=
  balanced_join_attains block (norin_sun (balancedJoin block))

#print axioms norin_sun_balanced_join

set_option maxHeartbeats 1000000 in
/-- A marking that attains the bound forces tightness of the pivot average. -/
theorem pivot_equality_of_extremal_marking {V : Type u} [Fintype V] [DecidableEq V]
    (G S : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel S.Adj]
    (h : IndependentMarks G S)
    (he : 4 * (S.edgeFinset.card + bipCost G) = (Fintype.card V)^2) :
    (∑ t : Fin 4 → V, pivotTerm (fun i j => shade G S (t i) (t j))) =
      ∑ t : Fin 4 → V, mark (shade G S (t 0) (t 1)) := by
  classical
  apply pivot_average_eq_of_lower G S h
  intro u v huv
  let side := pivotSide S u v
  let W := {x : V // side x = none}
  let Gr := G.induce (fun x => side x = none)
  let Sr := S.induce (fun x => side x = none)
  have hr : IndependentMarks Gr Sr := ⟨fun _ _ he => h.1 he, fun _ _ _ ha hb => h.2 ha hb⟩
  obtain ⟨d, hd⟩ := marked_cut_induction (Fintype.card W) W Gr Sr rfl hr
  let c (x : V) := if hx : side x = none then d ⟨x, hx⟩ else false
  have hc (x y : W) : markedCutAt Gr Sr d x y = markedCutAt G S c x y := by
    simp [markedCutAt, internalAt, Gr, Sr, c, x.property, y.property]
  have hfree : (∑ x, ∑ y, if side x = none ∧ side y = none
      then 2 * markedCutAt G S c x y else 0) ≤
      ∑ x, ∑ y, if side x = none ∧ side y = none then 1 else 0 := by
    rw [← sum_free (fun x => side x = none) (fun x y => 2 * markedCutAt G S c x y),
      ← sum_free (fun x => side x = none) (fun _ _ => 1)]
    simp only [← hc, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, mul_one]
    simpa [pow_two] using hd
  obtain ⟨c', hc'⟩ := pivot_lift_budget G S side c (pivot_side_independent G S h u v) hfree
  rw [ordered_marked_cut] at hc'
  have hb := bipCost_le_internal G c'
  change (Fintype.card V)^2 ≤ ∑ x, ∑ y, pivotBudgetAt G S side x y
  omega

/-- In an extremal marking, an ordinary edge cannot complete the pattern R. -/
theorem forbidden_R_of_extremal_marking {V : Type u} [Fintype V] [DecidableEq V]
    (G S : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel S.Adj]
    (h : IndependentMarks G S)
    (he : 4 * (S.edgeFinset.card + bipCost G) = (Fintype.card V)^2)
    {u v w x : V} (huv : S.Adj u v) (huw : S.Adj u w)
    (hn : ¬ G.Adj w x) (hg : G.Adj v x) (hs : ¬ S.Adj v x) : False :=
  forbidden_R_of_pivot_equality G S h (pivot_equality_of_extremal_marking G S h he)
    huv huw hn hg hs

#print axioms pivot_equality_of_extremal_marking
#print axioms forbidden_R_of_extremal_marking


/-- An ordinary edge at the ends of a marked three-step path forces a
strict increase in the size of the first and third marked neighborhoods. -/
theorem degree_lt_of_ordinary_close {V : Type u} [Fintype V] [DecidableEq V]
    (G S : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel S.Adj]
    (h : IndependentMarks G S)
    (he : 4 * (S.edgeFinset.card + bipCost G) = (Fintype.card V)^2)
    {a b c d : V} (hab : S.Adj a b) (hbc : S.Adj b c) (hcd : S.Adj c d)
    (had : G.Adj a d) (hsad : ¬ S.Adj a d) :
    (near S a).card < (near S c).card := by
  classical
  have ht := pivot_equality_of_extremal_marking G S h he
  have hac : ¬ G.Adj c a := h.2 hbc hab.symm
  have hbd : ¬ G.Adj b d := h.2 hbc.symm hcd
  have hsub : near S a ⊆ near S c := by
    intro x hx
    have hax : S.Adj a x := by simpa [near] using hx
    have hsxd : ¬ S.Adj x d := fun hxd => h.2 hax.symm hxd had
    have hgxd : ¬ G.Adj x d := by
      intro hd
      exact forbidden_R_of_pivot_equality G S h ht hax hab hbd hd hsxd
    suffices S.Adj c x by simpa [near] using this
    by_contra hcx
    have hxc : ¬ S.Adj x c := fun hn => hcx hn.symm
    have hprod := middlePairs_eq_product_of_pivot_equality G S h ht hxc
    have hmem : (a, d) ∈ (candidates G S x c) ×ˢ (candidates G S c x) := by
      simp [candidates, near, hax.symm, hcd, hac, hgxd]
    rw [← hprod] at hmem
    exact hsad ((show (a, d) ∈ (near S x) ×ˢ (near S c) ∧ S.Adj a d by
      simpa [middlePairs] using hmem).2)
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
  intro heq
  have hd : d ∈ near S c := by simpa [near] using hcd
  rw [← heq] at hd
  exact hsad (by simpa [near] using hd)

#print axioms degree_lt_of_ordinary_close


/-- In an extremal marking, every ambient edge whose endpoints are joined
by a marked walk is itself marked. -/
theorem marked_of_walk_of_extremal {V : Type u} [Fintype V] [DecidableEq V]
    (G S : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel S.Adj]
    (h : IndependentMarks G S)
    (he : 4 * (S.edgeFinset.card + bipCost G) = (Fintype.card V)^2)
    {a d : V} (p : S.Walk a d) (had : G.Adj a d) : S.Adj a d := by
  classical
  have go (n : ℕ) : ∀ a d : V, ∀ p : S.Walk a d,
      p.length = n → G.Adj a d → S.Adj a d := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a d p hp had
      by_contra hsad
      have ht := pivot_equality_of_extremal_marking G S h he
      have noClose {a b c d : V} (hab : S.Adj a b) (hbc : S.Adj b c) (hcd : S.Adj c d)
          (hg : G.Adj a d) (hs : ¬ S.Adj a d) : False := by
        have hl := degree_lt_of_ordinary_close G S h he hab hbc hcd hg hs
        have h₁ := near_card_eq_of_pivot_equality G S h ht hab
        have h₂ := near_card_eq_of_pivot_equality G S h ht hbc
        omega
      cases p with
      | nil => exact had.ne rfl
      | cons hab q =>
        cases q with
        | nil => exact hsad hab
        | cons hbc r =>
          cases r with
          | nil => exact h.2 hab.symm hbc had
          | cons hcx s =>
            cases s with
            | nil => exact noClose hab hbc hcx had hsad
            | cons hxy t =>
              rename_i b c x y
              have hcd : ¬ G.Adj c d := by
                intro hg
                let suffix := SimpleGraph.Walk.cons hcx (SimpleGraph.Walk.cons hxy t)
                have hlt : suffix.length < n := by
                  simp [suffix, SimpleGraph.Walk.length_cons] at hp ⊢
                  omega
                have hs := ih suffix.length hlt c d suffix rfl hg
                exact noClose hab hbc hs had hsad
              exact forbidden_R_of_pivot_equality G S h ht hab.symm hbc hcd had hsad
  exact go p.length a d p rfl had

#print axioms marked_of_walk_of_extremal

end MarkedCut
