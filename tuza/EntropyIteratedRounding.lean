module

public import EntropyPackingRound

@[expose] public section


namespace TuzaSplit.EntropyIteratedRounding

open Finset TuzaSplit.EntropyPackingRound TuzaSplit.EntropyBernoulliSurvival TuzaSplit.EntropyIsolatedSelection

/-- Coefficient of the surviving mass with t rounds left. -/
noncomputable def gain (p c : ℝ) : ℕ → ℝ
  | 0 => 0
  | t+1 => c + p*gain p c t

/-- Cumulative pruning loss with a per-round loss δ. -/
noncomputable def debit (p c δ : ℝ) : ℕ → ℝ
  | 0 => 0
  | t+1 => debit p c δ t + gain p c t * δ

private theorem gain_nonnegative {p c : ℝ} (hp : 0 ≤ p) (hc : 0 ≤ c) (t : ℕ) :
    0 ≤ gain p c t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => exact add_nonneg hc (mul_nonneg hp ih)

private theorem pick_positive {Ω : Type*} [Fintype Ω] (π f : Ω → ℝ)
    (hπ : 0 ≤ π) (h1 : ∑ ω, π ω = 1) {b : ℝ} (h : b ≤ ∑ ω, π ω*f ω) :
    ∃ ω, 0 < π ω ∧ b ≤ f ω := by
  classical
  have ha : ∃ ω, 0 < π ω := by
    by_contra! hh
    have hn := sum_nonpos (s := (univ : Finset Ω)) (fun ω _ => hh ω)
    linarith
  obtain ⟨a,ha⟩ := ha
  by_contra! hn
  have ht : (∑ ω, π ω * f ω) < ∑ ω, π ω * b := by
    apply sum_lt_sum
    · intro ω _
      by_cases hp : 0 < π ω
      · exact (mul_lt_mul_of_pos_left (hn ω hp) hp).le
      · simp [le_antisymm (le_of_not_gt hp) (hπ ω)]
    · exact ⟨a,mem_univ _,mul_lt_mul_of_pos_left (hn a ha) ha⟩
  rw [← sum_mul,h1,one_mul] at ht
  linarith

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- A fully deterministic backward induction. The chosen outcome has positive
probability and maximizes a single combined matching/surviving-mass budget.
Previously chosen objects are never reintroduced. -/
theorem iterated (row : I → Finset J) (hthree : ∀ i, (row i).card = 3)
    (θ d s : ℝ) (hθ : θ ∈ Set.Icc 0 (1/100)) (hd : d ∈ Set.Icc 0 1)
    (hs : 0 < s) (herr : 2*d ≤ s^2)
    (hlin : ∀ j k, j ≠ k → (univ.filter (fun i => j ∈ row i ∧ k ∈ row i)).card ≤ 1) (T : ℕ) :
    let p := Real.exp (-θ)
    let c := θ*p^3
    ∀ x : I → ℝ, (∀ i, x i ∈ Set.Icc 0 (d*(p^2)^T)) →
      (∀ j, (∑ i ∈ univ.filter (fun i => j ∈ row i), x i) ≤ 1) →
      ∃ P : Finset I, (P : Set I).Pairwise (fun i k => Disjoint (row i) (row k)) ∧
        (∀ i ∈ P, 0 < x i) ∧
        gain p c T*(∑ i, x i) - debit p c ((Fintype.card J : ℝ)*s) T ≤ P.card := by
  classical
  let p := Real.exp (-θ)
  let c := θ*p^3
  let δ := (Fintype.card J : ℝ)*s
  let D := debit p c δ
  let A := gain p c
  have hp : 0 < p := Real.exp_pos _
  have hp1 : p ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hθ.1)
  have hp2 : 0 < p^2 := sq_pos_of_pos hp
  have hc : 0 ≤ c := mul_nonneg hθ.1 (pow_nonneg hp.le _)
  change ∀ x : I → ℝ, (∀ i, x i ∈ Set.Icc 0 (d*(p^2)^T)) →
    (∀ j, (∑ i ∈ univ.filter (fun i => j ∈ row i), x i) ≤ 1) →
    ∃ P : Finset I, (P : Set I).Pairwise (fun i k => Disjoint (row i) (row k)) ∧
      (∀ i ∈ P, 0 < x i) ∧ A T*(∑ i, x i) - D T ≤ P.card
  induction T with
  | zero =>
    intro x _ _
    exact ⟨∅,by simp,by simp,by simp [A,D,gain,debit]⟩
  | succ t ih =>
    intro x hx hload
    let π := outcome (rates row x θ)
    have hd' (i : I) : x i ∈ Set.Icc 0 d := by
      refine ⟨(hx i).1, (hx i).2.trans ?_⟩
      exact mul_le_of_le_one_right hd.1 (pow_le_one₀ hp2.le (pow_le_one₀ hp.le hp1))
    obtain ⟨hπ,h1,_⟩ := physical_survival row x θ d hθ.1 hd.1 hd' hload hlin
    obtain ⟨y,hy,hyave,hmatch⟩ := one_round row hthree x θ d s hθ hd hs herr hd' hload hlin
    have hA := gain_nonnegative hp.le hc t
    let f := fun m => ((chosen row m).card : ℝ) + A t * ∑ i, y m i
    have haveAve : (c+p*A t)*(∑ i, x i)-A t*δ ≤ ∑ m, π m*f m := by
      have hm := mul_le_mul_of_nonneg_left hyave hA
      have hrewrite : (∑ m, π m*f m) =
          (∑ m, π m*(chosen row m).card) + A t * ∑ m, π m * ∑ i, y m i := by
        simp only [f,mul_add,sum_add_distrib]
        congr 1
        conv_rhs => rw [mul_sum]
        apply sum_congr rfl
        intro m _
        ring
      rw [hrewrite]
      change c*(∑ i, x i) ≤ ∑ m, π m*(chosen row m).card at hmatch
      change A t*(p*(∑ i, x i)-δ) ≤ A t*(∑ m, π m * ∑ i, y m i) at hm
      nlinarith only [hm,hmatch]
    obtain ⟨m,hm,hf⟩ := pick_positive π f hπ h1 haveAve
    obtain ⟨hyn,hyub,hyload,hchosen,hcompat⟩ := hy m
    have hycap (i : I) : y m i ∈ Set.Icc 0 (d*(p^2)^t) := by
      refine ⟨hyn i,(hyub i).trans ((div_le_iff₀ hp2).mpr ?_)⟩
      simpa only [pow_succ, mul_assoc] using (hx i).2
    obtain ⟨P,hP,hPpos,hPbig⟩ := ih (y m) hycap hyload
    have hcross (i) (hi : i ∈ chosen row m) (k) (hk : k ∈ P) :
        Disjoint (row i) (row k) := hcompat i hi k (hPpos k hk)
    have hdis : Disjoint (chosen row m) P := by
      apply disjoint_left.mpr
      intro i hi hk
      obtain ⟨v,hv⟩ : (row i).Nonempty := card_pos.mp (by rw [hthree]; decide)
      exact disjoint_left.mp (hcross i hi i hk) hv hv
    refine ⟨chosen row m ∪ P,?_,?_,?_⟩
    · intro i hi k hk hik
      rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hk with hk|hk
      · exact hchosen hi hk hik
      · exact hcross i hi k hk
      · exact (hcross k hk i hi).symm
      · exact hP hi hk hik
    · intro i hi
      rcases mem_union.mp hi with hi|hi
      · by_contra! hn
        have hx0 : x i = 0 := le_antisymm hn (hx i).1
        have hb := (mem_filter.mp hi).2.1
        have hzero : π m = 0 := by
          unfold π outcome
          apply prod_eq_zero (mem_univ (Sum.inl i))
          change (if m (Sum.inl i) then 1-Real.exp (-(θ*x i)) else Real.exp (-(θ*x i))) = 0
          simp [hb,hx0]
        linarith
      · have hypos := (hPpos i hi).trans_le (hyub i)
        exact (div_pos_iff_of_pos_right hp2).mp hypos
    · rw [card_union_of_disjoint hdis, Nat.cast_add]
      change (c+p*A t)*(∑ i, x i) - (D t+A t*δ) ≤ _
      change _ ≤ ((chosen row m).card : ℝ) + A t*∑ i, y m i at hf
      linarith

#print axioms iterated
end TuzaSplit.EntropyIteratedRounding
