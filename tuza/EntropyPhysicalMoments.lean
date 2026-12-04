module

public import EntropyBernoulliSurvival
public import EntropySurvivalMoments

@[expose] public section


namespace TuzaSplit.EntropyPhysicalMoments

open Finset TuzaSplit.EntropyBernoulliSurvival TuzaSplit.EntropySurvivalMoments

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The finite set of marks under which all vertices of S survive. -/
noncomputable def live (row : I → Finset J) (S : Finset J) : Finset (I ⊕ J → Bool) :=
  univ.filter fun m => ∀ a ∈ S.biUnion (marksAt row), m a = false

private theorem chance_live (row : I → Finset J) (π : (I ⊕ J → Bool) → ℝ) (S : Finset J) :
    chance π (live row S) = ∑ m, if ∀ a ∈ S.biUnion (marksAt row), m a = false then π m else 0 := by
  classical
  simp only [chance, live, sum_filter]

private theorem live_mono (row : I → Finset J) {s t : Finset J} (h : s ⊆ t) :
    live row t ⊆ live row s := by
  simp only [live, subset_iff, mem_filter, mem_univ, true_and]
  intro m hm a ha
  obtain ⟨j,hj,ha⟩ := mem_biUnion.mp ha
  exact hm a (mem_biUnion.mpr ⟨j,h hj,ha⟩)

private theorem live_union (row : I → Finset J) (s t : Finset J) :
    live row s ∩ live row t = live row (s ∪ t) := by
  ext m
  simp only [mem_inter, live, mem_filter, mem_univ, true_and, Finset.union_biUnion]
  constructor
  · rintro ⟨hs,ht⟩ a ha
    rcases mem_union.mp ha with hx | hx
    · exact hs a hx
    · exact ht a hx
  · intro h
    exact ⟨fun a ha => h a (mem_union_left _ ha), fun a ha => h a (mem_union_right _ ha)⟩

omit [Fintype J] [DecidableEq I] in
private theorem incident_union_five (row : I → Finset J) (hthree : ∀ i, (row i).card = 3)
    (hlin : ∀ j k, j ≠ k → (univ.filter (fun i => j ∈ row i ∧ k ∈ row i)).card ≤ 1)
    {v : J} {i i' : I} (hi : v ∈ row i) (hi' : v ∈ row i') (hne : i ≠ i') :
    (row i ∪ row i').card = 5 := by
  have hint : row i ∩ row i' = {v} := by
    ext u
    simp only [mem_inter,mem_singleton]
    refine ⟨fun hu => ?_,fun h => h ▸ ⟨hi,hi'⟩⟩
    by_contra! h
    exact hne (card_le_one.mp (hlin u v h) i (by simp [hu.1, hi]) i' (by simp [hu.2,hi']))
  have hh := card_union_add_card_inter (row i) (row i')
  rw [hthree,hthree,hint,card_singleton] at hh
  omega

/-- Unconditional link variance under the actual compensated product distribution.
The unscaled surviving load Y is zero when v dies. Dividing Y by p² gives the raw
next load. No conditional probability or independence assumption on incident
triangle survivals is used. -/
theorem physical_link_moments (row : I → Finset J) (hthree : ∀ i, (row i).card = 3)
    (x : I → ℝ) (θ d : ℝ) (hθ : 0 ≤ θ) (hd : 0 ≤ d) (hx : ∀ i, x i ∈ Set.Icc 0 d)
    (hload : ∀ j, (∑ i ∈ univ.filter (fun i => j ∈ row i), x i) ≤ 1)
    (hlin : ∀ j k, j ≠ k → (univ.filter (fun i => j ∈ row i ∧ k ∈ row i)).card ≤ 1) (v : J) :
    let π := outcome (rates row x θ)
    let p := Real.exp (-θ)
    let H := univ.filter fun i => v ∈ row i
    let l := ∑ i : H, x i.val
    let Y := fun ω => ∑ i : H, markedMass (live row (row i.val)) (x i.val) ω
    p^3*l ≤ expectation π Y ∧
      expectation π (fun ω => (Y ω - markedMass (live row {v}) (p^2*l) ω)^2)
        ≤ d*l + (p^5 * Real.exp (10*(θ*d)) - p^5)*l^2 := by
  classical
  let π := outcome (rates row x θ)
  let p := Real.exp (-θ)
  let H := univ.filter fun i => v ∈ row i
  obtain ⟨hπ,h1,prob⟩ := physical_survival row x θ d hθ hd hx hload hlin
  have bounds (S : Finset J) :
      p ^ S.card ≤ chance π (live row S) ∧
        chance π (live row S) ≤ p ^ S.card * Real.exp ((S.card.choose 2 : ℝ)*(θ*d)) := by
    rw [chance_live, show p ^ S.card = Real.exp (-(S.card : ℝ)*θ) by
      unfold p
      rw [← Real.exp_nat_mul]
      congr 1
      ring]
    exact prob S
  have vprob : chance π (live row {v}) = p := by
    obtain ⟨lo,hi⟩ := bounds {v}
    simp at lo hi
    exact le_antisymm hi lo
  have einc (i : H) : v ∈ row i.val := (mem_filter.mp i.property).2
  have eref (i : H) : live row (row i.val) ⊆ live row {v} :=
    live_mono row (singleton_subset_iff.mpr (einc i))
  have elow (i : H) : p^3 ≤ chance π (live row (row i.val)) := by
    simpa only [hthree] using (bounds (row i.val)).1
  have pair (i k : H) (hne : i ≠ k) :
      chance π (live row (row i.val) ∩ live row (row k.val)) ≤ p^5 * Real.exp (10*(θ*d)) := by
    rw [live_union]
    have hcard := incident_union_five row hthree hlin (einc i) (einc k) (fun h => hne (Subtype.ext h))
    have b := (bounds (row i.val ∪ row k.val)).2
    rw [hcard] at b
    norm_num [Nat.choose] at b ⊢
    exact b
  exact link_moments π hπ h1 (live row {v}) (fun i : H => live row (row i.val)) eref
    (fun i : H => x i.val) p d (p^5*Real.exp (10*(θ*d)))
    (mul_nonneg (pow_nonneg (Real.exp_nonneg _) _) (Real.exp_nonneg _)) (fun i => hx i.val)
    vprob elow pair

#print axioms physical_link_moments
/-- Numerical conversion of the five-resource correlation bound into 2d
for a compensated nibble step of size θ ≤ 1/100. -/
theorem rescale_budget {θ d l : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) (1/100))
    (hd : d ∈ Set.Icc (0 : ℝ) 1) (hl : l ∈ Set.Icc (0 : ℝ) 1) :
    let p := Real.exp (-θ)
    d*l + (p^5 * Real.exp (10*(θ*d))-p^5)*l^2 ≤ 2*d*p^4 := by
  let p := Real.exp (-θ)
  change d*l + (p^5 * Real.exp (10*(θ*d))-p^5)*l^2 ≤ 2*d*p^4
  let u := 10*(θ*d)
  have hu : 0 ≤ u := by unfold u; exact mul_nonneg (by norm_num) (mul_nonneg hθ.1 hd.1)
  have hx : u ≤ d/10 := by
    unfold u
    nlinarith only [mul_nonneg hd.1 (sub_nonneg.mpr hθ.2)]
  have hh : 0 < 1-u := by linarith [hd.2]
  have he : Real.exp u ≤ 1 + 2*u := by
    have hlow : 1-u ≤ Real.exp (-u) := by linarith only [Real.add_one_le_exp (-u)]
    have hinted := mul_le_mul_of_nonneg_left hlow (Real.exp_nonneg u)
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hinted
    have hm : 0 ≤ u*(1-2*u) := mul_nonneg hu (by linarith [hd.2])
    exact (le_of_mul_le_mul_right (show Real.exp u * (1-u) ≤ (1+2*u)*(1-u) by nlinarith only [hinted,hm]) hh)
  have hp : 0 ≤ p := Real.exp_nonneg _
  have hp1 : p ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hθ.1)
  have hp4 : 1-4*θ ≤ p^4 := by
    have hp4' : p^4 = Real.exp (4*(-θ)) := by
      unfold p
      simpa only [Nat.cast_ofNat] using (Real.exp_nat_mul (-θ) 4).symm
    rw [hp4']
    linarith only [Real.add_one_le_exp (4*(-θ))]
  have h5 : p^5 ≤ 1 := pow_le_one₀ hp hp1
  have hneg : 0 ≤ Real.exp u - 1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hu)
  have hdif : p^5 * Real.exp u - p^5 ≤ d/5 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr h5) hneg, he, hx]
  have hl2 : l^2 ≤ 1 := pow_le_one₀ hl.1 hl.2
  change d*l + (p^5 * Real.exp u-p^5)*l^2 ≤ 2*d*p^4
  have h1 := mul_le_mul_of_nonneg_right hdif (sq_nonneg l)
  have h2 := mul_le_mul_of_nonneg_left hl2 (show 0 ≤ d/5 by exact div_nonneg hd.1 (by norm_num))
  have h3 := mul_le_mul_of_nonneg_right hp4 hd.1
  nlinarith only [h1,h2,h3, mul_nonneg hd.1 (sub_nonneg.mpr hl.2),
    mul_nonneg hd.1 (sub_nonneg.mpr hθ.2),hd.1]

#print axioms rescale_budget

end TuzaSplit.EntropyPhysicalMoments
