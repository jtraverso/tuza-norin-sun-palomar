module

public import ExplicitBoundCertificate

public section

namespace TuzaSplit.ExplicitBound

private theorem affine_interval_lower (lo hi y a b ε : ℝ)
    (hlo : lo ≤ y) (hhi : y ≤ hi)
    (hleft : ε ≤ a + b * lo) (hright : ε ≤ a + b * hi) : ε ≤ a + b * y := by
  by_cases hb : 0 ≤ b
  · linarith only [hleft, mul_le_mul_of_nonneg_left hlo hb]
  · linarith only [hright, mul_le_mul_of_nonpos_left hhi (le_of_not_ge hb)]

/-- An affine form is bounded by its values at the four corners of a rectangle. -/
theorem affine_rectangle_lower (lo hi floor roof y x a b c ε : ℝ)
    (hlo : lo ≤ y) (hhi : y ≤ hi) (hfloor : floor ≤ x) (hroof : x ≤ roof)
    (hleft : ε ≤ a + b * lo + c * floor) (hright : ε ≤ a + b * hi + c * floor)
    (htopLeft : ε ≤ a + b * lo + c * roof) (htopRight : ε ≤ a + b * hi + c * roof) :
    ε ≤ a + b * y + c * x := by
  by_cases hc : 0 ≤ c
  · have h := affine_interval_lower lo hi y (a + c * floor) b ε hlo hhi
      (by linarith only [hleft]) (by linarith only [hright])
    linarith only [h, mul_le_mul_of_nonneg_left hfloor hc]
  · have h := affine_interval_lower lo hi y (a + c * roof) b ε hlo hhi
      (by linarith only [htopLeft]) (by linarith only [htopRight])
    linarith only [h, mul_le_mul_of_nonpos_left hroof (le_of_not_ge hc)]

/-- The exact endpoints of the five final certificate bands at order 1,656. -/
def finalBandEndpoint : Fin 6 → ℚ :=
  ![17/250, 3/40, 39/500, 81/1000, 33/400, 114743/1377800]

/-- Common coordinate denominators and integer vertices used by the final tables. -/
def finalBandIntegerGeometry (i : Fin 5) : ℕ × List (ℤ × ℤ) :=
  ![(414000, [(28152,263179),(28152,263429),(31050,268975),(31050,269225)]),
    (414000, [(31050,268975),(31050,269225),(32292,271459),(32292,271709)]),
    (414000, [(32292,271459),(32292,271709),(33534,273943),(33534,274193)]),
    (414000, [(33534,273943),(33534,274193),(34155,275185),(34155,275435)]),
    (570409200, [(47058759,379149893),(47058759,379494343),
      (47503602,380039579),(47503602,380384029)])] i

/-- Exact agreement between the integer table vertices and the four corners
of each analytic band. -/
theorem final_band_encoded_corners (i : Fin 5) (v w : ℝ)
    (hv : v = (finalBandEndpoint i.castSucc : ℝ) ∨ v = (finalBandEndpoint i.succ : ℝ))
    (hw : w = 0 ∨ w = 1/3312) :
    ∃ j k : ℤ, (j,k) ∈ (finalBandIntegerGeometry i).2 ∧
      v = (j : ℝ)/(finalBandIntegerGeometry i).1 ∧
      2*(1655/6624+v+w) = (k : ℝ)/(finalBandIntegerGeometry i).1 := by
  have witness (right top : Bool) :
      let v' := finalBandEndpoint (if right then i.succ else i.castSucc)
      let w' : ℚ := if top then 1/3312 else 0
      ∃ j k : ℤ, (j,k) ∈ (finalBandIntegerGeometry i).2 ∧
        (v' : ℝ) = (j : ℝ)/(finalBandIntegerGeometry i).1 ∧
        2*(1655/6624+(v' : ℝ)+(w' : ℝ)) = (k : ℝ)/(finalBandIntegerGeometry i).1 := by
    let pair := (finalBandIntegerGeometry i).2.getD (2 * right.toNat + top.toNat) (0,0)
    refine ⟨pair.1,pair.2,?_⟩
    fin_cases i <;> cases right <;> cases top <;>
      norm_num [pair, finalBandIntegerGeometry, finalBandEndpoint, List.getD]
  rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
  · simpa using witness false false
  · simpa using witness false true
  · simpa using witness true false
  · simpa using witness true true

/-- The last eight orders use these five closed bands above `17/250`. -/
theorem final_band_coverage (y : ℝ) (hl : 17/250 ≤ y) (hu : y ≤ 114743/1377800) :
    ∃ i : Fin 5, (finalBandEndpoint i.castSucc : ℝ) ≤ y ∧
      y ≤ (finalBandEndpoint i.succ : ℝ) := by
  by_cases h1 : y ≤ 3/40
  · exact ⟨0, by norm_num [finalBandEndpoint]; exact hl,
      by norm_num [finalBandEndpoint]; exact h1⟩
  by_cases h2 : y ≤ 39/500
  · exact ⟨1, by norm_num [finalBandEndpoint]; exact le_of_not_ge h1,
      by norm_num [finalBandEndpoint]; exact h2⟩
  by_cases h3 : y ≤ 81/1000
  · exact ⟨2, by norm_num [finalBandEndpoint]; exact le_of_not_ge h2,
      by norm_num [finalBandEndpoint]; exact h3⟩
  by_cases h4 : y ≤ 33/400
  · exact ⟨3, by norm_num [finalBandEndpoint]; exact le_of_not_ge h3,
      by norm_num [finalBandEndpoint]; exact h4⟩
  · exact ⟨4, by norm_num [finalBandEndpoint]; exact le_of_not_ge h4,
      by norm_num [finalBandEndpoint]; exact hu⟩

/-- The density frontier lies below the kink of the return polygon at 1,656. -/
theorem final_window_floor_zero (y : ℝ) (hy : y ≤ 114743/1377800) :
    max 0 (3*y - (1655/6624 : ℝ)) = 0 := by
  apply max_eq_left
  linarith only [hy]

/-- An affine row in the readers' `(y,p)` coordinates is bounded by the four
evaluations obtained from the rectangle in `(y,x)`. -/
theorem final_band_affine_lower (i : Fin 5) (y x a b c ε : ℝ)
    (hl : (finalBandEndpoint i.castSucc : ℝ) ≤ y)
    (hu : y ≤ (finalBandEndpoint i.succ : ℝ))
    (hx : 0 ≤ x) (htop : x ≤ 1/3312)
    (corners : ∀ v w : ℝ,
      (v = (finalBandEndpoint i.castSucc : ℝ) ∨ v = (finalBandEndpoint i.succ : ℝ)) →
      (w = 0 ∨ w = 1/3312) → ε ≤ a+b*v+c*(2*(1655/6624+v+w))) :
    ε ≤ a+b*y+c*(2*(1655/6624+y+x)) := by
  let lo : ℝ := (finalBandEndpoint i.castSucc : ℝ)
  let hi : ℝ := (finalBandEndpoint i.succ : ℝ)
  have rewrite (v w : ℝ) :
      a+c*(2*(1655/6624))+(b+2*c)*v+2*c*w = a+b*v+c*(2*(1655/6624+v+w)) := by ring
  rw [← rewrite]
  apply affine_rectangle_lower lo hi 0 (1/3312) y x _ _ _ ε hl hu hx htop
  · rw [rewrite]; exact corners lo 0 (Or.inl rfl) (Or.inl rfl)
  · rw [rewrite]; exact corners hi 0 (Or.inr rfl) (Or.inl rfl)
  · rw [rewrite]; exact corners lo (1/3312) (Or.inl rfl) (Or.inr rfl)
  · rw [rewrite]; exact corners hi (1/3312) (Or.inr rfl) (Or.inr rfl)

/-- A checked table of integer rows for one final band contradicts a
nonpositive expectation once the sample types and vertex coordinates are linked
to the corresponding rows and corners. -/
theorem final_band_table_contradiction {D : Type*} [Fintype D]
    (i : Fin 5) (y x : ℝ) (d : ℕ) (a b c : D → ℤ) (μ : D → ℝ)
    (rows : List (ℤ × ℤ × ℤ)) (corners : List (ℤ × ℤ))
    (checked : affineTableCheck d rows corners = true)
    (hl : (finalBandEndpoint i.castSucc : ℝ) ≤ y)
    (hu : y ≤ (finalBandEndpoint i.succ : ℝ)) (hx : 0 ≤ x) (htop : x ≤ 1/3312)
    (hrows : ∀ t, (a t, b t, c t) ∈ rows)
    (hcorners : ∀ v w : ℝ,
      (v = (finalBandEndpoint i.castSucc : ℝ) ∨ v = (finalBandEndpoint i.succ : ℝ)) →
      (w = 0 ∨ w = 1/3312) →
      ∃ j k : ℤ, (j,k) ∈ corners ∧ v = (j : ℝ)/d ∧ 2*(1655/6624+v+w) = (k : ℝ)/d)
    (hμ : ∀ t, 0 ≤ μ t) (hmass : ∑ t, μ t = 1)
    (hexpect : (∑ t, μ t * ((a t : ℝ)+b t*y+c t*(2*(1655/6624+y+x)))) ≤ 0) : False := by
  have hd : 0 < d := by
    have h := checked
    simp only [affineTableCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1
  have hpoint (t : D) : 1/(d : ℝ) ≤ (a t : ℝ)+b t*y+c t*(2*(1655/6624+y+x)) := by
    apply final_band_affine_lower i y x _ _ _ _ hl hu hx htop
    intro v w hv hw
    obtain ⟨j, k, hmem, hy, hp⟩ := hcorners v w hv hw
    rw [hp, hy]
    exact (affine_table_margin checked (hrows t) hmem).2
  have hpositive : 1/(d : ℝ) ≤ ∑ t, μ t * ((a t : ℝ)+b t*y+c t*(2*(1655/6624+y+x))) := by
    calc
      _ = ∑ t, μ t * (1/(d : ℝ)) := by rw [← Finset.sum_mul, hmass, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hpoint t) (hμ t)
  exact (not_le_of_gt (by positivity : 0 < 1/(d : ℝ))) (hpositive.trans hexpect)

/-- Independently checked integer chunks imply the contradiction for the
original affine coefficients, using the downward coefficient rounding. -/
theorem final_band_chunks_contradiction {D : Type*} [Fintype D]
    (i : Fin 5) (y x s : ℝ) (a b c : D → ℤ) (A B C μ : D → ℝ)
    (chunks : List (List (ℤ × ℤ × ℤ)))
    (checked : ∀ chunk ∈ chunks,
      affineTableCheck (finalBandIntegerGeometry i).1 chunk (finalBandIntegerGeometry i).2 = true)
    (hl : (finalBandEndpoint i.castSucc : ℝ) ≤ y)
    (hu : y ≤ (finalBandEndpoint i.succ : ℝ)) (hx : 0 ≤ x) (htop : x ≤ 1/3312)
    (hrows : ∀ t, (a t, b t, c t) ∈ chunks.flatten)
    (hs : 0 < s) (hμ : ∀ t, 0 ≤ μ t) (hmass : ∑ t, μ t = 1)
    (ha : ∀ t, (a t : ℝ) ≤ s * A t) (hb : ∀ t, (b t : ℝ) ≤ s * B t)
    (hc : ∀ t, (c t : ℝ) ≤ s * C t)
    (hexpect : (∑ t, μ t * (A t+B t*y+C t*(2*(1655/6624+y+x)))) ≤ 0) : False := by
  have hd : 0 < (finalBandIntegerGeometry i).1 := by
    fin_cases i <;> decide
  apply final_band_table_contradiction i y x (finalBandIntegerGeometry i).1 a b c μ
    chunks.flatten (finalBandIntegerGeometry i).2 (affineTableCheck_flatten hd chunks checked)
    hl hu hx htop hrows (final_band_encoded_corners i) hμ hmass
  have hy : 0 ≤ y := by
    have hlo : 0 ≤ (finalBandEndpoint i.castSucc : ℝ) := by
      fin_cases i <;> norm_num [finalBandEndpoint]
    exact hlo.trans hl
  have hp : 0 ≤ 2*(1655/6624+y+x) := by positivity
  calc
    _ ≤ ∑ t, μ t * (s * (A t+B t*y+C t*(2*(1655/6624+y+x)))) := by
      apply Finset.sum_le_sum
      intro t _
      have ht := (div_le_iff₀ hs).mp
        (scaled_affine_lower s (A t) (B t) (C t) (a t) (b t) (c t) y _
          hs hy hp (ha t) (hb t) (hc t))
      simpa only [mul_comm s] using mul_le_mul_of_nonneg_left ht (hμ t)
    _ = s * ∑ t, μ t * (A t+B t*y+C t*(2*(1655/6624+y+x))) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
    _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs.le hexpect

#print axioms final_band_coverage
#print axioms final_band_encoded_corners
#print axioms final_window_floor_zero
#print axioms final_band_affine_lower
#print axioms final_band_table_contradiction
#print axioms final_band_chunks_contradiction

end TuzaSplit.ExplicitBound
