module

public import Entropy93Layers
public import EntropyLocalGain
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section


namespace TuzaSplit.Entropy93

open Finset MeasureTheory Set
open scoped Interval

/-- Coefficient in the Gibbs bound for the integer price tags. -/
noncomputable def tagFactor (M : ℕ) : ℝ := 844/1000 + 1107/(1000*(M : ℝ))

private theorem price_weight (M : ℕ) (hm : 0 < M) :
    (M : ℝ)*tagFactor M = (844*(M : ℝ)+1107)/1000 := by
  unfold tagFactor
  field_simp

private theorem exp_power_lower (n : ℕ) :
    (271828/100000 : ℝ)^n ≤ Real.exp n := by
  have h : (271828/100000 : ℝ) ≤ Real.exp 1 :=
    (lt_trans (by norm_num) Real.exp_one_gt_d9).le
  simpa only [← Real.exp_nat_mul, mul_one] using pow_le_pow_left₀ (by norm_num) h n

/-- If the normalized repair reaches 0.99/E, its own price distribution
has a level with enough mass for the 59-level count. -/
theorem exists_entropy59_layer {T : Type*} (F : Finset T) (w d : T → ℝ)
    (hw : ∀ i ∈ F, 0 ≤ w i) (hd : ∀ i ∈ F, d i ∈ Icc (0 : ℝ) 1)
    (hcap : (∑ i ∈ F, w i) ≤ 1/6)
    (hcost : 99/(100*(scale : ℝ)) ≤ ∑ i ∈ F, w i*d i) :
    ∃ s ∈ Ioc (0 : ℝ) 1, let M := ⌈3/s⌉₊
      3*((M : ℝ)*tagFactor M)/(198*(scale : ℝ)) < layerMass F w d s := by
  classical
  by_contra! h
  let a : ℝ := (9*844)/(198000*(scale : ℝ))
  let b : ℝ := (3*(844+1107))/(198000*(scale : ℝ))
  let t : ℝ := 6*a
  have ht : 0 < t := by norm_num [t,a,scale]
  have ht1 : t ≤ 1 := by norm_num [t,a,scale]
  have ha : 0 < a := by norm_num [a,scale]
  have hsmall (s : ℝ) : layerMass F w d s ≤ 1/6 := by
    apply le_trans _ hcap
    apply Finset.sum_le_sum
    intro i hi
    by_cases hs : s ∈ Iic (d i)
    · simp [Set.indicator_of_mem hs]
    · simpa [Set.indicator_of_notMem hs] using hw i hi
  have hlarge (s : ℝ) (hs : s ∈ Icc t 1) : layerMass F w d s ≤ a*s⁻¹+b := by
    have hs0 := ht.trans_le hs.1
    have hceil := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (3 : ℝ)/s)).le
    have hpos : 0 < ⌈(3 : ℝ)/s⌉₊ := Nat.ceil_pos.mpr (by positivity)
    have hl := le_of_not_gt (h s ⟨hs0,hs.2⟩)
    rw [price_weight _ hpos] at hl
    norm_num [a,b,scale, div_eq_mul_inv] at hl hceil ⊢
    linarith only [hceil, hl]
  have hi {x y : ℝ} : IntervalIntegrable (layerMass F w d) volume x y := by
    have he : layerMass F w d = ∑ i ∈ F, (Set.Iic (d i)).indicator (fun _ => w i) := by
      funext z
      simp only [layerMass, Finset.sum_apply]
    rw [he]
    exact IntervalIntegrable.sum F (fun i _ =>
      ⟨intervalIntegrable_const.1.indicator measurableSet_Iic,
        intervalIntegrable_const.2.indicator measurableSet_Iic⟩)
  have hInv : IntervalIntegrable (fun x : ℝ => x⁻¹) volume t 1 := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_id.inv₀
    intro x hx
    rw [uIcc_of_le ht1] at hx
    exact (ht.trans_le hx.1).ne'
  have h1 : (∫ x in (0 : ℝ)..t, layerMass F w d x) ≤ t/6 := by
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, div_eq_mul_inv, one_mul] using
      intervalIntegral.integral_mono_on ht.le hi intervalIntegrable_const (fun x _ => hsmall x)
  have h2 := intervalIntegral.integral_mono_on ht1 hi
    ((hInv.const_mul a).add (intervalIntegrable_const (c := b))) hlarge
  rw [intervalIntegral.integral_add (hInv.const_mul a) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, integral_inv_of_pos ht zero_lt_one,
    intervalIntegral.integral_const, smul_eq_mul] at h2
  have hlog : Real.log (1/t) < 24 := by
    apply (Real.log_lt_iff_lt_exp (by positivity : 0 < 1/t)).mpr
    exact (show 1/t < (271828/100000 : ℝ)^24 by norm_num [t,a,scale]).trans_le
      (by simpa only [Nat.cast_ofNat] using exp_power_lower 24)
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (a := 0) (b := t) (c := 1) (f := layerMass F w d) hi hi
  rw [layer_integral F w d hd] at hadd
  have hm := mul_lt_mul_of_pos_left hlog ha
  have hj : (1-t)*b ≤ b :=
    mul_le_of_le_one_left (by norm_num [b,scale]) (by linarith)
  have hb : t/6+24*a+b < 99/(100*(scale : ℝ)) := by norm_num [t,a,b,scale]
  linarith only [hcost, h1, h2, hadd, hm, hj, hb]

theorem entropy59_level_bounds (s h : ℝ) (hs : 0 < s) (hs1 : s ≤ 1)
    (hcap : h ≤ 1/6) (hlarge :
      3*((⌈3/s⌉₊ : ℝ)*tagFactor ⌈3/s⌉₊)/(198*(scale : ℝ)) < h) :
    let M := ⌈3/s⌉₊
    3 ≤ M ∧ M < 14*scale ∧ tagFactor M/(198*(scale : ℝ)) < h/(3*M) ∧
      1/(2^41 : ℝ) < h/(3*M) := by
  dsimp
  let M := ⌈3/s⌉₊
  change 3*((M : ℝ)*tagFactor M)/(198*(scale : ℝ)) < h at hlarge
  change 3 ≤ M ∧ M < 14*scale ∧ tagFactor M/(198*(scale : ℝ)) < h/(3*M) ∧
      1/(2^41 : ℝ) < h/(3*M)
  have h3 : (3 : ℝ) ≤ M := ((le_div_iff₀ hs).mpr (by linarith) : (3 : ℝ) ≤ 3/s).trans (Nat.le_ceil _)
  have hn : 0 < M := by exact_mod_cast (show 0 < (M : ℝ) by linarith)
  have hM : 0 < (M : ℝ) := by exact_mod_cast hn
  have hb : tagFactor M/(198*(scale : ℝ)) < h/(3*M) := by
    apply (lt_div_iff₀ (by positivity : (0 : ℝ) < 3*M)).mpr
    convert hlarge using 1
    ring
  refine ⟨by exact_mod_cast h3, ?_, hb, ?_⟩
  · rw [price_weight M hn] at hlarge
    have hz : (M : ℝ) < 14*(scale : ℝ) := by
      norm_num [scale] at hlarge
      have heq : 14*(scale : ℝ) = 82600000000 := by norm_num [scale]
      rw [heq]
      linarith only [hcap, hlarge]
    exact_mod_cast hz
  · apply lt_trans _ hb
    unfold tagFactor
    have hh : (0 : ℝ) ≤ 1107/(1000*(M : ℝ)) := by positivity
    norm_num [scale]
    linarith only [hh]

private theorem gibbs_partition (q : ℕ) (hq : 0 < q) :
    ∑ j ∈ range (q+1), Real.exp (-(2*(j : ℝ)/(q : ℝ))) ≤ 1+(q : ℝ)*(433/1000) := by
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  let t : ℝ := 2/(q : ℝ)
  let r := Real.exp (-t)
  have ht : 0 < t := by unfold t; positivity
  have hr : 0 < r := Real.exp_pos _
  have hrpow : r^q = Real.exp (-2) := by
    rw [show r = Real.exp (-t) from rfl, ← Real.exp_nat_mul]
    congr 1
    dsimp only [t]
    field_simp
  have hZ : (∑ j ∈ range (q+1), Real.exp (-(2*(j : ℝ)/(q : ℝ)))) =
      1 + (∑ j ∈ range q, r^j)*r := by
    calc
      _ = ∑ j ∈ range (q+1), r^j := by
        apply sum_congr rfl
        intro j _
        dsimp only [t,r]
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      _ = _ := by rw [sum_range_succ',sum_mul]; simp only [pow_succ, pow_zero, add_comm]
  have hrden : t*r ≤ 1-r := by
    have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp t) hr.le
    have he : Real.exp t*r = 1 := by dsimp only [r]; rw [← Real.exp_add]; simp
    linarith only [hh,he]
  have hgeom := geom_sum_mul_neg r q
  rw [hrpow] at hgeom
  have hsum := mul_le_mul_of_nonneg_left hrden (show 0 ≤ ∑ j ∈ range q, r^j by positivity)
  have hquot : (∑ j ∈ range q, r^j)*r ≤ (q : ℝ)*(1-Real.exp (-2))/2 := by
    apply (mul_le_mul_iff_right₀ ht).mp
    calc
        t*((∑ j ∈ range q, r^j)*r) = (∑ j ∈ range q, r^j)*(t*r) := by ring
        _ ≤ (∑ j ∈ range q, r^j)*(1-r) := hsum
        _ = 1-Real.exp (-2) := hgeom
        _ = t*((q : ℝ)*(1-Real.exp (-2))/2) := by dsimp only [t]; field_simp
  have he1 : Real.exp 1 < 2719/1000 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he2 : Real.exp 2 ≤ (2719/1000 : ℝ)^2 := by
    rw [show (2 : ℝ) = 1+1 by norm_num,Real.exp_add,pow_two]
    exact mul_self_le_mul_self (Real.exp_nonneg _) he1.le
  have hneg : (134/1000 : ℝ) ≤ Real.exp (-2) := by
    rw [Real.exp_neg, ← one_div]
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    linarith only [he2]
  rw [hZ]
  linarith only [hquot, mul_le_mul_of_nonneg_left hneg hqR.le]

/-- Gibbs estimate for adjusted tags on the three cyclic placements. -/
theorem entropy59_tag_distribution (q : ℕ) (hq : 0 < q) (P : ℕ → ℝ)
    (hP : ∀ j ∈ range (q+1), 0 ≤ P j) (h1 : ∑ j ∈ range (q+1), P j = 1)
    (hmean : (∑ j ∈ range (q+1), P j*(j : ℝ)) = (q : ℝ)/3) :
    -(∑ j ∈ range (q+1), P j*Real.log (P j)) ≤
      Real.log (((q+1 : ℕ) : ℝ)*tagFactor (q+1)) := by
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have h := gibbs_finite (range (q+1)) P (fun j => 2*(j : ℝ)/(q : ℝ)) hP h1
  have he : (∑ j ∈ range (q+1), P j*(2*(j : ℝ)/(q : ℝ))) = 2/3 := by
    calc
      _ = (∑ j ∈ range (q+1), P j*(j : ℝ))*(2/(q : ℝ)) := by
        rw [sum_mul]
        apply sum_congr rfl
        intro j _
        ring
      _ = _ := by rw [hmean]; field_simp
  rw [he] at h
  have hzpos : 0 < ∑ j ∈ range (q+1), Real.exp (-(2*(j : ℝ)/q)) :=
    sum_pos (fun _ _ => Real.exp_pos _) ⟨0,by simp⟩
  have hlog := Real.log_le_log hzpos (gibbs_partition q hq)
  have hx := Real.exp_bound' (x := (2/3 : ℝ)) (by norm_num) (by norm_num) (n := 8) (by decide)
  have hexp : Real.exp (2/3 : ℝ) ≤ 1948/1000 :=
    hx.trans (by norm_num [Finset.sum_range_succ])
  have hpos : 0 < 1+(q : ℝ)*(433/1000) := by positivity
  have hx2 : Real.exp (2/3 : ℝ)*(1+(q : ℝ)*(433/1000)) ≤
      ((q+1 : ℕ) : ℝ)*tagFactor (q+1) := by
    rw [price_weight _ (by positivity),Nat.cast_add,Nat.cast_one]
    have hh := mul_le_mul_of_nonneg_right hexp hpos.le
    linarith only [hh, hqR]
  have hfinal := Real.log_le_log (mul_pos (Real.exp_pos _) hpos) hx2
  rw [Real.log_mul (Real.exp_ne_zero _) hpos.ne',Real.log_exp] at hfinal
  linarith only [h,hlog,hfinal]

theorem entropy59_initial_log : Real.log (11*(scale : ℝ)) < 249/10 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num [scale] : 0 < 11*(scale : ℝ))).mpr
  have h := Real.exp_bound' (x := (1/10 : ℝ)) (by norm_num) (by norm_num) (n := 6) (by decide)
  have he : Real.exp (1/10 : ℝ) ≤ 1106/1000 := h.trans (by norm_num [sum_range_succ])
  have h25 : (271828/100000 : ℝ)^25 ≤ Real.exp 25 := by
    simpa only [Nat.cast_ofNat] using exp_power_lower 25
  rw [show (249/10 : ℝ) = 25-1/10 by norm_num,Real.exp_sub]
  apply (lt_div_iff₀ (Real.exp_pos _)).mpr
  exact (mul_le_mul_of_nonneg_left he (by norm_num [scale])).trans_lt
    ((show 11*(scale : ℝ)*(1106/1000) < (271828/100000 : ℝ)^25 by norm_num [scale]).trans_le h25)

theorem entropy59_initial_potential (M : ℕ) (hM : 0 < M) (p φ : ℝ)
    (hmass : tagFactor M/(198*(scale : ℝ)) < p)
    (hφ : 3*p*Real.log (18*p/tagFactor M) ≤ φ) : -(3*p)*(249/10) < φ := by
  have hposM : 0 < (M : ℝ) := by exact_mod_cast hM
  have htag : 0 < tagFactor M := by unfold tagFactor; positivity
  have hE : 0 < 198*(scale : ℝ) := by norm_num [scale]
  have hp : 0 < p := (div_pos htag hE).trans hmass
  have hlow : (11*(scale : ℝ))⁻¹ < 18*p/tagFactor M := by
    apply (lt_div_iff₀ htag).mpr
    have h := (div_lt_iff₀ hE).mp hmass
    norm_num [scale] at h ⊢
    linarith only [h]
  have hlog := Real.log_lt_log (by norm_num [scale] : 0 < (11*(scale : ℝ))⁻¹) hlow
  rw [Real.log_inv] at hlog
  have hbetter : -(249/10) < Real.log (18*p/tagFactor M) := by linarith only [entropy59_initial_log,hlog]
  have hstep := mul_lt_mul_of_pos_left hbetter (show 0 < 3*p by positivity)
  linarith only [hstep,hφ]

#print axioms entropy59_tag_distribution
#print axioms entropy59_initial_potential

/-- Three identical tag histograms in the initial partition yield the claimed
lower bound, with the entropy term evaluated on that same distribution. -/
theorem entropy59_from_tag_areas (q : ℕ) (hq : 0 < q) (P : ℕ → ℝ)
    (hP : ∀ j ∈ range (q+1), 0 ≤ P j) (h1 : ∑ j ∈ range (q+1), P j = 1)
    (hmean : (∑ j ∈ range (q+1), P j*(j : ℝ)) = (q : ℝ)/3)
    (p φ : ℝ) (hmass : tagFactor (q+1)/(198*(scale : ℝ)) < p)
    (hareas : 3*p*(∑ j ∈ range (q+1), P j*Real.log (18*(q+1)*p*P j)) ≤ φ) :
    -(3*p)*(249/10) < φ := by
  let M := q+1
  have hM : 0 < M := Nat.succ_pos _
  have hMR : 0 < (M : ℝ) := by exact_mod_cast hM
  have hb : 0 < tagFactor M := by unfold tagFactor; positivity
  have hp : 0 < p := (div_pos hb (by norm_num [scale])).trans hmass
  have hC : 0 < 18*(M : ℝ)*p := by positivity
  have hh := entropy59_tag_distribution q hq P hP h1 hmean
  apply entropy59_initial_potential M hM p φ hmass
  apply le_trans _ hareas
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he :
      (∑ j ∈ range (q+1), P j*Real.log (18*(M : ℝ)*p*P j)) =
        Real.log (18*(M : ℝ)*p) + ∑ j ∈ range (q+1), P j*Real.log (P j) := by
    calc
      _ = ∑ j ∈ range (q+1), (P j*Real.log (18*(M : ℝ)*p) + P j*Real.log (P j)) := by
        apply sum_congr rfl
        intro j _
        by_cases hz : P j = 0
        · simp [hz]
        · rw [Real.log_mul hC.ne' hz,mul_add]
      _ = _ := by rw [sum_add_distrib, ← sum_mul, h1, one_mul]
  have hv : Real.log (18*p/tagFactor M) =
      Real.log (18*(M : ℝ)*p)-Real.log ((M : ℝ)*tagFactor M) := by
    rw [← Real.log_div hC.ne' (mul_pos hMR hb).ne']
    congr 1
    field_simp
  rw [hv]
  push_cast [M] at he
  rw [he]
  dsimp only [M]
  push_cast at hh ⊢
  linarith only [hh]

/-- Histogram of the three integer tags of physical triangles with normalized
weights. Each tag has one third of its triangle's weight. -/
noncomputable def tagHistogram {A : Type*} (F : Finset A) (w : A → ℝ)
    (tag : A → Fin 3 → ℕ) (j : ℕ) : ℝ :=
  ∑ t ∈ F, ∑ i, if tag t i = j then w t/3 else 0

private theorem tag_moment {A : Type*} (q : ℕ) (F : Finset A) (w : A → ℝ)
    (tag : A → Fin 3 → ℕ) (hb : ∀ t ∈ F, ∀ i, tag t i ≤ q) (f : ℕ → ℝ) :
    (∑ j ∈ range (q+1), tagHistogram F w tag j * f j) =
      ∑ t ∈ F, ∑ i, w t/3 * f (tag t i) := by
  classical
  simp only [tagHistogram, Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro t ht
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have hmem : tag t i ∈ range (q+1) := mem_range.mpr (Nat.lt_succ_of_le (hb t ht i))
  simp only [ite_mul, zero_mul]
  rw [sum_ite_eq_of_mem _ _ _ hmem]

theorem entropy59_physical_tags {A : Type*} (q : ℕ) (hq : 0 < q)
    (F : Finset A) (w : A → ℝ) (tag : A → Fin 3 → ℕ)
    (hw : ∀ t ∈ F, 0 ≤ w t) (hw1 : ∑ t ∈ F, w t = 1)
    (ht : ∀ t ∈ F, ∑ i, tag t i = q) :
    -(∑ j ∈ range (q+1), tagHistogram F w tag j * Real.log (tagHistogram F w tag j)) ≤
      Real.log (((q+1 : ℕ) : ℝ)*tagFactor (q+1)) := by
  have hb (t) (h : t ∈ F) (i) : tag t i ≤ q := by
    rw [← ht t h]
    exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  apply entropy59_tag_distribution q hq
  · intro j _
    exact sum_nonneg fun t ht' => sum_nonneg fun i _ =>
      ite_nonneg (div_nonneg (hw t ht') (by norm_num)) le_rfl
  · have h := tag_moment q F w tag hb (fun _ => 1)
    have hmul (x : ℝ) : 3*(x/3) = x := by ring
    simpa [hmul,hw1] using h
  · have h := tag_moment q F w tag hb (fun j => (j : ℝ))
    rw [h]
    calc
      _ = ∑ t ∈ F, w t/3 * (q : ℝ) := by
        apply sum_congr rfl
        intro t ht'
        have hs : (∑ i, (tag t i : ℝ)) = (q : ℝ) := by exact_mod_cast ht t ht'
        rw [← mul_sum, hs]
      _ = _ := by rw [← sum_mul,← sum_div,hw1]; ring

#print axioms entropy59_physical_tags
#print axioms entropy59_from_tag_areas

#print axioms exists_entropy59_layer
#print axioms entropy59_level_bounds

end TuzaSplit.Entropy93
