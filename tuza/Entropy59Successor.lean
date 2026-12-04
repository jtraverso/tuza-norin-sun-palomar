module

public import Entropy59System
public import Entropy59FrameDensity
public import Entropy59TripleTransport
public import Entropy59JointTests
public import Entropy59StepBudget
public import Entropy59ReferenceCharge
public import Entropy59Process

@[expose] public section


namespace TuzaSplit.Entropy59Successor

open Finset WeakCutPartition Entropy59Frames Entropy59JointTests Entropy59TripleTransport
open Entropy59PhysicalGain Entropy59Exceptions Entropy93

set_option exponentiation.threshold 1200
set_option maxHeartbeats 1200000

variable {V Ω T : Type} [Fintype V] [DecidableEq V] [Fintype Ω] [DecidableEq Ω] [Fintype T]

variable (D : System V Ω T)

private theorem chart_data (s : State D.side) (labels : Triple s.k) (t : T)
    (hl : ∀ j, s.color (D.tri t j) = labels j) {p : ℝ}
    (ht : survives D.tri D.weight s.color s.X (p/10^6) t) :
    (∀ j, Fintype.card (Cell s.color (labels j)) = s.m) ∧
    (∀ j (x : Cell s.color (labels j)), D.side x.val = j) := by
  constructor
  · intro j
    rw [←hl j]
    apply s.balanced.regular
    intro hx
    have diff := (by decide : ∀ j : Fin 3, j ≠ j+1) j
    exact ht (D.tri t j,D.tri t (j+1)) ⟨j,j+1,diff,rfl,rfl⟩ (Or.inr (Or.inl hx))
  · intro j x
    rw [←s.side_eq,x.property,←hl j,s.side_eq,D.part]

private theorem bounds (s : State D.side) (p : ℝ) (hp : 1/(2:ℝ)^41 ≤ p)
    (fits : (2:ℕ)^600*2^369*s.k^3 ≤ Fintype.card V)
    (labels : Triple s.k) (hf : ∀ j, Fintype.card (Cell s.color (labels j)) = s.m)
    (hs : ∀ j (x : Cell s.color (labels j)), D.side x.val = j) :
    let F := makeFrame s.color D.side labels hf hs
    let U := matrix (referenceLoad D.edges D.weight) (chart D.sites F)
    cyclicMass U ≤ stepDelta p*(Fintype.card (Fin s.m) : ℝ)^3 := by
  classical
  intro F U
  have nonneg (q : Ω) : 0 ≤ referenceLoad D.edges D.weight q :=
    sum_nonneg fun t _ => sum_nonneg fun _ _ => ite_nonneg (D.nonneg t) le_rfl
  let := D.dec
  have hcount := local_count D.G (embed F) U (fun e => nonneg _)
    (fun e => (D.load_eq _).trans_le (D.capacity _)) (by
      rintro ⟨j,x,y⟩ h
      change 0 < referenceLoad D.edges D.weight (D.sites.symm (pointPair F j (x,y))) at h
      rw [D.load_eq,D.sites.apply_symm_apply] at h
      change D.G.Adj (vertex F j x) (vertex F (j+1) y)
      by_cases hj : j=2
      · apply D.G.adj_symm
        apply D.supported
        simpa [pointPair,ordered,hj] using h
      · apply D.supported
        simpa [pointPair,ordered,hj] using h)
  have countR : ((D.G.cliqueFinset 3).card : ℝ) ≤ (2:ℝ)^600*(Fintype.card V : ℝ)^2 := by
    exact_mod_cast D.count
  rw [Fintype.card_fin]
  exact hcount.trans (countR.trans ((step_count _ _ _ s.balanced.chunk_lower fits).trans
    (mul_le_mul_of_nonneg_right (step_bounds p hp).1 (by positivity))))

/-- The local choice is shared by every triangle with these three classes. -/
private theorem tests (s : State D.side) [NeZero s.m] (p : ℝ) (hp : 1/(2:ℝ)^41 ≤ p)
    (fits : (2:ℕ)^600*2^369*s.k^3 ≤ Fintype.card V) (labels : Triple s.k) :
    ∃ b ≤ 2^740, ∃ l : Fin 3 × Fin s.m → Label b,
      ∀ (t : T) (hl : ∀ j, s.color (D.tri t j) = labels j)
      (ht : survives D.tri D.weight s.color s.X (p/10^6) t),
      let data := chart_data D s labels t hl ht
      let F := makeFrame s.color D.side labels data.1 data.2
      let U := matrix (referenceLoad D.edges D.weight) (chart D.sites F)
      1385/1000 < ∑ j, (((∑ a : Fin s.m × Fin s.m, area a * blockValue U l (j,a) *
        Real.log (blockValue U l (j,a))) - density U j * Real.log (density U j))/density U j) := by
  classical
  by_cases active : ∃ t : T, (∀ j, s.color (D.tri t j) = labels j) ∧
      survives D.tri D.weight s.color s.X (p/10^6) t
  · obtain ⟨t,hl,ht⟩ := active
    have h := chart_data D s labels t hl ht
    let F := makeFrame s.color D.side labels h.1 h.2
    let W := referenceLoad D.edges D.weight
    let U := matrix W (chart D.sites F)
    have ueq (j x) : U (j,x) = edgeLoad D.tri D.weight (pointPair F j x).val := by
      change referenceLoad _ _ (D.sites.symm _) = _
      rw [D.load_eq,D.sites.apply_symm_apply]
    obtain ⟨b,hb,l,g⟩ := physical_gain U p ((by positivity : (0:ℝ)<1/2^41).trans_le hp)
      (fun e => sum_nonneg fun t _ => sum_nonneg fun _ _ => ite_nonneg (D.nonneg t) le_rfl)
      (fun e => (ueq e.1 e.2).trans_le (D.capacity _))
      (Entropy59FrameDensity.density_of_survives D.tri D.weight s.color D.side s.X _ t ht labels hl F U ueq)
      (2^740) (by simpa only [Nat.cast_pow,Nat.cast_ofNat,stepDelta] using (step_bounds p hp).2)
      (bounds D s p hp fits labels h.1 h.2)
    refine ⟨b,hb,l,?_⟩
    intro t' hl' ht'
    exact g
  · exact ⟨0,by omega,fun _ _ => (false,false),fun t hl ht => (active ⟨t,hl,ht⟩).elim⟩

/-- A single common partition delivers all the gains and all the invariants
of a new state. No collection of compatible local tests is needed as input. -/
theorem successor (s : State D.side) (p : ℝ) (hp : 1/(2:ℝ)^41 ≤ p)
    (hmass : ∑ t, D.weight t = p*(Fintype.card V : ℝ)^2)
    (fits : (2:ℕ)^600*2^369*s.k^3 ≤ Fintype.card V) :
    ∃ y : State D.side, y.k ≤ 2^(2^742*s.k^2) ∧
      (1385/1000)*(1-3/10^6)*p*(Fintype.card V : ℝ)^2 ≤ energy D y - energy D s := by
  classical
  let : NeZero s.m := ⟨s.balanced.chunk_pos.ne'⟩
  choose b hb l good using tests D s p hp fits
  have big : 10^6*2^41 ≤ Fintype.card V :=
    (Nat.le_mul_of_pos_right _ s.balanced.chunk_pos).trans s.balanced.chunk_upper
  obtain ⟨k',m',X',c',parent,read,hbal,hsize,hold,hr⟩ :=
    joint_tests s.color D.side (position (m:=s.m) s.color) b hb l s.balanced.order_pos (le_refl _) big
  let y : State D.side := ⟨k',c',s.sideOf ∘ parent,fun v => by
    change s.sideOf (parent (c' v)) = _
    rw [hold,s.side_eq],m',X',hbal⟩
  refine ⟨y,hsize,?_⟩
  let S := survivingSet D.tri D.weight s.color s.X (p/10^6)
  let W := referenceLoad D.edges D.weight
  let f := Prod.map parent parent
  have same : f ∘ keyOf D y = keyOf D s := by
    funext v
    exact Prod.ext (hold _) (hold _)
  have hm := surviving_mass D.tri D.weight s.color s.X s.m p
    ((by positivity : (0:ℝ) ≤ 1/2^41).trans hp) D.nonneg D.capacity (by
      intro u
      simpa only [Fintype.card_subtype] using s.balanced.fiber_upper (s.color u))
    (small_part _ _ p hp s.balanced.chunk_upper) (small_part _ _ p hp s.balanced.exceptional) hmass
  have per (t : T) (ht : t ∈ S) : (1385/1000 : ℝ) ≤ ∑ j,
      increment W (keyOf D y) f (f (keyOf D y (D.edges t j))) /
        cellMass W (f ∘ keyOf D y) (f (keyOf D y (D.edges t j))) := by
    let labels (j : Fin 3) := s.color (D.tri t j)
    have ht' : survives D.tri D.weight s.color s.X (p/10^6) t := (mem_filter.mp ht).2
    have h := chart_data D s labels t (fun _ => rfl) ht'
    let F := makeFrame s.color D.side labels h.1 h.2
    let pair := parentPair labels
    let recover (j : Fin 3) (v : Fin k' × Fin k') :=
      let e := ordered j v.1 v.2
      (read labels j e.1,read labels (j+1) e.2)
    have decode (j : Fin 3) (x : Fin s.m) :
        read labels j (c' (vertex F j x)) = l labels (j,x) := by
      have ha := vertex_side F j x
      have hd := hr labels (vertex F j x) (by rw [ha]; exact vertex_class F j x)
      rw [ha,position_vertex] at hd
      exact hd
    have tr := transport W (fun q => sum_nonneg fun t _ => sum_nonneg fun _ _ =>
      ite_nonneg (D.nonneg t) le_rfl) (keyOf D y) f pair (chart D.sites F)
      (fun j => by rw [same]; exact chart_fiber D.sites F j) (l labels) recover (by
        intro j x
        change recover j (pairKey (fun q => (D.sites q).val) c' (D.sites.symm (pointPair F j x))) = _
        by_cases hj : j=2 <;> simp [recover,pairKey,pointPair,ordered,hj,decode])
    have idx (j : Fin 3) : f (keyOf D y (D.edges t (D.perm j))) = pair j := by
      change (f ∘ keyOf D y) _ = _
      rw [same]
      change pairKey (fun q => (D.sites q).val) s.color _ = _
      simp only [pairKey,D.endpoints]
      by_cases hj : j=2 <;> simp [pair,parentPair,ordered,hj,labels]
    let val (z : Fin s.k × Fin s.k) := increment W (keyOf D y) f z / cellMass W (f ∘ keyOf D y) z
    calc
      _ ≤ ∑ j, val (pair j) := (good labels t (fun _ => rfl) ht').le.trans tr
      _ = ∑ j, val (f (keyOf D y (D.edges t (D.perm j)))) := sum_congr rfl fun j _ => congrArg val (idx j).symm
      _ = _ := D.perm.sum_comp (fun j => val (f (keyOf D y (D.edges t j))))
  have gain := gain_on_survivors D.edges D.weight D.nonneg (keyOf D y) f S (1385/1000) per
  rw [same] at gain
  change _ ≤ potential W (keyOf D y) - potential W (keyOf D s)
  calc
    _ = (1385/1000)*((1-3/10^6)*p*(Fintype.card V : ℝ)^2) := by ring
    _ ≤ (1385/1000)*(∑ t ∈ S, D.weight t) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ ≤ _ := gain

#print axioms successor

/-- The gain is unnormalised in the successor: all states can therefore use
one fixed positive mass rather than transporting divisions at each step. -/
theorem exclude (p : ℝ) (hp : 1/(2:ℝ)^41 ≤ p)
    (hmass : ∑ t, D.weight t = p*(Fintype.card V : ℝ)^2)
    (hn : twr 59 ≤ Fintype.card V) (start : State D.side)
    (hs : start.k ≤ 2^102)
    (hi : -3*(p*(Fintype.card V : ℝ)^2)*(249/10) < energy D start) : False := by
  classical
  have pos := start.balanced.chunk_pos
  have big := start.balanced.chunk_upper
  have hv : 0 < Fintype.card V := lt_of_lt_of_le (Nat.mul_pos (by decide) pos) big
  have pp := (by positivity : (0:ℝ) < 1/2^41).trans_le hp
  apply exclude_by_one_step State.k (energy D) (Fintype.card V) hn
    (p*(Fintype.card V : ℝ)^2) (by positivity) start hs hi
  · intro s
    apply sum_nonpos
    intro e _
    have hh := mean_mem_unit (referenceLoad D.edges D.weight) (keyOf D s) ((keyOf D s) e)
      (fun q => sum_nonneg fun t _ => sum_nonneg fun _ _ => ite_nonneg (D.nonneg t) le_rfl)
      (fun q => (D.load_eq q).trans_le (D.capacity _))
    exact mul_nonpos_of_nonneg_of_nonpos hh.1 (Real.log_nonpos hh.1 hh.2)
  · intro s fits
    obtain ⟨y,hk,hg⟩ := successor D s p hp hmass fits
    exact ⟨y,hk,by linarith only [hg]⟩

#print axioms exclude
end TuzaSplit.Entropy59Successor
