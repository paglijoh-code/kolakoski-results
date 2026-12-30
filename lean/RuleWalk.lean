import RuleMin
import DkMass
import FLBand
import KolakoskiCore.RangeRate

/-! rule-modulo-eight, Section 5: the walk of the rotation number along prefixes of K, and three
rows that begin with the same prefix. -/
namespace Kol.Ru
open Kol.TT Kol.TZ Kol.FG Kol.FL Kol.Eb Set MeasureTheory Filter Topology
open Kol.OM (cpl cpl_cpl Dz_cpl)
variable {η ξ : Law}

/-- D_j, the alternating sum of the first 2j letters of K. -/
def Dj (j : ℕ) : ℤ := ∑ i ∈ Finset.range j, ((val (k (2*i)) : ℤ)-val (k (2*i+1)))

lemma Dj_succ (j : ℕ) : Dj (j+1) = Dj j+((val (k (2*j)) : ℤ)-val (k (2*j+1))) :=
  Finset.sum_range_succ _ _

lemma Dj_step (j : ℕ) : |Dj (j+1)-Dj j| ≤ 1 := by
  rw [Dj_succ]
  cases k (2*j) <;> cases k (2*j+1) <;> simp [val]

/-- After its first 2j runs K has -D_j more letters 2 than 1. -/
lemma Dj_ht (j : ℕ) : RG.D (P (2*j)) = -Dj j := by
  induction j with
  | zero => simp [Dj,P_zero,RG.D,RG.ht]
  | succ j ih =>
    have run (x : ℕ) : RG.D (P (x+1)) = RG.D (P x)+(if x.bodd then 1 else -1)*val (k x) := by
      unfold RG.D
      cases h : k x
      · rw [P_succ,h]; simp only [val,Bool.false_eq_true,ite_false]
        rw [RG.ht_succ,k_P]; cases x.bodd <;> simp [RG.sgn]
      · rw [P_succ,h]; simp only [val,ite_true]
        rw [show P x+2 = P x+1+1 from rfl,RG.ht_succ,RG.ht_succ,k_P,k_P_succ h]
        cases x.bodd <;> simp only [RG.sgn,ite_true,Bool.false_eq_true,ite_false] <;> push_cast <;> ring
    rw [show 2*(j+1) = 2*j+1+1 by ring,run,run,ih,Dj_succ]
    simp; ring

/-- The numbers D_0, …, D_L take every value of some interval of any given length. -/
theorem Dj_range (N : ℕ) : ∃ L : ℕ, ∃ a : ℤ, ∀ i : ℤ, a ≤ i → i ≤ a+N → ∃ j ≤ L, Dj j = i := by
  have near (n : ℕ) : ∃ j, |RG.D n+Dj j| ≤ 4 := by
    have ex : ∃ j, P (2*j) ≤ n ∧ n < P (2*(j+1)) := by
      have h : ∃ j, n < P (2*(j+1)) := ⟨n,by have := le_P (2*(n+1)); omega⟩
      classical
      refine ⟨Nat.find h,?_,Nat.find_spec h⟩
      rcases e : Nat.find h with _ | i
      · simp [P_zero]
      · exact not_lt.1 (Nat.find_min h (e ▸ Nat.lt_succ_self i))
    obtain ⟨j,h1,h2⟩ := ex
    have lip (a d : ℕ) : |RG.D (a+d)-RG.D a| ≤ d := by
      induction d with
      | zero => simp
      | succ d ih =>
        have := RG.ht_succ k (a+d)
        unfold RG.D at *
        rw [← add_assoc,this,abs_le] at *
        cases k (a+d) <;> simp only [RG.sgn,ite_true,Bool.false_eq_true,ite_false] <;>
          push_cast <;> constructor <;> linarith [ih.1,ih.2]
    refine ⟨j,?_⟩
    have a := lip (P (2*j)) (n-P (2*j))
    rw [Nat.add_sub_cancel' h1,Dj_ht,sub_neg_eq_add] at a
    refine a.trans ?_
    have b : P (2*(j+1)) = P (2*j)+val (k (2*j))+val (k (2*j+1)) := by
      rw [show 2*(j+1) = 2*j+1+1 by ring,P_succ,P_succ]
    have := val_le_two (k (2*j)); have := val_le_two (k (2*j+1))
    omega
  obtain ⟨p,_,q,_,h⟩ := RG.K_range_note (N+8) (by omega)
  obtain ⟨i,hi⟩ := near p
  obtain ⟨j,hj⟩ := near q
  rw [abs_le] at hi hj
  push_cast at h
  -- discrete intermediate values
  have ivt (s : ℤ) (hs : s = 1 ∨ s = -1) (a : ℕ) : ∀ (d : ℕ) (v : ℤ), s*Dj a ≤ s*v →
      s*v ≤ s*Dj (a+d) → ∃ j ≤ a+d, Dj j = v := by
    intro d
    induction d with
    | zero => intro v h1 h2; exact ⟨a,le_rfl,by rcases hs with rfl | rfl <;> simp at h1 h2 <;> omega⟩
    | succ d ih =>
      intro v h1 h2
      by_cases c : s*v ≤ s*Dj (a+d)
      · obtain ⟨j,l,e⟩ := ih v h1 c; exact ⟨j,by omega,e⟩
      · refine ⟨a+d+1,le_rfl,?_⟩
        have := Dj_step (a+d)
        rw [abs_le] at this
        rw [← add_assoc] at h2
        rcases hs with rfl | rfl <;> omega
  refine ⟨max i j,Dj i,fun v h1 h2 => ?_⟩
  rcases le_total i j with l | l
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
    obtain ⟨t,ht,e⟩ := ivt 1 (.inl rfl) i d v (by omega) (by omega)
    exact ⟨t,by omega,e⟩
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
    obtain ⟨t,ht,e⟩ := ivt (-1) (.inr rfl) j d v (by omega) (by omega)
    exact ⟨t,by omega,e⟩

/-- m is a function with m(Sy) = 2y₀ - m(y). -/
def Rl {q : ℕ} (η : Law) (m : (ℤ → Bool) → ZMod q) : Prop :=
  ∀ᵐ y ∂η, m (zsh 1 y) = 2*((val (y 0) : ℕ) : ZMod q)-m y

lemma rl_two (h : η ∈ MX) {q : ℕ} {m : (ℤ → Bool) → ZMod q} (r : Rl η m) :
    ∀ᵐ y ∂η, ∀ j : ℕ, m (zsh (2*j:ℕ) y) =
      m y-2*∑ i ∈ Finset.range j, (((val (y (2*i:ℕ)) : ℕ) : ZMod q)-((val (y (2*i+1:ℕ)) : ℕ) : ZMod q)) := by
  filter_upwards [ae_all_iff.2 fun j : ℕ => (mp_zsh h j).quasiMeasurePreserving.ae r] with y a j
  have b (i : ℕ) : m (zsh (i+1:ℕ) y) = 2*((val (y i) : ℕ) : ZMod q)-m (zsh i y) := by
    have := a i
    rw [zsh_apply,zero_add] at this
    rw [← this]; congr 1; funext z; simp only [zsh_apply]; congr 1; push_cast; ring
  induction j with
  | zero => simp [zsh_zero]
  | succ j ih =>
    rw [show 2*(j+1) = 2*j+1+1 by ring,b,b,ih,Finset.sum_range_succ]; ring

/-- The prefix of K of length n is read at site 0. -/
def Pf (n : ℕ) : Set (ℤ → Bool) := {y | wd y 0 n = seg 0 n}

lemma meas_Pf (n : ℕ) : MeasurableSet (Pf n) := (isClopen_wd 0 n (· = seg 0 n)).isOpen.measurableSet

lemma Pf_get {n i : ℕ} {y : ℤ → Bool} (h : y ∈ Pf n) (hi : i < n) : y i = k i := by
  have a : (wd y 0 n)[i]? = (seg 0 n)[i]? := by rw [show wd y 0 n = seg 0 n from h]
  have b := RG.seg_eq_map 0 n
  rw [Nat.zero_add] at b
  rw [b] at a
  simpa [wd,hi] using a

/-- A row whose rotation number avoids one residue class of its parity cannot begin with a long
prefix of K. -/
theorem no_prefix (h : η ∈ MX) {n : ℕ} {L : ℕ} {a : ℤ}
    (hL : ∀ i : ℤ, a ≤ i → i ≤ a+(2^n:ℕ) → ∃ j ≤ L, Dj j = i)
    {m : (ℤ → Bool) → ZMod (2^n)} (r : Rl η m) (t : ZMod (2^n))
    (z : ∀ᵐ y ∂η, m y ≠ t) (z' : ∀ᵐ y ∂η, m y ≠ 3-t) : η (Pf (2*L)) = 0 := by
  rw [measure_eq_zero_iff_ae_notMem]
  have orb {t} (z : ∀ᵐ y ∂η, m y ≠ t) := ae_all_iff.2 fun j : ℕ =>
    (mp_zsh h (2*j:ℕ)).quasiMeasurePreserving.ae z
  filter_upwards [rl_two h r,orb z,orb z'] with y a1 a2 a3 hy
  -- some 2D_j equals m(y) - t or m(y) - 3 + t
  have hit (u : ZMod (2^n)) (e : ∃ d : ZMod (2^n), 2*d = m y-u) : ∃ j : ℕ, m (zsh (2*j:ℕ) y) = u := by
    obtain ⟨d,hd⟩ := e
    obtain ⟨j,hj,e⟩ := hL (a+((d-(a:ZMod (2^n))).val:ℤ)) (by omega)
      (by have := ZMod.val_lt (d-(a:ZMod (2^n))); omega)
    refine ⟨j,?_⟩
    have s : ∑ i ∈ Finset.range j, (((val (y (2*i:ℕ)) : ℕ) : ZMod (2^n))-
        ((val (y (2*i+1:ℕ)) : ℕ) : ZMod (2^n))) = ((Dj j : ℤ) : ZMod (2^n)) := by
      unfold Dj; push_cast
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.1 hi
      have e1 := Pf_get hy (i := 2*i) (by omega)
      have e2 := Pf_get hy (i := 2*i+1) (by omega)
      push_cast at e1 e2
      rw [e1,e2]
    rw [a1,s,e]; push_cast
    rw [ZMod.natCast_zmod_val]
    linear_combination -hd
  have par : (∃ d : ZMod (2^n), 2*d = m y-t) ∨ ∃ d : ZMod (2^n), 2*d = m y-(3-t) := by
    have w (u : ZMod (2^n)) : u = ((u.val:ℕ) : ZMod (2^n)) := (ZMod.natCast_zmod_val u).symm
    rcases Nat.even_or_odd ((m y).val+t.val) with ⟨c,hc⟩ | ⟨c,hc⟩
    · left; refine ⟨c-t,?_⟩
      have : (m y)+t = c+c := by rw [w (m y),w t]; exact_mod_cast congrArg (Nat.cast (R := ZMod (2^n))) hc
      linear_combination -this
    · right; refine ⟨c-1,?_⟩
      have : (m y)+t = 2*c+1 := by rw [w (m y),w t]; exact_mod_cast congrArg (Nat.cast (R := ZMod (2^n))) hc
      linear_combination -this
  rcases par with p | p
  · obtain ⟨j,e⟩ := hit _ p; exact a2 j e
  · obtain ⟨j,e⟩ := hit _ p; exact a3 j e

/-! ### Three rows -/

/-- The rows with a run of 1s that starts at site 0 and with run lengths in Q. -/
def Up (Q : Set (ℤ → Bool)) : Set (ℤ → Bool) := {x | x ∈ Bs ∧ x 0 = false ∧ Dz x ∈ Q}

lemma meas_Up {Q : Set (ℤ → Bool)} (h : MeasurableSet Q) : MeasurableSet (Up Q) :=
  measurableSet_Bs.inter ((measurableSet_letter false).inter
    (measurable_Dz h))

/-- K reads its own run lengths. -/
lemma Up_Pf {n : ℕ} {x : ℤ → Bool} (hx : x ∈ Xs) (h : x ∈ Up (Pf n)) : x ∈ Pf n := by
  have e := FL.init_word hx h.1 n
  rw [show wd (Dz x) 0 n = seg 0 n from h.2.2,h.2.1] at e
  have f := E_seg (Nat.zero_le n)
  rw [Nat.bodd_zero,P_zero] at f
  rw [f] at e
  have l := congrArg List.length e
  rw [length_wd] at l
  rw [l,length_seg] at e
  have g := congrArg (List.take n) e
  have hn := le_P n
  change wd x 0 n = seg 0 n
  have b := RG.seg_eq_map 0 n
  have b' := RG.seg_eq_map 0 (P n)
  rw [Nat.zero_add] at b b'
  rw [b'] at g; rw [b]
  apply List.ext_getElem
  · simp [wd]
  · intro i h1 h2
    have i1 : i < n := by simpa [wd] using h1
    have := congrArg (fun l => l[i]?) g
    simpa [wd,List.getElem?_take,i1,i1.trans_le hn] using this

/-- Under ν the row Δx keeps the law ν and the first letter is a fair coin. -/
lemma Up_pos {Q : Set (ℤ → Bool)} (h : MeasurableSet Q) (p : nu Q ≠ 0) : nu (Up Q) ≠ 0 := by
  intro z
  have c : nu (cpl ⁻¹' Up Q) = 0 := by
    rw [← Measure.map_apply measurable_cpl' (meas_Up h),nu_cpl,z]
  have a := Palm_apply nu h
  rw [Palm_nu] at a
  have s : Bs ∩ Dz ⁻¹' Q ⊆ Up Q ∪ cpl ⁻¹' Up Q := by
    rintro x ⟨h1,h2⟩
    cases e : x 0
    · exact .inl ⟨h1,e,h2⟩
    · refine .inr ⟨?_,by simp [cpl,e],show Dz (cpl x) ∈ Q by rwa [Dz_cpl]⟩
      change cpl x (-1) ≠ cpl x 0
      simpa [cpl,Bs] using h1
  rw [measure_mono_null s (measure_union_null z c),mul_zero] at a
  exact p a

lemma Up_palm {Q : Set (ℤ → Bool)} (h : MeasurableSet Q) (hη : η ∈ MX) (z : Palm η Q = 0) :
    η (Up Q) = 0 := by
  have := MX.prob hη
  rw [Palm_apply _ h,mul_eq_zero,or_iff_right (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))] at z
  exact measure_mono_null (show Up Q ⊆ Bs ∩ Dz ⁻¹' Q from fun x h => ⟨h.1,h.2.2⟩) z

/-- With positive probability the first three rows give the prefix positive mass. -/
theorem three_rows (n : ℕ) : ¬ ∀ᵐ ω ∂nu, ∃ i ≤ 2, Palm^[i] (Kp ω) (Pf n) = 0 := by
  intro h
  have p : nu (Pf n) ≠ 0 := fun z => by
    have := Dk.m_pos (DB.smooth_seg 0 n)
    rw [Dk.m,show Dk.cyl (seg 0 n) = Pf n by unfold Dk.cyl Pf; rw [length_seg,Nat.sub_zero],
      measureReal_def,z] at this
    simp at this
  have mP := meas_Pf n
  have q := Up_pos (meas_Up mP) (Up_pos mP p)
  refine q ?_
  rw [← bind_cK (μ := nu),Measure.bind_apply (meas_Up (meas_Up mP)) (cK nu).aemeasurable,
    lintegral_eq_zero_iff ((cK nu).measurable_coe (meas_Up (meas_Up mP)))]
  filter_upwards [h,kp_good] with ω a g
  change Kp ω (Up (Up (Pf n))) = 0
  have low {ζ : Law} (g : ζ ∈ MX) (z : ζ (Pf n) = 0) : ζ (Up (Pf n)) = 0 := by
    refine measure_mono_null_ae ?_ z
    filter_upwards [ae_Xs g] with x hx h using Up_Pf hx h
  have low2 {ζ : Law} (g : ζ ∈ MX) (z : ζ (Pf n) = 0) : ζ (Up (Up (Pf n))) = 0 := by
    have := MX.prob g
    refine measure_mono_null_ae ?_ (low g z)
    filter_upwards [ae_Xs g] with x hx h
    exact ⟨h.1,h.2.1,Up_Pf (Dz_mem_Xs hx h.1) h.2.2⟩
  obtain ⟨i,hi,z⟩ := a
  interval_cases i
  · exact low2 g.1 z
  · exact Up_palm (meas_Up mP) g.1 (low g.palm.1 z)
  · exact Up_palm (meas_Up mP) g.1 (Up_palm mP g.palm.1 z)

end Kol.Ru
