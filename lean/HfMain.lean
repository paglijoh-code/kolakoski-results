import HfSound
import HfPot
import HfRun
import RestartParse
import KolakoskiCore.DZGrow
import DensityRun.Main

/-!
# `structure/height-four-cost`: the estimate at height four fails

`height_four`: for the sequences b, H of the note (`Pot b H`; they exist and are unique by
`HfPot.lean`), 784/n times the excess is eventually above a constant larger than 5. `height_four_liminf`
is the same as a lower limit.

It uses two runs of the search (`HfRun.lean`) and the density bound (`DensityRun`), all by
`native_decide`. The two signed counts are bounded directly, over 18 levels; the note counts the runs
1 and 11 over 22 levels.
-/
namespace Kol.Hf
open Kol List Filter

lemma P_zero_iter (j : ℕ) : P^[j] 0 = 0 := Function.iterate_fixed P_zero j

/-- The number of ones (t = true) or of twos (t = false) before the cut i is odd. -/
def u (t : Bool) (i : ℕ) : Bool := (P i).bodd ^^ (!t && i.bodd)

lemma u_zero (t : Bool) : u t 0 = false := by simp [u,P_zero]

lemma u_succ (t : Bool) (i : ℕ) : u t (i+1) = (u t i ^^ (k i ^^ t)) := by
  rw [u,u,P_succ,Nat.bodd_add,Nat.bodd_succ]
  cases k i <;> cases t <;> cases (P i).bodd <;> cases i.bodd <;> rfl

lemma seg_step (n : ℕ) : seg 0 (n+1) = seg 0 n++[k n] := seg_snoc (Nat.zero_le n)

lemma u_run (t : Bool) (n : ℕ) : u t (P (n+1)) = (u t (P n) ^^ ((t ^^ n.bodd) && !k n)) := by
  rw [P_succ]
  cases h : k n
  · rw [show P n+Kol.val false = P n+1 from rfl,u_succ,k_P]; cases t <;> cases n.bodd <;> simp
  · rw [show P n+Kol.val true = P n+1+1 from rfl,u_succ,u_succ,k_P,Restart.second,h]
    cases t <;> cases n.bodd <;> simp

lemma sums (kind t : Bool) (n : ℕ) : odd (E t (seg 0 n)) = u t (P n) ∧ scr kind t (seg 0 n) =
    if kind then ∑ i ∈ Finset.range n, sg (u t (P i)) 1 else ∑ i ∈ Finset.range (P n), sg (u t i) 1 := by
  induction n with
  | zero => cases kind <;> simp [seg_self,odd,scr,u_zero,P_zero]
  | succ n ih =>
    have hl : (seg 0 n).length = n := by rw [length_seg]; omega
    constructor
    · rw [seg_step,E_append,odd_append,ih.1,hl,u_run]
      congr 1
      simp [E,odd_run]
    · rw [seg_step,scr_append,ih.1,ih.2,hl]
      cases kind
      · simp only [Bool.false_eq_true,ite_false]
        rw [P_succ]
        cases h : k n
        · rw [show P n+Kol.val false = P n+1 from rfl,Finset.sum_range_succ]
          cases t <;> cases n.bodd <;> simp [scr,val,sg]
        · rw [show P n+Kol.val true = P n+1+1 from rfl,Finset.sum_range_succ,Finset.sum_range_succ,u_succ,k_P]
          cases t <;> cases n.bodd <;> cases u _ (P n) <;> simp [scr,val,sg,add_assoc]
      · simp only [ite_true]
        rw [Finset.sum_range_succ]
        simp [scr,val,sg]

lemma S_snoc (kind t : Bool) : ∀ (us x : List Bool), S kind (us++[t]) x = scr kind t (Wf x us)
  | [], _ => rfl
  | [_], _ => rfl
  | a::b::us, x => S_snoc kind t (b::us) (E a x)

lemma gap (j m : ℕ) : P^[j] (m+1) ≤ P^[j] m+2^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',pow_succ]
    have := P_sub_le (P_iter_mono j (Nat.le_succ m))
    have := P_mono (P_iter_mono j (Nat.le_succ m))
    simp only [Nat.succ_eq_add_one] at *
    omega

lemma tile (j n : ℕ) : ∃ m, P^[j] m ≤ n ∧ n < P^[j] (m+1) := by
  induction j generalizing n with
  | zero => exact ⟨n,by simp,by simp⟩
  | succ j ih =>
    obtain ⟨c,h1,h2⟩ := exists_run n
    obtain ⟨m,h3,h4⟩ := ih c
    refine ⟨m,?_,?_⟩ <;> rw [Function.iterate_succ_apply']
    · exact (P_mono h3).trans h1
    · exact h2.trans_le (P_mono h4)

lemma tail {f : ℕ → ℤ} (hf : ∀ i, |f i| ≤ 1) {a b : ℕ} (h : a ≤ b) :
    |∑ i ∈ Finset.range b, f i| ≤ |∑ i ∈ Finset.range a, f i|+(b-a) := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b _ ih =>
    rw [Finset.sum_range_succ]
    have := abs_add_le (∑ i ∈ Finset.range b, f i) (f b)
    have := hf b
    push_cast; linarith

lemma sg_one (b : Bool) : |sg b 1| ≤ 1 := by cases b <;> simp [sg]

lemma image_len (t : Bool) (j m : ℕ) : (Wf (seg 0 m) (phs j 0++[t])).length = P (P^[j] m) := by
  have e := Wf_seg j (Nat.zero_le m)
  rw [P_zero_iter] at e
  rw [Wf_snoc,e,Kol.length_E]; rfl

lemma image_S (kind t : Bool) (j m : ℕ) : S kind (phs j 0++[t]) (seg 0 m) = scr kind t (seg 0 (P^[j] m)) := by
  have e := Wf_seg j (Nat.zero_le m)
  rw [P_zero_iter] at e
  rw [S_snoc,e]

lemma count_gen {kind : Bool} {j p : ℕ} (hr : test kind j p = true) (t : Bool) (m : ℕ) :
    1000*|scr kind t (seg 0 (P^[j] m))| ≤ p*(P (P^[j] m):ℕ)+64000*2^(j+1) := by
  have hb := bound_of_test hr (ts := phs j 0++[t]) (x := seg 0 m) (by simp [length_phs]) (DB.smooth_seg 0 m)
  rwa [image_S,image_len] at hb

lemma q_gen {j p : ℕ} (hr : test false j p = true) (t : Bool) (n : ℕ) :
    1000*|∑ i ∈ Finset.range n, sg (u t i) 1| ≤ p*n+65000*2^(j+1) := by
  obtain ⟨m,h1,h2⟩ := tile (j+1) n
  have h3 := gap (j+1) m
  have hb := count_gen hr t m
  rw [(sums false t _).2] at hb
  simp only [Bool.false_eq_true,ite_false] at hb
  rw [← Function.iterate_succ_apply' P j m] at hb
  have ht := tail (f := fun i => sg (u t i) 1) (fun i => sg_one _) h1
  have h4 : (n:ℤ) ≤ (P^[j+1] m:ℕ)+2^(j+1) := by exact_mod_cast (h2.trans_le h3).le
  have h5 : (p:ℤ)*(P^[j+1] m:ℕ) ≤ p*n := by exact_mod_cast Nat.mul_le_mul_left p h1
  linarith

lemma b_gen {j p : ℕ} (hr : test true j p = true) (t : Bool) (n : ℕ) :
    1000*|∑ i ∈ Finset.range n, sg (u t (P i)) 1| ≤ p*P n+65000*2^(j+1) := by
  obtain ⟨m,h1,h2⟩ := tile j n
  have h3 := gap j m
  have hb := count_gen hr t m
  rw [(sums true t _).2] at hb
  simp only [ite_true] at hb
  have ht := tail (f := fun i => sg (u t (P i)) 1) (fun i => sg_one _) h1
  have h4 : (n:ℤ) ≤ (P^[j] m:ℕ)+2^j := by exact_mod_cast (h2.trans_le h3).le
  have h5 : (p:ℤ)*(P (P^[j] m):ℕ) ≤ p*P n := by exact_mod_cast Nat.mul_le_mul_left p (P_mono h1)
  have h6 : (0:ℤ) ≤ 2^j := by positivity
  rw [pow_succ] at hb ⊢
  linarith

/-- **The first signed count**, over all cuts: at most 7/1000. -/
theorem count_q (t : Bool) (n : ℕ) : 1000*|∑ i ∈ Finset.range n, sg (u t i) 1| ≤ 7*n+10^11 := by
  have h := q_gen run_q t n
  norm_num at h ⊢
  linarith

/-- **The second signed count**, over the starts of the runs: at most 7/1000 of the length. -/
theorem count_b (t : Bool) (n : ℕ) : 1000*|∑ i ∈ Finset.range n, sg (u t (P i)) 1| ≤ 7*P n+10^11 := by
  have h := b_gen run_b t n
  norm_num at h ⊢
  linarith

/-! ### The sums of §2 -/

/-- A sum whose neighbours cancel from every cut of one parity is bounded. -/
lemma paired {f : ℕ → ℚ} (c : Bool) (hf : ∀ i, |f i| ≤ 1) (h : ∀ i : ℕ, i.bodd = c → f i+f (i+1) = 0) (n : ℕ) :
    |∑ i ∈ Finset.range n, f i| ≤ 2 := by
  have key : ∀ n : ℕ, (n.bodd = c → |∑ i ∈ Finset.range n, f i| ≤ 1) ∧
      (n.bodd = !c → |∑ i ∈ Finset.range (n+1), f i| ≤ 1) := by
    intro n
    induction n with
    | zero => exact ⟨fun _ => by simp,fun _ => by simpa using hf 0⟩
    | succ n ih =>
      have e (h1 : n.bodd = !c) : (n+1).bodd = c := by rw [Nat.bodd_succ,h1,Bool.not_not]
      refine ⟨fun h1 => ih.2 (by rw [← h1,Nat.bodd_succ,Bool.not_not]),fun h1 => ?_⟩
      have h2 : n.bodd = c := by
        rw [Nat.bodd_succ] at h1; exact Bool.not_inj h1
      rw [Finset.sum_range_succ,Finset.sum_range_succ,add_assoc,h n h2,add_zero]
      exact ih.1 h2
  by_cases hc : n.bodd = c
  · exact ((key n).1 hc).trans (by norm_num)
  · have h1 := (key n).2 (by cases c <;> cases h : n.bodd <;> simp_all)
    rw [Finset.sum_range_succ] at h1
    have h2 := abs_sub (∑ i ∈ Finset.range n, f i+f n) (f n)
    rw [add_sub_cancel_right] at h2
    linarith [hf n]

/-- The sign of the j-th image of the cut x. -/
def z (j x : ℕ) : ℚ := sn (P^[j] x).bodd

lemma abs_sn (b : Bool) : |sn b| = 1 := by cases b <;> simp [sn]
lemma abs_z (j x : ℕ) : |z j x| = 1 := abs_sn _

lemma phs_five (x : ℕ) : phs 5 x = [x.bodd,(P x).bodd,(P^[2] x).bodd,(P^[3] x).bodd,(P^[4] x).bodd] := rfl
lemma phs_four (x : ℕ) : phs 4 x = [x.bodd,(P x).bodd,(P^[2] x).bodd,(P^[3] x).bodd] := rfl

lemma next_three (x : ℕ) : [(x+1).bodd,(P (x+1)).bodd,(P^[2] (x+1)).bodd] =
    g (k x) [x.bodd,(P x).bodd,(P^[2] x).bodd] := (B_phs 3 x).symm

lemma sum_t (n : ℕ) : |∑ x ∈ Finset.range n, z 0 x| ≤ 2 :=
  paired true (fun i => (abs_z 0 i).le) (fun i _ => by
    simp only [z,Function.iterate_zero_apply,Nat.bodd_succ]; cases i.bodd <;> simp [sn]) n

lemma cancel_w : ∀ a r w : Bool, ∀ t' r' w' : Bool, [t',r',w'] = g a [true,r,w] →
    sn true*sn w+sn t'*sn w' = 0 := by decide +kernel
lemma cancel_rw : ∀ a r w : Bool, ∀ t' r' w' : Bool, [t',r',w'] = g a [false,r,w] →
    sn false*sn r*sn w+sn t'*sn r'*sn w' = 0 := by decide +kernel

lemma sum_tw (n : ℕ) : |∑ x ∈ Finset.range n, z 0 x*z 2 x| ≤ 2 :=
  paired true (fun i => by rw [abs_mul,abs_z,abs_z]; norm_num) (fun i hi => by
    have h := next_three i
    rw [hi] at h
    have := cancel_w _ _ _ _ _ _ h
    simpa [z,hi] using this) n

lemma sum_trw (n : ℕ) : |∑ x ∈ Finset.range n, z 0 x*z 1 x*z 2 x| ≤ 2 :=
  paired false (fun i => by rw [abs_mul,abs_mul,abs_z,abs_z,abs_z]; norm_num) (fun i hi => by
    have h := next_three i
    rw [hi] at h
    have := cancel_rw _ _ _ _ _ _ h
    simpa [z,hi] using this) n

lemma z_r (x : ℕ) : z 1 x = -((sg (u true x) 1:ℤ):ℚ) := by
  simp only [z,u,Function.iterate_one]; cases (P x).bodd <;> simp [sn,sg]
lemma z_tr (x : ℕ) : z 0 x*z 1 x = ((sg (u false x) 1:ℤ):ℚ) := by
  simp only [z,u,Function.iterate_one,Function.iterate_zero_apply]
  cases (P x).bodd <;> cases x.bodd <;> simp [sn,sg]
lemma z_w (x : ℕ) : z 2 x = -((sg (u true (P x)) 1:ℤ):ℚ) := z_r (P x)
lemma z_rw (x : ℕ) : z 1 x*z 2 x = ((sg (u false (P x)) 1:ℤ):ℚ) := z_tr (P x)

lemma cast_q {t : Bool} {n : ℕ} : 1000*|∑ i ∈ Finset.range n, ((sg (u t i) 1:ℤ):ℚ)| ≤ 7*n+10^11 := by
  exact_mod_cast count_q t n
lemma cast_b {t : Bool} {n : ℕ} : 1000*|∑ i ∈ Finset.range n, ((sg (u t (P i)) 1:ℤ):ℚ)| ≤ 7*P n+10^11 := by
  exact_mod_cast count_b t n

/-- The excess of the note at height four, before the factor 784/n. -/
def excess (b H : ℕ → List Bool → ℚ) (n : ℕ) : ℚ :=
  ∑ x ∈ Finset.range n, (G H 4 (phs 5 x))^2-2*∑ y ∈ Finset.range (P n), (b 4 (phs 4 y))^2

/-- The formula of §2. -/
theorem excess_eq {b H : ℕ → List Bool → ℚ} (h : Pot b H) (n : ℕ) : 784*excess b H n =
    304.5*n-196*P n+8*∑ x ∈ Finset.range n, z 0 x-42*∑ x ∈ Finset.range n, z 1 x
      -174*∑ x ∈ Finset.range n, z 2 x-108*∑ x ∈ Finset.range n, z 0 x*z 1 x
      -108*∑ x ∈ Finset.range n, z 0 x*z 2 x-20.5*∑ x ∈ Finset.range n, z 1 x*z 2 x
      +176*∑ x ∈ Finset.range n, z 0 x*z 1 x*z 2 x+196*∑ y ∈ Finset.range (P n), z 1 y := by
  have e1 : ∀ x, 784*(G H 4 (phs 5 x))^2 = 304.5+8*z 0 x-42*z 1 x-174*z 2 x-108*(z 0 x*z 1 x)
      -108*(z 0 x*z 2 x)-20.5*(z 1 x*z 2 x)+176*(z 0 x*z 1 x*z 2 x) := fun x => by
    rw [phs_five]; exact square_five h _ _ _ _ _
  have e2 : ∀ y, 8*(b 4 (phs 4 y))^2 = 1-z 1 y := fun y => by rw [phs_four]; exact square_four h _ _ _ _
  have f1 : 784*∑ x ∈ Finset.range n, (G H 4 (phs 5 x))^2 = _ :=
    (Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun x _ => e1 x)
  have f2 : 8*∑ y ∈ Finset.range (P n), (b 4 (phs 4 y))^2 = _ :=
    (Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun x _ => e2 x)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul,mul_one] at f1 f2
  rw [excess]; linear_combination f1-196*f2

/-- A lower bound with constants, for every n. -/
theorem excess_ge {b H : ℕ → List Bool → ℚ} (h : Pot b H) (n : ℕ) :
    303.45*n-198.7335*P n-10^12 ≤ 784*excess b H n := by
  rw [excess_eq h]
  have a1 := abs_le.1 (sum_t n)
  have a2 := abs_le.1 (sum_tw n)
  have a3 := abs_le.1 (sum_trw n)
  have b1 := cast_q (t := true) (n := n)
  have b2 := cast_q (t := false) (n := n)
  have b3 := cast_b (t := true) (n := n)
  have b4 := cast_b (t := false) (n := n)
  have b5 := cast_q (t := true) (n := P n)
  rw [Finset.sum_congr rfl fun x _ => z_tr x,Finset.sum_congr rfl fun x _ => z_rw x,
    Finset.sum_congr (s₁ := Finset.range n) rfl fun x _ => z_r x,Finset.sum_congr rfl fun x _ => z_w x,
    Finset.sum_congr (s₁ := Finset.range (P n)) rfl fun x _ => z_r x]
  simp only [Finset.sum_neg_distrib]
  rw [← le_div_iff₀' (by norm_num),abs_le] at b1 b2 b3 b4 b5
  obtain ⟨b1,b1'⟩ := b1
  obtain ⟨b2,b2'⟩ := b2
  obtain ⟨b3,b3'⟩ := b3
  obtain ⟨b4,b4'⟩ := b4
  obtain ⟨b5,b5'⟩ := b5
  linarith

lemma P_q {n : ℕ} (hn : 0 < n) : (P n:ℝ) = n*(1+DB.q n) := by
  have h1 : P n = n+(pre n).count true := by
    have := valsum_eq (pre n); rwa [length_pre] at this
  have h2 := DZ.count_add (pre n)
  rw [length_pre] at h2
  have h3 : (d (pre n):ℝ) = 2*(pre n).count true-n := by
    have : d (pre n) = 2*((pre n).count true:ℤ)-n := by unfold d; omega
    rw [this]; push_cast; ring
  have : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [DB.q,h3,h1]; push_cast; field_simp; ring

/-- **The claim.** 784/n times the excess is eventually above 5.3. -/
theorem height_four {b H : ℕ → List Bool → ℚ} (h : Pot b H) :
    ∀ᶠ n : ℕ in atTop, (5.3:ℝ) ≤ 784/n*(excess b H n:ℚ) := by
  filter_upwards [DS.density_bound (ε := 1/10^6) (by norm_num),eventually_ge_atTop (10^15)] with n hq hn
  have h0 : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast h0
  have h1 : (P n:ℝ) ≤ n*1.500026 := by
    rw [P_q h0]; exact mul_le_mul_of_nonneg_left (by linarith [hq.2]) hn'.le
  have h2 : ((303.45*n-198.7335*P n-10^12:ℚ):ℝ) ≤ ((784*excess b H n:ℚ):ℝ) := by
    exact_mod_cast excess_ge h n
  push_cast at h2
  have h3 : (10:ℝ)^15 ≤ n := by exact_mod_cast hn
  rw [div_mul_eq_mul_div,le_div_iff₀ hn']
  linarith

/-- The claim as in the note: the lower limit is larger than 5. -/
theorem height_four_liminf {b H : ℕ → List Bool → ℚ} (h : Pot b H) :
    ((5:ℝ):EReal) < liminf (fun n : ℕ => ((784/n*(excess b H n:ℚ):ℝ):EReal)) atTop := by
  have h1 : ((5.3:ℝ):EReal) ≤ liminf (fun n : ℕ => ((784/n*(excess b H n:ℚ):ℝ):EReal)) atTop := by
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [height_four h] with n hn
    exact EReal.coe_le_coe_iff.2 hn
  refine lt_of_lt_of_le ?_ h1
  exact EReal.coe_lt_coe_iff.2 (by norm_num)

end Kol.Hf
