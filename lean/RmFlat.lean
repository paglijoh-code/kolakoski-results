import RmPart
import OpWorst

/-! structure/rate-and-morphicity, section 4: flat tiles and prefixes (Theorem 4). -/
namespace Kol.Rm
open List Kol.Lc.Cut Filter Topology
open Kol.Hist (Col col_succ)
open Kol.Lc hiding dd
open Kol.Tr (dd dd_seg)
variable {k m n N' : ℕ} {Δ : ℕ → ℝ} {w u v J : List Bool} {D : ℝ}

/-! ### (4.1) -/

/-- φ_M(s). -/
noncomputable def ph (M s : ℝ) : ℝ := s*(1+Real.log (M/s))

lemma ph_near {L R s : ℝ} (L0 : 0 < L) (R0 : 0 < R) (s0 : 0 ≤ s) :
    ph L s+s*(R/(L+R)) ≤ ph (L+R) s := by
  rcases s0.eq_or_lt with e | s0
  · subst e; simp [ph]
  have a := Real.one_sub_inv_le_log_of_pos (show 0 < (L+R)/L by positivity)
  have b : Real.log ((L+R)/s) = Real.log (L/s)+Real.log ((L+R)/L) := by
    rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
  have c : 1-((L+R)/L)⁻¹ = R/(L+R) := by field_simp; ring
  rw [c] at a
  unfold ph; rw [b]
  have := mul_le_mul_of_nonneg_left a s0.le
  linarith

lemma ph_far {L R t : ℝ} (L0 : 0 < L) (R0 : 0 < R) (t0 : 0 < t) :
    ph R t+L*((R-t)/(L+R)) ≤ ph (L+R) (L+t) := by
  have a := Real.one_sub_inv_le_log_of_pos (show 0 < (L+R)/(L+t) by positivity)
  have b := Real.log_le_sub_one_of_pos (show 0 < R*(L+t)/(t*(L+R)) by positivity)
  have e : Real.log (R*(L+t)/(t*(L+R))) = Real.log (R/t)-Real.log ((L+R)/(L+t)) := by
    rw [← Real.log_div (by positivity) (by positivity)]; congr 1; field_simp
  rw [e] at b
  have a' := mul_le_mul_of_nonneg_left a L0.le
  have b' := mul_le_mul_of_nonneg_left b t0.le
  have c1 : L*(1-((L+R)/(L+t))⁻¹) = L*((R-t)/(L+R)) := by field_simp; ring
  have c2 : t*(R*(L+t)/(t*(L+R))-1) = R*(L+t)/(L+R)-t := by field_simp
  have c4 : R*(L+t)/(L+R)-t = L*((R-t)/(L+R)) := by field_simp; ring
  have c5 : L*((R-t)/(L+R)) ≤ L := by
    have : (R-t)/(L+R) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    nlinarith
  rw [c1] at a'
  rw [c2,c4] at b'
  unfold ph
  nlinarith

lemma ph_le {M s : ℝ} (M0 : 0 < M) (s0 : 0 ≤ s) : ph M s ≤ M := by
  rcases s0.eq_or_lt with e | s0
  · subst e; simpa [ph] using M0.le
  have a := Real.log_le_sub_one_of_pos (show 0 < M/s by positivity)
  have b := mul_le_mul_of_nonneg_left a s0.le
  have : s*(M/s-1) = M-s := by field_simp
  unfold ph; linarith

/-- **(4.1)**: the first s signs of an interval of the partition. -/
theorem four_one (D0 : 0 ≤ D) (h : Pt k Δ m N' w) : (∀ h, k ≤ h → 2*h < N' → Δ h ≤ D) →
    ∀ s ≤ w.length, |(d (w.take s):ℝ)-s*be w| ≤ D*ph w.length s+2*m := by
  induction h with
  | block N w h0 hm =>
    intro _ s hs
    have a := be_mul (w.take s)
    rw [length_take,min_eq_left hs] at a
    have b := be_abs (w.take s)
    have c := be_abs w
    have e : |be (w.take s)-be w| ≤ 2 := (abs_sub _ _).trans (by linarith)
    rw [← a,show be (w.take s)*s-s*be w = (be (w.take s)-be w)*s by ring,abs_mul,Nat.abs_cast]
    have s1 : (s:ℝ) ≤ m := by exact_mod_cast hs.trans hm
    have p : 0 ≤ ph w.length s := by
      rcases Nat.eq_zero_or_pos s with z | z
      · simp [z,ph]
      · have z' : (0:ℝ) < s := by exact_mod_cast z
        have := Real.log_nonneg (show 1 ≤ (w.length:ℝ)/s by
          rw [le_div_iff₀ z',one_mul]; exact_mod_cast hs)
        unfold ph; positivity
    have := mul_nonneg D0 p
    nlinarith [abs_nonneg (be (w.take s)-be w)]
  | split N n u v h1 h2 h3 hu hv ihu ihv =>
    intro hD s hs
    have hd := h3.trans (hD (n/2) h2 (by omega))
    have iu := ihu fun h a b => hD h a (by omega)
    have iv := ihv fun h a b => hD h a (by omega)
    have L0 : (0:ℝ) < u.length := by exact_mod_cast length_pos_iff.2 hu.ne
    have R0 : (0:ℝ) < v.length := by exact_mod_cast length_pos_iff.2 hv.ne
    have e1 := be_first (B := v) hu.ne
    have e2 := be_second (A := u) hv.ne
    set L : ℝ := (u.length:ℝ)
    set R : ℝ := (v.length:ℝ)
    have lw : ((u++v).length:ℝ) = L+R := by simp [L,R]
    rw [lw]
    by_cases c : s ≤ u.length
    · rw [take_append_of_le_length c]
      have i := iu s c
      have p := mul_le_mul_of_nonneg_left (ph_near L0 R0 (Nat.cast_nonneg s)) D0
      have q : |s*(be u-be (u++v))| ≤ D*(s*(R/(L+R))) := by
        rw [show be u-be (u++v) = R/(L+R)*(be u-be v) by linarith,abs_mul,abs_mul,Nat.abs_cast,
          abs_of_nonneg (show 0 ≤ R/(L+R) by positivity)]
        have := mul_le_mul_of_nonneg_left hd (show 0 ≤ s*(R/(L+R)) by positivity)
        linarith
      have t := abs_add_le ((d (u.take s):ℝ)-s*be u) (s*(be u-be (u++v)))
      rw [show (d (u.take s):ℝ)-s*be u+s*(be u-be (u++v)) = d (u.take s)-s*be (u++v) by ring] at t
      linarith
    · obtain ⟨t,rfl⟩ : ∃ t, s = u.length+t := ⟨s-u.length,by omega⟩
      have t0 : 0 < t := by omega
      have t1 : t ≤ v.length := by rw [length_append] at hs; omega
      rw [take_length_add_append,d_append]
      have i := iv t t1
      have t0' : (0:ℝ) < t := by exact_mod_cast t0
      have t1' : (t:ℝ) ≤ R := Nat.cast_le.2 t1
      have p := mul_le_mul_of_nonneg_left (ph_far L0 R0 t0') D0
      have q : |L*((R-t)/(L+R))*(be u-be v)| ≤ D*(L*((R-t)/(L+R))) := by
        have nn : 0 ≤ L*((R-t)/(L+R)) := mul_nonneg L0.le (div_nonneg (by linarith) (by linarith))
        rw [abs_mul,abs_of_nonneg nn]
        have := mul_le_mul_of_nonneg_left hd nn
        linarith
      have tt := abs_add_le ((d (v.take t):ℝ)-t*be v) (L*((R-t)/(L+R))*(be u-be v))
      have bm := be_mul u
      have key : (d (v.take t):ℝ)-t*be v+L*((R-t)/(L+R))*(be u-be v) =
          ((d u+d (v.take t):ℤ):ℝ)-((u.length+t:ℕ):ℝ)*be (u++v) := by
        have x : be (u++v) = be u+R/(L+R)*(be v-be u) := by linarith
        push_cast
        rw [x,← bm]
        change _ = be u*L+(d (v.take t):ℝ)-(L+t)*(be u+R/(L+R)*(be v-be u))
        field_simp; ring
      rw [key] at tt
      push_cast at tt p ⊢
      linarith

/-- (4.2), before the division: every interval inside. -/
theorem four_two (D0 : 0 ≤ D) (h : Pt k Δ m N' (u++J++v)) (hD : ∀ h, k ≤ h → 2*h < N' → Δ h ≤ D) :
    |be J-be (u++J++v)| * (J.length:ℝ) ≤ 2*D*(u++J++v).length+4*m := by
  have M0 : (0:ℝ) < (u++J++v).length := by exact_mod_cast length_pos_iff.2 h.ne
  have a := four_one D0 h hD u.length (by simp)
  have b := four_one D0 h hD (u++J).length (by simp)
  rw [append_assoc,take_left,← append_assoc] at a
  rw [take_left,d_append] at b
  have pa := mul_le_mul_of_nonneg_left (ph_le M0 (Nat.cast_nonneg u.length)) D0
  have pb := mul_le_mul_of_nonneg_left (ph_le M0 (Nat.cast_nonneg (u++J).length)) D0
  have e := be_mul J
  rw [show |be J-be (u++J++v)| * (J.length:ℝ) = |(be J-be (u++J++v))*J.length| by
    rw [abs_mul,Nat.abs_cast],sub_mul,e]
  have t := abs_sub (((d u+d J:ℤ):ℝ)-((u++J).length:ℕ)*be (u++J++v)) ((d u:ℝ)-u.length*be (u++J++v))
  have x : ((d u+d J:ℤ):ℝ)-((u++J).length:ℕ)*be (u++J++v)-((d u:ℝ)-u.length*be (u++J++v)) =
      d J-be (u++J++v)*J.length := by rw [length_append]; push_cast; ring
  rw [x] at t
  linarith

/-! ### Theorem 4(a) -/

/-- e_m → 0. -/
def Ez : Prop := Tendsto ee atTop (𝓝 0)

lemma Ez.eta (h : Ez) : Tendsto Lc.Cut.eta atTop (𝓝 0) := by
  refine (tendsto_add_atTop_iff_nat 1).1 (h.congr fun m => (eta_ee m).symm)

lemma Ez.small (h : Ez) {ε : ℝ} (e0 : 0 < ε) : ∃ k0, ∀ k ≥ k0, ∀ h ≥ k, Dl k h ≤ ε := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 (h.eta.eventually (ge_mem_nhds (show 0 < ε/22 by linarith)))
  obtain ⟨b,hb⟩ := eventually_atTop.1 ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 0.892 by norm_num) (by norm_num)).eventually (ge_mem_nhds (show 0 < ε/10 by linarith)))
  refine ⟨4*a+b,fun k hk h hh => ?_⟩
  have s : st (fk k) h ≤ ε/22 := st_le (fun i => by
    unfold fk; split_ifs with c
    · exact ha i (by omega)
    · positivity) h
  have := hb h (by omega)
  unfold Dl; linarith

/-- **Theorem 4(a)**: long intervals in 2-tiles have the bias of the tile. -/
theorem four_a (hE : Ez) {α t : ℝ} (a0 : 0 < α) (t0 : 0 < t) : ∃ H0, ∀ H ≥ H0, ∀ y u J v,
    ex H y = u++J++v → α*(ex H y).length ≤ J.length → |be J-psi H y| ≤ t := by
  obtain ⟨k0,hk⟩ := hE.small (show 0 < α*t/4 by positivity)
  have T : Tendsto (fun n : ℕ => (128*(2/(4/3)^3:ℝ))*(54/64:ℝ)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 54/64 by norm_num)
      (by norm_num)).const_mul (128*(2/(4/3)^3:ℝ))
  obtain ⟨n0,hn⟩ := eventually_atTop.1 (T.eventually (ge_mem_nhds (show 0 < α*t/2 by positivity)))
  refine ⟨3*(k0+n0+8)+3,fun H hH y u J v e l => ?_⟩
  set k := H/3 with hkd
  have L0 := ex_pos H y
  have pt := lemma_four (k := k) (by omega) H y
  rw [e] at pt
  have b := four_two (D := α*t/4) (by positivity) pt fun h h1 _ => hk k (by omega) h h1
  rw [← e,← psi_be] at b
  have big := ex_ge y (show 3 ≤ H by omega)
  have g : (4*(2^(k+1):ℕ):ℝ) ≤ α*t/2*(ex H y).length := by
    have h1 := hn k (by omega)
    have h2 : (4/3:ℝ)^(3*k)/(4/3)^3 ≤ (ex H y).length := by
      refine le_trans ?_ big
      rw [div_le_iff₀ (by positivity),← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : (54/64:ℝ)^k*(4/3)^(3*k) = 2^k := by rw [pow_mul,← mul_pow]; norm_num
    have h4 := mul_le_mul h1 h2 (by positivity) (by positivity)
    refine le_trans ?_ h4
    rw [show 128*(2/(4/3)^3:ℝ)*(54/64)^k*((4/3)^(3*k)/(4/3)^3) =
      128*(2/(4/3)^3:ℝ)/(4/3)^3*((54/64)^k*(4/3)^(3*k)) by ring,h3]
    push_cast; rw [pow_succ]
    have : (0:ℝ) < 2^k := by positivity
    norm_num; linarith
  have J0 : (0:ℝ) < J.length := lt_of_lt_of_le (by positivity) l
  have : |be J-psi H y| * (J.length:ℝ) ≤ t*J.length := by
    have := mul_le_mul_of_nonneg_left l t0.le
    push_cast at b g; nlinarith
  exact le_of_mul_le_mul_right this J0

/-! ### Rows of K -/

/-- A 2-tile of K. -/
lemma tileK {q : ℕ} (h : Kol.k q = true) (n : ℕ) : ex n (Col q) = seg (P^[n] q) (P^[n] (q+1)) := by
  rw [← FS.ex_seg n q (q+1) (Nat.le_succ q),seg_single,h]; rfl

/-- m_H, the bias of the row I_H. -/
noncomputable def mr (H : ℕ) : ℝ := psi H (Col 2)

lemma N_succ (H : ℕ) : Tr.N (H+1) = P (Tr.N H) := Function.iterate_succ_apply' _ _ _
lemma N_lt (H : ℕ) : Tr.N H < Tr.N (H+1) := by
  rw [N_succ]; have := Kol.Hist.P_big (show 2 ≤ Tr.N H by have := Tr.N_big H; omega); omega
lemma N_le (H : ℕ) : Tr.N H ≤ Tr.N (H+1) := (N_lt H).le

lemma two_letter : Kol.k 2 = true := by decide +kernel
lemma it_three (n : ℕ) : P^[n] 3 = Tr.N (n+1) := by rw [Tr.N,Function.iterate_succ_apply]; rfl

lemma row_ex (H : ℕ) : ex H (Col 2) = seg (Tr.N H) (Tr.N (H+1)) := by rw [tileK two_letter,it_three]; rfl

/-- The rows of K are flat. -/
def Flat : Prop := ∀ α > 0, ∀ t > 0, ∃ H0, ∀ H ≥ H0, ∀ a b : ℕ, Tr.N H ≤ a → a ≤ b → b ≤ Tr.N (H+1) →
  α*((Tr.N (H+1):ℝ)-Tr.N H) ≤ (b:ℝ)-a → |dd b-dd a-((b:ℝ)-a)*mr H| ≤ t*((b:ℝ)-a)

lemma flat_of (hE : Ez) : Flat := by
  intro α a0 t t0
  obtain ⟨H0,h⟩ := four_a hE a0 t0
  refine ⟨H0,fun H hH a b h1 h2 h3 l => ?_⟩
  have e := h H hH (Col 2) (seg (Tr.N H) a) (seg a b) (seg b (Tr.N (H+1)))
    (by rw [row_ex,seg_append h1 h2,seg_append (h1.trans h2) h3])
    (by rw [row_ex,length_seg,length_seg,Nat.cast_sub (h1.trans (h2.trans h3)),Nat.cast_sub h2]; exact l)
  have m := be_mul (seg a b)
  rw [length_seg,Nat.cast_sub h2] at m
  have c : (0:ℝ) ≤ (b:ℝ)-a := by have : (a:ℝ) ≤ b := by exact_mod_cast h2
                                 linarith
  rw [dd_seg h2,← m,show be (seg a b)*((b:ℝ)-a)-((b:ℝ)-a)*mr H = (be (seg a b)-mr H)*((b:ℝ)-a) by ring,
    abs_mul,abs_of_nonneg c]
  exact mul_le_mul_of_nonneg_right e c

lemma col_two : Col 2 = co false (Lc.g true (Col 2)) := by
  have e : Lc.g true (Col 2) = Col 3 := by rw [← Tr.gr_g,← two_letter,← Tr.col_next]
  rw [e]; funext n
  cases n with
  | zero => rfl
  | succ n => exact col_succ 2 n

/-- m_H − m_{H−1} → 0. -/
lemma mr_step (H : ℕ) : |mr (H+1)-mr H| ≤ Lc.Cut.eta (H+1)+Lc.Cut.eta H := by
  unfold mr; nth_rw 1 [col_two]; exact two_two H (Col 2)

lemma steps_of (hE : Ez) : Tendsto (fun H => |mr (H+1)-mr H|) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => abs_nonneg _) mr_step ?_
  simpa using ((tendsto_add_atTop_iff_nat 1).2 hE.eta).add hE.eta

/-- A sequence that shrinks by a factor, up to errors that vanish, vanishes. -/
lemma shrink {x e : ℕ → ℝ} {q : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) (x0 : ∀ n, 0 ≤ x n)
    (he : Tendsto e atTop (𝓝 0)) (h : ∀ᶠ n in atTop, x (n+1) ≤ q*x n+e n) :
    Tendsto x atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := x) (Eventually.of_forall fun n => by
    rw [Real.norm_eq_abs,abs_of_nonneg (x0 n)]) ?_
  rw [Metric.tendsto_atTop]
  intro ε e0
  obtain ⟨n0,g⟩ := eventually_atTop.1 (h.and (he.eventually (ge_mem_nhds
    (show 0 < ε/2*(1-q) by have : 0 < 1-q := by linarith
                           positivity))))
  have key (j : ℕ) : x (n0+j) ≤ q^j*x n0+ε/2 := by
    induction j with
    | zero => simp; linarith
    | succ j ih =>
      obtain ⟨g1,g2⟩ := g (n0+j) (by omega)
      have := mul_le_mul_of_nonneg_left ih q0
      rw [← add_assoc,pow_succ]; nlinarith
  have T : Tendsto (fun j => q^j*x n0) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one q0 q1).mul_const (x n0)
  obtain ⟨j0,hj⟩ := eventually_atTop.1 (T.eventually (gt_mem_nhds (show 0 < ε/2 by linarith)))
  refine ⟨n0+j0,fun n hn => ?_⟩
  obtain ⟨j,rfl⟩ : ∃ j, n = n0+j := ⟨n-n0,by omega⟩
  have := key j
  have := hj j (by omega)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (x0 _)]; linarith

/-- **(4.3)**: the bias of the prefix of n letters is that of the row that it ends in, up to o(1). -/
theorem four_three (hf : Flat) (hs : Tendsto (fun H => |mr (H+1)-mr H|) atTop (𝓝 0)) {t : ℝ} (t0 : 0 < t) :
    ∃ H0, ∀ H ≥ H0, ∀ n : ℕ, Tr.N H < n → n ≤ Tr.N (H+1) → |dd n/n-mr H| ≤ t := by
  have Np (H : ℕ) : (0:ℝ) < Tr.N H := by have := Tr.N_big H; exact_mod_cast (by omega : 0 < Tr.N H)
  have full (H : ℕ) : dd (Tr.N (H+1))-dd (Tr.N H) = ((Tr.N (H+1):ℝ)-Tr.N H)*mr H := by
    have l : Tr.N H ≤ Tr.N (H+1) := N_le H
    rw [dd_seg l,← row_ex]
    have := be_mul (ex H (Col 2))
    rw [← psi_be] at this
    rw [← this]
    rw [row_ex,length_seg,Nat.cast_sub l]; unfold mr; ring
  let x (H : ℕ) : ℝ := |dd (Tr.N H)/Tr.N H-mr H|
  have hx : Tendsto x atTop (𝓝 0) := by
    refine shrink (q := 4/5) (by norm_num) (by norm_num) (fun _ => abs_nonneg _) hs ?_
    filter_upwards [eventually_ge_atTop 20] with H hH
    have r : (Tr.N H:ℝ)/Tr.N (H+1) ≤ 4/5 := by
      rw [div_le_iff₀ (Np _)]
      have a := P_growth (Nat.zero_le (Tr.N H))
      rw [show P 0 = 0 from rfl,show P (Tr.N H) = Tr.N (H+1) from (N_succ H).symm] at a
      have b := Tr.N_big H
      have : 5*Tr.N H ≤ 4*Tr.N (H+1) := by omega
      have : (5:ℝ)*Tr.N H ≤ 4*Tr.N (H+1) := by exact_mod_cast this
      linarith
    have e : dd (Tr.N (H+1))/Tr.N (H+1)-mr (H+1) = Tr.N H/Tr.N (H+1)*(dd (Tr.N H)/Tr.N H-mr H)-(mr (H+1)-mr H) := by
      have f := full H
      have := Np H; have := Np (H+1)
      have f' : dd (Tr.N (H+1)) = dd (Tr.N H)+((Tr.N (H+1):ℝ)-Tr.N H)*mr H := by linarith
      rw [f']; field_simp; ring
    change |_| ≤ _
    rw [e]
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_mul,abs_of_nonneg (div_nonneg (Np _).le (Np _).le)]
    exact mul_le_mul_of_nonneg_right r (abs_nonneg _)
  obtain ⟨a,ha⟩ := eventually_atTop.1 (hx.eventually (ge_mem_nhds (show 0 < t/2 by linarith)))
  obtain ⟨b,hb⟩ := hf (t/4) (by positivity) (t/2) (by positivity)
  refine ⟨max a b,fun H hH n h1 h2 => ?_⟩
  have n0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have g1 := ha H ((le_max_left _ _).trans hH)
  have p1 : |dd (Tr.N H)-Tr.N H*mr H| ≤ t/2*Tr.N H := by
    have : dd (Tr.N H)-Tr.N H*mr H = Tr.N H*(dd (Tr.N H)/Tr.N H-mr H) := by have := Np H; field_simp
    rw [this,abs_mul,Nat.abs_cast]
    have := mul_le_mul_of_nonneg_left g1 (Np H).le
    linarith
  have h1' : (Tr.N H:ℝ) ≤ n := by exact_mod_cast h1.le
  have p2 : |dd n-dd (Tr.N H)-((n:ℝ)-Tr.N H)*mr H| ≤ t/2*n := by
    by_cases c : t/4*((Tr.N (H+1):ℝ)-Tr.N H) ≤ (n:ℝ)-Tr.N H
    · refine (hb H ((le_max_right _ _).trans hH) (Tr.N H) n le_rfl h1.le h2 c).trans ?_
      have := Np H; nlinarith
    · have q := be_mul (seg (Tr.N H) n)
      rw [dd_seg h1.le,← q,length_seg,Nat.cast_sub h1.le,
        show be (seg (Tr.N H) n)*((n:ℝ)-Tr.N H)-((n:ℝ)-Tr.N H)*mr H = (be (seg (Tr.N H) n)-mr H)*((n:ℝ)-Tr.N H) by ring,
        abs_mul,abs_of_nonneg (show (0:ℝ) ≤ (n:ℝ)-Tr.N H by linarith)]
      have b1 := be_abs (seg (Tr.N H) n)
      have b2 : |mr H| ≤ 1 := abs_psi H (Col 2)
      have b3 := (abs_sub (be (seg (Tr.N H) n)) (mr H)).trans (add_le_add b1 b2)
      have b4 : (Tr.N (H+1):ℝ) ≤ 2*Tr.N H := by
        have : Tr.N (H+1) ≤ 2*Tr.N H := by
          rw [N_succ]; exact Fr.P_two _
        exact_mod_cast this
      push Not at c
      have := mul_le_mul_of_nonneg_right b3 (show (0:ℝ) ≤ (n:ℝ)-Tr.N H by linarith)
      nlinarith
  have q : dd n/n-mr H = ((dd (Tr.N H)-Tr.N H*mr H)+(dd n-dd (Tr.N H)-((n:ℝ)-Tr.N H)*mr H))/n := by field_simp; ring
  rw [q,abs_div,Nat.abs_cast,div_le_iff₀ n0]
  refine (abs_add_le _ _).trans ?_
  have := mul_le_mul_of_nonneg_left h1' t0.le
  linarith

/-- The density exists iff m_H converges, with the same limit. -/
theorem mean_rows (hf : Flat) (hs : Tendsto (fun H => |mr (H+1)-mr H|) atTop (𝓝 0)) (m : ℝ) :
    Tr.Mean m ↔ Tendsto mr atTop (𝓝 m) := by
  constructor
  · intro h
    rw [Tr.Mean,Metric.tendsto_atTop] at h
    rw [Metric.tendsto_atTop]
    intro ε e0
    obtain ⟨x0,h⟩ := h (ε/2) (by linarith)
    obtain ⟨H0,g⟩ := four_three hf hs (show 0 < ε/4 by linarith)
    refine ⟨max H0 x0,fun H hH => ?_⟩
    have nb := Tr.N_big (H+1)
    have lt : Tr.N H < Tr.N (H+1) := N_lt H
    have a := g H ((le_max_left _ _).trans hH) (Tr.N (H+1)) lt le_rfl
    have b := h (Tr.N (H+1)) (by have := (le_max_right H0 x0).trans hH; omega)
    rw [Real.dist_eq] at b ⊢
    rw [abs_sub_comm] at a
    have := abs_sub_le (mr H) (dd (Tr.N (H+1))/(Tr.N (H+1):ℕ)) m
    linarith
  · intro h
    rw [Tr.Mean,Metric.tendsto_atTop]
    rw [Metric.tendsto_atTop] at h
    intro ε e0
    obtain ⟨H1,h⟩ := h (ε/2) (by linarith)
    obtain ⟨H0,g⟩ := four_three hf hs (show 0 < ε/4 by linarith)
    refine ⟨Tr.N (max H0 H1+1)+3,fun x hx => ?_⟩
    obtain ⟨r,r1,r2⟩ := Tr.row_of (show 3 ≤ x by omega)
    have hr : max H0 H1 ≤ r := by
      by_contra! c
      have : Tr.N (r+1) ≤ Tr.N (max H0 H1+1) := (monotone_nat_of_le_succ N_le) (by omega)
      omega
    have a := g r ((le_max_left _ _).trans hr) x r2 r1
    have b := h r ((le_max_right _ _).trans hr)
    rw [Real.dist_eq] at b ⊢
    have := abs_sub_le (dd x/x) (mr r) m
    linarith

/-- **Theorem 4(b)**, last sentence. -/
theorem four_b (hE : Ez) : Tendsto (fun H => |mr (H+1)-mr H|) atTop (𝓝 0) ∧
    (∀ t > 0, ∃ H0, ∀ H ≥ H0, ∀ n : ℕ, Tr.N H < n → n ≤ Tr.N (H+1) → |dd n/n-mr H| ≤ t) ∧
    ((∃ m, Tr.Mean m) ↔ ∃ m, Tendsto mr atTop (𝓝 m)) ∧ (Tr.Mean 0 ↔ Tendsto mr atTop (𝓝 0)) :=
  ⟨steps_of hE,fun _ t0 => four_three (flat_of hE) (steps_of hE) t0,
    exists_congr fun m => mean_rows (flat_of hE) (steps_of hE) m,mean_rows (flat_of hE) (steps_of hE) 0⟩

end Kol.Rm
