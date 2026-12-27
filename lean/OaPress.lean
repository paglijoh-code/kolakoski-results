import OaLow
import Mathlib.Analysis.Subadditive

/-!
# relatives/odd-alphabet-complexity, §7: sums of negative powers over a binary tree

An abstract form of the argument for the exact order. A system `Sys` has three positive
functions R, Q, Z on finite 0-1 words, written newest letter first, with
c·R(u)R(v) ≤ R(uv) ≤ R(u)Q(v) and Q(uv) ≤ Q(u)Q(v), where uv means first u, then v.

* `U s l`, `J s l`: the sums of R^(-s) and Q^(-s) over the words of length l.
* `ph s`: the limit of log U(s, l)/l (`ph_lim`), with `ph_zero`, `ph_le`, `ph_ge`, `exists_d`.
* `U_low`, `J_le`, `U_up`, `J_low`: at the zero d of `ph` both sums stay between positive constants.
-/

namespace Kol.Oa
open List Filter Topology

lemma sum_conv {M : Type*} [AddCommMonoid M] (f : List Bool → M) (i j : ℕ) :
    ∑ w ∈ bt (i+j), f w = ∑ v ∈ bt i, ∑ u ∈ bt j, f (v++u) := by
  induction i generalizing f with
  | zero => simp [bt]
  | succ i ih =>
    rw [show i+1+j = i+j+1 by omega,sum_bt,sum_bt,ih]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_add_distrib

lemma sum_snoc {M : Type*} [AddCommMonoid M] (f : List Bool → M) (i : ℕ) :
    ∑ w ∈ bt (i+1), f w = ∑ v ∈ bt i, (f (v++[true])+f (v++[false])) := by
  rw [sum_conv]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [sum_bt]; simp [bt]

lemma anti {x y s : ℝ} (hx : 0 < x) (h : x ≤ y) (hs : 0 ≤ s) : y^(-s) ≤ x^(-s) :=
  Real.rpow_le_rpow_of_nonpos hx h (by linarith)

/-- Comparable positive sequences have the same exponential rate. -/
lemma rate_congr {A B : ℕ → ℝ} {k1 k2 f : ℝ} (h1 : 0 < k1) (hB : ∀ l, 0 < B l)
    (h : ∀ l, k1*B l ≤ A l ∧ A l ≤ k2*B l) (t : Tendsto (fun l : ℕ => Real.log (B l)/l) atTop (𝓝 f)) :
    Tendsto (fun l : ℕ => Real.log (A l)/l) atTop (𝓝 f) := by
  have k2p : 0 < k2 := by
    have := h 0; have := hB 0
    have : 0 < k2*B 0 := (mul_pos h1 this).trans_le (by linarith)
    exact pos_of_mul_pos_left this (by linarith)
  have z (k : ℝ) : Tendsto (fun l : ℕ => k/l+Real.log (B l)/l) atTop (𝓝 f) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat k).add t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (z (Real.log k1)) (z (Real.log k2)) ?_ ?_
  · intro l
    change Real.log k1/l+Real.log (B l)/l ≤ Real.log (A l)/l
    rw [← add_div,← Real.log_mul h1.ne' (hB l).ne']
    exact div_le_div_of_nonneg_right (Real.log_le_log (mul_pos h1 (hB l)) (h l).1) (by positivity)
  · intro l
    change Real.log (A l)/l ≤ Real.log k2/l+Real.log (B l)/l
    rw [← add_div,← Real.log_mul k2p.ne' (hB l).ne']
    exact div_le_div_of_nonneg_right
      (Real.log_le_log ((mul_pos h1 (hB l)).trans_le (h l).1) (h l).2) (by positivity)

structure Sys (R Q Z : List Bool → ℝ) (c K c1 L B : ℝ) : Prop where
  c0 : 0 < c
  K0 : 0 < K
  c10 : 0 < c1
  L1 : 1 < L
  Z1 : ∀ u, 1 ≤ Z u
  Q1 : ∀ u, 1 ≤ Q u
  ZR : ∀ u, Z u ≤ R u
  RZ : ∀ u, R u ≤ 4*Z u
  g1 : ∀ e u, L*Z u ≤ Z (e::u)
  g2 : ∀ e u, Z (e::u) ≤ B*Z u
  low : ∀ u v, c*(R u*R v) ≤ R (v++u)
  sub : ∀ u v, Q (v++u) ≤ Q u*Q v
  up : ∀ u v, R (v++u) ≤ R u*Q v
  QR : ∀ u, R u ≤ K*Q u
  spl : ∀ i v, c1*L^i*Q v ≤ R (v++true::replicate i false)

noncomputable def U (R : List Bool → ℝ) (s : ℝ) (l : ℕ) : ℝ := ∑ u ∈ bt l, R u^(-s)

/-- The limit function. -/
noncomputable def ph (R : List Bool → ℝ) (c s : ℝ) : ℝ :=
  limUnder atTop fun n : ℕ => Real.log (c^(-s)*U R s n)/n

variable {R Q Z : List Bool → ℝ} {c K c1 L B s d : ℝ}

lemma U_pos (h : ∀ u, 0 < R u) (s : ℝ) (l : ℕ) : 0 < U R s l :=
  Finset.sum_pos (fun u _ => Real.rpow_pos_of_pos (h u) _)
    (Finset.card_pos.1 (by rw [card_bt]; positivity))

lemma U_zero (l : ℕ) : U R 0 l = 2^l := by
  unfold U; simp [card_bt]

namespace Sys
variable (h : Sys R Q Z c K c1 L B)
include h

lemma Rp (u) : 0 < R u := by have := h.Z1 u; have := h.ZR u; linarith
lemma Qp (u) : 0 < Q u := by have := h.Q1 u; linarith
lemma B1 : 1 < B := by
  have := h.g1 true []; have := h.g2 true []; have := h.Z1 []; have := h.L1
  by_contra n
  have : B*Z [] ≤ 1*Z [] := mul_le_mul_of_nonneg_right (not_lt.1 n) (by linarith)
  nlinarith
lemma Z_ge (u v : List Bool) : L^v.length*Z u ≤ Z (v++u) := by
  induction v with
  | nil => simp
  | cons e v ih =>
    have := h.L1
    calc _ = L*(L^v.length*Z u) := by rw [length_cons,pow_succ]; ring
      _ ≤ L*Z (v++u) := mul_le_mul_of_nonneg_left ih (by linarith)
      _ ≤ _ := h.g1 e _
lemma Z_le (v : List Bool) : Z v ≤ B^v.length*Z [] := by
  induction v with
  | nil => simp
  | cons e v ih =>
    have := h.B1
    calc _ ≤ B*Z v := h.g2 e v
      _ ≤ B*(B^v.length*Z []) := mul_le_mul_of_nonneg_left ih (by linarith)
      _ = _ := by rw [length_cons,pow_succ]; ring
lemma R_ge (v : List Bool) : L^v.length ≤ R v := by
  have a := h.Z_ge [] v; rw [append_nil] at a
  have := h.ZR v; have := h.Z1 []
  have : 0 < L^v.length := pow_pos (by linarith [h.L1]) _
  nlinarith
lemma R_le (v : List Bool) : R v ≤ B^v.length*(4*Z []) := by
  have := h.Z_le v; have := h.RZ v; linarith

lemma U_sub (hs : 0 ≤ s) (i j : ℕ) : U R s (i+j) ≤ c^(-s)*(U R s i*U R s j) := by
  unfold U
  rw [sum_conv,Finset.sum_mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  have a := h.Rp u; have b := h.Rp v; have k := h.c0
  refine (anti (by positivity) (h.low u v) hs).trans_eq ?_
  rw [Real.mul_rpow k.le (by positivity),Real.mul_rpow a.le b.le,mul_comm (R u^(-s))]

lemma J_sup (hs : 0 ≤ s) (i j : ℕ) : U Q s i*U Q s j ≤ U Q s (i+j) := by
  unfold U
  rw [sum_conv,Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun u _ => ?_
  rw [mul_comm,← Real.mul_rpow (h.Qp u).le (h.Qp v).le]
  exact anti (h.Qp _) (h.sub u v) hs

lemma JU (hs : 0 ≤ s) (l : ℕ) : U Q s l ≤ K^s*U R s l := by
  unfold U
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  have a := anti (h.Rp u) (h.QR u) hs
  rw [Real.mul_rpow h.K0.le (h.Qp u).le] at a
  have k : 0 < K^s := Real.rpow_pos_of_pos h.K0 _
  calc Q u^(-s) = K^s*(K^(-s)*Q u^(-s)) := by
        rw [← mul_assoc,← Real.rpow_add h.K0,add_neg_cancel,Real.rpow_zero,one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left a k.le

/-- A larger exponent divides the sum by at least L^(t·l) and at most a constant times B^(t·l). -/
lemma U_add {t : ℝ} (ht : 0 ≤ t) (s : ℝ) (l : ℕ) : U R (s+t) l ≤ (L^l)^(-t)*U R s l ∧
    (B^l*(4*Z []))^(-t)*U R s l ≤ U R (s+t) l := by
  have L0 : 0 < L := by linarith [h.L1]
  unfold U
  rw [Finset.mul_sum,Finset.mul_sum]
  constructor <;> refine Finset.sum_le_sum fun u hu => ?_
  all_goals
    have r := h.Rp u
    have p := Real.rpow_pos_of_pos r (-s)
    have e := (mem_bt l u).1 hu
    rw [show -(s+t) = -t+-s by ring,Real.rpow_add r]
    refine mul_le_mul_of_nonneg_right ?_ p.le
  · rw [← e]; exact anti (by positivity) (h.R_ge u) ht
  · rw [← e]; exact anti r (h.R_le u) ht

lemma subad (hs : 0 ≤ s) : Subadditive fun n => Real.log (c^(-s)*U R s n) := by
  intro i j
  have k : 0 < c^(-s) := Real.rpow_pos_of_pos h.c0 _
  have a := U_pos h.Rp s i; have b := U_pos h.Rp s j
  change Real.log (c^(-s)*U R s (i+j)) ≤ Real.log (c^(-s)*U R s i)+Real.log (c^(-s)*U R s j)
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (mul_pos k (U_pos h.Rp s _)) ?_
  calc _ ≤ c^(-s)*(c^(-s)*(U R s i*U R s j)) := mul_le_mul_of_nonneg_left (h.U_sub hs i j) k.le
    _ = _ := by ring

lemma bdd (hs : 0 ≤ s) : BddBelow (Set.range fun n : ℕ => Real.log (c^(-s)*U R s n)/n) := by
  have B0 := h.B1
  have z0 := h.Z1 []
  have k : 0 < c^(-s) := Real.rpow_pos_of_pos h.c0 _
  refine ⟨-|Real.log (c^(-s))|-s*(Real.log B+Real.log (4*Z [])),?_⟩
  rintro _ ⟨n,rfl⟩
  have lb := Real.log_pos B0
  have lz : 0 < Real.log (4*Z []) := Real.log_pos (by linarith)
  have ab := neg_abs_le (Real.log (c^(-s)))
  have ab' := abs_nonneg (Real.log (c^(-s)))
  have sB : 0 ≤ s*(Real.log B+Real.log (4*Z [])) := by positivity
  change _ ≤ Real.log (c^(-s)*U R s n)/n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp; linarith
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have a := (h.U_add hs 0 n).2
  rw [zero_add,U_zero] at a
  have a' : (B^n*(4*Z []))^(-s) ≤ U R s n := by
    refine le_trans ?_ a
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  have l1 := Real.log_le_log (by positivity) a'
  rw [Real.log_rpow (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow] at l1
  rw [le_div_iff₀ (by linarith),Real.log_mul k.ne' (U_pos h.Rp s n).ne']
  have e1 : |Real.log (c^(-s))| ≤ |Real.log (c^(-s))| * n := le_mul_of_one_le_right ab' n1
  have e2 : s*Real.log (4*Z []) ≤ s*Real.log (4*Z [])*n :=
    le_mul_of_one_le_right (by positivity) n1
  linarith

lemma ph_eq (hs : 0 ≤ s) : ph R c s = (h.subad hs).lim :=
  ((h.subad hs).tendsto_lim (h.bdd hs)).limUnder_eq

lemma ph_lim (hs : 0 ≤ s) : Tendsto (fun n : ℕ => Real.log (U R s n)/n) atTop (𝓝 (ph R c s)) := by
  have k : 0 < c^(-s) := Real.rpow_pos_of_pos h.c0 _
  have t : Tendsto (fun n : ℕ => Real.log (c^(-s)*U R s n)/n) atTop (𝓝 (ph R c s)) := by
    rw [h.ph_eq hs]; exact (h.subad hs).tendsto_lim (h.bdd hs)
  refine rate_congr (k1 := (c^(-s))⁻¹) (k2 := (c^(-s))⁻¹) (by positivity)
    (fun l => mul_pos k (U_pos h.Rp s l)) (fun l => ?_) t
  rw [inv_mul_cancel_left₀ k.ne']
  exact ⟨le_rfl,le_rfl⟩

lemma ph_zero : ph R c 0 = Real.log 2 := by
  refine tendsto_nhds_unique (h.ph_lim le_rfl) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have : (0 : ℝ) < n := by exact_mod_cast hn
  rw [U_zero,Real.log_pow]; field_simp

lemma ph_le {t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : ph R c (s+t) ≤ ph R c s-t*Real.log L := by
  have L0 : 0 < L := by linarith [h.L1]
  refine le_of_tendsto_of_tendsto (h.ph_lim (add_nonneg hs ht)) ((h.ph_lim hs).sub_const _) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have a := Real.log_le_log (U_pos h.Rp _ _) (h.U_add ht s n).1
  rw [Real.log_mul (by positivity) (U_pos h.Rp s n).ne',Real.log_rpow (by positivity),Real.log_pow] at a
  rw [div_le_iff₀ n0,sub_mul,div_mul_cancel₀ _ n0.ne']
  linarith

lemma ph_ge {t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : ph R c s-t*Real.log B ≤ ph R c (s+t) := by
  have B0 : 0 < B := by linarith [h.B1]
  have z0 := h.Z1 []
  have l : Tendsto (fun n : ℕ => Real.log (U R s n)/n-t*Real.log B-t*Real.log (4*Z [])/n) atTop
      (𝓝 (ph R c s-t*Real.log B-0)) :=
    ((h.ph_lim hs).sub_const _).sub (tendsto_const_div_atTop_nhds_zero_nat _)
  rw [sub_zero] at l
  refine le_of_tendsto_of_tendsto l (h.ph_lim (add_nonneg hs ht)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have u0 := U_pos h.Rp s n
  have a := Real.log_le_log (by positivity) (h.U_add ht s n).2
  rw [Real.log_mul (by positivity) u0.ne',Real.log_rpow (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow] at a
  rw [le_div_iff₀ n0,sub_mul,sub_mul,div_mul_cancel₀ _ n0.ne',div_mul_cancel₀ _ n0.ne']
  linarith

lemma ph_anti : StrictAntiOn (ph R c) (Set.Ici 0) := by
  intro x hx y _ xy
  have := h.ph_le (s := x) (t := y-x) hx (by linarith)
  rw [add_sub_cancel] at this
  have := mul_pos (sub_pos.2 xy) (Real.log_pos h.L1)
  linarith

lemma ph_cont : ContinuousOn (ph R c) (Set.Ici 0) := by
  have lb := Real.log_pos h.B1
  have ll := Real.log_pos h.L1
  have key : ∀ x ∈ Set.Ici (0 : ℝ), ∀ y ∈ Set.Ici (0 : ℝ), x ≤ y →
      |ph R c x-ph R c y| ≤ Real.log B*|x-y| := by
    intro x hx y _ xy
    have a := h.ph_le (s := x) (t := y-x) hx (by linarith)
    have b := h.ph_ge (s := x) (t := y-x) hx (by linarith)
    rw [add_sub_cancel] at a b
    have := mul_nonneg (sub_nonneg.2 xy) ll.le
    rw [abs_of_nonneg (by linarith),abs_of_nonpos (by linarith)]
    linarith
  refine (LipschitzOnWith.of_dist_le_mul (K := ⟨Real.log B,lb.le⟩) fun x hx y hy => ?_).continuousOn
  rw [Real.dist_eq,Real.dist_eq]
  rcases le_total x y with xy | xy
  · exact key x hx y hy xy
  · rw [abs_sub_comm,abs_sub_comm x]; exact key y hy x hx xy

lemma ph_bot : Tendsto (ph R c) atTop atBot := by
  have ll := Real.log_pos h.L1
  have g : Tendsto (fun t : ℝ => Real.log 2-t*Real.log L) atTop atBot :=
    tendsto_atBot_add_const_left _ _ (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const ll))
  refine tendsto_atBot_mono' _ ?_ g
  filter_upwards [eventually_ge_atTop 0] with t ht
  have := h.ph_le (s := 0) le_rfl ht
  rwa [zero_add,h.ph_zero] at this

/-- The zero d. -/
lemma exists_d : ∃! d, 0 < d ∧ ph R c d = 0 := by
  have ll := Real.log_pos h.L1
  have l2 := Real.log_pos one_lt_two
  set S := Real.log 2/Real.log L
  have S0 : 0 ≤ S := by positivity
  have e : ph R c S ≤ 0 := by
    have := h.ph_le (s := 0) le_rfl S0
    rw [zero_add,h.ph_zero,div_mul_cancel₀ _ ll.ne',sub_self] at this
    exact this
  obtain ⟨d,hd,e0⟩ := intermediate_value_Icc' S0 (h.ph_cont.mono fun x hx => hx.1)
    (show (0 : ℝ) ∈ Set.Icc (ph R c S) (ph R c 0) from ⟨e,by rw [h.ph_zero]; exact l2.le⟩)
  have dp : 0 < d := by
    refine lt_of_le_of_ne hd.1 fun q => ?_
    rw [← q,h.ph_zero] at e0; linarith
  exact ⟨d,⟨dp,e0⟩,fun y hy => h.ph_anti.injOn hy.1.le dp.le (hy.2.trans e0.symm)⟩

/-! ### The two sums at the exponent d -/

lemma U_low (hd : 0 ≤ d) (z : ph R c d = 0) : ∃ k, 0 < k ∧ ∀ l, k ≤ U R d l := by
  have cd : 0 < c^(-d) := Real.rpow_pos_of_pos h.c0 _
  refine ⟨min (c^(-d))⁻¹ (U R d 0),lt_min (by positivity) (U_pos h.Rp _ _),fun l => ?_⟩
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · exact min_le_right _ _
  · refine (min_le_left _ _).trans ?_
    have a : ph R c d ≤ Real.log (c^(-d)*U R d l)/l := by
      rw [h.ph_eq hd]; exact (h.subad hd).lim_le_div (h.bdd hd) hl.ne'
    rw [z] at a
    have l0 : (0 : ℝ) < l := by exact_mod_cast hl
    have b : 0 ≤ Real.log (c^(-d)*U R d l) := by
      have := mul_nonneg a l0.le
      rwa [div_mul_cancel₀ _ l0.ne'] at this
    have := (Real.log_nonneg_iff (mul_pos cd (U_pos h.Rp _ _))).1 b
    rw [inv_le_iff_one_le_mul₀' cd]; exact this

lemma J_pow (hd : 0 ≤ d) (l n : ℕ) : U Q d l^(n+1) ≤ U Q d ((n+1)*l) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc _ = U Q d l^(n+1)*U Q d l := pow_succ _ _
      _ ≤ U Q d ((n+1)*l)*U Q d l := mul_le_mul_of_nonneg_right ih (U_pos h.Qp _ _).le
      _ ≤ _ := by
        refine (h.J_sup hd _ _).trans_eq ?_
        rw [show (n+1)*l+l = (n+1+1)*l by ring]

lemma J_le (hd : 0 ≤ d) (z : ph R c d = 0) (l : ℕ) : U Q d l ≤ 1 := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp only [U,bt,Finset.sum_singleton]
    exact Real.rpow_le_one_of_one_le_of_nonpos (h.Q1 _) (by linarith)
  by_contra n
  have J1 := Real.log_pos (not_le.1 n)
  have kd : 0 < K^d := Real.rpow_pos_of_pos h.K0 _
  have t : Tendsto (fun n : ℕ => Real.log (K^d*U R d n)/n) atTop (𝓝 0) := by
    rw [← z]
    exact rate_congr kd (fun l => U_pos h.Rp d l) (fun l => ⟨le_rfl,le_rfl⟩) (h.ph_lim hd)
  have g : Tendsto (fun n : ℕ => (n+1)*l) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ (n+1)*l; nlinarith) tendsto_id
  have l0 : (0 : ℝ) < l := by exact_mod_cast hl
  have : Real.log (U Q d l)/l ≤ 0 := by
    refine ge_of_tendsto' (t.comp g) fun n => ?_
    change _ ≤ Real.log (K^d*U R d ((n+1)*l))/((n+1)*l : ℕ)
    have a := (h.J_pow hd l n).trans (h.JU hd _)
    have b := Real.log_le_log (pow_pos (U_pos h.Qp d l) _) a
    rw [Real.log_pow] at b
    have m0 : (0 : ℝ) < ((n+1)*l : ℕ) := by exact_mod_cast Nat.mul_pos n.succ_pos hl
    rw [div_le_div_iff₀ l0 m0]
    push_cast at b ⊢
    have := mul_le_mul_of_nonneg_right b l0.le
    linarith
  exact absurd this (not_le.2 (div_pos J1 l0))

/-- Splitting at the first 1. -/
lemma split (hd : 0 ≤ d) (m i : ℕ) : ∑ v ∈ bt m, R (v++replicate i false)^(-d) ≤
    (L^(-d))^(i+m)+c1^(-d)*∑ j ∈ Finset.range m, (L^(-d))^(i+j)*U Q d (m-1-j) := by
  have L0 : 0 < L := by linarith [h.L1]
  have q (i : ℕ) : (L^i)^(-d) = (L^(-d))^i := by
    rw [← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_mul L0.le,← Real.rpow_mul L0.le,mul_comm]
  induction m generalizing i with
  | zero =>
    simp only [bt,Finset.sum_singleton,nil_append,Finset.range_zero,Finset.sum_empty,mul_zero,add_zero]
    have := h.R_ge (replicate i false)
    rw [length_replicate] at this
    rw [← q]; exact anti (by positivity) this hd
  | succ m ih =>
    rw [sum_snoc,Finset.sum_add_distrib,Finset.sum_range_succ',mul_add]
    have a : ∑ v ∈ bt m, R (v++[true]++replicate i false)^(-d) ≤ c1^(-d)*((L^(-d))^i*U Q d m) := by
      unfold U
      rw [← mul_assoc,Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ => ?_
      have c0 := h.c10; have q0 := h.Qp v
      have := anti (by positivity) (h.spl i v) hd
      rw [Real.mul_rpow (by positivity) q0.le,Real.mul_rpow c0.le (by positivity),q] at this
      rw [append_assoc]; exact this
    have b := ih (i+1)
    have e (v : List Bool) : v++[false]++replicate i false = v++replicate (i+1) false := by
      rw [append_assoc,replicate_succ]; rfl
    simp only [e]
    have e2 : ∑ k ∈ Finset.range m, (L^(-d))^(i+(k+1))*U Q d (m+1-1-(k+1)) =
        ∑ k ∈ Finset.range m, (L^(-d))^(i+1+k)*U Q d (m-1-k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show i+(k+1) = i+1+k by omega,show m+1-1-(k+1) = m-1-k by omega]
    rw [e2,show i+(m+1) = i+1+m by omega]
    simp only [add_zero,Nat.add_sub_cancel,Nat.sub_zero] at a b ⊢
    linarith

lemma q_lt (hd : 0 < d) : 0 < L^(-d) ∧ L^(-d) < 1 := by
  have L0 := h.L1
  exact ⟨Real.rpow_pos_of_pos (by linarith) _,Real.rpow_lt_one_of_one_lt_of_neg L0 (by linarith)⟩

omit h in
lemma geo {q : ℝ} (q0 : 0 < q) (q1 : q < 1) (n : ℕ) : ∑ j ∈ Finset.range n, q^j ≤ 1/(1-q) := by
  rw [le_div_iff₀ (by linarith),mul_comm,mul_neg_geom_sum]
  linarith [pow_pos q0 n]

lemma U_eq (l : ℕ) : U R d l ≤ (L^(-d))^l+c1^(-d)*∑ j ∈ Finset.range l, (L^(-d))^j*U Q d (l-1-j) ∨
    ¬0 ≤ d := by
  by_cases hd : 0 ≤ d
  · left
    have := h.split hd l 0
    simpa [U] using this
  · exact Or.inr hd

lemma U_up (hd : 0 < d) (z : ph R c d = 0) : ∃ k, 0 < k ∧ ∀ l, U R d l ≤ k := by
  obtain ⟨q0,q1⟩ := h.q_lt hd
  have A : 0 < c1^(-d) := Real.rpow_pos_of_pos h.c10 _
  refine ⟨1+c1^(-d)*(1/(1-L^(-d))),by have : 0 < 1-L^(-d) := by linarith
                                      positivity,fun l => ?_⟩
  have a := (h.U_eq (d := d) l).resolve_right (not_not.2 hd.le)
  have b : ∑ j ∈ Finset.range l, (L^(-d))^j*U Q d (l-1-j) ≤ 1/(1-L^(-d)) :=
    (Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (by positivity)
      (h.J_le hd.le z _)).trans (geo q0 q1 l)
  have := mul_le_mul_of_nonneg_left b A.le
  have := pow_le_one₀ q0.le q1.le (n := l)
  linarith

lemma J_low (hd : 0 < d) (z : ph R c d = 0) : ∃ k, 0 < k ∧ ∀ l, k ≤ U Q d l := by
  obtain ⟨q0,q1⟩ := h.q_lt hd
  obtain ⟨k0,kp,k0U⟩ := h.U_low hd.le z
  set q := L^(-d)
  have A : 0 < c1^(-d) := Real.rpow_pos_of_pos h.c10 _
  set a := c1^(-d)
  have q2 : 0 < 1-q := by linarith
  have G : 0 < 1+a*(1/(1-q)) := by positivity
  obtain ⟨M,hM⟩ := exists_pow_lt_of_lt_one (show 0 < k0/2/(1+a*(1/(1-q))) by positivity) q1
  rw [lt_div_iff₀ G] at hM
  obtain ⟨i0,-,hi0⟩ := Finset.exists_min_image (Finset.range (M+1)) (U Q d) ⟨0,by simp⟩
  have μ0 := U_pos h.Qp d i0
  set c2 := k0/(2*a*(M+1)) with c2e
  have c20 : 0 < c2 := by positivity
  refine ⟨min (U Q d i0) (c2*U Q d i0),lt_min μ0 (by positivity),fun l => ?_⟩
  rcases Nat.lt_or_ge l (M+1) with hl | hl
  · exact (min_le_left _ _).trans (hi0 l (Finset.mem_range.2 hl))
  refine (min_le_right _ _).trans ?_
  obtain ⟨j,jM,hj⟩ : ∃ j < M, c2 ≤ U Q d (l-1-j) := by
    by_contra n
    push Not at n
    obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le (show M ≤ l by omega)
    have b := (h.U_eq (d := d) (M+e)).resolve_right (not_not.2 hd.le)
    rw [Finset.sum_range_add] at b
    have b1 : ∑ j ∈ Finset.range M, q^j*U Q d (M+e-1-j) ≤ M*c2 := by
      calc _ ≤ ∑ j ∈ Finset.range M, c2 := by
            refine Finset.sum_le_sum fun j hj => ?_
            have := pow_le_one₀ q0.le q1.le (n := j)
            have := (n j (Finset.mem_range.1 hj)).le
            have := U_pos h.Qp d (M+e-1-j)
            nlinarith
        _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    have b2 : ∑ j ∈ Finset.range e, q^(M+j)*U Q d (M+e-1-(M+j)) ≤ q^M*(1/(1-q)) := by
      calc _ ≤ ∑ j ∈ Finset.range e, q^M*q^j := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [← pow_add]
            exact mul_le_of_le_one_right (by positivity) (h.J_le hd.le z _)
        _ = q^M*∑ j ∈ Finset.range e, q^j := by rw [Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left (geo q0 q1 e) (by positivity)
    have b3 := mul_le_mul_of_nonneg_left (add_le_add b1 b2) A.le
    have b4 : a*(M*c2) < k0/2 := by
      have : a*((M+1)*c2) = k0/2 := by rw [c2e]; field_simp
      nlinarith [mul_pos A c20]
    have b5 : q^(M+e) ≤ q^M := pow_le_pow_of_le_one q0.le q1.le (by omega)
    have := k0U (M+e)
    nlinarith
  have s := h.J_sup hd.le (l-1-j) (j+1)
  rw [show l-1-j+(j+1) = l by omega] at s
  have t := hi0 (j+1) (Finset.mem_range.2 (by omega))
  exact (mul_le_mul hj t μ0.le (c20.le.trans hj)).trans s

end Sys
end Kol.Oa
#print axioms Kol.Oa.Sys.J_low
#print axioms Kol.Oa.Sys.U_up
#print axioms Kol.Oa.Sys.exists_d
#print axioms Kol.Oa.Sys.ph_bot
