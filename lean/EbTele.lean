import EbLaw
import EbMono
import SrTower

/-! equal-types-phases, Lemma 9: the logarithm of the number of copies loses at least a third of the
share in every second step. -/
namespace Kol.Eb
open Kol.TT Kol.TZ Kol.Sr Kol.FG Kol.FL Kol.Dk Finset MeasureTheory
variable {x y : ℤ → Bool} {n d : ℕ}

/-- The number of n-cells in the tile of height n+d. -/
noncomputable def Wn (n d : ℕ) (x : ℤ → Bool) : ℕ := Lty (kz d (DD^[n] x))

lemma frame (n d : ℕ) (hx : x ∈ Xs) (h : tl (n+d) x = 0) :
    Dk.En n x 0 = 0 ∧ Dk.En n x (Wn n d x : ℤ) = th (n+d) x ∧
      wd (DD^[n] x) 0 (Wn n d x) = Wty (kz d (DD^[n] x)) ∧
      tl d (DD^[n] x) = 0 ∧ th d (DD^[n] x) = Wn n d x := by
  have hX' := Es.it_Xs' n hx
  have t0 := Es.tl_top n d hx h
  have tp := (tl_nonpos_th_pos d hX').2
  have w := wd_tile d hX'
  have l := ln_int d hX'
  rw [t0,sub_zero] at w l
  have m : (th d (DD^[n] x)).toNat = Wn n d x := by rw [l]; rfl
  refine ⟨?_,?_,by rw [← m,w],t0,l⟩
  · have := En_comp n d x 0
    rw [En_zero,En_zero,h,t0] at this; exact this.symm
  · have := En_comp n d x 1
    rw [En_one,En_one] at this
    rw [this,l]; rfl

/-- A site of the l-th cell. -/
lemma in_tile (n d : ℕ) (hx : x ∈ Xs) (h : tl (n+d) x = 0) {l : ℕ} (hl : l < Wn n d x) {s : ℤ}
    (hs : Dk.En n x l ≤ s ∧ s < Dk.En n x (l+1)) :
    (tl (n+d) x ≤ s ∧ s < th (n+d) x) ∧ tl (n+d) (zsh s x) = -s ∧ th (n+d) (zsh s x) = th (n+d) x-s ∧
      tl n (zsh s x) = Dk.En n x l-s ∧ Wn n d (zsh s x) = Wn n d x := by
  obtain ⟨a,b,-,t0,t1⟩ := frame n d hx h
  have mo := (En_mono n hx).monotone
  have p := mo (show (0:ℤ) ≤ l by omega)
  have q := mo (show (l:ℤ)+1 ≤ (Wn n d x : ℤ) by omega)
  have i : tl (n+d) x ≤ s ∧ s < th (n+d) x := by omega
  have t := tile_zsh (n+d) hx i
  refine ⟨i,by omega,t.2,?_,?_⟩
  · have := En_zsh n hx hs 0
    rwa [En_zero,add_zero] at this
  · unfold Wn
    rw [(cross n hx hs).1,kz_zsh d (Es.it_Xs' n hx)]
    rw [t0,t1]; exact ⟨by omega,by exact_mod_cast hl⟩

/-- Counting copies from a site of the l-th cell. -/
lemma copies_shift (k d : ℕ) (hx : x ∈ Xs) (h : tl (k+2+d) x = 0) {l : ℕ} (hl : l < Wn (k+2) d x) {s : ℤ}
    (hs : Dk.En (k+2) x l ≤ s ∧ s < Dk.En (k+2) x (l+1)) (R : ℤ → Prop) [DecidablePred R] :
    ((Ico (tl (k+2+d) (zsh s x)) (th (k+2+d) (zsh s x))).filter fun z => (tl (k+2) (zsh z (zsh s x)) = 0 ∧
      kz (k+2) (zsh z (zsh s x)) = kz (k+2) (zsh s x)) ∧ R (z+s)).card =
    ((Jc (Wty (kz d (DD^[k+2] x))) l).filter fun j =>
      Bc (Es.str (Wty (kz d (DD^[k+2] x))) l j) ((cl (k+2) x l).take k) ∧ R (Dk.En (k+2) x j)).card := by
  rw [← copies_card k d hx h hl R]
  obtain ⟨-,b,c,-⟩ := in_tile (k+2) d hx h hl hs
  have e : kz (k+2) (zsh s x) = kz (k+2) (zsh (Dk.En (k+2) x l) x) := by
    rw [cell_kz hx hs,cell_kz hx (En_self hx l)]
  rw [b,c,e]
  refine card_bij (fun z _ => z+s) ?_ (fun a _ b _ q => by omega) ?_
  · intro z hz
    rw [mem_filter,mem_Ico,zsh_zsh] at hz
    rw [mem_filter,mem_Ico]
    exact ⟨by omega,hz.2⟩
  · intro z hz
    rw [mem_filter,mem_Ico] at hz
    refine ⟨z-s,?_,by omega⟩
    rw [mem_filter,mem_Ico,zsh_zsh,sub_add_cancel]
    exact ⟨by omega,hz.2⟩

lemma NN_cell (k d : ℕ) (hx : x ∈ Xs) (h : tl (k+2+d) x = 0) {l : ℕ} (hl : l < Wn (k+2) d x) {s : ℤ}
    (hs : Dk.En (k+2) x l ≤ s ∧ s < Dk.En (k+2) x (l+1)) :
    NN (k+2) (k+2+d) (zsh s x) = Kc (Jc (Wty (kz d (DD^[k+2] x))) l)
      (Es.str (Wty (kz d (DD^[k+2] x))) l) ((cl (k+2) x l).take k) := by
  have := copies_shift k d hx h hl hs fun _ => True
  simp only [and_true] at this
  exact this

lemma Fi_cell (k d : ℕ) (hx : x ∈ Xs) (h : tl (k+2+d) x = 0) {l : ℕ} (hl : l < Wn (k+2) d x) {s : ℤ}
    (hs : Dk.En (k+2) x l ≤ s ∧ s < Dk.En (k+2) x (l+1)) :
    Fi 2 (k+2) (k+2+d) (zsh s x) = (Vc (Jc (Wty (kz d (DD^[k+2] x))) l)
      (Es.str (Wty (kz d (DD^[k+2] x))) l) ((cl (k+2) x l).take k):ℝ)/
      Kc (Jc (Wty (kz d (DD^[k+2] x))) l) (Es.str (Wty (kz d (DD^[k+2] x))) l) ((cl (k+2) x l).take k) := by
  rw [← NN_cell k d hx h hl hs]
  obtain ⟨-,-,w,-,-⟩ := frame (k+2) d hx h
  have t := (in_tile (k+2) d hx h hl hs).2.2.2.1
  have a := copies_shift k d hx h hl hs fun z =>
    ¬ 4 ∣ rn (min z (Dk.En (k+2) x l)) (max z (Dk.En (k+2) x l)) x
  unfold Fi
  congr 2
  have b : (Cp (k+2) (k+2+d) (zsh s x)).filter (fun z => ¬ 2^2 ∣ rn (min z (tl (k+2) (zsh s x)))
      (max z (tl (k+2) (zsh s x))) (zsh s x)) =
      (Ico (tl (k+2+d) (zsh s x)) (th (k+2+d) (zsh s x))).filter fun z => (tl (k+2) (zsh z (zsh s x)) = 0 ∧
      kz (k+2) (zsh z (zsh s x)) = kz (k+2) (zsh s x)) ∧
        ¬ 4 ∣ rn (min (z+s) (Dk.En (k+2) x l)) (max (z+s) (Dk.En (k+2) x l)) x := by
    unfold Cp
    rw [filter_filter]
    refine filter_congr fun z _ => and_congr_right fun _ => ?_
    rw [rn_zsh,t,← min_add_add_right,← max_add_add_right,sub_add_cancel]
    exact Iff.rfl
  rw [b,a,Vc]
  congr 1
  refine filter_congr fun j hj => and_congr_right fun c => ?_
  have j1 : j < Wn (k+2) d x := mem_range.1 (mem_filter.1 hj).1
  rw [← w] at c ⊢
  rw [runs_type k hx hl.le j1.le ((same_type k hl.le j1.le).2 c)]

/-! ### Bounds and measurability -/

lemma lty_pow (T : List Bool) (h : T.length = n+1) : (Lty T:ℝ) ≤ 2^(n+1) := by
  have := Lty_two T
  rw [h] at this; exact_mod_cast this

lemma log_small {N m : ℕ} (h : (N:ℝ) ≤ 2^m) : |Real.log N| ≤ m := by
  rw [abs_of_nonneg (Real.log_natCast_nonneg _)]
  rcases Nat.eq_zero_or_pos N with rfl | p
  · simp
  have a := Real.log_le_log (by exact_mod_cast p) h
  rw [Real.log_pow] at a
  have b := Real.log_two_lt_d9
  have c : (0:ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith

lemma NN_le (n H : ℕ) (hx : x ∈ Xs) : (NN n H x:ℝ) ≤ 2^(H+1) := by
  have : NN n H x ≤ Lty (kz H x) := by
    refine (card_filter_le _ _).trans ?_
    rw [Int.card_Ico,ln_int H hx,Int.toNat_natCast]
  exact (Nat.cast_le.2 this).trans (lty_pow _ (length_kz ..))

lemma Wn_le (n d : ℕ) (x : ℤ → Bool) : (Wn n d x:ℝ) ≤ 2^(d+1) := lty_pow _ (length_kz ..)

lemma measurable_NN (n H : ℕ) : Measurable fun x => (NN n H x:ℝ) := by
  classical
  have c (a b : ℤ) : Measurable fun x : ℤ → Bool => (((Ico a b).filter fun z =>
      tl n (zsh z x) = 0 ∧ kz n (zsh z x) = kz n x).card : ℝ) := by
    have : (fun x : ℤ → Bool => (((Ico a b).filter fun z =>
        tl n (zsh z x) = 0 ∧ kz n (zsh z x) = kz n x).card : ℝ)) =
        fun x => ∑ z ∈ Ico a b, if tl n (zsh z x) = 0 ∧ kz n (zsh z x) = kz n x then (1:ℝ) else 0 := by
      funext x; rw [card_filter]; push_cast; rfl
    rw [this]
    refine Finset.measurable_fun_sum _ fun z _ => Measurable.ite ?_ measurable_const measurable_const
    have m1 : MeasurableSet {x : ℤ → Bool | tl n (zsh z x) = 0} :=
      ((measurable_tl n).comp (measurable_zsh z)) (measurableSet_singleton 0)
    have m2 : MeasurableSet {x : ℤ → Bool | kz n (zsh z x) = kz n x} := by
      have : {x : ℤ → Bool | kz n (zsh z x) = kz n x} =
          ⋃ v ∈ KS n, zsh z ⁻¹' {x | kz n x = v} ∩ {x | kz n x = v} := by
        ext x
        simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_preimage,exists_prop]
        exact ⟨fun h => ⟨_,kz_mem_KS n x,h,rfl⟩,fun ⟨_,_,a,b⟩ => a.trans b.symm⟩
      rw [this]
      exact Finset.measurableSet_biUnion _ fun v _ =>
        ((measurable_zsh z) (measurableSet_kz_eq n v)).inter (measurableSet_kz_eq n v)
    exact m1.inter m2
  exact measurable_at (F := fun a x => (((Ico a (th H x)).filter fun z =>
      tl n (zsh z x) = 0 ∧ kz n (zsh z x) = kz n x).card : ℝ)) (fun a =>
    measurable_at (F := fun b x => (((Ico a b).filter fun z =>
      tl n (zsh z x) = 0 ∧ kz n (zsh z x) = kz n x).card : ℝ)) (fun b => c a b) (measurable_th H)) (measurable_tl H)

lemma measurable_Wn (n d : ℕ) : Measurable fun x => (Wn n d x:ℝ) :=
  (meas_key d (F := fun v _ => (Lty v:ℝ)) fun _ => measurable_const).comp (measurable_DD.iterate n)

/-! ### The three means -/

/-- 𝔼 log K. -/
noncomputable def Ph (d k : ℕ) : ℝ := ∫ x, Real.log (NN (k+2) (k+2+d) x) ∂nu
/-- 𝔼 log |W|. -/
noncomputable def La (d k : ℕ) : ℝ := ∫ x, Real.log (Wn (k+2) d x) ∂nu

/-- A function of the first k letters. -/
lemma law_free (k d : ℕ) {G : (ℤ → Bool) → ℝ} {f : List Bool → ℕ → List Bool → ℝ} (m : Measurable G) {C : ℝ}
    (hC : ∀ x ∈ Xs, |G x| ≤ C)
    (hG : ∀ x ∈ Xs, tl (k+2+d) x = 0 → ∀ l < Wn (k+2) d x, ∀ s : ℤ,
      Dk.En (k+2) x l ≤ s ∧ s < Dk.En (k+2) x (l+1) → G (zsh s x) = f (kz d (DD^[k+2] x)) l ((cl (k+2) x l).take k)) :
    ∫ x, G x ∂nu = (∑ t ∈ KS d, ∑ l ∈ range (Wty t).length, ∑ p ∈ Es.LS k,
      (wt ((Wty t).getD l false) p:ℝ)*f t l p)/(3*3^(k+d)) := by
  rw [place_law (k+2) d (g := fun t l z => f t l (z.take k)) m hC hG]
  simp only [sum_div]
  refine sum_congr rfl fun t _ => sum_congr rfl fun l _ => ?_
  rw [← sum_div,← sum_div,two_free]
  rw [show k+2+d = k+d+2 by omega,pow_add]
  have : ∑ p ∈ Es.LS k, 6*(wt ((Wty t).getD l false) p:ℝ)*f t l p =
      6*∑ p ∈ Es.LS k, (wt ((Wty t).getD l false) p:ℝ)*f t l p := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  rw [this]; field_simp; ring

/-- The logarithm of the number of places with the type of place l. -/
noncomputable def lK (t : List Bool) (l : ℕ) (p : List Bool) : ℝ :=
  Real.log (Kc (Jc (Wty t) l) (Es.str (Wty t) l) p)
/-- The share of those with a number of runs ≡ 2 mod 4. -/
noncomputable def sK (t : List Bool) (l : ℕ) (p : List Bool) : ℝ :=
  (Vc (Jc (Wty t) l) (Es.str (Wty t) l) p:ℝ)/Kc (Jc (Wty t) l) (Es.str (Wty t) l) p

lemma Ph_eq (d k : ℕ) : Ph d k = (∑ t ∈ KS d, ∑ l ∈ range (Wty t).length, ∑ p ∈ Es.LS k,
    (wt ((Wty t).getD l false) p:ℝ)*lK t l p)/(3*3^(k+d)) :=
  law_free k d (measurable_NN _ _).log (fun x hx => log_small (NN_le _ _ hx)) fun x hx h l hl s hs => by
    rw [NN_cell k d hx h hl hs]; rfl

lemma share_eq' (d k : ℕ) : phi 2 (k+2) (k+2+d) nu = (∑ t ∈ KS d, ∑ l ∈ range (Wty t).length, ∑ p ∈ Es.LS k,
    (wt ((Wty t).getD l false) p:ℝ)*sK t l p)/(3*3^(k+d)) := by
  have e : phi 2 (k+2) (k+2+d) nu = ∫ x, 1-Dn 2 (k+2) (k+2+d) x ∂nu :=
    integral_congr_ae ((ae_Xs nu_mem).mono fun x hx => Fi_eq 2 (by omega) hx)
  rw [e]
  refine law_free k d (measurable_const.sub (measurable_Dn _ _ _)) (C := 1) (fun x _ => ?_) fun x hx h l hl s hs => ?_
  · have a := Dn_nonneg 2 (k+2) (k+2+d) x
    have b := Dn_le 2 (k+2) (k+2+d) x
    rw [abs_le]; constructor <;> linarith
  · rw [← Fi_eq 2 (by omega) (zsh_mem_Xs hx s),Fi_cell k d hx h hl hs]; rfl

lemma La_eq (d k : ℕ) : La d k = (∑ t ∈ KS d, ∑ l ∈ range (Wty t).length, ∑ p ∈ Es.LS k,
    (wt ((Wty t).getD l false) p:ℝ)*Real.log (Wty t).length)/(3*3^(k+d)) :=
  law_free k d (f := fun t _ _ => Real.log (Wty t).length) (measurable_Wn _ _).log
    (fun x _ => log_small (Wn_le _ _ x)) fun x hx h l hl s hs => by
    rw [(in_tile (k+2) d hx h hl hs).2.2.2.2]; rfl

lemma three_wt (c : Bool) (p : List Bool) : (wt c (p++[false]):ℝ)+wt c (p++[true]) = 3*wt c p := by
  exact_mod_cast wt_two c p

/-- The law of the upper type, the place and the letters does not depend on the height. -/
lemma La_step (d k : ℕ) : La d (k+1) = La d k := by
  rw [La_eq,La_eq,show 3*(3:ℝ)^(k+1+d) = 3*(3*3^(k+d)) by rw [show k+1+d = k+d+1 by omega,pow_succ]; ring,
    ← mul_div_mul_left _ (3*3^(k+d):ℝ) (by norm_num : (3:ℝ) ≠ 0),mul_sum]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [mul_sum,Es.LS_succ]
  refine sum_congr rfl fun p _ => ?_
  have := three_wt ((Wty t).getD l false) p
  linear_combination Real.log (Wty t).length*this

lemma str_self (W : List Bool) (l : ℕ) : Es.str W l l = [] := by
  unfold Es.str; rw [max_self,min_self]; exact List.drop_eq_nil_of_le (List.length_take_le _ _)

lemma mem_Jc {W : List Bool} {l : ℕ} (h : l < W.length) : l ∈ Jc W l :=
  mem_filter.2 ⟨mem_range.2 h,rfl⟩

lemma Ph_anti (d k : ℕ) : Ph d (k+1) ≤ Ph d k := by
  rw [Ph_eq,Ph_eq,show 3*(3:ℝ)^(k+1+d) = 3*(3*3^(k+d)) by rw [show k+1+d = k+d+1 by omega,pow_succ]; ring,
    ← mul_div_mul_left _ (3*3^(k+d):ℝ) (by norm_num : (3:ℝ) ≠ 0),mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun t _ => ?_) (by positivity)
  rw [mul_sum]
  refine sum_le_sum fun l hl => ?_
  rw [mul_sum,Es.LS_succ]
  refine sum_le_sum fun p _ => ?_
  have q (a : Bool) : (wt ((Wty t).getD l false) (p++[a]):ℝ)*lK t l (p++[a]) ≤
      wt ((Wty t).getD l false) (p++[a])*lK t l p :=
    mul_le_mul_of_nonneg_left (Real.log_le_log
      (by exact_mod_cast Kc_pos _ _ (mem_Jc (mem_range.1 hl)) (str_self _ _) _)
      (by exact_mod_cast Kc_anti _ _ _ _)) (Nat.cast_nonneg _)
  have := three_wt ((Wty t).getD l false) p
  have a := q false
  have b := q true
  have c : (wt ((Wty t).getD l false) (p++[false]):ℝ)*lK t l p+wt ((Wty t).getD l false) (p++[true])*lK t l p =
      3*(wt ((Wty t).getD l false) p*lK t l p) := by linear_combination lK t l p*this
  linarith

/-- **Two steps**: 𝔼 log K_{n+2} ≤ 𝔼 log K_n − φ_n/3. -/
theorem Ph_step (d k : ℕ) : Ph d (k+2) ≤ Ph d k-phi 2 (k+2) (k+2+d) nu/3 := by
  rw [Ph_eq,Ph_eq,share_eq',show 3*(3:ℝ)^(k+2+d) = 9*(3*3^(k+d)) by
    rw [show k+2+d = k+d+2 by omega,pow_add]; ring,div_right_comm,← sub_div,
    ← mul_div_mul_left _ (3*3^(k+d):ℝ) (by norm_num : (9:ℝ) ≠ 0)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [sum_div,← sum_sub_distrib,mul_sum]
  refine sum_le_sum fun t _ => ?_
  rw [sum_div,← sum_sub_distrib,mul_sum]
  refine sum_le_sum fun l hl => ?_
  rw [sum_div,← sum_sub_distrib,mul_sum,Es.LS_succ,Es.LS_succ]
  refine sum_le_sum fun p _ => ?_
  have := log_step _ (Es.str (Wty t) l) (mem_Jc (mem_range.1 hl)) (str_self _ _) ((Wty t).getD l false) p
  simp only [Fintype.sum_bool] at this
  unfold lK sK
  linarith

lemma Ph_le (d k : ℕ) : Ph d k ≤ La d k := by
  rw [Ph_eq,La_eq]
  refine div_le_div_of_nonneg_right (sum_le_sum fun t _ => sum_le_sum fun l hl => sum_le_sum fun p _ => ?_)
    (by positivity)
  refine mul_le_mul_of_nonneg_left (Real.log_le_log
    (by exact_mod_cast Kc_pos _ _ (mem_Jc (mem_range.1 hl)) (str_self _ _) _) ?_) (Nat.cast_nonneg _)
  exact_mod_cast (card_filter_le _ _).trans ((card_filter_le _ _).trans (card_range _).le)

lemma La_const (d k : ℕ) : La d k = La d 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [La_step,ih]

/-- **(6.2)**: Σ_{n=2}^{M} φ_{n,n+d}(ν) ≤ 6·𝔼 log(|W|/K_{M+2}), with M = N+1. -/
theorem six_two (d N : ℕ) : ∑ k ∈ range N, phi 2 (k+2) (k+2+d) nu ≤ 6*(La d (N+1)-Ph d (N+1)) := by
  have t : ∑ k ∈ range N, phi 2 (k+2) (k+2+d) nu ≤ 3*(Ph d 0+Ph d 1-Ph d N-Ph d (N+1)) := by
    induction N with
    | zero => simp
    | succ N ih => rw [sum_range_succ]; have := Ph_step d N; linarith
  have a := Ph_le d 0
  have b := Ph_le d 1
  rw [La_const] at b
  rw [La_const]
  have c := Ph_anti d N
  linarith

end Kol.Eb
#print axioms Kol.Eb.six_two
