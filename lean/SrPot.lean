import SrTower
import SrEnt

/-! The potential along a random tower, and the bound for δ. -/
namespace Kol.Sr
open Kol.FG Kol.Dk List MeasureTheory Filter Topology

/-- The potential. -/
noncomputable def Pt (m l : ℝ) : ℝ := 5/18*(m+l)+l^2/6

/-- The potential inequality at ratio 2/3. -/
lemma pot_core {x m l : ℝ} (hx : 0 ≤ x) (hl : 0 ≤ l) (hlm : l ≤ m) (hm : m ≤ 1) (h : x+2/3*m ≤ 1) :
    5/6*x^2-5/18*x+5/18*m+5/54*l+5/54*l^2-5/18*max x (2/3*l) ≤ 5/18 := by
  have hx1 : x ≤ 1 := by linarith
  have hl1 : l ≤ 1 := by linarith
  rcases le_total (2/3*l) x with k | k
  · rw [max_eq_left k]
    nlinarith [mul_nonneg hx (sub_nonneg.2 h),mul_nonneg hl (sub_nonneg.2 k),
      mul_nonneg hl (sub_nonneg.2 h),mul_nonneg hl (sub_nonneg.2 hlm),
      mul_nonneg hl (sub_nonneg.2 hm),mul_nonneg hx (sub_nonneg.2 k)]
  · rw [max_eq_right k]
    nlinarith [mul_nonneg hx (sub_nonneg.2 h),mul_nonneg hl (sub_nonneg.2 k),
      mul_nonneg hl (sub_nonneg.2 h),mul_nonneg hl (sub_nonneg.2 hlm),
      mul_nonneg hl (sub_nonneg.2 hm),mul_nonneg hx (sub_nonneg.2 k)]

/-- The potential inequality for a ratio near 2/3; both signs of the new row are averaged. -/
lemma pot {x m l r : ℝ} (hx : 0 ≤ x) (hl : 0 ≤ l) (hlm : l ≤ m) (hm : m ≤ 1) (h : x+r*m ≤ 1)
    (r1 : 2/3-51/1000000 ≤ r) (r2 : r ≤ 2/3+51/1000000) :
    x^2+Pt m l-(Pt (x+r*l) (x+r*l)+Pt (x+r*l) |x-r*l|)/2 ≤ 5/18+2/10000 := by
  have hl1 : l ≤ 1 := hlm.trans hm
  have hm0 : 0 ≤ m := hl.trans hlm
  have rl : |r*l-2/3*l| ≤ 51/1000000 := by
    rw [← sub_mul,abs_mul,abs_of_nonneg hl]
    have : |r-2/3| ≤ 51/1000000 := abs_le.2 ⟨by linarith,by linarith⟩
    calc |r-2/3| * l ≤ 51/1000000*1 := mul_le_mul this hl1 hl (by norm_num)
      _ = _ := mul_one _
  have rl := abs_le.1 rl
  have rm : r*m ≥ 2/3*m-51/1000000 := by nlinarith
  have rl0 : 0 ≤ r*l := mul_nonneg (by linarith) hl
  have x1 : x ≤ 1 := by have : 0 ≤ r*m := mul_nonneg (by linarith) hm0
                        linarith
  have mx : (x+r*l)+|x-r*l| = 2*max x (r*l) := by
    rcases le_total (r*l) x with k | k
    · rw [max_eq_left k,abs_of_nonneg (by linarith)]; ring
    · rw [max_eq_right k,abs_of_nonpos (by linarith)]; ring
  have e : x^2+Pt m l-(Pt (x+r*l) (x+r*l)+Pt (x+r*l) |x-r*l|)/2 =
      5/6*x^2-5/18*x+5/18*m+5/18*l+l^2/6-5/18*(r*l)-(r*l)^2/6-5/18*max x (r*l) := by
    simp only [Pt,sq_abs]
    linear_combination (-5/36)*mx
  rw [e]
  have M1 : max x (2/3*l) ≤ max x (r*l)+51/1000000 := max_le (by linarith [le_max_left x (r*l)])
    (by linarith [le_max_right x (r*l)])
  have s1 : (r*l)^2 ≥ (2/3*l)^2-51/1000000*(3/2) := by nlinarith
  rcases le_total x (51/1000000) with k | k
  · have := pot_core (x := 0) le_rfl hl hlm hm (by linarith)
    have : max 0 (2/3*l) ≤ max x (2/3*l) := max_le_max hx le_rfl
    nlinarith
  · have := pot_core (x := x-51/1000000) (by linarith) hl hlm hm (by linarith)
    have : max (x-51/1000000) (2/3*l) ≤ max x (2/3*l) := max_le_max (by linarith) le_rfl
    nlinarith

/-- (1+z)log(1+z) to second order. -/
lemma log_two {z : ℝ} (h : |z| ≤ 1/3) : (1+z)*Real.log (1+z) ≤ z+z^2/2+|z|^3 := by
  have a := Real.abs_log_sub_add_sum_range_le (x := -z) (by rw [abs_neg]; linarith) 3
  rw [abs_neg] at a
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,sub_neg_eq_add] at a
  norm_num at a
  have b := (abs_le.1 a).2
  have z0 := abs_nonneg z
  have c : |z|^4/(1-|z|) ≤ 3/2*|z|^4 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [pow_nonneg z0 4]
  have z1 := abs_le.1 h
  have d : Real.log (1+z) ≤ z-z^2/2+z^3/3+3/2*|z|^4 := by nlinarith
  have e : |z|^4 = z^4 := by rw [← abs_pow,abs_of_nonneg (by positivity)]
  have f : z^4 ≤ 1/3*|z|^3 := by
    rw [← e,pow_succ |z| 3]; nlinarith [pow_nonneg z0 3]
  have g : -z^3 ≤ |z|^3 := by rw [← abs_pow]; exact neg_le_abs _
  have k := mul_le_mul_of_nonneg_left d (by linarith : 0 ≤ 1+z)
  rw [e] at k
  have : z^5 ≤ 1/3*z^4 := by
    have := mul_le_mul_of_nonneg_right z1.2 (by positivity : 0 ≤ z^4)
    linarith [(by ring : z^5 = z*z^4)]
  nlinarith

/-- The tile-weighted mean over the types of level n. -/
noncomputable def EE (n : ℕ) (f : List Bool → ℝ) : ℝ := ∑ t ∈ KS n, Lty t/(2*3^n)*f t

/-- The relative discrepancy of the last row. -/
noncomputable def zd (t : List Bool) : ℝ := (d (Wty t):ℝ)/(3*Lty t)

variable {n : ℕ} {t : List Bool}

lemma ks_ne (h : t ∈ KS n) : t ≠ [] := by
  rintro rfl; rw [mem_KS] at h; simp at h

lemma lpos (h : t ≠ []) : (0:ℝ) < Lty t := by
  exact_mod_cast List.length_pos_iff.2 (IG.Wty_ne_nil h)

lemma two_real (h : t ≠ []) (c : Bool) : 2*(Lty (t++[c]):ℝ) = 3*Lty t+d (Wty t) := by
  exact_mod_cast two_len h c

lemma abs_dr (t : List Bool) : |(d (Wty t):ℝ)| ≤ Lty t := by exact_mod_cast abs_d (Wty t)

lemma zd_le (h : t ≠ []) : |zd t| ≤ 1/3 := by
  have := lpos h
  rw [zd,abs_div,abs_of_pos (by positivity : (0:ℝ) < 3*Lty t),div_le_iff₀ (by positivity)]
  have := abs_dr t
  linarith

lemma next_len (h : t ≠ []) (c : Bool) : (Lty (t++[c]):ℝ) = 3/2*Lty t*(1+zd t) := by
  have := lpos h
  have := two_real h c
  rw [zd]; field_simp; linarith

lemma EE_succ (n : ℕ) (f : List Bool → ℝ) :
    EE (n+1) f = EE n fun w => (1+zd w)*((f (w++[false])+f (w++[true]))/2) := by
  rw [EE,sum_KS_succ]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [next_len (ks_ne hw),next_len (ks_ne hw),pow_succ]
  field_simp

lemma EE_law (n : ℕ) (f : List Bool → ℝ) : EE n f = ∫ x, f (kz n x) ∂nu := (tile_law n f).symm

lemma EE_one (n : ℕ) (c : ℝ) : EE n (fun _ => c) = c := by rw [EE_law]; simp

lemma EE_mono {f g : List Bool → ℝ} (h : ∀ t ∈ KS n, f t ≤ g t) : EE n f ≤ EE n g :=
  Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (h t ht) (by positivity)

lemma EE_add (n : ℕ) (f g : List Bool → ℝ) : EE n (fun t => f t+g t) = EE n f+EE n g := by
  simp only [EE,mul_add,Finset.sum_add_distrib]

lemma EE_mul (n : ℕ) (c : ℝ) (f : List Bool → ℝ) : EE n (fun t => c*f t) = c*EE n f := by
  simp only [EE,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma zd_flip (h : t ≠ []) : zd (t++[true]) = -zd (t++[false]) := by
  rw [zd,zd,d_flip h,Lty_snoc h,Lty_snoc h]; push_cast; ring

/-- The sign of the last row is fair. -/
lemma EE_zero (n : ℕ) {g : List Bool → ℝ} (h : ∀ w ∈ KS n, g (w++[true]) = g (w++[false])) :
    EE (n+1) (fun t => zd t*g t) = 0 := by
  rw [EE_succ,EE]
  refine Finset.sum_eq_zero fun w hw => ?_
  simp only [h w hw,zd_flip (ks_ne hw)]
  ring

/-- The constant 3B′ of the proof. -/
noncomputable def qb : ℝ := 15003/100000000
lemma qb_pos : 0 < qb := by norm_num [qb]

noncomputable def xw (t : List Bool) : ℝ := |(d (Wty t):ℝ)|/(qb*Lty t)
noncomputable def cw (t : List Bool) : ℝ := |(OO t:ℝ)|/(qb*Lty t)
noncomputable def mw (t : List Bool) : ℝ := (|(d (Wty t):ℝ)|+|(OO t.dropLast:ℝ)|)/(qb*Lty t)
noncomputable def Ph (t : List Bool) : ℝ := Pt (min (mw t) 1) (min (cw t) 1)

lemma Pt_le {m l : ℝ} (h : 0 ≤ m) (k : 0 ≤ l) (h1 : m ≤ 1) (k1 : l ≤ 1) :
    0 ≤ Pt m l ∧ Pt m l ≤ 73/100 := by
  unfold Pt; constructor
  · positivity
  · nlinarith

lemma Ph_le (t : List Bool) : 0 ≤ Ph t ∧ Ph t ≤ 73/100 := by
  have := qb_pos
  exact Pt_le (le_min (by unfold mw; positivity) zero_le_one)
    (le_min (by unfold cw; positivity) zero_le_one) (min_le_right _ _) (min_le_right _ _)

lemma xw_nonneg (t : List Bool) : 0 ≤ xw t := by have := qb_pos; unfold xw; positivity

lemma zd_xw (h : t ≠ []) : |zd t| = qb/3*xw t := by
  have := lpos h; have := qb_pos
  rw [zd,xw,abs_div,abs_of_pos (by positivity : (0:ℝ) < 3*Lty t)]; field_simp

lemma xw_le (h : t ≠ []) : xw t ≤ 1/qb := by
  have := lpos h; have := qb_pos; have := abs_dr t
  rw [xw,div_le_div_iff₀ (by positivity) qb_pos]; nlinarith

/-- The tile is long enough for the constants to be absorbed. -/
def Good (K : ℝ) (t : List Bool) : Prop := K*(t.length+2) ≤ Lty t

/-- The inequality for the last rows, relative to the length of the last row. -/
def Rows (K : ℝ) : Prop := ∀ u : List Bool, u ≠ [] → ∀ p q : Bool,
  K*(u.length+3) ≤ Lty (u++[p]++[q]) →
  |(d (Wty (u++[p]++[q])):ℝ)|+|(d (Wty (u++[p])):ℝ)|+|(OO u:ℝ)| ≤ qb*Lty (u++[p]++[q])

theorem rows_of {B₁ B₂ : ℤ} (h₁ : DB.ThmA 1 B₁) (h₂ : DB.ThmA (-1) B₂) : ∃ K : ℝ, 0 < K ∧ Rows K := by
  obtain ⟨K,hK,h⟩ := two_rows h₁ h₂
  refine ⟨K*100000000+1,by positivity,fun u hu p q g => ?_⟩
  have a := h u hu p q
  have b : (SL (u++[p]++[q]):ℝ) = 3*Lty (u++[p]++[q])-2-(OO u+d (Wty (u++[p]))) := by
    have := len_id (t := u++[p]) (by simp) q
    have s := SL_snoc (u++[p]) q
    rw [OO_snoc] at this
    have : SL (u++[p]++[q]) = 3*Lty (u++[p]++[q])-2-(OO u+d (Wty (u++[p]))) := by omega
    exact_mod_cast this
  rw [b] at a
  have c := neg_abs_le (OO u:ℝ)
  have e := neg_abs_le (d (Wty (u++[p])):ℝ)
  have n0 : (0:ℝ) ≤ u.length+3 := by positivity
  have f : K*(u.length+3) ≤ 1/100000000*Lty (u++[p]++[q]) := by nlinarith
  have := abs_nonneg (d (Wty (u++[p]++[q])):ℝ)
  have := abs_nonneg (OO u:ℝ)
  have := lpos (t := u++[p]++[q]) (by simp)
  unfold qb
  linarith

lemma good_two {K : ℝ} (hK : 0 < K) (h : Rows K) (hn : 2 ≤ n) (ht : t ∈ KS n) (g : Good K t) :
    |(d (Wty t):ℝ)|+|(OO t.dropLast:ℝ)| ≤ qb*Lty t ∧
      ∀ c, |(d (Wty (t++[c])):ℝ)|+|(d (Wty t):ℝ)|+|(OO t.dropLast:ℝ)| ≤ qb*Lty (t++[c]) := by
  have l := (mem_KS).1 ht
  obtain ⟨u,p,rfl⟩ := List.eq_nil_or_concat' t |>.resolve_left (ks_ne ht)
  have l1 : u.length = n := by simpa using l
  obtain ⟨v,r,rfl⟩ := List.eq_nil_or_concat' u |>.resolve_left (by rintro rfl; simp at l1; omega)
  have l2 : v.length+1 = n := by simpa using l1
  have v0 : v ≠ [] := by rintro rfl; simp at l2; omega
  rw [List.dropLast_concat]
  unfold Good at g
  simp only [length_append,length_singleton] at g
  push_cast at g
  constructor
  · have := h v v0 r p (by linarith)
    have e : (OO (v++[r]):ℝ) = OO v+d (Wty (v++[r])) := by exact_mod_cast OO_snoc v r
    have := abs_add_le (OO v:ℝ) (d (Wty (v++[r])))
    rw [e]; linarith
  · intro c
    refine h (v++[r]) (by simp) p c ?_
    have := two_real (t := v++[r]++[p]) (by simp) c
    have := (abs_le.1 (abs_dr (v++[r]++[p]))).1
    simp only [length_append,length_singleton]
    push_cast; linarith

/-- Reflection of the last row in the potential. -/
lemma refl_sum (M o e D : ℝ) :
    Pt M (|o+e|/D)+Pt M (|o-e|/D) = Pt M ((|e|+|o|)/D)+Pt M (|(|e|-|o|)|/D) := by
  rcases le_total 0 o with a | a <;> rcases le_total 0 e with b | b
  · rw [abs_of_nonneg a,abs_of_nonneg b,abs_of_nonneg (add_nonneg a b),abs_sub_comm,add_comm e]
  · rw [abs_of_nonneg a,abs_of_nonpos b,abs_of_nonneg (by linarith : 0 ≤ o-e),
      show -e-o = -(o+e) by ring,abs_neg,add_comm,show -e+o = o-e by ring]
  · rw [abs_of_nonpos a,abs_of_nonneg b,abs_of_nonpos (by linarith : o-e ≤ 0),add_comm,
      show e-(-o) = o+e by ring,show e+(-o) = -(o-e) by ring]
  · rw [abs_of_nonpos a,abs_of_nonpos b,abs_of_nonpos (by linarith : o+e ≤ 0),
      show -e-(-o) = o-e by ring,show -e+(-o) = -(o+e) by ring]

/-- One step of the potential on a good type. -/
lemma step_good {K : ℝ} (hK : 0 < K) (h : Rows K) (hn : 2 ≤ n) (ht : t ∈ KS n) (g : Good K t) :
    ((xw (t++[false])^2-Ph (t++[false]))+(xw (t++[true])^2-Ph (t++[true])))/2 ≤
      5/18+2/10000-Ph t := by
  obtain ⟨g1,g2⟩ := good_two hK h hn ht g
  have t0 := ks_ne ht
  have L0 := lpos t0
  have q0 := qb_pos
  have g3 := g2 false
  have e : (Lty (t++[true]):ℝ) = Lty (t++[false]) := by rw [Lty_snoc t0,Lty_snoc t0]
  have dd : (d (Wty (t++[true])):ℝ) = -d (Wty (t++[false])) := by exact_mod_cast d_flip t0
  have L1 := lpos (t := t++[false]) (by simp)
  have two := two_real t0 false
  have hO : |(OO t:ℝ)| ≤ |(d (Wty t):ℝ)|+|(OO t.dropLast:ℝ)| := by
    have := OO_snoc t.dropLast (t.getLast t0)
    rw [List.dropLast_append_getLast] at this
    rw [this]; push_cast
    linarith [abs_add_le (OO t.dropLast:ℝ) (d (Wty t))]
  have o1 : (OO (t++[false]):ℝ) = OO t+d (Wty (t++[false])) := by exact_mod_cast OO_snoc t false
  have o2 : (OO (t++[true]):ℝ) = OO t-d (Wty (t++[false])) := by
    have : (OO (t++[true]):ℝ) = OO t+d (Wty (t++[true])) := by exact_mod_cast OO_snoc t true
    rw [this,dd]; ring
  have x2 : xw (t++[true]) = xw (t++[false]) := by rw [xw,xw,e,dd,abs_neg]
  have m1 : mw (t++[false]) = (|(d (Wty (t++[false])):ℝ)|+|(OO t:ℝ)|)/(qb*Lty (t++[false])) := by
    rw [mw,List.dropLast_concat]
  have m2 : mw (t++[true]) = mw (t++[false]) := by
    rw [m1,mw,List.dropLast_concat,e,dd,abs_neg]
  have c1 : cw (t++[false]) = |(OO t:ℝ)+d (Wty (t++[false]))|/(qb*Lty (t++[false])) := by rw [cw,o1]
  have c2 : cw (t++[true]) = |(OO t:ℝ)-d (Wty (t++[false]))|/(qb*Lty (t++[false])) := by rw [cw,o2,e]
  have hx : xw (t++[false]) = |(d (Wty (t++[false])):ℝ)|/(qb*Lty (t++[false])) := rfl
  have hm : mw t = (|(d (Wty t):ℝ)|+|(OO t.dropLast:ℝ)|)/(qb*Lty t) := rfl
  have hc : cw t = |(OO t:ℝ)|/(qb*Lty t) := rfl
  have w1 := (abs_le.1 (le_refl |(d (Wty t):ℝ)|))
  have w2 := abs_nonneg (d (Wty (t++[false])):ℝ)
  have w3 := abs_nonneg (OO t.dropLast:ℝ)
  have w4 := abs_nonneg (OO t:ℝ)
  have w5 := abs_nonneg (d (Wty t):ℝ)
  generalize (d (Wty (t++[false])):ℝ) = E at *
  generalize (Lty (t++[false]):ℝ) = L' at *
  generalize (Lty t:ℝ) = L at *
  generalize (OO t:ℝ) = O at *
  generalize |(OO t.dropLast:ℝ)| = O' at *
  generalize (d (Wty t):ℝ) = D at *
  have D0 : 0 < qb*L' := mul_pos q0 L1
  have D1 : 0 < qb*L := mul_pos q0 L0
  set r := L/L' with hr
  have rc : r*cw t = |O|/(qb*L') := by rw [hr,hc]; field_simp
  have rm : r*mw t = (|D|+O')/(qb*L') := by rw [hr,hm]; field_simp
  have cap : xw (t++[false])+r*mw t ≤ 1 := by
    rw [rm,hx,← add_div,div_le_one D0]; linarith
  have cm : cw t ≤ mw t := by rw [hc,hm]; exact div_le_div_of_nonneg_right hO D1.le
  have ml : mw t ≤ 1 := by rw [hm,div_le_one D1]; exact g1
  have x0 : 0 ≤ xw (t++[false]) := xw_nonneg _
  have c0 : 0 ≤ cw t := by rw [hc]; positivity
  have r1 : 2/3-51/1000000 ≤ r := by
    rw [hr,le_div_iff₀ L1]; unfold qb at g3; linarith
  have r2 : r ≤ 2/3+51/1000000 := by
    rw [hr,div_le_iff₀ L1]; unfold qb at g3; linarith
  have key := pot x0 c0 cm ml cap r1 r2
  have M : mw (t++[false]) = xw (t++[false])+r*cw t := by rw [m1,rc,hx,add_div]
  have M1 : xw (t++[false])+r*cw t ≤ 1 := by
    have : r*cw t ≤ r*mw t := mul_le_mul_of_nonneg_left cm (by linarith)
    linarith
  have M2 : |E|+|O| ≤ qb*L' := by
    rw [← div_le_one D0,← m1,M]; exact M1
  have p0 : Ph t = Pt (mw t) (cw t) := by rw [Ph,min_eq_left ml,min_eq_left (cm.trans ml)]
  have p1 : Ph (t++[false]) = Pt (mw (t++[false])) (|O+E|/(qb*L')) := by
    rw [Ph,min_eq_left (M.trans_le M1),c1,min_eq_left]
    rw [div_le_one D0]; linarith [abs_add_le O E]
  have p2 : Ph (t++[true]) = Pt (mw (t++[false])) (|O-E|/(qb*L')) := by
    rw [Ph,m2,min_eq_left (M.trans_le M1),c2,min_eq_left]
    rw [div_le_one D0]; linarith [abs_sub O E]
  have s := refl_sum (mw (t++[false])) O E (qb*L')
  have s1 : (|E|+|O|)/(qb*L') = xw (t++[false])+r*cw t := by rw [← M,m1]
  have s2 : |(|E|-|O|)|/(qb*L') = |xw (t++[false])-r*cw t| := by
    rw [rc,hx,← sub_div,abs_div,abs_of_pos D0]
  rw [s1,s2,M] at s
  rw [x2,p0,p1,p2,M]
  linarith

#print axioms step_good
