import EsFin
import SrEnt

/-! even-stretches, Section 2: the site law P. The tile of height n+d around site 0 has the string
t ++ y, where t is the string of the tile of height d in the row n above, and y is the column at its
start. The type of the n-cell of site 0 is the type of a place of t, and every place of t has the
probability L_n(u)/(2·3^{n+d}). This gives the change of law. -/
namespace Kol.Es
open Kol.TT Kol.TZ Kol.Sr Kol.FG Kol.FL Kol.Dk Finset MeasureTheory
variable {x z : ℤ → Bool}

/-- A cell that starts at site 0: so does the cell of the row above. -/
lemma tl_down (m : ℕ) (hx : x ∈ Xs) (h : tl (m+1) x = 0) : tl m (DD x) = 0 := by
  have hN := noTri_of_mem_Xs hx
  have a := (tl_nonpos_th_pos m (DD_mem_Xs hx)).1
  have sm := strictMono_rs (noTri_hd hN) (isRS_hd hN)
  have s : st x ≤ 0 := by rcases st_cases x with q | q <;> omega
  rw [tl] at h
  by_contra q
  have := sm (show tl m (DD x) < 0 by omega)
  rw [rs_zero] at this; omega

lemma kz_split (n d : ℕ) (hx : x ∈ Xs) (h : tl (n+d) x = 0) : kz (n+d) x = kz d (DD^[n] x)++ps n x := by
  induction n generalizing x with
  | zero => simp [ps]
  | succ n ih =>
    have e : n+1+d = n+d+1 := by omega
    rw [e] at h
    have t := Dk.tile_le (show n+1 ≤ n+d+1 by omega) hx
    have t' := (tl_nonpos_th_pos (n+1) hx).1
    rw [e,kz_succ,ih (DD_mem_Xs hx) (tl_down _ hx h),ps,Function.iterate_succ_apply,List.append_assoc,FG.ph,
      FG.ph,h,show tl (n+1) x = 0 by omega]

lemma tl_top (n d : ℕ) (hx : x ∈ Xs) (h : tl (n+d) x = 0) : tl d (DD^[n] x) = 0 := by
  induction n generalizing x with
  | zero => simpa using h
  | succ n ih =>
    rw [show n+1+d = n+d+1 by omega] at h
    rw [Function.iterate_succ_apply]; exact ih (DD_mem_Xs hx) (tl_down _ hx h)

lemma it_Xs' (n : ℕ) (hx : x ∈ Xs) : DD^[n] x ∈ Xs := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih (DD_mem_Xs hx)

lemma wd_get (x : ℤ → Bool) {n l : ℕ} (h : l < n) : (wd x 0 n).getD l false = x l := by
  have e : wd x 0 n = wd x 0 l++wd x l (n-l) := by
    have := wd_add x 0 l (n-l)
    rwa [Nat.add_sub_cancel' h.le,zero_add] at this
  rw [e,List.getD_append_right _ _ _ _ (by rw [length_wd]),length_wd,Nat.sub_self]
  obtain ⟨m,hm⟩ : ∃ m, n-l = m+1 := ⟨n-l-1,by omega⟩
  have := wd_add x l 1 m
  rw [add_comm 1 m] at this
  rw [hm,this,wd_one]; rfl

lemma wd_take (x : ℤ → Bool) {n l : ℕ} (h : l ≤ n) : (wd x 0 n).take l = wd x 0 l := by
  have e : wd x 0 n = wd x 0 l++wd x l (n-l) := by
    have := wd_add x 0 l (n-l)
    rwa [Nat.add_sub_cancel' h,zero_add] at this
  rw [e]; exact List.take_left' (length_wd ..)

lemma sum_Ico_cells (f : ℤ → ℝ) (e : ℕ → ℤ) (he : ∀ l, e l ≤ e (l+1)) (m : ℕ) :
    ∑ z ∈ Ico (e 0) (e m), f z = ∑ l ∈ range m, ∑ z ∈ Ico (e l) (e (l+1)), f z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,← ih,← sum_union (Ico_disjoint_Ico_consecutive ..),Ico_union_Ico_eq_Ico _ (he m)]
    exact monotone_nat_of_le_succ he (Nat.zero_le m)

/-- The sites of the big tile, counted by the types of the places of t. -/
lemma count_start (n d : ℕ) (hx : x ∈ Xs) (h : tl (n+d) x = 0) (u : List Bool) :
    pt n (n+d) u x = ct val (Wty (kz d (DD^[n] x))) (ps n x) u*Lty u/ln (n+d) x := by
  set X := DD^[n] x with hX
  have hX' : X ∈ Xs := it_Xs' n hx
  have t0 : tl d X = 0 := tl_top n d hx h
  have tp := (tl_nonpos_th_pos d hX').2
  have w := wd_tile d hX'
  rw [t0,sub_zero] at w
  set m := (th d X).toNat with hm
  have lm : (Wty (kz d X)).length = m := by rw [← w,length_wd]
  have mono := En_mono n hx
  have e0 : Dk.En n x ((0:ℕ):ℤ) = 0 := by
    have := En_comp n d x 0
    rw [En_zero,En_zero,h,t0] at this; exact this.symm
  have e1 : Dk.En n x (m:ℤ) = th (n+d) x := by
    have := En_comp n d x 1
    rw [En_one,En_one] at this
    rw [this,show (m:ℤ) = th d X by omega]
  unfold Sr.pt tileAvg
  rw [ct_real,h,← e1,lm,sum_mul]
  congr 1
  have q := sum_Ico_cells (fun s => ({y | kz n y = u}.indicator (fun _ => (1:ℝ)) (zsh s x)))
    (fun l => Dk.En n x l) (fun l => (mono (show (l:ℤ) < (l+1 : ℕ) by push_cast; omega)).le) m
  simp only [e0] at q
  rw [q]
  refine sum_congr rfl fun l hl => ?_
  have hl := mem_range.1 hl
  have c : ∀ s ∈ Ico (Dk.En n x l) (Dk.En n x ((l+1 : ℕ):ℤ)), kz n (zsh s x) = ty val (Wty (kz d X)) (ps n x) l := by
    intro s hs
    have hs := mem_Ico.1 hs
    push_cast at hs
    obtain ⟨a,b⟩ := cross n hx hs
    rw [show kz n (zsh s x) = DD^[n] (zsh s x) 0 :: ps n (zsh s x) from rfl,a,b,← hX]
    unfold ty
    change (zsh l X 0 :: _) = (Wty (kz d X)).getD l false :: _
    rw [← w,wd_get X hl,wd_take X hl.le,zsh_apply,zero_add]
  rw [sum_congr rfl fun s hs => show _ = if ty val (Wty (kz d X)) (ps n x) l = u then (1:ℝ) else 0 by
    simp only [Set.indicator,Set.mem_ofPred_eq,c s hs],sum_const,Int.card_Ico,nsmul_eq_mul]
  split_ifs with k
  · rw [mul_one,one_mul]
    have lt := mono (lt_add_one (l:ℤ))
    have r := c (Dk.En n x l) (left_mem_Ico.2 (by push_cast; exact lt))
    have g := ln_int n (zsh_mem_Xs hx (Dk.En n x l))
    have i := En_zsh n hx (z := Dk.En n x l) (i := l) ⟨le_rfl,lt⟩
    have i0 := i 0
    have i1 := i 1
    rw [En_zero] at i0; rw [En_one] at i1; rw [add_zero] at i0
    rw [r,k,i0,i1] at g
    push_cast
    have : (Dk.En n x (l+1)-Dk.En n x l).toNat = Lty u := by omega
    exact_mod_cast this
  · simp

/-- **The share of a type** among the sites of the tile of height n+d around site 0. -/
theorem share (n d : ℕ) (hx : x ∈ Xs) (u : List Bool) :
    pt n (n+d) u x = ct val (Wty ((kz (n+d) x).take (d+1))) ((kz (n+d) x).drop (d+1)) u*Lty u/
      Lty (kz (n+d) x) := by
  have t := tl_nonpos_th_pos (n+d) hx
  have hz := zsh_mem_Xs hx (tl (n+d) x)
  have k : kz (n+d) (zsh (tl (n+d) x) x) = kz (n+d) x := kz_zsh _ hx ⟨le_rfl,by omega⟩
  have s : tl (n+d) (zsh (tl (n+d) x) x) = 0 := by rw [(tile_zsh _ hx ⟨le_rfl,by omega⟩).1,sub_self]
  rw [← pt_type (Nat.le_add_right n d) hz hx k,count_start n d hz s,ln_eq _ hz,k]
  have e := kz_split n d hz s
  rw [k] at e
  rw [e,List.take_left' (length_kz ..),List.drop_left' (length_kz ..)]

/-- The joint law of the string T of the tile of height n+d and the type of the n-cell. -/
theorem joint (n d : ℕ) {T : List Bool} (hT : T ∈ KS (n+d)) (u : List Bool) :
    nu.real ({x | kz n x = u} ∩ {x | kz (n+d) x = T}) =
      ct val (Wty (T.take (d+1))) (T.drop (d+1)) u*Lty u/(2*3^(n+d)) := by
  have L : (0:ℝ) < Lty T := by
    exact_mod_cast Lty_pos T (by rintro rfl; have := mem_KS.1 hT; simp at this)
  have p : nu.real {x | kz (n+d) x = T} ≠ 0 := by rw [nu_kz hT,HH]; positivity
  obtain ⟨a,ha,hX⟩ : ∃ a, kz (n+d) a = T ∧ a ∈ Xs := by
    by_contra q
    push Not at q
    refine p ((measureReal_eq_zero_iff (measure_ne_top _ _)).2 (measure_eq_zero_iff_ae_notMem.2 ?_))
    filter_upwards [ae_Xs nu_mem] with x hx h using q x h hx
  have := pt_mass nu_mem (Nat.le_add_right n d) (fm_kz (n+d)) (kz_const _) (fun _ _ _ _ k => k) u hX
  rw [share n d hX,ms,ha,nu_kz hT,HH] at this
  rw [this]; field_simp

/-- **The site law P**: a mean over ν of a function of the tile (t;y) and of the type of the cell. -/
theorem site_law (n d : ℕ) (f : List Bool → List Bool → ℝ) :
    ∫ x, f (kz (n+d) x) (kz n x) ∂nu = ∑ t ∈ KS d, ∑ y ∈ LS n, ∑ u ∈ KS n,
      ct val (Wty t) y u*(Lty u:ℝ)/(2*3^(n+d))*f (t++y) u := by
  have := ((fm_kz (n+d)).pair (fm_kz n)).int_eq (μ := nu) (S := KS (n+d) ×ˢ KS n)
    (fun x => mem_product.2 ⟨kz_mem_KS _ x,kz_mem_KS _ x⟩) fun p => f p.1 p.2
  rw [this,sum_product,sum_KS_add]
  refine sum_congr rfl fun t ht => sum_congr rfl fun y hy => sum_congr rfl fun u _ => ?_
  have lt := mem_KS.1 ht
  have T : t++y ∈ KS (n+d) := by rw [mem_KS,List.length_append,lt,mem_LS.1 hy]; omega
  have j := joint n d T u
  rw [List.take_left' lt,List.drop_left' lt] at j
  rw [← j]; congr 2
  ext x; simp only [Set.mem_ofPred_eq,Prod.mk_inj,Set.mem_inter_iff]; tauto

/-- **The change of law**: P has the density L_n(u_i)/(3/2)ⁿ with respect to the cell law U, which
gives every triple (t,y,i) the mass 1/(2·3^d·2ⁿ). -/
theorem change_of_law (n d : ℕ) (f : List Bool → List Bool → ℝ) :
    ∑ t ∈ KS d, (Lty t:ℝ)/(2*3^d)*av n (fun y => ∑ u ∈ KS n, (ct val (Wty t) y u:ℝ)/Lty t*f (t++y) u) =
      ∫ x, (3/2)^n/ln n x*f (kz (n+d) x) (kz n x) ∂nu := by
  have e : ∫ x, (3/2)^n/ln n x*f (kz (n+d) x) (kz n x) ∂nu =
      ∫ x, (fun T u => (3/2)^n/(Lty u:ℝ)*f T u) (kz (n+d) x) (kz n x) ∂nu := by
    refine integral_congr_ae ?_
    filter_upwards [ae_Xs nu_mem] with x hx
    rw [ln_eq n hx]
  rw [e,site_law n d fun T u => (3/2)^n/(Lty u:ℝ)*f T u]
  refine sum_congr rfl fun t ht => ?_
  have p : (0:ℝ) < Lty t := by have := tile_pos ht; rw [tile_eq] at this; exact_mod_cast this
  unfold av
  rw [sum_div,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_div,mul_sum]
  refine sum_congr rfl fun u hu => ?_
  have q : (0:ℝ) < Lty u := by
    exact_mod_cast Lty_pos u (by rintro rfl; have := mem_KS.1 hu; simp at this)
  rw [pow_add,div_pow]; field_simp

/-- q: the share of the type of site 0 among the cells of the tile of height n+d around it. -/
noncomputable def qq (d : ℕ) (T u : List Bool) : ℝ :=
  (ct val (Wty (T.take (d+1))) (T.drop (d+1)) u:ℝ)/Lty (T.take (d+1))

lemma qq_app {d : ℕ} {t : List Bool} (ht : t ∈ KS d) (y u : List Bool) :
    qq d (t++y) u = (ct val (Wty t) y u:ℝ)/Lty t := by
  rw [qq,List.take_left' (mem_KS.1 ht),List.drop_left' (mem_KS.1 ht)]

/-- F(n,d) = 𝔼_U q = 𝔼_P[q·(3/2)ⁿ/L_n(u)]. -/
theorem F_site (n d : ℕ) : FF n d = ∫ x, (3/2)^n/ln n x*qq d (kz (n+d) x) (kz n x) ∂nu := by
  rw [← change_of_law,two_one_F]
  refine sum_congr rfl fun t ht => ?_
  congr 2; funext y
  refine sum_congr rfl fun u _ => ?_
  rw [qq_app ht,sq]

/-- (3.1): p L = q |t| L_n(u). -/
lemma three_one (n d : ℕ) (hx : x ∈ Xs) (u : List Bool) :
    pt n (n+d) u x*ln (n+d) x = qq d (kz (n+d) x) u*Lty ((kz (n+d) x).take (d+1))*Lty u := by
  have p := ln_pos (n+d) hx
  have p' : (0:ℝ) < Lty ((kz (n+d) x).take (d+1)) := by
    exact_mod_cast Lty_pos _ (by
      intro h; have := congrArg List.length h
      rw [List.length_take,length_kz] at this; simp at this)
  rw [share n d hx,← ln_eq _ hx,qq]; field_simp

end Kol.Es
#print axioms Kol.Es.F_site
#print axioms Kol.Es.three_one
