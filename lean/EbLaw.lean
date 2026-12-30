import EbPlace

/-! equal-types-phases, Lemma 9: the law of a marked cell. A mean over Dekking's law of a function
of the tile and of the place of the cell of site 0 is a finite sum. -/
namespace Kol.Eb
open Kol.TT Kol.TZ Kol.Sr Kol.FG Kol.FL Kol.Dk Finset MeasureTheory
variable {x y : ℤ → Bool} {n d : ℕ}

/-- The mean over the tile whose first site is site 0, cell by cell. -/
lemma avg_places (n d : ℕ) {G : (ℤ → Bool) → ℝ} {g : List Bool → ℕ → List Bool → ℝ}
    (hG : ∀ x ∈ Xs, tl (n+d) x = 0 → ∀ l < (Wty (kz d (DD^[n] x))).length, ∀ s : ℤ,
      Dk.En n x l ≤ s ∧ s < Dk.En n x (l+1) → G (zsh s x) = g (kz d (DD^[n] x)) l (cl n x l))
    (hx : x ∈ Xs) (h : tl (n+d) x = 0) :
    tileAvg (n+d) G x = (∑ l ∈ range (Wty (kz d (DD^[n] x))).length,
      (Lty ((Wty (kz d (DD^[n] x))).getD l false :: cl n x l):ℝ)*g (kz d (DD^[n] x)) l (cl n x l))/
        ln (n+d) x := by
  have hX' := Es.it_Xs' n hx
  have t0 := Es.tl_top n d hx h
  have tp := (tl_nonpos_th_pos d hX').2
  have w := wd_tile d hX'
  rw [t0,sub_zero] at w
  set m := (th d (DD^[n] x)).toNat with hm
  have lm : (Wty (kz d (DD^[n] x))).length = m := by rw [← w,length_wd]
  have mono := En_mono n hx
  have e1 : Dk.En n x (m:ℤ) = th (n+d) x := by
    have := En_comp n d x 1
    rw [En_one,En_one] at this
    rw [this,show (m:ℤ) = th d (DD^[n] x) by omega]
  have e0 : Dk.En n x ((0:ℕ):ℤ) = 0 := by
    have := En_comp n d x 0
    rw [En_zero,En_zero,h,t0] at this; exact this.symm
  unfold tileAvg
  congr 1
  have q := Es.sum_Ico_cells (fun s => G (zsh s x)) (fun l => Dk.En n x l)
    (fun l => (mono (show (l:ℤ) < (l+1 : ℕ) by push_cast; omega)).le) m
  simp only [e0] at q
  rw [h,← e1,q,lm]
  refine sum_congr rfl fun l hl => ?_
  have hl := mem_range.1 hl
  rw [sum_congr rfl fun s hs => hG x hx h l (by rwa [lm]) s (by simpa using mem_Ico.1 hs),sum_const,
    Int.card_Ico,nsmul_eq_mul]
  congr 1
  have lt := mono (lt_add_one (l:ℤ))
  have r := cell_kz hx (En_self (n := n) hx l)
  have a := ln_int n (zsh_mem_Xs hx (Dk.En n x l))
  have i := En_zsh n hx (En_self (n := n) hx l)
  have i0 := i 0
  have i1 := i 1
  rw [En_zero] at i0; rw [En_one] at i1; rw [add_zero] at i0
  rw [r,i0,i1] at a
  rw [← w,Es.wd_get _ hl]
  push_cast
  have : (Dk.En n x (l+1)-Dk.En n x l).toNat = Lty (DD^[n] x l :: cl n x l) := by omega
  exact_mod_cast this

/-- The mean over a tile as a function of its type. -/
noncomputable def hT (d : ℕ) (g : List Bool → ℕ → List Bool → ℝ) (T : List Bool) : ℝ :=
  (∑ l ∈ range (Wty (T.take (d+1))).length,
    (Lty ((Wty (T.take (d+1))).getD l false :: Od.g val ((Wty (T.take (d+1))).take l) (T.drop (d+1))):ℝ)*
      g (T.take (d+1)) l (Od.g val ((Wty (T.take (d+1))).take l) (T.drop (d+1))))/Lty T

variable {G : (ℤ → Bool) → ℝ} {g : List Bool → ℕ → List Bool → ℝ}

lemma to_start (H : ℕ) (hx : x ∈ Xs) : zsh (tl H x) x ∈ Xs ∧ kz H (zsh (tl H x) x) = kz H x ∧
    tl H (zsh (tl H x) x) = 0 ∧ (tl H x ≤ tl H x ∧ tl H x < th H x) := by
  have t := tl_nonpos_th_pos H hx
  have q : tl H x ≤ tl H x ∧ tl H x < th H x := ⟨le_rfl,by omega⟩
  exact ⟨zsh_mem_Xs hx _,kz_zsh _ hx q,by rw [(tile_zsh _ hx q).1,sub_self],q⟩

lemma avg_hT (n d : ℕ)
    (hG : ∀ x ∈ Xs, tl (n+d) x = 0 → ∀ l < (Wty (kz d (DD^[n] x))).length, ∀ s : ℤ,
      Dk.En n x l ≤ s ∧ s < Dk.En n x (l+1) → G (zsh s x) = g (kz d (DD^[n] x)) l (cl n x l))
    (hx : x ∈ Xs) : tileAvg (n+d) G x = hT d g (kz (n+d) x) := by
  obtain ⟨a,b,c,q⟩ := to_start (n+d) hx
  rw [← avg_zsh _ _ hx q,avg_places n d hG a c,ln_eq _ a,b]
  have e := Es.kz_split n d a c
  rw [b] at e
  have hX' := Es.it_Xs' n a
  have t0 := Es.tl_top n d a c
  have w := wd_tile d hX'
  rw [t0,sub_zero] at w
  unfold hT
  rw [e,List.take_left' (length_kz ..),List.drop_left' (length_kz ..)]
  congr 1
  refine sum_congr rfl fun l hl => ?_
  have hl := mem_range.1 hl
  have t : (Wty (kz d (DD^[n] (zsh (tl (n+d) x) x)))).take l = wd (DD^[n] (zsh (tl (n+d) x) x)) 0 l := by
    rw [← w,length_wd] at hl
    rw [← w,Es.wd_take _ hl.le]
  rw [t]; rfl

/-- **The law of a marked cell.** -/
theorem place_law (n d : ℕ) (m : Measurable G) {C : ℝ} (hC : ∀ x ∈ Xs, |G x| ≤ C)
    (hG : ∀ x ∈ Xs, tl (n+d) x = 0 → ∀ l < (Wty (kz d (DD^[n] x))).length, ∀ s : ℤ,
      Dk.En n x l ≤ s ∧ s < Dk.En n x (l+1) → G (zsh s x) = g (kz d (DD^[n] x)) l (cl n x l)) :
    ∫ x, G x ∂nu = ∑ t ∈ KS d, ∑ l ∈ range (Wty t).length, ∑ z ∈ Es.LS n,
      (Lty ((Wty t).getD l false :: z):ℝ)*g t l z/(2*3^(n+d)) := by
  rw [← avg_mean nu_mem (n+d) m hC,integral_congr_ae ((ae_Xs nu_mem).mono fun x hx => avg_hT n d hG hx),
    tile_law,Es.sum_KS_add]
  refine sum_congr rfl fun t ht => ?_
  rw [sum_comm]
  have inv (l : ℕ) : ∑ z ∈ Es.LS n, (Lty ((Wty t).getD l false :: z):ℝ)*g t l z/(2*3^(n+d)) =
      ∑ y ∈ Es.LS n, (Lty ((Wty t).getD l false :: Od.g val ((Wty t).take l) y):ℝ)*
        g t l (Od.g val ((Wty t).take l) y)/(2*3^(n+d)) := by
    have := Es.av_inv (n := n) (φ := Od.g val ((Wty t).take l)) (fun y => Od.length_g ..)
      (fun a b h => Od.g_inj _ h) fun z => (Lty ((Wty t).getD l false :: z):ℝ)*g t l z/(2*3^(n+d))
    unfold Es.av at this
    exact ((div_left_inj₀ (by positivity)).1 this).symm
  rw [sum_comm,sum_congr rfl fun l _ => inv l,sum_comm]
  refine sum_congr rfl fun y hy => ?_
  have p : (0:ℝ) < Lty (t++y) := by
    exact_mod_cast FG.Lty_pos _ (by rintro h; have := mem_KS.1 ht; simp [(List.append_eq_nil_iff.1 h).1] at this)
  unfold hT
  rw [List.take_left' (mem_KS.1 ht),List.drop_left' (mem_KS.1 ht),div_mul_div_comm,mul_comm (2*3^(n+d):ℝ),
    mul_div_mul_left _ _ p.ne',sum_div]

/-- Two last letters that do not matter. -/
lemma two_free (c : Bool) (k : ℕ) (f : List Bool → ℝ) :
    ∑ z ∈ Es.LS (k+2), (Lty (c::z):ℝ)*f (z.take k) = ∑ p ∈ Es.LS k, 6*(wt c p:ℝ)*f p := by
  rw [Es.LS_succ,Es.LS_succ]
  refine sum_congr rfl fun p hp => ?_
  have h := Es.mem_LS.1 hp
  have w : (wt c (p++[false]):ℝ)+wt c (p++[true]) = 3*wt c p := by exact_mod_cast wt_two c p
  have t (a b : Bool) : (p++[a]++[b]).take k = p := by
    rw [List.append_assoc]; exact List.take_left' h
  rw [t,t,t,t,lty_two,lty_two,lty_two,lty_two]
  linear_combination 2*f p*w

end Kol.Eb
#print axioms Kol.Eb.place_law
