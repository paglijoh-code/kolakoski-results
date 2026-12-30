import XbForce
import XbWidth
import EsRow

/-! exact-birth, Step 2: a copy that is far from the marked one gives a word born at height d. -/
namespace Kol.Xb
open Kol.TT Kol.TZ Kol.FG List
variable {x y : ℤ → Bool}

lemma up_En (n : ℕ) (hx : x ∈ Xs) {z l : ℤ} :
    up n x z = l ↔ Dk.En n x l ≤ z ∧ z < Dk.En n x (l+1) := by
  induction n generalizing x z with
  | zero => simp only [up,Dk.En]; omega
  | succ n ih =>
    have hN := noTri_of_mem_Xs hx
    have r := ka_run hN z
    have m := Sg_mono hN
    rw [inRun_iff] at r
    change up n (DD x) (ka x z) = l ↔ Sg x (Dk.En n (DD x) l) ≤ z ∧ z < Sg x (Dk.En n (DD x) (l+1))
    rw [ih (DD_mem_Xs hx)]
    constructor
    · rintro ⟨a,b⟩
      exact ⟨(m.monotone a).trans r.1,r.2.trans_le (m.monotone (by omega))⟩
    · rintro ⟨a,b⟩
      have p := m.lt_iff_lt.1 (a.trans_lt r.2)
      have q := m.lt_iff_lt.1 (r.1.trans_lt b)
      omega

/-- The site z carries a copy of the m-cell of site 0, at the same place. -/
def Cpy (m : ℕ) (x : ℤ → Bool) (z : ℤ) : Prop :=
  tl m (zsh z x) = tl m x ∧ kz m (zsh z x) = kz m x

lemma kz_ps (m : ℕ) (x : ℤ → Bool) : kz m x = DD^[m] x 0 :: ps m x := rfl

lemma up_zero_iff (m : ℕ) (hx : x ∈ Xs) {z : ℤ} : up m x z = 0 ↔ tl m x ≤ z ∧ z < th m x := by
  rw [up_En m hx,Dk.En_zero,zero_add,Dk.En_one]

lemma up_inj {m : ℕ} (hx : x ∈ Xs) {z w : ℤ} (hz : Cpy m x z) (hw : Cpy m x w)
    (e : up m x z = up m x w) : z = w := by
  have a := (up_En (x := x) (z := z) m hx).1 rfl
  have b := (up_En m hx).1 e.symm
  have t (z : ℤ) (h : Dk.En m x (up m x z) ≤ z ∧ z < Dk.En m x (up m x z+1)) :
      tl m (zsh z x) = Dk.En m x (up m x z)-z := by
    rw [← Dk.En_zero,Dk.En_zsh m hx h,add_zero]
  have p := t z a
  have q := t w (e ▸ b)
  rw [hz.1] at p; rw [hw.1,← e] at q
  omega

lemma copy_pos {m l : ℕ} (hx : x ∈ Xs) {z : ℤ} (hz : Cpy m x z) (e : up m x z = l) :
    Od.g val (wd (DD^[m] x) 0 l) (ps m x) = ps m x ∧ DD^[m] x l = DD^[m] x 0 := by
  have c := Sr.cross m hx ((up_En m hx).1 e)
  have k := hz.2
  rw [kz_ps,kz_ps,List.cons.injEq] at k
  exact ⟨c.2.symm.trans k.2,by have := k.1; rw [c.1] at this; simpa using this⟩

lemma copy_neg {m l : ℕ} (hx : x ∈ Xs) {z : ℤ} (hz : Cpy m x z) (e : up m x z = -(l:ℤ)) :
    Od.g val (wd (DD^[m] x) (-(l:ℤ)) l) (ps m x) = ps m x ∧
      DD^[m] x (-(l:ℤ)) = DD^[m] x 0 := by
  have hy := zsh_mem_Xs hx z
  have a := (up_En m hx).1 e
  have t := tl_nonpos_th_pos m hx
  have b : up m (zsh z x) (-z) = l := by
    rw [up_En m hy,Dk.En_zsh m hx a,Dk.En_zsh m hx a,neg_add_cancel,
      show -(l:ℤ)+(l+1) = 1 by ring,Dk.En_zero,Dk.En_one]
    omega
  have r : zsh (-z) (zsh z x) = x := by rw [zsh_zsh]; simp [zsh_zero]
  have c := copy_pos hy (z := -z) (m := m) (l := l) ⟨by rw [r,hz.1],by rw [r,hz.2]⟩ b
  have d := up_zsh m hx z
  have k := hz.2
  rw [kz_ps,kz_ps,List.cons.injEq] at k
  rw [e] at d
  rw [k.2,d,wd_zsh,zero_add] at c
  refine ⟨c.1,?_⟩
  have := k.1
  rw [d] at this; simpa using this

/-! ### The words that are counted -/

/-- V fixes the string s. -/
def Fx (V s : List Bool) : Prop := Od.g val V s = s

/-- The set 𝒱_d for the type v of the m-cell; lo and hi are the bounds for the length and b is the
greatest number of forced letters. -/
def Vd (d : ℕ) (lo hi b : ℝ) (v : List Bool) : Set (List Bool) :=
  {V | V.head? = v.head? ∧ Born d (V++v.take 1) ∧ Fx V v.tail ∧
    lo ≤ V.length ∧ V.length ≤ hi ∧ fc (Fx V) v.tail ≤ b}

/-- The word between two letters of the tile of type u, the first one included. -/
def VV (u : List Bool) (j i : ℕ) : List Bool := ((Wty u).drop (min j i)).take (max j i-min j i)

open Classical in
/-- Partners i of the letter j that have more than b forced letters. -/
noncomputable def G1 (b : ℝ) (s u : List Bool) (j : ℕ) : Finset ℕ :=
  (Finset.range (Lty u)).filter fun i => Fx (VV u j i) s ∧ b < fc (Fx (VV u j i)) s

open Classical in
/-- Partners i of the letter j with a word in the set 𝒱. -/
noncomputable def G2 (Vs : Set (List Bool)) (c u : List Bool) (j : ℕ) : Finset ℕ :=
  (Finset.range (Lty u)).filter fun i => ∃ V ∈ Vs, V++c <+: (Wty u).drop (min j i) ∧
    max j i = min j i+V.length

lemma wd_split (y : ℤ → Bool) (a : ℤ) (n : ℕ) : wd y a n++[y (a+n)] = wd y a (n+1) := (wd_succ ..).symm

lemma MM_pos (y : ℤ → Bool) : 1 ≤ MM (kz 12 y) := by
  have := Lty_pos (kz 12 y) (by rw [kz_ps]; simp)
  unfold MM; omega

/-- One far partner. -/
lemma far_one {e : ℕ} {lo hi b : ℝ} {s : List Bool} (hy : y ∈ Xs)
    (t1 : ln (12+e) y ≤ hi) (t2 : lo ≤ th (11+e) y)
    (t3 : lo ≤ 1-tl (11+e) y) {l : ℤ}
    (hl : tl (12+e) y ≤ l ∧ l < th (12+e) y)
    (hf : (MM (kz 12 (DD^[e] y)):ℤ) < |up e y l|+1)
    (fx : Fx (wd y (min 0 l) (max 0 l-min 0 l).toNat) s)
    (el : y l = y 0) (nb : ¬b < fc (Fx (wd y (min 0 l) (max 0 l-min 0 l).toNat)) s) :
    wd y (min 0 l) (max 0 l-min 0 l).toNat ∈ Vd (12+e) lo hi b (y 0::s) := by
  have t := tl_nonpos_th_pos (12+e) hy
  have t' := tl_nonpos_th_pos (11+e) hy
  have n0 : l ≠ 0 := by
    rintro rfl
    rw [up_zero e hy] at hf
    have := MM_pos (DD^[e] y)
    rw [abs_zero] at hf; omega
  set a := min 0 l with ha
  set c := max 0 l with hc
  have ac : a < c := by omega
  set n := (c-a).toNat with hn
  have yc : y (a+n) = y 0 := by
    rw [show a+(n:ℤ) = c by omega]
    rcases le_total 0 l with h | h
    · rw [show c = l by omega,el]
    · rw [show c = 0 by omega]
  have ya : y a = y 0 := by
    rcases le_total 0 l with h | h
    · rw [show a = 0 by omega]
    · rw [show a = l by omega,el]
  have w : wd y a n++[y 0] = wd y a (c-a+1).toNat := by
    rw [← yc,wd_split,show (c-a+1).toNat = n+1 by omega]
  have oc (N : ℕ) (h1 : tl N y ≤ a) (h2 : c < th N y) : Oc N (wd y a (c-a+1).toNat) :=
    ⟨kz N y,kz_mem_KS N y,((wd_drop hy h1 (by omega)).isInfix).trans (drop_suffix _ _).isInfix⟩
  have bad : ¬Oc (11+e) (wd y a (c-a+1).toNat) := by
    intro o
    have := three_b hy ac.le (by omega) (by omega) (kk_cm _) o
    have u0 := up_zero e hy
    have mm : ((MM (kz 12 (DD^[e] y)) : ℕ):ℤ) =
        min ((Lty (kz 12 (DD^[e] y)) : ℕ) : ℤ) (kk (kz 12 (DD^[e] y))+8) := by
      unfold MM; push_cast; rfl
    rw [← mm] at this
    have g : |up e y l| ≤ up e y c-up e y a := by
      rcases le_total 0 l with h | h
      · have := (up_mono e hy h).1
        rw [show c = l by omega,show a = 0 by omega,u0]
        rw [u0] at this
        rw [abs_of_nonneg this]; omega
      · have := (up_mono e hy h).1
        rw [show c = 0 by omega,show a = l by omega,u0]
        rw [u0] at this
        rw [abs_of_nonpos this]; omega
    omega
  have far : th (11+e) y ≤ c ∨ a < tl (11+e) y := by
    by_contra h
    push Not at h
    exact bad (oc _ h.2 h.1)
  have ln' : ((n:ℕ):ℝ) = ((c-a:ℤ):ℝ) := by
    rw [← Int.cast_natCast,hn,Int.toNat_of_nonneg (by omega)]
  refine ⟨?_,⟨?_,fun N hN o => ?_⟩,fx,?_,?_,not_lt.1 nb⟩
  · obtain ⟨n',e'⟩ : ∃ n', n = n'+1 := ⟨n-1,by omega⟩
    rw [e',add_comm,wd_add,wd_one,ya]; rfl
  · change Oc _ (wd y a n++[y 0])
    rw [w]; exact oc _ (by omega) (by omega)
  · change Oc _ (wd y a n++[y 0]) at o
    rw [w] at o
    exact bad (Oc_mono (by omega) o)
  · rw [length_wd,ln']
    rcases far with h | h
    · refine t2.trans ?_
      have : th (11+e) y ≤ c-a := by omega
      exact_mod_cast this
    · refine t3.trans ?_
      have : 1-tl (11+e) y ≤ c-a := by omega
      exact_mod_cast this
  · rw [length_wd,ln']
    refine le_trans ?_ t1
    unfold ln
    have : c-a ≤ th (12+e) y-tl (12+e) y := by omega
    exact_mod_cast this

open Classical in
/-- **The far copies** are counted by the two sets of partners. -/
theorem far_count {m e : ℕ} {lo hi b : ℝ} (hx : x ∈ Xs)
    (t1 : ln (12+e) (DD^[m] x) ≤ hi) (t2 : lo ≤ th (11+e) (DD^[m] x))
    (t3 : lo ≤ 1-tl (11+e) (DD^[m] x)) :
    ((Finset.Ico (tl (m+(12+e)) x) (th (m+(12+e)) x)).filter fun z => Cpy m x z ∧
      (MM (kz 12 (DD^[e] (DD^[m] x))):ℤ) < |up e (DD^[m] x) (up m x z)|+1).card ≤
    (G1 b (ps m x) (kz (12+e) (DD^[m] x)) (-tl (12+e) (DD^[m] x)).toNat).card+
      (G2 (Vd (12+e) lo hi b (kz m x)) ((kz m x).take 1) (kz (12+e) (DD^[m] x))
        (-tl (12+e) (DD^[m] x)).toNat).card := by
  have hy : DD^[m] x ∈ Xs := Es.it_Xs' m hx
  set y := DD^[m] x with hy'
  have t := tl_nonpos_th_pos (12+e) hy
  have li := ln_int (12+e) hy
  refine le_trans ?_ (Finset.card_union_le _ _)
  have q : ∀ z ∈ (Finset.Ico (tl (m+(12+e)) x) (th (m+(12+e)) x)).filter (fun z => Cpy m x z ∧
      (MM (kz 12 (DD^[e] y)):ℤ) < |up e y (up m x z)|+1),
      tl (12+e) y ≤ up m x z ∧ up m x z < th (12+e) y := by
    intro z hz
    rw [Finset.mem_filter,Finset.mem_Ico,add_comm m] at hz
    exact up_mem m (12+e) hx hz.1
  refine Finset.card_le_card_of_injOn (fun z => (up m x z-tl (12+e) y).toNat) (fun z hz => ?_)
    (fun z hz w hw h => ?_)
  · have hl := q z hz
    obtain ⟨cp,hf⟩ := (Finset.mem_filter.1 (Finset.mem_coe.1 hz)).2
    set l := up m x z with el
    have fx : Fx (wd y (min 0 l) (max 0 l-min 0 l).toNat) (ps m x) ∧ y l = y 0 := by
      rcases le_total 0 l with h | h
      · obtain ⟨n,hn⟩ := Int.eq_ofNat_of_zero_le h
        have := copy_pos hx cp (l := n) (el.symm.trans hn)
        rw [show min 0 l = 0 by omega,show (max 0 l-0).toNat = n by omega,hn]
        exact this
      · obtain ⟨n,hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 h)
        have hn : l = -(n:ℤ) := by omega
        have := copy_neg hx cp (l := n) (el.symm.trans hn)
        rw [show min 0 l = -(n:ℤ) by omega,show (max 0 l- -(n:ℤ)).toNat = n by omega,hn]
        exact this
    set j := (-tl (12+e) y).toNat with hj
    have mn : min j (l-tl (12+e) y).toNat = (min 0 l-tl (12+e) y).toNat := by omega
    have mx : max j (l-tl (12+e) y).toNat = (max 0 l-tl (12+e) y).toNat := by omega
    have pr := wd_drop hy (a := min 0 l) (l := (max 0 l-min 0 l).toNat) (n := 12+e)
      (by omega) (by omega)
    have vv : VV (kz (12+e) y) j (l-tl (12+e) y).toNat =
        wd y (min 0 l) (max 0 l-min 0 l).toNat := by
      rw [VV,mn,mx,prefix_iff_eq_take.1 pr,length_wd]
      congr 1; omega
    have rg : (l-tl (12+e) y).toNat ∈ Finset.range (Lty (kz (12+e) y)) := by
      rw [Finset.mem_range]; omega
    rw [Finset.mem_coe,Finset.mem_union]
    by_cases nb : b < fc (Fx (wd y (min 0 l) (max 0 l-min 0 l).toNat)) (ps m x)
    · left
      refine Finset.mem_filter.2 ⟨rg,?_⟩
      change Fx (VV _ j (l-tl (12+e) y).toNat) _ ∧ _ < (fc (Fx (VV _ j (l-tl (12+e) y).toNat)) _ : ℝ)
      rw [vv]
      exact ⟨fx.1,nb⟩
    · right
      refine Finset.mem_filter.2 ⟨rg,_,far_one hy t1 t2 t3 hl hf fx.1 fx.2 nb,?_,?_⟩
      · change _ <+: drop (min j (l-tl (12+e) y).toNat) _
        rw [mn]
        have e0 : y 0 = y (min 0 l+(max 0 l-min 0 l).toNat) := by
          rcases le_total 0 l with h | h
          · rw [show min 0 l+((max 0 l-min 0 l).toNat:ℤ) = l by omega,fx.2]
          · rw [show min 0 l+((max 0 l-min 0 l).toNat:ℤ) = 0 by omega]
        rw [kz_ps,take_succ_cons,take_zero,← hy',e0,wd_split]
        exact wd_drop hy (by omega) (by omega)
      · change max j (l-tl (12+e) y).toNat = min j (l-tl (12+e) y).toNat+_
        rw [mn,mx,length_wd]; omega
  · have a := q z hz
    have b := q w hw
    have h : (up m x z-tl (12+e) y).toNat = (up m x w-tl (12+e) y).toNat := h
    exact up_inj hx (Finset.mem_filter.1 (Finset.mem_coe.1 hz)).2.1
      (Finset.mem_filter.1 (Finset.mem_coe.1 hw)).2.1 (by omega)

end Kol.Xb
#print axioms Kol.Xb.far_count
