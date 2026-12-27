import MaxList
import RowCounts

/-! signed-gaps: finitely many roots, consecutive pairs and their descent. -/
namespace Kol.Pairs
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR Finset
variable {a b c d x y z r q n m N B t i j u v : ℕ} {S : ℕ → ℕ → Prop}

/-- The row bound for an abstract supply. -/
def Rows (S : ℕ → ℕ → Prop) (B : ℕ) := ∀ i F,
  Family (fun a b => ¬ S a b) (Kol.u i) (Kol.u (i+1)) F → F.card ≤ B

lemma left_iter_mono (ha : 3 ≤ a) (ab : a < b) (t : ℕ) : left^[t] a < left^[t] b := by
  have := lam_add ha ab.le t
  omega

lemma left_iter_ge (ha : 3 ≤ a) (t : ℕ) : a+t ≤ left^[t] a := by
  have := grows ha t; omega

lemma left_iter_inj (ha : 3 ≤ a) (hb : 3 ≤ b) (e : left^[t] a = left^[t] b) : a = b := by
  rcases lt_trichotomy a b with l | l | l
  · have := left_iter_mono ha l t; omega
  · exact l
  · have := left_iter_mono hb l t; omega

lemma three_margin {lo : ℕ} (h : lo+3 ≤ x) (t : ℕ) : P^[t] lo+3 ≤ left^[t] x := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    have := SQ.P_add3 (P^[t] lo)
    have := P_mono ih
    show _ ≤ P (left^[t] x)-1
    omega

lemma row_ex (hx : 2 ≤ x) : ∃ i, Kol.u i ≤ x ∧ x < Kol.u (i+1) := by
  classical
  have ex : ∃ i, x < Kol.u (i+1) := ⟨3*x+3,by have := u_ge (3*x+3+1); omega⟩
  refine ⟨Nat.find ex,?_,Nat.find_spec ex⟩
  rcases Nat.eq_zero_or_pos (Nat.find ex) with e | e
  · rw [e]; exact hx
  · have := Nat.find_min ex (show Nat.find ex-1 < Nat.find ex by omega)
    rw [Nat.sub_add_cancel e] at this
    omega

/-- An iterate starting in row i lies in one of the two rows i+t-1 and i+t. -/
lemma land (hx : 10 ≤ x) (lo : Kol.u i ≤ x) (hi : x < Kol.u (i+1)) (t : ℕ) :
    1 ≤ i ∧ Kol.u (i-1+t) ≤ left^[t] x ∧ left^[t] x < Kol.u (i+1+t) := by
  have i4 : 4 ≤ i := by
    by_contra! g
    have := row_mono (show i+1 ≤ 4 by omega)
    rw [show Kol.u 4 = 10 by decide +kernel] at this
    omega
  have e : Kol.u i = P (Kol.u (i-1)) := by
    rw [show i = i-1+1 by omega,Nat.add_sub_cancel]
    exact Function.iterate_succ_apply' _ _ _
  have s : Kol.u (i-1)+3 ≤ Kol.u i := by
    have a := row_mono (show 3 ≤ i-1 by omega)
    rw [show Kol.u 3 = 7 by decide +kernel] at a
    have b := SQ.P_add_ge a
    rw [show P 7 = 10 by decide +kernel] at b
    omega
  refine ⟨by omega,?_,?_⟩
  · have := three_margin (show Kol.u (i-1)+3 ≤ x by omega) t
    rw [row_iter] at this
    omega
  · rw [← row_iter]
    clear lo s e
    induction t with
    | zero => exact hi
    | succ t ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      have := P_strictMono ih
      show P (left^[t] x)-1 < _
      omega

section
variable (A : ¬ Supply 3 3) (H : Sup S)
include A H

lemma Mx.iter (h : Mx S a b) (t : ℕ) : Mx S (left^[t] a) (right^[t] b) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact ih.pad A H

/-- At most 8B+8 maximal intervals start in one row. -/
theorem row_starts (R : Rows S B) (T : Finset ℕ) (h : ∀ a ∈ T, ∃ b, Mx S a b)
    (lo : ∀ a ∈ T, Kol.u i ≤ a) (hi : ∀ a ∈ T, a < Kol.u (i+1)) : T.card ≤ 8*B+8 := by
  classical
  by_contra! big
  choose! g hg using h
  let o := T.orderEmbOfFin rfl
  let f (j : ℕ) : ℕ := if l : j < T.card then o ⟨j,l⟩ else 0
  have fm {j : ℕ} (l : j < T.card) : f j ∈ T := by
    unfold f; rw [dite_eq_left l]; exact T.orderEmbOfFin_mem rfl _
  have fl {j j' : ℕ} (l : j < j') (l' : j' < T.card) : f j < f j' := by
    unfold f; rw [dite_eq_left l',dite_eq_left (l.trans l')]
    exact o.lt_iff_lt.mpr (Fin.lt_def.mpr l)
  have sev {j : ℕ} (l : j+7 < T.card) : g (f j)+6 ≤ f (j+7) :=
    seven A H (fun s => f (j+s)) (fun s => g (f (j+s)))
      (fun s hs => hg _ (fm (by omega))) (fun s hs => fl (by omega) (by omega))
  let I := (range (B+1)).image fun q => (f (8*q),g (f (8*q+1)))
  have mem {p : ℕ × ℕ} (h : p ∈ I) : ∃ q, q < B+1 ∧ p = (f (8*q),g (f (8*q+1))) := by
    obtain ⟨q,hq,e⟩ := mem_image.mp h
    exact ⟨q,mem_range.mp hq,e.symm⟩
  have fam : Family (fun a b => ¬ S a b) (Kol.u i) (Kol.u (i+1)) I := by
    constructor
    · intro p hp
      obtain ⟨q,l,rfl⟩ := mem hp
      have a := fl (show 8*q < 8*q+1 by omega) (by omega)
      have b := (hg _ (fm (show 8*q+1 < T.card by omega))).2.1
      show f (8*q) < g (f (8*q+1))
      omega
    · intro p hp
      obtain ⟨q,l,rfl⟩ := mem hp
      exact lo _ (fm (by omega))
    · intro p hp
      obtain ⟨q,l,rfl⟩ := mem hp
      have a := sev (show 8*q+1+7 < T.card by omega)
      have b := hi _ (fm (show 8*q+1+7 < T.card by omega))
      show g (f (8*q+1)) ≤ _
      omega
    · intro p hp s
      obtain ⟨q,l,rfl⟩ := mem hp
      have a := fl (show 8*q < 8*q+1 by omega) (by omega)
      have b := ((hg _ (fm (show 8*q+1 < T.card by omega))).2.2.2 _ _
        (hg _ (fm (show 8*q < T.card by omega))).1 a.le le_rfl s).1
      omega
    · intro p hp p' hp' ne
      obtain ⟨q,l,rfl⟩ := mem hp
      obtain ⟨q',l',rfl⟩ := mem hp'
      have go {q q' : ℕ} (l' : q' < B+1) (h : q < q') : g (f (8*q+1)) ≤ f (8*q') := by
        have a := sev (show 8*q+1+7 < T.card by omega)
        rcases Nat.eq_or_lt_of_le (show 8*q+1+7 ≤ 8*q' by omega) with e | e
        · rw [← e]; omega
        · have := fl e (by omega); omega
      rcases lt_trichotomy q q' with h | h | h
      · exact Or.inl (go l' h)
      · exact (ne (by rw [h])).elim
      · exact Or.inr (go l h)
  have c := R i I fam
  have inj : Set.InjOn (fun q => (f (8*q),g (f (8*q+1)))) (range (B+1) : Set ℕ) := by
    intro q hq q' hq' e
    have hq := mem_range.mp (mem_coe.mp hq)
    have hq' := mem_range.mp (mem_coe.mp hq')
    have e := (Prod.mk.inj e).1
    rcases lt_trichotomy q q' with h | h | h
    · have := fl (show 8*q < 8*q' by omega) (by omega); omega
    · exact h
    · have := fl (show 8*q' < 8*q by omega) (by omega); omega
  unfold I at c
  rw [card_image_of_injOn inj,card_range] at c
  omega

def Root (S : ℕ → ℕ → Prop) (a : ℕ) := ∃ b, Mx S a b ∧ b ≤ a+1

lemma not_root (h : Mx S a b) (ht : 1 ≤ t) : ¬ Root S (left^[t] a) := by
  rintro ⟨c,g,l⟩
  have p := h.iter A H t
  have e := g.first p
  have w := (h.iter A H (t-1)).2.1
  rw [show t = t-1+1 by omega,Function.iterate_succ_apply'] at e l
  have := P_mono w
  have := le_P (left^[t-1] a)
  have := (h.iter A H (t-1)).1
  unfold left right at *
  omega

/-- There are finitely many roots. -/
theorem roots (R : Rows S B) : ∃ N, ∀ a, Root S a → a ≤ N := by
  classical
  by_contra! inf
  have big : {a | Root S a ∧ 10 ≤ a}.Infinite := by
    rw [Set.infinite_iff_exists_gt]
    intro M
    obtain ⟨a,r,l⟩ := inf (M+10)
    exact ⟨a,⟨r,by omega⟩,by omega⟩
  obtain ⟨T,sub,card⟩ := big.exists_subset_card_eq (2*(8*B+8)+1)
  have rt {a} (h : a ∈ T) := sub (mem_coe.mpr h)
  have ix (a : ℕ) : ∃ i, a ∈ T → Kol.u i ≤ a ∧ a < Kol.u (i+1) := by
    by_cases h : a ∈ T
    · obtain ⟨i,p⟩ := row_ex (show 2 ≤ a by have := (rt h).2; omega)
      exact ⟨i,fun _ => p⟩
    · exact ⟨0,fun g => (h g).elim⟩
  choose I hI using ix
  let J := ∑ a ∈ T, I a
  have IJ {a} (h : a ∈ T) : I a ≤ J := single_le_sum (fun _ _ => Nat.zero_le _) h
  let g (a : ℕ) := left^[J+1-I a] a
  have pos {a} (h : a ∈ T) : Kol.u J ≤ g a ∧ g a < Kol.u (J+1+1) := by
    have l := land (rt h).2 (hI a h).1 (hI a h).2 (J+1-I a)
    have := IJ h
    rw [show I a-1+(J+1-I a) = J by omega,show I a+1+(J+1-I a) = J+1+1 by omega] at l
    exact l.2
  have mx {a} (h : a ∈ T) : ∃ b, Mx S (g a) b := by
    obtain ⟨⟨b,p,_⟩,_⟩ := rt h
    exact ⟨_,p.iter A H _⟩
  have inj : Set.InjOn g (T : Set ℕ) := by
    have go {a a'} (h : a ∈ T) (h' : a' ∈ T) (l : I a' ≤ I a) (e : g a = g a') : a = a' := by
      unfold g at e
      have := IJ h
      rw [show J+1-I a' = (J+1-I a)+(I a-I a') by omega,Function.iterate_add_apply] at e
      obtain ⟨⟨b,p,_⟩,_⟩ := rt h'
      have a3 := (rt h).2
      have b3 := left_iter_ge (show 3 ≤ a' by have := (rt h').2; omega) (I a-I a')
      have e := left_iter_inj (by omega) (by omega) e
      rcases Nat.eq_zero_or_pos (I a-I a') with z | z
      · rwa [z] at e
      · exact (not_root A H p z (e ▸ (rt h).1)).elim
    intro a h a' h' e
    rcases Nat.le_total (I a') (I a) with l | l
    · exact go (mem_coe.mp h) (mem_coe.mp h') l e
    · exact (go (mem_coe.mp h') (mem_coe.mp h) l e.symm).symm
  let G := T.image g
  have cG : G.card = 2*(8*B+8)+1 := by
    unfold G; rw [card_image_of_injOn inj,card]
  have split := card_filter_add_card_filter_not (s := G) (fun a => a < Kol.u (J+1))
  have e1 := row_starts A H R (i := J) (G.filter fun a => a < Kol.u (J+1))
    (fun a h => by obtain ⟨c,hc,rfl⟩ := mem_image.mp (mem_filter.mp h).1; exact mx hc)
    (fun a h => by obtain ⟨c,hc,rfl⟩ := mem_image.mp (mem_filter.mp h).1; exact (pos hc).1)
    (fun a h => (mem_filter.mp h).2)
  have e2 := row_starts A H R (i := J+1) (G.filter fun a => ¬ a < Kol.u (J+1))
    (fun a h => by obtain ⟨c,hc,rfl⟩ := mem_image.mp (mem_filter.mp h).1; exact mx hc)
    (fun a h => not_lt.mp (mem_filter.mp h).2)
    (fun a h => by obtain ⟨c,hc,rfl⟩ := mem_image.mp (mem_filter.mp h).1; exact (pos hc).2)
  omega

/-- Some maximal interval exists. -/
theorem some_max (R : Rows S B) : ∃ a b, Mx S a b := by
  by_contra! none
  obtain ⟨i,_,F,s,c⟩ := singles (G := fun a b => ¬ S a b) (fun a ha s => by
    obtain ⟨c,d,_,_,m⟩ := cover A H ha (Nat.le_succ a) s
    exact none c d m) (B+1)
  have := R i F s
  omega

/-! Consecutive pairs. -/

def Nx (S : ℕ → ℕ → Prop) (a b a' b' : ℕ) :=
  Mx S a b ∧ Mx S a' b' ∧ a < a' ∧ ∀ c d, Mx S c d → c ≤ a ∨ a' ≤ c

omit A H in
lemma Nx.first {a b a' b' : ℕ} (h : Nx S a b a' b') {c c' d' : ℕ} (g : Nx S a c c' d') :
    b = c ∧ a' = c' ∧ b' = d' := by
  have e := h.1.first g.1
  have l := (h.2.2.2 c' d' g.2.1).resolve_left (by have := g.2.2.1; omega)
  have l' := (g.2.2.2 a' b' h.2.1).resolve_left (by have := h.2.2.1; omega)
  have e' : a' = c' := by omega
  subst e'
  exact ⟨e,rfl,h.2.1.first g.2.1⟩

/-- Every late cut lies between two consecutive starts. -/
theorem between (R : Rows S B) : ∃ N, ∀ x ≥ N, ∃ a b a' b', Nx S a b a' b' ∧ a ≤ x ∧ x < a' := by
  classical
  obtain ⟨p,q,h⟩ := some_max A H R
  refine ⟨p,fun x hx => ?_⟩
  have p3 := h.1
  have ex : ∃ c, x < c ∧ ∃ d, Mx S c d :=
    ⟨left^[x] p,by have := left_iter_ge (show 3 ≤ p by omega) x; omega,_,h.iter A H x⟩
  have ex' : ∃ j, j ≤ x ∧ ∃ d, Mx S (x-j) d :=
    ⟨x-p,by omega,q,by rwa [show x-(x-p) = p by omega]⟩
  obtain ⟨l,d,m⟩ := Nat.find_spec ex
  obtain ⟨l',d',m'⟩ := Nat.find_spec ex'
  refine ⟨_,d',_,d,⟨m',m,by omega,fun c e g => ?_⟩,Nat.sub_le _ _,l⟩
  by_contra! w
  by_cases cx : c ≤ x
  · exact Nat.find_min ex' (show x-c < Nat.find ex' by omega)
      ⟨Nat.sub_le _ _,e,by rwa [show x-(x-c) = c by omega]⟩
  · exact Nat.find_min ex w.2 ⟨by omega,e,g⟩

omit A in
/-- Cuts strictly inside a gap and sites meeting a gap have no supply. -/
lemma Nx.cut (A : ¬ Supply 3 3) {a b a' b' : ℕ} (h : Nx S a b a' b') (xy : x ≤ y) (lo : b < y)
    (hi : x < a') (hx : 4 ≤ x) : ¬ S x y := by
  intro s
  obtain ⟨c,d,cx,yd,m⟩ := cover A H hx xy s
  rcases h.2.2.2 c d m with l | l
  · rcases l.eq_or_lt with rfl | l
    · have := m.first h.1; omega
    · have := m.lt h.1 l; omega
  · omega

theorem Nx.pad (hN : ∀ a, Root S a → a ≤ N) {a b a' b' : ℕ} (h : Nx S a b a' b') (l : N ≤ a) :
    Nx S (left a) (right b) (left a') (right b') := by
  have a4 := h.1.1
  refine ⟨h.1.pad A H,h.2.1.pad A H,left_iter_mono (by omega) h.2.2.1 1,fun c d m => ?_⟩
  by_contra! w
  have ga := left_grows (show 3 ≤ a by omega)
  have len : c+2 ≤ d := by
    by_contra! g
    have := hN c ⟨d,m,by omega⟩
    omega
  obtain ⟨u,v,mu,e,_⟩ := m.parent A H len
  have u4 := mu.1
  rcases h.2.2.2 u v mu with g | g
  · have := P_mono g; have := le_P u; unfold left at *; omega
  · have := P_mono g; have := le_P u; unfold left at *; omega

theorem Nx.parent (hN : ∀ a, Root S a → a ≤ N) {a b a' b' : ℕ} (h : Nx S a b a' b')
    (l : N < a) : ∃ c d c' d', Nx S c d c' d' ∧ left c = a ∧ right d = b ∧ left c' = a' ∧
      right d' = b' := by
  have big {x z : ℕ} (m : Mx S x z) (l : N < x) : x+2 ≤ z := by
    by_contra! g
    have := hN x ⟨z,m,by omega⟩
    omega
  have aa := h.2.2.1
  obtain ⟨c,d,m,e,f⟩ := h.1.parent A H (big h.1 l)
  obtain ⟨c',d',m',e',f'⟩ := h.2.1.parent A H (big h.2.1 (by omega))
  have c4 := m.1
  have c4' := m'.1
  have back {x y : ℕ} (hx : 4 ≤ x) (g : left x < left y) : x < y := by
    by_contra! w
    have := P_mono w; unfold left at g; omega
  refine ⟨c,d,c',d',⟨m,m',back c4 (by omega),fun p q w => ?_⟩,e,f,e',f'⟩
  by_contra! g
  have s := left_iter_mono (show 3 ≤ c by omega) g.1 1
  have t := left_iter_mono (show 3 ≤ p by have := w.1; omega) g.2 1
  rw [Function.iterate_one] at s t
  rcases h.2.2.2 _ _ (w.pad A H) with z | z <;> omega

/-- Iterates of a pair. -/
def It (S : ℕ → ℕ → Prop) (c d c' d' t : ℕ) :=
  Nx S (left^[t] c) (right^[t] d) (left^[t] c') (right^[t] d')

theorem ancestor (hN : ∀ a, Root S a → a ≤ N) {a b a' b' : ℕ} (h : Nx S a b a' b') :
    ∃ t c d c' d', c ≤ N ∧ (∀ s ≤ t, It S c d c' d' s) ∧ left^[t] c = a ∧ right^[t] d = b ∧
      left^[t] c' = a' ∧ right^[t] d' = b' := by
  induction a using Nat.strong_induction_on generalizing b a' b' with
  | _ a ih =>
  by_cases l : a ≤ N
  · exact ⟨0,a,b,a',b',l,fun s hs => by rw [Nat.le_zero.mp hs]; exact h,rfl,rfl,rfl,rfl⟩
  obtain ⟨p,q,p',q',g,e,f,e',f'⟩ := h.parent A H hN (by omega)
  have lt := left_grows (show 3 ≤ p by have := g.1.1; omega)
  obtain ⟨t,c,d,c',d',hc,al,w,x,y,z⟩ := ih p (by omega) g
  have w' : left^[t+1] c = a := by rw [Function.iterate_succ_apply',w,e]
  have x' : right^[t+1] d = b := by rw [Function.iterate_succ_apply',x,f]
  have y' : left^[t+1] c' = a' := by rw [Function.iterate_succ_apply',y,e']
  have z' : right^[t+1] d' = b' := by rw [Function.iterate_succ_apply',z,f']
  refine ⟨t+1,c,d,c',d',hc,fun s hs => ?_,w',x',y',z'⟩
  rcases Nat.eq_or_lt_of_le hs with rfl | l
  · unfold It; rw [w',x',y',z']; exact h
  · exact al s (by omega)

/-- A property that holds eventually on every infinite chain of consecutive pairs holds for all
late consecutive pairs. -/
theorem uniform (hN : ∀ a, Root S a → a ≤ N) (Q : ℕ → ℕ → ℕ → ℕ → Prop)
    (h : ∀ c d c' d', (∀ t, It S c d c' d' t) → ∃ T, ∀ t ≥ T,
      Q (left^[t] c) (right^[t] d) (left^[t] c') (right^[t] d')) :
    ∃ M, ∀ a b a' b', Nx S a b a' b' → M ≤ a → Q a b a' b' := by
  classical
  have ex (c : ℕ) : ∃ T, ∀ d c' d', Nx S c d c' d' → ∀ t ≥ T, (∀ s ≤ t, It S c d c' d' s) →
      Q (left^[t] c) (right^[t] d) (left^[t] c') (right^[t] d') := by
    by_cases e : ∃ d c' d', Nx S c d c' d'
    · obtain ⟨d,c',d',g⟩ := e
      have same {d₁ c₁ d₂} (g₁ : Nx S c d₁ c₁ d₂) : d = d₁ ∧ c' = c₁ ∧ d' = d₂ := g.first g₁
      by_cases all : ∀ t, It S c d c' d' t
      · obtain ⟨T,p⟩ := h c d c' d' all
        refine ⟨T,fun d₁ c₁ d₂ g₁ t ht _ => ?_⟩
        obtain ⟨rfl,rfl,rfl⟩ := same g₁
        exact p t ht
      · push Not at all
        obtain ⟨T,p⟩ := all
        refine ⟨T,fun d₁ c₁ d₂ g₁ t ht w => ?_⟩
        obtain ⟨rfl,rfl,rfl⟩ := same g₁
        exact (p (w T ht)).elim
    · exact ⟨0,fun d c' d' g => (e ⟨d,c',d',g⟩).elim⟩
  choose T hT using ex
  let R := ∑ c ∈ range (N+1), T c
  have TR {c} (l : c ≤ N) : T c ≤ R :=
    single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
  refine ⟨left^[R] (N+4)+1,fun a b a' b' g l => ?_⟩
  obtain ⟨t,c,d,c',d',hc,al,w,x,y,z⟩ := ancestor A H hN g
  have c4 : 4 ≤ c := (al 0 (Nat.zero_le _)).1.1
  have tR : R ≤ t := by
    by_contra! lt
    have p := lam_add (show 3 ≤ c by omega) (show c ≤ N+4 by omega) t
    have q := left_iter_ge (show 3 ≤ left^[t] (N+4) by
      have := left_iter_ge (show 3 ≤ N+4 by omega) t; omega) (R-t)
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel lt.le] at q
    omega
  rw [← w,← x,← y,← z]
  exact hT c d c' d' (al 0 (Nat.zero_le _)) t ((TR hc).trans tR) al
end

#print axioms row_starts
#print axioms roots
#print axioms between
#print axioms Nx.pad
#print axioms Nx.parent
#print axioms uniform
end Kol.Pairs
