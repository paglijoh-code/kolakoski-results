import LossGap

/-! # Consecutive maximal recurrent intervals (results/returns/joined-intervals): the count -/
namespace Kol.Joined
open List Function Kol.Pairs Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages
open Kol.EndsTest Kol.RO Kol.FC Kol.MR

variable {q r a b c d x y z s t i n m u v L R : ℕ}

/-- Condition 1: no fixed cut from 3 on has strong supply. -/
def NoCut : Prop := ∀ x ≥ 3, ¬ Strong x x

/-- The intervals M_q: inclusion-maximal among the intervals from cut 4 on whose words recur with
the first q history bits at the starting cut. -/
structure Mq (q a b : ℕ) : Prop where
  four : 4 ≤ a
  le : a ≤ b
  far : Far q a b
  max : ∀ x y, 4 ≤ x → x ≤ a → b ≤ y → Far q x y → x = a ∧ y = b

lemma Mq.lt (h : Mq q a b) (g : Mq q c d) (l : a < c) : b < d := by
  by_contra! w
  have := (g.max a b h.four l.le w h.far).1
  omega

lemma Mq.mono (h : Mq q a b) (g : Mq q c d) (l : a ≤ c) : b ≤ d := by
  rcases l.eq_or_lt with e | e
  · subst e
    by_contra! w
    have := (g.max a b h.four le_rfl w.le h.far).2
    omega
  · exact (h.lt g e).le

/-- Two consecutive members of M_q that overlap or touch. -/
structure Nb (q a b c d : ℕ) : Prop where
  first : Mq q a b
  last : Mq q c d
  lt : a < c
  meet : c ≤ b
  right : b < d
  next : ∀ x y, Mq q x y → ¬ (a < x ∧ x < c)

lemma ext (A : NoCut) (ha : 3 ≤ a) : ∃ B, ∀ b, Far 0 a b → b ≤ B := by
  by_contra! w
  refine A a ha ((far_strong le_rfl).mp fun r => ?_)
  obtain ⟨b,f,l⟩ := w (right^[r] a)
  have g := (full_far ha le_rfl r 0).mp
    (f.sub (by have := grows ha r; omega) (pads_le le_rfl r) l.le)
  rwa [Nat.zero_add] at g

lemma ext_upto (A : NoCut) (M : ℕ) : ∃ B, ∀ a, 3 ≤ a → a ≤ M → ∀ b, Far 0 a b → b ≤ B := by
  induction M with
  | zero => exact ⟨0,fun a h g => by omega⟩
  | succ M ih =>
    obtain ⟨B,hB⟩ := ih
    by_cases h : 3 ≤ M+1
    · obtain ⟨C,hC⟩ := ext A h
      refine ⟨B+C,fun a h3 l b f => ?_⟩
      rcases l.eq_or_lt with rfl | l
      · have := hC b f; omega
      · have := hB a h3 (by omega) b f; omega
    · exact ⟨B,fun a h3 l => by omega⟩

/-- Every interval of the family has a maximal cover. -/
theorem cover (A : NoCut) (ha : 4 ≤ a) (ab : a ≤ b) (h : Far q a b) :
    ∃ c d, c ≤ a ∧ b ≤ d ∧ Mq q c d := by
  classical
  have ex : ∃ x, 4 ≤ x ∧ Far q x b := ⟨a,ha,h⟩
  let x := Nat.find ex
  have x4 : 4 ≤ x := (Nat.find_spec ex).1
  have xf : Far q x b := (Nat.find_spec ex).2
  have xa : x ≤ a := Nat.find_min' ex ⟨ha,h⟩
  obtain ⟨B,hB⟩ := ext A (show 3 ≤ x by omega)
  let y := Nat.findGreatest (Far q x) B
  have bB := hB b (xf.weaken (Nat.zero_le q))
  have yf : Far q x y := Nat.findGreatest_spec bB xf
  have byy : b ≤ y := Nat.le_findGreatest bB xf
  refine ⟨x,y,xa,byy,x4,by omega,yf,fun x' y' h4 l r f => ?_⟩
  have e : x' = x := le_antisymm l
    (Nat.find_min' ex ⟨h4,f.sub le_rfl (by omega) (by omega)⟩)
  rw [e] at f
  exact ⟨e,le_antisymm (Nat.le_findGreatest (hB y' (f.weaken (Nat.zero_le q))) f) r⟩

lemma left_eq (x : ℕ) : left x = P x-1 := rfl
lemma right_eq (x : ℕ) : right x = P x+1 := rfl

lemma width (x n q : ℕ) : right^[q] (x+n)+2 ≤ left^[q] x+(n+2)*2^q := by
  induction q with
  | zero => simp only [iterate_zero_apply,pow_zero]; omega
  | succ q ih =>
    rw [iterate_succ_apply',iterate_succ_apply',pow_succ,← mul_assoc]
    have o := pads_le (show x ≤ x+n by omega) q
    have := P_sub_le o
    have := P_mono o
    rw [left_eq,right_eq]
    omega

/-- Every sufficiently late start admits a given width. -/
lemma wide (q n : ℕ) : ∃ S, ∀ x ≥ S, Far q x (x+n) := by
  obtain ⟨B,hB⟩ := starts ((n+2)*2^q)
  refine ⟨B+3,fun x hx => ?_⟩
  have := (full_far (show 3 ≤ x by omega) (Nat.le_add_right x n) q 0).mp (by
    by_contra w
    have := width x n q
    have := hB _ _ (by omega) (pads_le (Nat.le_add_right x n) q) w
    have := grows (show 3 ≤ x by omega) q
    omega)
  rwa [Nat.zero_add] at this

lemma left_lt (ha : 1 ≤ a) (h : a < c) : left a < left c := by
  have := P_lt_iff.mpr h
  have := le_P a
  unfold left; omega

lemma right_lt (h : a < c) : right a < right c := by
  have := P_lt_iff.mpr h
  unfold right; omega

/-- A late member of M_q is the pad of a unique member of M_{q+1}. -/
theorem Mq.parent (h : Mq q x y) (hx : 5 ≤ x) (xy : x+2 ≤ y) :
    ∃ u v, Mq (q+1) u v ∧ left u = x ∧ right v = y := by
  classical
  have ex : ∃ u, x+1 < P (u+1) := ⟨x+1,by have := PR.P_gt (show 2 ≤ x+1+1 by omega); omega⟩
  have ez : ∃ v, y-1 ≤ P v := ⟨y,by have := le_P y; omega⟩
  let u := Nat.find ex
  let v := Nat.find ez
  have u2 : x+1 < P (u+1) := Nat.find_spec ex
  have u1 : P u ≤ x+1 := by
    rcases Nat.eq_zero_or_pos u with h | h
    · rw [h]; exact Nat.zero_le _
    · have := Nat.find_min ex (show u-1 < u by omega)
      rwa [Nat.sub_add_cancel h,not_lt] at this
  have v1 : y-1 ≤ P v := Nat.find_spec ez
  have v2 : ∀ i < v, P i < y-1 := fun i hi => not_le.mp (Nat.find_min ez hi)
  obtain ⟨uv,f⟩ := far_reduce (r := q) (by omega) xy ⟨u1,u2,v1,v2⟩
  have g := f.mp h.far
  have u4 : 4 ≤ u := by
    by_contra! w
    have := P_mono (show u+1 ≤ 4 by omega)
    rw [show P 4 = 6 by decide] at this
    omega
  have pu := left_grows (show 3 ≤ u by omega)
  obtain ⟨e₁,e₂⟩ := h.max (left u) (right v) (by omega) (by unfold left; omega)
    (by unfold right; omega) ((far_pad (by omega) uv).mpr g)
  refine ⟨u,v,⟨u4,uv,g,fun u' v' h4 l r f' => ?_⟩,e₁,e₂⟩
  have := left_grows (show 3 ≤ u' by omega)
  obtain ⟨g₁,g₂⟩ := h.max (left u') (right v') (by omega)
    (by rw [← e₁]; exact lm l) (by rw [← e₂]; exact rm r)
    ((far_pad (by omega) (by omega)).mpr f')
  constructor
  · by_contra ne
    have := left_lt (by omega) (show u' < u by omega)
    omega
  · by_contra ne
    have := right_lt (show v < v' by omega)
    omega

/-- The interval meets the window two sites wider than the images of s and t. -/
def Meet (s t i x y : ℕ) : Prop := P^[i] s ≤ y+2 ∧ x ≤ P^[i] t+2

lemma Meet.parent (h : Meet s t (i+1) (left u) (right v)) : Meet s t i u v := by
  obtain ⟨h₁,h₂⟩ := h
  rw [iterate_succ_apply'] at h₁ h₂
  unfold left at h₂
  unfold right at h₁
  constructor
  · by_contra! w
    have := P_mono (show v+3 ≤ P^[i] s by omega)
    have := SQ.P_add3 v
    omega
  · by_contra! w
    have := P_mono (show P^[i] t+3 ≤ u by omega)
    have := SQ.P_add3 (P^[i] t)
    omega

/-- A recurrent interval contains no high pad of a cut without supply. -/
lemma no_pad (hc : 3 ≤ c) (no : ¬ Far r c c) (ri : r ≤ i) (lo : x ≤ left^[i] c)
    (hi : right^[i] c ≤ y) : ¬ Far q x y := fun f =>
  no (((full_far hc le_rfl i q).mp (f.sub lo (pads_le le_rfl i) hi)).weaken (by omega))

lemma unsupplied (A : NoCut) (hc : 3 ≤ c) : ∃ r, ¬ Far r c c := by
  have := A c hc
  rw [← far_strong le_rfl] at this
  push Not at this
  exact this

/-- Late members meeting the window lie inside the pad. -/
lemma inside (A : NoCut) (hL : 3 ≤ L) (hs : L+10 ≤ s) (st : s ≤ t) (hR : t+10 ≤ R) :
    ∃ I, ∀ i ≥ I, ∀ q x y, Mq q x y → Meet s t i x y → left^[i] L ≤ x ∧ y ≤ right^[i] R := by
  obtain ⟨r,hr⟩ := unsupplied A (show 3 ≤ L+3 by omega)
  obtain ⟨r',hr'⟩ := unsupplied A (show 3 ≤ R-3 by omega)
  refine ⟨r+r',fun i hi q x y h ⟨m₁,m₂⟩ => ⟨?_,?_⟩⟩
  · by_contra! w
    have g := (guards (b := L+3) (u := s) (v := s+6) (by omega) le_rfl i).1
    have := lm.iterate i (show L ≤ L+3 by omega)
    exact no_pad (i := i) (by omega) hr (by omega) (by omega) (by omega) h.far
  · by_contra! w
    have g := (guards (b := t-6) (u := t-3) (v := R-3) (by omega) (by omega) i).2
    rw [Nat.sub_add_cancel (by omega)] at g
    have := rm.iterate i (show R-3 ≤ R by omega)
    exact no_pad (i := i) (by omega) hr' (by omega) (by omega) (by omega) h.far

/-- The members of M_q meeting the window at age i. -/
def Win (q s t i : ℕ) : Set (ℕ × ℕ) := {p | Mq q p.1 p.2 ∧ Meet s t i p.1 p.2}

lemma win_finite (A : NoCut) (q s t i : ℕ) : (Win q s t i).Finite := by
  obtain ⟨B,hB⟩ := ext_upto A (P^[i] t+2)
  refine ((Set.finite_Iic (P^[i] t+2)).prod (Set.finite_Iic B)).subset fun p ⟨h,g⟩ => ?_
  have := h.four
  exact ⟨g.2,hB p.1 (by omega) g.2 p.2 (h.far.weaken (Nat.zero_le q))⟩

lemma gap_grows (h : s+3 ≤ t) (j : ℕ) : P^[j] s+3+j ≤ P^[j] t := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [iterate_succ_apply',iterate_succ_apply']
    have := SQ.P_add3 (P^[j] s)
    have := SQ.P_add_ge (show P^[j] s+3 ≤ P^[j] t by omega)
    omega

lemma iter_late (hs : 2 ≤ s) (j : ℕ) : s+j ≤ P^[j] s := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iterate_succ_apply']
    have := PR.P_gt (show 2 ≤ P^[j] s by omega)
    omega

/-- The number of members meeting the window is unbounded. -/
theorem count_grows (A : NoCut) (q : ℕ) (hs : 6 ≤ s) (st : s+3 ≤ t) (n I : ℕ) :
    ∃ i ≥ I, n < (Win q s t i).ncard := by
  classical
  let j := 6*n
  have gj := gap_grows st j
  have sj := iter_late (show 2 ≤ s by omega) j
  let c : ℕ → ℕ := fun e => P^[j] s+6*e
  have ex : ∀ e, ∃ r, ¬ Far r (c e+3) (c e+3) := fun e => unsupplied A (by omega)
  choose r hr using ex
  obtain ⟨S,hS⟩ := wide q 0
  let h := I+S+∑ e ∈ Finset.range n, r e
  have rh (e : ℕ) (he : e < n) : r e ≤ h := by
    have := Finset.single_le_sum (f := r) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr he)
    exact this.trans (Nat.le_add_left _ _)
  have c3 (e : ℕ) : 6 ≤ c e := by unfold c; omega
  have cov (e : ℕ) : ∃ p : ℕ × ℕ, p.1 ≤ P^[h] (c e) ∧ P^[h] (c e) ≤ p.2 ∧ Mq q p.1 p.2 := by
    have := iter_late (show 2 ≤ c e by have := c3 e; omega) h
    have := c3 e
    by_cases h0 : h = 0
    · obtain ⟨x,y,l,r,m⟩ := cover A (q := q) (a := P^[h] (c e)) (b := P^[h] (c e))
        (by unfold c at *; omega) le_rfl (hS _ (by unfold h at *; omega))
      exact ⟨(x,y),l,r,m⟩
    · obtain ⟨x,y,l,r,m⟩ := cover A (q := q) (a := P^[h] (c e)) (b := P^[h] (c e))
        (by omega) le_rfl (hS _ (by unfold h at *; omega))
      exact ⟨(x,y),l,r,m⟩
  choose f f₁ f₂ f₃ using cov
  have mono : Monotone (P^[h]) := P_mono.iterate h
  have sep (e e' : ℕ) (he' : e' ≤ n) (l : e < e') : f e ≠ f e' := by
    intro eq
    have g := guards (b := c e+3) (u := c e+6) (v := c e+12) le_rfl le_rfl h
    have g' := guards (b := c e-6) (u := c e-3) (v := c e+3) (by have := c3 e; omega)
      (by have := c3 e; omega) h
    rw [Nat.sub_add_cancel (by have := c3 e; omega)] at g'
    have up := mono (show c e+6 ≤ c e' by unfold c; omega)
    have := f₁ e
    have := f₂ e'
    rw [← eq] at this
    exact no_pad (i := h) (by omega) (hr e) (rh e (by omega)) (by omega) (by omega) (f₃ e).far
  refine ⟨h+j,by unfold h; omega,?_⟩
  have sub : ((Finset.range (n+1)).image f : Set (ℕ × ℕ)) ⊆ Win q s t (h+j) := by
    intro p hp
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
    have := Finset.mem_range.mp he
    refine ⟨f₃ e,?_,?_⟩
    · rw [iterate_add_apply]
      have := mono (show P^[j] s ≤ c e by unfold c; omega)
      have := f₂ e
      omega
    · rw [iterate_add_apply]
      have := mono (show c e ≤ P^[j] t by unfold c j at *; omega)
      have := f₁ e
      omega
  have card := Set.ncard_le_ncard sub (win_finite A q s t (h+j))
  rw [Set.ncard_coe_finset,Finset.card_image_of_injOn,Finset.card_range] at card
  · omega
  · intro e he e' he' eq
    have := Finset.mem_range.mp (Finset.mem_coe.mp he)
    have := Finset.mem_range.mp (Finset.mem_coe.mp he')
    rcases lt_trichotomy e e' with l | l | l
    · exact (sep e e' (by omega) l eq).elim
    · exact l
    · exact (sep e' e (by omega) l eq.symm).elim

/-- Two members of M_{q+1} inside one recurrent interval give a consecutive pair there. -/
lemma pair_of_cover (A : NoCut) : ∃ S, ∀ u v u' v' e f, Mq (q+1) u v → Mq (q+1) u' v' → u < u' →
    S ≤ u → e ≤ u → v' ≤ f → Far q e f → ∃ c d, Nb (q+1) u v c d ∧ d ≤ f ∧ Far q u d := by
  classical
  obtain ⟨S,hS⟩ := wide (q+1) 1
  refine ⟨S,fun u v u' v' e f h h' l su eu vf g => ?_⟩
  have ex : ∃ c, u < c ∧ ∃ d, Mq (q+1) c d := ⟨u',l,v',h'⟩
  let c := Nat.find ex
  obtain ⟨uc,d,hd⟩ : u < c ∧ ∃ d, Mq (q+1) c d := Nat.find_spec ex
  have least : ∀ x y, Mq (q+1) x y → ¬ (u < x ∧ x < c) := fun x y m w =>
    Nat.find_min ex w.2 ⟨w.1,y,m⟩
  have cu : c ≤ u' := Nat.find_min' ex ⟨l,v',h'⟩
  have dv := hd.mono h' cu
  have cv : c ≤ v := by
    have u4 := h.four
    have w := hS (c-1) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at w
    obtain ⟨x,y,hx,hy,m⟩ := cover A (by omega) (by omega) w
    have xu : x ≤ u := by
      by_contra! g
      exact least x y m ⟨g,by omega⟩
    exact hy.trans (m.mono h xu)
  have := hd.le
  exact ⟨c,d,⟨h,hd,uc,cv,h.lt hd uc,least⟩,by omega,g.sub eu (by omega) (by omega)⟩

lemma pad_width (hz : 3 ≤ z) (m : ℕ) : left^[m] z+2*m ≤ right^[m] z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iterate_succ_apply',iterate_succ_apply']
    have := SQ.P_add_ge (show left^[m] z ≤ right^[m] z by omega)
    have := grows hz m
    have := le_P (left^[m] z)
    rw [left_eq,right_eq]
    omega

/-- **Condition 1 implies condition 3.** -/
theorem placed (A : NoCut) (q : ℕ) (hz : 4 ≤ z) (N : ℕ) : ∃ h ≥ N, ∃ a b c d,
    Nb (q+1) a b c d ∧ left^[h] z ≤ a ∧ d ≤ right^[h] z ∧ Far q a d := by
  classical
  by_contra! no
  let L := left^[12] z
  let R := right^[12] z
  have hL : 16 ≤ L := by have := grows (show 3 ≤ z by omega) 12; unfold L; omega
  have hR : L+24 ≤ R := pad_width (by omega) 12
  obtain ⟨I₀,hI⟩ := inside A (s := L+10) (t := L+13) (show 3 ≤ L by omega) le_rfl (by omega)
    (show L+13+10 ≤ R by omega)
  obtain ⟨S₁,hS₁⟩ := wide q 2
  obtain ⟨S₂,hS₂⟩ := pair_of_cover (q := q) A
  let I := I₀+S₁+S₂+N
  have late (i : ℕ) : i+5 ≤ left^[i] L := by have := grows (show 3 ≤ L by omega) i; omega
  have step (i : ℕ) (hi : I ≤ i) :
      (Win q (L+10) (L+13) (i+1)).ncard ≤ (Win q (L+10) (L+13) i).ncard := by
    have ex (p : ℕ × ℕ) : ∃ w : (ℕ × ℕ) × (ℕ × ℕ), p ∈ Win q (L+10) (L+13) (i+1) →
        Mq (q+1) w.1.1 w.1.2 ∧ left w.1.1 = p.1 ∧ right w.1.2 = p.2 ∧
        w.2 ∈ Win q (L+10) (L+13) i ∧ w.2.1 ≤ w.1.1 ∧ w.1.2 ≤ w.2.2 := by
      by_cases hp : p ∈ Win q (L+10) (L+13) (i+1)
      · obtain ⟨m,g⟩ := hp
        have lo := (hI (i+1) (by unfold I at hi; omega) q p.1 p.2 m g).1
        have := late (i+1)
        have long : p.1+2 ≤ p.2 := by
          by_contra! w
          have := (m.max p.1 (p.1+2) m.four le_rfl (by omega)
            (hS₁ p.1 (by unfold I at hi; omega))).2
          omega
        obtain ⟨u,v,mu,e₁,e₂⟩ := m.parent (by omega) long
        rw [← e₁,← e₂] at g
        have g' := g.parent
        obtain ⟨e,f,l,r,mc⟩ := cover A mu.four mu.le (mu.far.weaken (Nat.le_succ q))
        exact ⟨((u,v),(e,f)),fun _ => ⟨mu,e₁,e₂,⟨mc,g'.1.trans (by simpa using r),
          l.trans g'.2⟩,l,r⟩⟩
      · exact ⟨((0,0),(0,0)),fun h => (hp h).elim⟩
    choose w hw using ex
    refine Set.ncard_le_ncard_of_injOn (fun p => (w p).2) (fun p hp => (hw p hp).2.2.2.1) ?_
      (win_finite A _ _ _ _)
    have main (p p' : ℕ × ℕ) (hp : p ∈ Win q (L+10) (L+13) (i+1))
        (hp' : p' ∈ Win q (L+10) (L+13) (i+1)) (eq : (w p).2 = (w p').2) :
        ¬ (w p).1.1 < (w p').1.1 := by
      intro l
      obtain ⟨m,_,_,⟨mc,mt⟩,l₁,r₁⟩ := hw p hp
      obtain ⟨m',_,_,_,_,r₁'⟩ := hw p' hp'
      rw [← eq] at r₁'
      obtain ⟨lo,hi'⟩ := hI i (by unfold I at hi; omega) q _ _ mc mt
      have := late i
      obtain ⟨c,d,nb,df,fr⟩ := hS₂ _ _ _ _ _ _ m m' l (by unfold I at hi; omega) l₁ r₁' mc.far
      refine no (i+12) (by unfold I at hi; omega) _ _ _ _ nb ?_ ?_ fr
      · rw [iterate_add_apply]; exact lo.trans l₁
      · rw [iterate_add_apply]; exact df.trans hi'
    intro p hp p' hp' eq
    have h₁ := main p p' hp hp' eq
    have h₂ := main p' p hp' hp eq.symm
    obtain ⟨m,a₁,a₂,_⟩ := hw p hp
    obtain ⟨m',b₁,b₂,_⟩ := hw p' hp'
    have e : (w p).1.1 = (w p').1.1 := by omega
    have e' := le_antisymm (m.mono m' e.le) (m'.mono m e.ge)
    exact Prod.ext (by rw [← a₁,← b₁,e]) (by rw [← a₂,← b₂,e'])
  have bound (i : ℕ) (hi : I ≤ i) :
      (Win q (L+10) (L+13) i).ncard ≤ (Win q (L+10) (L+13) I).ncard := by
    induction i, hi using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih => exact (step i hi).trans ih
  obtain ⟨i,hi,g⟩ := count_grows A q (show 6 ≤ L+10 by omega) (show L+10+3 ≤ L+13 by omega)
    (Win q (L+10) (L+13) I).ncard I
  exact absurd (bound i hi) (not_le.mpr g)

#print axioms placed
end Kol.Joined
