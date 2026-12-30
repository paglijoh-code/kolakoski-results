import HistCount

/-! first-repeats: least elements, forks of columns, first repeats and first conflicts. -/
namespace Kol.Fr
open List Function Filter Kol.Hist
variable {n m t s x y p q : ℕ} {S T : Set ℕ}

/-- The least element of a set of natural numbers, ⊤ for the empty set. -/
noncomputable def least (S : Set ℕ) : ℕ∞ := ⨅ n ∈ S, (n : ℕ∞)

lemma least_le (h : n ∈ S) : least S ≤ n := iInf₂_le n h

lemma least_eq (h : S.Nonempty) : least S = (sInf S : ℕ) :=
  le_antisymm (least_le (Nat.sInf_mem h)) (le_iInf₂ fun _ hm => Nat.cast_le.2 (Nat.sInf_le hm))

lemma least_mem (h : least S = n) : n ∈ S := by
  rcases S.eq_empty_or_nonempty with e | e
  · simp [least,e] at h
  · rw [least_eq e] at h
    rw [← Nat.cast_inj.1 h]
    exact Nat.sInf_mem e

lemma not_mem (h : (n : ℕ∞) < least S) : n ∉ S := fun a => (least_le a).not_gt h

lemma lt_least (h : ∀ m ∈ S, n < m) : (n : ℕ∞) < least S := by
  rcases S.eq_empty_or_nonempty with e | e
  · simp [least,e]
  · rw [least_eq e]; exact Nat.cast_lt.2 (h _ (Nat.sInf_mem e))

lemma least_finite (h : least S ≠ ⊤) : ∃ n ∈ S, least S = n := by
  obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.1 h
  exact ⟨n,least_mem hn.symm,hn.symm⟩

/-- A property that holds infinitely often, each time for one of finitely many objects, holds
infinitely often for one of them. -/
lemma pigeon {α : Type*} {A : Set α} (fin : A.Finite) {Q : α → ℕ → Prop}
    (h : ∃ᶠ t in atTop, ∃ a ∈ A, Q a t) : ∃ a ∈ A, ∃ᶠ t in atTop, Q a t := by
  by_contra! c
  refine h ?_
  have := (Set.Finite.eventually_all fin (l := atTop) (p := fun a t => ¬ Q a t)).2
    fun a ha => c a ha
  filter_upwards [this] with t ht
  rintro ⟨a,ha,q⟩
  exact ht a ha q

/-! ### Forks -/

/-- The columns of the cuts x and y agree in exactly t digits. -/
def Fork (t x y : ℕ) : Prop := phs t x = phs t y ∧ phs (t+1) x ≠ phs (t+1) y

lemma phs_le (h : s ≤ t) (e : phs t x = phs t y) : phs s x = phs s y := by
  rw [← take_phs h,← take_phs h,e]

lemma Fork.symm (h : Fork t x y) : Fork t y x := ⟨h.1.symm,h.2.symm⟩

lemma Fork.ne (h : Fork t x y) : x ≠ y := fun e => h.2 (by rw [e])

/-- Two cuts fork at most once. -/
lemma Fork.once (h : Fork t x y) (g : Fork s x y) : t = s := by
  rcases lt_trichotomy t s with l | l | l
  · exact absurd (phs_le (by omega) g.1) h.2
  · exact l
  · exact absurd (phs_le (by omega) h.1) g.2

lemma of_all (h : ∃ᶠ t in atTop, phs t x = phs t y) : Col x = Col y := by
  rw [col_iff]
  intro n
  obtain ⟨t,ht,e⟩ := frequently_atTop.1 h n
  exact phs_le ht e

lemma of_no_fork (h : ∀ t, ¬ Fork t x y) : Col x = Col y := by
  rw [col_iff]
  intro n
  induction n with
  | zero => rfl
  | succ n ih => by_contra c; exact h n ⟨ih,c⟩

/-- f_t: the least f such that two cuts ≤ f fork at t. -/
noncomputable def ft (t : ℕ) : ℕ∞ := least {f | ∃ x y, x ≤ f ∧ y ≤ f ∧ Fork t x y}

lemma no_fork (hx : (x : ℕ∞) < ft t) (hy : (y : ℕ∞) < ft t) : ¬ Fork t x y := fun h => by
  have : ((max x y : ℕ) : ℕ∞) < ft t := by
    rcases le_total x y with l | l
    · rwa [max_eq_right l]
    · rwa [max_eq_left l]
  exact not_mem this ⟨x,y,le_max_left _ _,le_max_right _ _,h⟩

lemma deeper (hx : (x : ℕ∞) < ft t) (hy : (y : ℕ∞) < ft t) (h : phs t x = phs t y) :
    phs (t+1) x = phs (t+1) y := by
  by_contra c; exact no_fork hx hy ⟨h,c⟩

lemma forks_finite (m : ℕ) : {t | ∃ x y, x ≤ m ∧ y ≤ m ∧ Fork t x y}.Finite := by
  have : {t | ∃ x y, x ≤ m ∧ y ≤ m ∧ Fork t x y} ⊆
      ⋃ x ∈ Set.Iic m, ⋃ y ∈ Set.Iic m, {t | Fork t x y} := by
    rintro t ⟨x,y,hx,hy,h⟩
    simp only [Set.mem_iUnion]
    exact ⟨x,hx,y,hy,h⟩
  refine Set.Finite.subset ?_ this
  exact (Set.finite_Iic m).biUnion fun x _ => (Set.finite_Iic m).biUnion fun y _ =>
    Set.Subsingleton.finite fun s hs t ht => Fork.once hs ht

/-- Among the cuts below m there is no fork at t, for large t. -/
lemma ft_large (m : ℕ) : ∀ᶠ t in atTop, (m : ℕ∞) < ft t := by
  have := (forks_finite m).eventually_cofinite_notMem
  rw [Nat.cofinite_eq_atTop] at this
  filter_upwards [this] with t ht
  refine lt_least fun f hf => ?_
  obtain ⟨x,y,hx,hy,h⟩ := hf
  by_contra! c
  exact ht ⟨x,y,hx.trans c,hy.trans c,h⟩

/-- The cuts whose first t digits have occurred at an earlier cut. -/
def Rh (t : ℕ) : Set ℕ := {q | ∃ p < q, phs t p = phs t q}

/-- ρ_t: the first cut whose first t digits have occurred before. -/
noncomputable def rho (t : ℕ) : ℕ := sInf (Rh t)

lemma Rh_nonempty (t : ℕ) : (Rh t).Nonempty := by
  obtain ⟨x,y,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite
    fun x : ℕ => (⟨phs t x,length_phs t x⟩ : List.Vector Bool t)
  have e : phs t x = phs t y := congrArg Subtype.val e
  rcases lt_or_gt_of_ne ne with l | l
  · exact ⟨y,x,l,e⟩
  · exact ⟨x,y,l,e.symm⟩

lemma rho_spec (t : ℕ) : ∃ p < rho t, phs t p = phs t (rho t) := Nat.sInf_mem (Rh_nonempty t)

lemma rho_le (h : p < q) (e : phs t p = phs t q) : rho t ≤ q := Nat.sInf_le ⟨p,h,e⟩

lemma rho_mono : Monotone rho := fun s t h => by
  obtain ⟨p,hp,e⟩ := rho_spec t
  exact rho_le hp (phs_le h e)

lemma rho_le_ft (t : ℕ) : (rho t : ℕ∞) ≤ ft t := by
  by_cases h : ft t = ⊤
  · rw [h]; exact le_top
  obtain ⟨f,⟨x,y,hx,hy,g⟩,e⟩ := least_finite h
  have e : ft t = f := e
  rw [e,Nat.cast_le]
  rcases lt_or_gt_of_ne g.ne with l | l
  · exact (rho_le l g.1).trans hy
  · exact (rho_le l g.1.symm).trans hx

lemma phs_ncard (t : ℕ) (A : Set ℕ) : (phs t '' A).ncard ≤ 2^t := by
  have : phs t '' A ⊆ Set.range fun v : List.Vector Bool t => v.1 := by
    rintro _ ⟨x,_,rfl⟩; exact ⟨⟨phs t x,length_phs t x⟩,rfl⟩
  refine (Set.ncard_le_ncard this (Set.finite_range _)).trans ?_
  rw [← Set.image_univ]
  refine (Set.ncard_image_le Set.finite_univ).trans ?_
  rw [Set.ncard_univ,Nat.card_eq_fintype_card,card_vector,Fintype.card_bool]

lemma rho_le_pow (t : ℕ) : rho t ≤ 2^t := by
  have inj : Set.InjOn (phs t) (Set.Iio (rho t)) := by
    intro x hx y hy e
    rw [Set.mem_Iio] at hx hy
    by_contra ne
    rcases lt_or_gt_of_ne ne with l | l
    · have := rho_le l e; omega
    · have := rho_le l e.symm; omega
  have := phs_ncard t (Set.Iio (rho t))
  rwa [inj.ncard_image,Set.ncard_eq_toFinset_card',Set.toFinset_Iio,
    Nat.card_Iio] at this

/-- (DC): no two different cuts of K have the same column. -/
def DC : Prop := ∀ x y, Col x = Col y → x = y

lemma not_DC : ¬ DC ↔ ∃ p q, p < q ∧ Col p = Col q := by
  unfold DC
  push Not
  constructor
  · rintro ⟨x,y,e,ne⟩
    rcases lt_or_gt_of_ne ne with l | l
    · exact ⟨x,y,l,e⟩
    · exact ⟨y,x,l,e.symm⟩
  · rintro ⟨p,q,l,e⟩; exact ⟨p,q,e,l.ne⟩

/-- Theorem 1, last sentence, second half: without a fork the first repeat persists. -/
theorem rho_stays (h : (rho t : ℕ∞) < ft t) : rho (t+1) = rho t := by
  obtain ⟨p,hp,e⟩ := rho_spec t
  refine le_antisymm (rho_le hp (deeper ?_ h e)) (rho_mono (Nat.le_succ t))
  exact (Nat.cast_lt.2 hp).trans h

/-- Theorem 1, last sentence, first half: if ρ_t = f_t, the first repeated string is a fork, with
the only earlier cut that carries the string. -/
theorem rho_fork (h : (rho t : ℕ∞) = ft t) : ∃ p < rho t, Fork t p (rho t) ∧
    ∀ p' < rho t, phs t p' = phs t (rho t) → p' = p := by
  obtain ⟨x,y,hx,hy,g⟩ : ∃ x y, x ≤ rho t ∧ y ≤ rho t ∧ Fork t x y := least_mem h.symm
  obtain ⟨p,l,g⟩ : ∃ p < rho t, Fork t p (rho t) := by
    rcases lt_or_gt_of_ne g.ne with l | l
    · have := rho_le l g.1
      obtain rfl : y = rho t := by omega
      exact ⟨x,l,g⟩
    · have := rho_le l g.1.symm
      obtain rfl : x = rho t := by omega
      exact ⟨y,l,g.symm⟩
  refine ⟨p,l,g,fun p' l' e => ?_⟩
  by_contra ne
  have e := e.trans g.1.symm
  rcases lt_or_gt_of_ne ne with a | a
  · have := rho_le a e; omega
  · have := rho_le a e.symm; omega

/-- first-repeats, Theorem 1. -/
theorem theorem_one : DC ↔ ∃ᶠ t in atTop, (rho t : ℕ∞) = ft t := by
  constructor
  · intro dc c
    have c : ∀ᶠ t in atTop, (rho t : ℕ∞) < ft t := by
      filter_upwards [c] with t ht; exact lt_of_le_of_ne (rho_le_ft t) ht
    obtain ⟨t0,h0⟩ := eventually_atTop.1 c
    have const : ∀ t ≥ t0, rho t = rho t0 := by
      intro t ht
      induction t,ht using Nat.le_induction with
      | base => rfl
      | succ t ht ih => rw [rho_stays (h0 t ht),ih]
    obtain ⟨p,hp,f⟩ := pigeon (Set.finite_Iio (rho t0)) (Q := fun p t => phs t p = phs t (rho t0))
      (Eventually.frequently (eventually_atTop.2 ⟨t0,fun t ht => by
        obtain ⟨p,hp,e⟩ := rho_spec t
        rw [const t ht] at hp e
        exact ⟨p,hp,e⟩⟩))
    have := dc _ _ (of_all f)
    rw [Set.mem_Iio] at hp
    omega
  · intro f
    by_contra nd
    obtain ⟨p,q,l,e⟩ := not_DC.1 nd
    refine f ?_
    filter_upwards [ft_large q] with t ht
    exact ne_of_lt ((Nat.cast_le.2 (rho_le l (col_iff.1 e t))).trans_lt ht)

/-! ### Words -/

/-- The prefixes that contain some word of n letters at two different cuts. -/
def RS (n : ℕ) : Set ℕ := {N | ∃ a b, a < b ∧ b+n ≤ N ∧ seg a (a+n) = seg b (b+n)}
/-- The first repeat: the least N such that K₁…K_N contains a word of n letters twice. -/
noncomputable def R (n : ℕ) : ℕ := sInf (RS n)
/-- The prefixes that contain a conflict of length n. -/
def LS (n : ℕ) : Set ℕ :=
  {N | ∃ a b, a+n ≤ N ∧ b+n ≤ N ∧ seg a (a+n) = seg b (b+n) ∧ a.bodd ≠ b.bodd}
/-- The first conflict: the least N such that K₁…K_N contains one word of n letters at two places
of different parity, ⊤ if there is none. -/
noncomputable def L (n : ℕ) : ℕ∞ := least (LS n)
/-- The words u of n letters such that u1 and u2 both occur in the first L(n)-1 letters. -/
def Bw (n : ℕ) : Set (List Bool) := {u | ∃ x y, ((x+n+1 : ℕ) : ℕ∞) < L n ∧
  ((y+n+1 : ℕ) : ℕ∞) < L n ∧ seg x (x+n) = u ∧ seg y (y+n) = u ∧ k (x+n) ≠ k (y+n)}
/-- b(n). -/
noncomputable def bn (n : ℕ) : ℕ := (Bw n).ncard

lemma len_win (a n : ℕ) : (seg a (a+n)).length = n := by rw [length_seg]; omega

lemma words_finite (n : ℕ) : {u : List Bool | u.length = n}.Finite := List.finite_length_eq Bool n

lemma Bw_finite (n : ℕ) : (Bw n).Finite := (words_finite n).subset fun u hu => by
  obtain ⟨x,-,-,-,e,-⟩ := hu
  rw [← e]; exact len_win x n

lemma RS_nonempty (n : ℕ) : (RS n).Nonempty := by
  obtain ⟨x,y,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite
    fun x : ℕ => (⟨seg x (x+n),len_win x n⟩ : List.Vector Bool n)
  have e : seg x (x+n) = seg y (y+n) := congrArg Subtype.val e
  rcases lt_or_gt_of_ne ne with l | l
  · exact ⟨y+n,x,y,l,le_rfl,e⟩
  · exact ⟨x+n,y,x,l,le_rfl,e.symm⟩

/-- The first repeated word: its later copy ends at R(n). -/
lemma R_spec (n : ℕ) : ∃ a b, a < b ∧ b+n = R n ∧ seg a (a+n) = seg b (b+n) := by
  obtain ⟨a,b,l,h,e⟩ : ∃ a b, a < b ∧ b+n ≤ R n ∧ seg a (a+n) = seg b (b+n) :=
    Nat.sInf_mem (RS_nonempty n)
  have : R n ≤ b+n := Nat.sInf_le ⟨a,b,l,le_rfl,e⟩
  exact ⟨a,b,l,by omega,e⟩

lemma R_le {a b N : ℕ} (l : a < b) (h : b+n ≤ N) (e : seg a (a+n) = seg b (b+n)) : R n ≤ N :=
  Nat.sInf_le ⟨a,b,l,h,e⟩

lemma win_le {a b : ℕ} (h : m ≤ n) (e : seg a (a+n) = seg b (b+n)) :
    seg a (a+m) = seg b (b+m) := by
  have g (c : ℕ) : (seg c (c+n)).take m = seg c (c+m) := by
    rw [← seg_append (show c ≤ c+m by omega) (show c+m ≤ c+n by omega)]
    exact List.take_left' (len_win c m)
  rw [← g,← g,e]

lemma R_mono : Monotone R := fun m n h => by
  obtain ⟨a,b,l,e,w⟩ := R_spec n
  exact R_le l (by omega) (win_le h w)

lemma R_le_L (n : ℕ) : (R n : ℕ∞) ≤ L n := by
  by_cases h : L n = ⊤
  · rw [h]; exact le_top
  obtain ⟨N,⟨a,b,ha,hb,w,ne⟩,e⟩ := least_finite h
  have e : L n = N := e
  rw [e,Nat.cast_le]
  rcases lt_trichotomy a b with l | l | l
  · exact R_le l hb w
  · exact absurd (by rw [l]) ne
  · exact R_le l ha w.symm

lemma parity {a b : ℕ} (ha : ((a+n : ℕ) : ℕ∞) < L n) (hb : ((b+n : ℕ) : ℕ∞) < L n)
    (w : seg a (a+n) = seg b (b+n)) : a.bodd = b.bodd := by
  by_contra ne
  rcases le_total a b with l | l
  · exact not_mem hb ⟨a,b,by omega,le_rfl,w,ne⟩
  · exact not_mem ha ⟨a,b,le_rfl,by omega,w,ne⟩

/-- A conflict of length n contains one of each smaller length. -/
lemma L_mono : Monotone L := fun m n h => by
  refine le_iInf₂ fun N hN => ?_
  obtain ⟨a,b,ha,hb,w,ne⟩ := hN
  exact least_le ⟨a,b,by omega,by omega,win_le h w,ne⟩

/-- R(n) = L(n) gives b(n) = 0. -/
theorem bn_zero (h : (R n : ℕ∞) = L n) : bn n = 0 := by
  rw [bn,Set.ncard_eq_zero (Bw_finite n)]
  refine Set.eq_empty_of_forall_notMem ?_
  rintro u ⟨x,y,hx,hy,ex,ey,ne⟩
  rw [← h,Nat.cast_lt] at hx hy
  have w := ex.trans ey.symm
  rcases lt_trichotomy x y with l | l | l
  · have := R_le l le_rfl w; omega
  · exact ne (by rw [l])
  · have := R_le l le_rfl w.symm; omega

/-- In terms of sites: the words at a and b are equal letter by letter. -/
lemma win_iff {a b : ℕ} : seg a (a+n) = seg b (b+n) ↔ ∀ i < n, k (a+i) = k (b+i) := by
  rw [SQ.seg_eq_map,SQ.seg_eq_map,List.map_inj_left]
  exact forall_congr' fun i => by rw [List.mem_range]

end Kol.Fr
