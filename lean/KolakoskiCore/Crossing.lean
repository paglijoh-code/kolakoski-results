import KolakoskiCore.Kseq

/-!
# Crossing permutations and the key graph

`g c` is the crossing permutation of one letter `c` on phase strings (oldest phase first):
`g c t = Bf [c] t`, so `B c = g c` by definition, and `Bf w` crosses a whole word `w`.
Letters and the first phase bit are `Bool`; the notes' `g_{1+i}` is `g i` here.
-/

namespace Kol

open List

/-- The crossing permutation of the letter `c`. -/
def g (c : Bool) (t : List Bool) : List Bool := Bf [c] t

/-- `B(c,t) = (c, g_c t)`: agreement with the `B` of `Defs.lean`. -/
theorem B_eq_g (c : Bool) (t : List Bool) : B c t = g c t := rfl

/-- Crossing `u` then `v` is crossing `u ++ v`. -/
lemma Bf_append (u v ts : List Bool) : Bf (u ++ v) ts = Bf v (Bf u ts) := by
  induction ts generalizing u v with
  | nil => rfl
  | cons t ts ih =>
    simp only [Bf_cons, E_append, ih, length_append, Nat.bodd_add, Bool.xor_assoc]

lemma Bf_nil_left (t : List Bool) : Bf [] t = t := by
  induction t with
  | nil => rfl
  | cons x t ih => simp [Bf, E, ih]

lemma Bf_replicate (m : ℕ) (c : Bool) (t : List Bool) : Bf (replicate m c) t = (g c)^[m] t := by
  induction m generalizing t with
  | zero => exact Bf_nil_left t
  | succ m ih =>
    rw [Function.iterate_succ_apply, ← ih, replicate_succ, ← singleton_append, Bf_append]; rfl

/-- **The crossing recursion** `g_c(i,t) = (1−i, g_{1+i}^c t)`. -/
theorem g_cons (c i : Bool) (t : List Bool) : g c (i :: t) = (!i) :: (g i)^[val c] t := by
  rw [g, Bf_cons, ← Bf_replicate]
  cases c <;> simp

lemma g_nil (c : Bool) : g c [] = [] := rfl

lemma length_g (c : Bool) (t : List Bool) : (g c t).length = t.length := Bf_length _ _

/-- The inverse of `g c`. -/
def ginv (c : Bool) (t : List Bool) : List Bool := Binv c t

lemma g_ginv (c : Bool) (t : List Bool) : g c (ginv c t) = t := B_Binv c t
lemma ginv_g (c : Bool) (t : List Bool) : ginv c (g c t) = t := Binv_B c t

/-- **Sections of `T = g₁⁻¹g₂`.** It fixes the first bit, with section `g₁` below `0` and `g₂`
below `1` (letters `1 = false`, `2 = true`). -/
theorem ginv_g_two (i : Bool) (t : List Bool) : ginv false (g true (i :: t)) = i :: g i t := by
  apply (B_bijective false).1
  change g false (ginv false _) = g false _
  rw [g_ginv, g_cons, g_cons]
  cases i <;> simp [Function.iterate_succ_apply]

/-- **Sections of `g₁²`:** `(g₂g₁, g₁g₂)`, composing right to left. -/
theorem g_one_sq (i : Bool) (t : List Bool) : g false (g false (i :: t)) = i :: g (!i) (g i t) := by
  rw [g_cons, g_cons]; simp

/-! ### The key graph is connected -/

/-- One step of the phase graph: `t → g_c t`. -/
def gStep (s t : List Bool) : Prop := ∃ c, t = g c s

/-- Phase strings connected by the crossings, walked in either direction. -/
abbrev gConn := Relation.EqvGen gStep

lemma gConn_g (c : Bool) (s : List Bool) : gConn s (g c s) := Relation.EqvGen.rel _ _ ⟨c, rfl⟩

lemma gConn_cons_g_false (i : Bool) (s : List Bool) : gConn (i :: s) (i :: g i s) := by
  -- `i :: g_i s = g₁⁻¹ g₂ (i :: s)`
  have h := ginv_g_two i s
  have e1 := gConn_g true (i :: s)
  have e2 : gConn (i :: g i s) (g true (i :: s)) := by
    rw [← h]; have := gConn_g false (ginv false (g true (i :: s))); rwa [g_ginv] at this
  exact e1.trans _ _ _ e2.symm

lemma gConn_cons_step (i c : Bool) (s : List Bool) : gConn (i :: s) (i :: g c s) := by
  by_cases hc : c = i
  · subst hc; exact gConn_cons_g_false c s
  · -- c = !i: write s = g_i s₀ and use g₁² (i :: s₀) = i :: g_{!i} g_i s₀
    have hc' : c = !i := by cases c <;> cases i <;> simp_all
    subst hc'
    set s₀ := ginv i s
    have hs : s = g i s₀ := (g_ginv i s).symm
    have a1 : gConn (i :: s₀) (i :: s) := by rw [hs]; exact gConn_cons_g_false i s₀
    have a2 : gConn (i :: s₀) (i :: g (!i) s) := by
      rw [hs, ← g_one_sq]
      exact (gConn_g false _).trans _ _ _ (gConn_g false _)
    exact a1.symm.trans _ _ _ a2

lemma gConn_cons {s s' : List Bool} (h : gConn s s') (i : Bool) : gConn (i :: s) (i :: s') := by
  induction h with
  | rel a b hab => obtain ⟨c, rfl⟩ := hab; exact gConn_cons_step i c a
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans _ _ _ ih2

/-- **Transitivity at every depth.** Any two phase strings of the same length are connected
by the crossing permutations. -/
theorem gConn_all : ∀ (s t : List Bool), s.length = t.length → gConn s t
  | [], [], _ => Relation.EqvGen.refl _
  | i :: s, j :: t, h => by
    have hl : s.length = t.length := by simpa using h
    -- first make the first bits agree with one g₁, then connect the tails
    have a1 : gConn (i :: s) (i :: t) := gConn_cons (gConn_all s t hl) i
    by_cases hij : i = j
    · subst hij; exact a1
    · have hj : j = !i := by cases i <;> cases j <;> simp_all
      subst hj
      have a2 : gConn (i :: t) ((!i) :: (g i)^[val false] t) := by
        rw [← g_cons]; exact gConn_g false _
      have a3 : gConn ((!i) :: (g i)^[val false] t) ((!i) :: t) :=
        gConn_cons (gConn_all _ _ (by simp [val, length_g])) _
      exact a1.trans _ _ _ (a2.trans _ _ _ a3)

/-- The moves on keys: `T(c,t) = (c, g_c t)` and `O(c,t) = (3−c, g_c t)`. -/
def Tk : List Bool → List Bool
  | [] => []
  | c :: t => c :: g c t

def Ok : List Bool → List Bool
  | [] => []
  | c :: t => (!c) :: g c t

lemma Tk_eq_Bty (y : List Bool) : Tk y = Bty y := by cases y <;> rfl

def kStep (y z : List Bool) : Prop := z = Tk y ∨ z = Ok y

/-- **The key graph with moves `T`, `O` is connected on keys of every depth.** -/
theorem key_graph_connected (y z : List Bool) (hy : y ≠ []) (h : y.length = z.length) :
    Relation.EqvGen kStep y z := by
  obtain ⟨c, s, rfl⟩ := exists_cons_of_ne_nil hy
  obtain ⟨d, t, rfl⟩ : ∃ d t, z = d :: t := by
    cases z with
    | nil => simp at h
    | cons d t => exact ⟨d, t, rfl⟩
  have hl : s.length = t.length := by simpa using h
  have stepT : ∀ c s, Relation.EqvGen kStep (c :: s) (c :: g c s) :=
    fun c s => Relation.EqvGen.rel _ _ (Or.inl rfl)
  -- `O T⁻¹` flips the seed only
  have flip : ∀ c s, Relation.EqvGen kStep (c :: s) ((!c) :: s) := by
    intro c s
    have e1 : Relation.EqvGen kStep (c :: ginv c s) (c :: s) := by
      have := stepT c (ginv c s); rwa [g_ginv] at this
    have e2 : Relation.EqvGen kStep (c :: ginv c s) ((!c) :: s) := by
      have := Relation.EqvGen.rel (r := kStep) (c :: ginv c s) ((!c) :: g c (ginv c s))
        (Or.inr rfl)
      rwa [g_ginv] at this
    exact e1.symm.trans _ _ _ e2
  -- any phase step can be taken under any seed
  have tail : ∀ c s s', gStep s s' → Relation.EqvGen kStep (c :: s) (c :: s') := by
    intro c s s' ⟨c', hs'⟩
    subst hs'
    by_cases hc : c' = c
    · subst hc; exact stepT _ _
    · have hc' : c' = !c := by cases c <;> cases c' <;> simp_all
      subst hc'
      exact (flip c s).trans _ _ _ ((stepT _ s).trans _ _ _ (by
        have := flip (!c) (g (!c) s); simpa using this))
  have tails : ∀ c s s', gConn s s' → Relation.EqvGen kStep (c :: s) (c :: s') := by
    intro c s s' h
    induction h with
    | rel a b hab => exact tail c a b hab
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans _ _ _ ih2
  have a1 := tails c s t (gConn_all s t hl)
  by_cases hcd : c = d
  · subst hcd; exact a1
  · have : d = !c := by cases c <;> cases d <;> simp_all
    subst this
    exact a1.trans _ _ _ (flip c t)

/-! ### Run-edge identities (1) on any interval of cuts -/

section RunEdge

variable (n : ℕ) (a b : ℕ)

/-- `S_y`: singletons whose child has key `y`. -/
def Sc (y : List Bool) : ℕ := ((Finset.Ico a b).filter fun x => k x = false ∧ keyK n (P x) = y).card
/-- `F_y`: doubles whose first child has key `y`. -/
def Fc (y : List Bool) : ℕ := ((Finset.Ico a b).filter fun x => k x = true ∧ keyK n (P x) = y).card
/-- `Z_y`: doubles whose second child has key `y`. -/
def Zc (y : List Bool) : ℕ :=
  ((Finset.Ico a b).filter fun x => k x = true ∧ keyK n (P x + 1) = y).card
/-- Count of a depth-`m` key on an interval of cuts. -/
def Cc (m : ℕ) (lo hi : ℕ) (y : List Bool) : ℕ := ((Finset.Ico lo hi).filter fun x => keyK m x = y).card

lemma keyK_succ (n x : ℕ) : keyK (n + 1) x = k x :: keyK n (P x) := by
  rw [keyK, phs_succ, keyK, k_P]

lemma keyK_second {x : ℕ} (hx : k x = true) : keyK n (P x + 1) = Tk (keyK n (P x)) := by
  rw [Tk_eq_Bty, keyK, keyK, Bty, k_P_succ hx, k_P, ← B_phs, k_P]

lemma keyK_next (c : ℕ) : keyK n (c + 1) = Ok (keyK n c) ∨ k (c + 1) = k c := by
  by_cases h : k (c + 1) = k c
  · exact Or.inr h
  · left
    have : k (c + 1) = !k c := by cases hc : k c <;> cases hc' : k (c + 1) <;> simp_all
    rw [keyK, keyK, Ok, this, ← B_phs]; rfl

/-- The three counts are `C_{n+1}(1y)`, `C_{n+1}(2y)`, `C_{n+1}(2T⁻¹y)`. -/
theorem Sc_eq (y : List Bool) : Sc n a b y = Cc (n + 1) a b (false :: y) := by
  simp only [Sc, Cc, keyK_succ, cons.injEq]

theorem Fc_eq (y : List Bool) : Fc n a b y = Cc (n + 1) a b (true :: y) := by
  simp only [Fc, Cc, keyK_succ, cons.injEq]

theorem Zc_eq (y : List Bool) : Zc n a b y = Cc (n + 1) a b (true :: Btyinv y) := by
  simp only [Zc, Cc, keyK_succ, cons.injEq]
  congr 1
  apply Finset.filter_congr
  intro x _
  constructor
  · rintro ⟨hx, h⟩; refine ⟨hx, ?_⟩; rw [← h, keyK_second n hx, Tk_eq_Bty, Btyinv_Bty]
  · rintro ⟨hx, h⟩; refine ⟨hx, ?_⟩; rw [keyK_second n hx, h, Tk_eq_Bty, Bty_Btyinv]

/-- Indicator as an integer. -/
def ind (p : Prop) [Decidable p] : ℤ := if p then 1 else 0

lemma card_filter_ind (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((s.filter p).card : ℤ) = ∑ x ∈ s, ind (p x) := by
  rw [Finset.card_filter]; push_cast; rfl

lemma sum_Ico_shift (f : ℕ → ℤ) {a b : ℕ} (hab : a ≤ b) :
    ∑ x ∈ Finset.Ico a b, f (x + 1) = ∑ x ∈ Finset.Ico a b, f x + f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih => rw [Finset.sum_Ico_succ_top hab, Finset.sum_Ico_succ_top hab, ih]; ring

lemma sum_Ico_P (f : ℕ → ℤ) {a b : ℕ} (hab : a ≤ b) :
    ∑ p ∈ Finset.Ico (P a) (P b), f p = ∑ x ∈ Finset.Ico a b, ∑ p ∈ Finset.Ico (P x) (P (x + 1)), f p := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, ← ih, Finset.sum_Ico_consecutive _ (P_mono hab)
      (P_mono (Nat.le_succ b))]

lemma sum_children (f : ℕ → ℤ) (x : ℕ) :
    ∑ p ∈ Finset.Ico (P x) (P (x + 1)), f p
      = (if k x = false then f (P x) else 0) + (if k x = true then f (P x) else 0)
        + (if k x = true then f (P x + 1) else 0) := by
  rw [P_succ]
  cases k x
  · simp [val]
  · simp only [val, ↓reduceIte, Bool.true_eq_false]
    rw [Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega)]; simp

/-- `C_n(y) = S_y + F_y + Z_y`: the children of the cuts `[a, b)` are the cuts `[P a, P b)`. -/
theorem Cc_split (y : List Bool) (hab : a ≤ b) :
    Cc n (P a) (P b) y = Sc n a b y + Fc n a b y + Zc n a b y := by
  have : (Cc n (P a) (P b) y : ℤ) = Sc n a b y + Fc n a b y + Zc n a b y := by
    simp only [Cc, Sc, Fc, Zc, card_filter_ind]
    rw [sum_Ico_P _ hab, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [sum_children]
    cases k x <;> simp [ind]
  exact_mod_cast this

/-- **(1), first identity.** `F_y = Z_{Ty}`. -/
theorem F_eq_Z (y : List Bool) : Fc n a b y = Zc n a b (Tk y) := by
  simp only [Fc, Zc]
  congr 1
  apply Finset.filter_congr
  intro x _
  constructor
  · rintro ⟨hx, h⟩; exact ⟨hx, by rw [keyK_second n hx, h]⟩
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    rw [keyK_second n hx, Tk_eq_Bty, Tk_eq_Bty] at h
    exact Bty_injective h

/-- The boundary term `η_y`: a run start enters at the far end and leaves at the near end. -/
def eta (y : List Bool) : ℤ := ind (keyK n (P b) = Ok y) - ind (keyK n (P a) = Ok y)

lemma Ok_injective : Function.Injective Ok := by
  intro y z h
  cases y with
  | nil => cases z with
    | nil => rfl
    | cons d t => simp [Ok] at h
  | cons c s => cases z with
    | nil => simp [Ok] at h
    | cons d t =>
      simp only [Ok, cons.injEq, Bool.not_inj_iff] at h
      obtain ⟨rfl, h⟩ := h
      rw [← ginv_g c s, h, ginv_g]

/-- The last child of cut `x` (its run end) is followed by the first child of `x + 1`. -/
lemma keyK_first_after_last (x : ℕ) :
    keyK n (P (x + 1)) = Ok (keyK n (P (x + 1) - 1)) := by
  have hpos : 1 ≤ P (x + 1) := by rw [P_succ]; have := val_pos (k x); omega
  have hlast : k (P (x + 1) - 1) = x.bodd := by
    cases hx : k x
    · rw [P_succ, hx]; simp [val, k_P]
    · rw [P_succ, hx]; simp only [val, ↓reduceIte]
      rw [show P x + 2 - 1 = P x + 1 by omega, k_P_succ hx]
  have hfirst : k (P (x + 1)) = !x.bodd := by rw [k_P]; simp
  have e : P (x + 1) = P (x + 1) - 1 + 1 := by omega
  conv_lhs => rw [e]
  rw [keyK, keyK, Ok, ← B_phs, ← e, hfirst, hlast]; rfl

lemma last_child (x : ℕ) :
    keyK n (P (x + 1) - 1) = if k x then keyK n (P x + 1) else keyK n (P x) := by
  rw [P_succ]; cases k x <;> simp [val]

/-- **(1), second identity.** `S_y + Z_y = S_{Oy} + F_{Oy} + η_y`. -/
theorem S_Z_eq (y : List Bool) (hab : a ≤ b) :
    (Sc n a b y : ℤ) + Zc n a b y = Sc n a b (Ok y) + Fc n a b (Ok y) + eta n a b y := by
  simp only [Sc, Zc, Fc, card_filter_ind, eta]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hl : ∀ x, ind (k x = false ∧ keyK n (P x) = y) + ind (k x = true ∧ keyK n (P x + 1) = y)
      = ind (keyK n (P (x + 1)) = Ok y) := by
    intro x
    have e := keyK_first_after_last n x
    unfold ind
    simp only [e, Ok_injective.eq_iff, last_child]
    cases k x <;> simp
  have hr : ∀ x, ind (k x = false ∧ keyK n (P x) = Ok y) + ind (k x = true ∧ keyK n (P x) = Ok y)
      = ind (keyK n (P x) = Ok y) := by
    intro x; cases k x <;> simp [ind]
  simp only [hl, hr]
  rw [sum_Ico_shift (fun x => ind (keyK n (P x) = Ok y)) hab]
  ring

/-- `Σ_y |η_y| ≤ 2`, over any finite set of keys. -/
theorem sum_abs_eta_le (Y : Finset (List Bool)) : ∑ y ∈ Y, |eta n a b y| ≤ 2 := by
  have h1 : ∑ y ∈ Y, |eta n a b y| ≤ ∑ y ∈ Y, (ind (keyK n (P b) = Ok y) + ind (keyK n (P a) = Ok y)) := by
    refine Finset.sum_le_sum fun y _ => ?_
    unfold eta ind; split_ifs <;> simp
  have hone : ∀ c, ∑ y ∈ Y, ind (keyK n c = Ok y) ≤ 1 := by
    intro c
    unfold ind
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have : (Y.filter fun y => keyK n c = Ok y).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro y hy z hz
      simp only [Finset.mem_filter] at hy hz
      exact Ok_injective (hy.2.symm.trans hz.2)
    exact_mod_cast this
  rw [Finset.sum_add_distrib] at h1
  linarith [hone (P b), hone (P a)]

end RunEdge

/-! ### Orbit period of the crossing permutations -/

/-- `w` returns the phases `t`: crossing `w` fixes them. -/
def Returns (w t : List Bool) : Prop := Bf w t = t

lemma Bf_snoc (w ts : List Bool) (b : Bool) :
    Bf w (ts ++ [b]) = Bf w ts ++ [b ^^ (Wf w ts).length.bodd] := by
  induction ts generalizing w with
  | nil => simp
  | cons t ts ih => simp [ih]

lemma returns_mul {w t : List Bool} (h : Returns w t) (m : ℕ) :
    Returns ((List.replicate m w).flatten) t := by
  induction m with
  | zero => exact Bf_nil_left t
  | succ m ih =>
    show Bf _ t = t
    rw [replicate_succ', flatten_append, Bf_append, ih]; simpa [Returns] using h

lemma replicate_mul_eq (m e : ℕ) (c : Bool) :
    replicate (2 ^ e * m) c = (replicate m (replicate (2 ^ e) c)).flatten := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, replicate_add, ih, replicate_succ', flatten_append]; simp

/-- The invariant: some `2^e` copies of `c` return `t`, with no two successive
doublings. -/
lemma period_invariant (c : Bool) (t : List Bool) :
    ∃ e, Returns (replicate (2 ^ e) c) t ∧
      (2 * e ≤ t.length ∨
        (2 * e = t.length + 1 ∧ (Wf (replicate (2 ^ e) c) t).length.bodd = false)) := by
  induction t using List.reverseRecOn with
  | nil => exact ⟨0, by simp [Returns], Or.inl (by simp)⟩
  | append_singleton t b ih =>
    obtain ⟨e, hret, hinv⟩ := ih
    set w := replicate (2 ^ e) c
    set v := Wf w t
    cases hv : v.length.bodd
    · -- even: the same word returns one more bit
      refine ⟨e, ?_, ?_⟩
      · rw [Returns, Bf_snoc, hret, hv]; simp
      · left; simp; omega
    · -- odd: double it
      have h2e : 2 * e ≤ t.length := by
        rcases hinv with h | ⟨_, h⟩
        · exact h
        · rw [h] at hv; simp at hv
      have hw2 : replicate (2 ^ (e + 1)) c = w ++ w := by
        rw [pow_succ, mul_two, replicate_add]
      have hWf2 : Wf (w ++ w) t = v ++ v := by rw [Wf_append, hret]
      refine ⟨e + 1, ?_, ?_⟩
      · rw [Returns, hw2, Bf_snoc, Bf_append, hret, hret, hWf2]
        simp [Nat.bodd_add]
      · by_cases h : 2 * (e + 1) ≤ (t ++ [b]).length
        · exact Or.inl h
        · right
          refine ⟨by simp at h ⊢; omega, ?_⟩
          rw [hw2, Wf_snoc, hWf2, E_append, length_append, length_E, length_E, Nat.bodd_add]
          simp

/-- **Orbit period.** On strings of at most `h` bits, every `g_c`-orbit has period dividing
`2^⌈h/2⌉`: `(g c)^[2^⌈h/2⌉] t = t`. -/
theorem orbit_period (h : ℕ) (c : Bool) (t : List Bool) (ht : t.length ≤ h) :
    (g c)^[2 ^ ((h + 1) / 2)] t = t := by
  obtain ⟨e, hret, hinv⟩ := period_invariant c t
  have he : e ≤ (h + 1) / 2 := by
    rcases hinv with h1 | ⟨h1, _⟩ <;> omega
  rw [← Bf_replicate]
  obtain ⟨m, hm⟩ : 2 ^ e ∣ 2 ^ ((h + 1) / 2) := pow_dvd_pow 2 he
  rw [hm, replicate_mul_eq]
  exact returns_mul hret m

end Kol
