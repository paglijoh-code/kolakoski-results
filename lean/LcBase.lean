import FinExp

/-! local-comparison, §2 and §6.1: rays, crossing maps, mass functions. Everything is proved for
mass functions; the lengths are the case f = 1. -/
namespace Kol.Lc
open List

/-- A ray: a sequence of first letters (true = 2). -/
abbrev Ray := ℕ → Bool

/-- The ray iu. -/
def co (i : Bool) (u : Ray) : Ray
  | 0 => i
  | n+1 => u n
/-- The ray without its first letter. -/
def tl (y : Ray) : Ray := fun n => y (n+1)
/-- The exchange of letters. -/
def C (y : Ray) : Ray := fun n => !y n

variable {i c : Bool} {u v w x y z e : Ray} {n k m : ℕ}

lemma co_tl (y : Ray) : co (y 0) (tl y) = y := by funext n; cases n <;> rfl
lemma split (y : Ray) : (∃ u, y = co false u) ∨ ∃ u, y = co true u := by
  have h := co_tl y
  cases e : y 0 <;> rw [e] at h
  · exact .inl ⟨_,h.symm⟩
  · exact .inr ⟨_,h.symm⟩
@[simp] lemma C_C (y : Ray) : C (C y) = y := by funext n; simp [C]
@[simp] lemma C_co (i : Bool) (u : Ray) : C (co i u) = co (!i) (C u) := by
  funext n; cases n <;> rfl

/-- Approximations of the crossing maps: right on the first k letters. -/
def ga : ℕ → Bool → Ray → Ray
  | 0,_,y => y
  | k+1,c,y => co (!y 0) (if c then ga k (y 0) (ga k (y 0) (tl y)) else ga k (y 0) (tl y))

lemma ga_congr (n : ℕ) : ∀ k m c x y, (∀ i < n, x i = y i) → n ≤ k → n ≤ m →
    ∀ i < n, ga k c x i = ga m c y i := by
  induction n with
  | zero => intro k m c x y _ _ _ i hi; omega
  | succ n ih =>
    intro k m c x y h hk hm i hi
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m by omega)
    have h0 := h 0 (by omega)
    have ht : ∀ i < n, tl x i = tl y i := fun i hi => h (i+1) (by omega)
    cases i with
    | zero => change (!x 0) = !y 0; rw [h0]
    | succ i =>
      cases c
      · change ga k (x 0) (tl x) i = ga m (y 0) (tl y) i
        rw [h0]; exact ih _ _ _ _ _ ht (by omega) (by omega) i (by omega)
      · change ga k (x 0) (ga k (x 0) (tl x)) i = ga m (y 0) (ga m (y 0) (tl y)) i
        rw [h0]
        exact ih _ _ _ _ _ (ih _ _ _ _ _ ht (by omega) (by omega)) (by omega) (by omega) i
          (by omega)

/-- The crossing map g_c. -/
def g (c : Bool) (y : Ray) : Ray := fun k => ga (k+1) c y k
abbrev g1 : Ray → Ray := g false
abbrev g2 : Ray → Ray := g true

lemma g_congr (h : ∀ i < n, x i = y i) : ∀ i < n, g c x i = g c y i := fun i hi =>
  ga_congr (i+1) _ _ c x y (fun j hj => h j (by omega)) le_rfl le_rfl i (by omega)

lemma ga_eq {i : ℕ} (h : i < k) : ga k c y i = g c y i :=
  ga_congr (i+1) _ _ c y y (fun _ _ => rfl) h le_rfl i (by omega)

/-- (2.1). -/
lemma g_co (c i : Bool) (u : Ray) :
    g c (co i u) = co (!i) (if c then g i (g i u) else g i u) := by
  funext k
  cases k with
  | zero => rfl
  | succ k =>
    cases c
    · rfl
    · change ga (k+1) i (ga (k+1) i u) k = ga (k+1) i (g i u) k
      exact ga_congr (k+1) _ _ i _ _ (fun j hj => ga_eq hj) le_rfl le_rfl k (by omega)

@[simp] lemma g1f (u : Ray) : g false (co false u) = co true (g false u) := g_co _ _ _
@[simp] lemma g1t (u : Ray) : g false (co true u) = co false (g true u) := g_co _ _ _
@[simp] lemma g2f (u : Ray) : g true (co false u) = co true (g false (g false u)) := g_co _ _ _
@[simp] lemma g2t (u : Ray) : g true (co true u) = co false (g true (g true u)) := g_co _ _ _

/-- **Lemma 1**, first half: C g_c C = g_c⁻¹. -/
@[simp] lemma g_C_g (c : Bool) (y : Ray) : g c (C (g c y)) = C y := by
  have key (n : ℕ) : ∀ c y, ∀ i < n, g c (C (g c y)) i = C y i := by
    induction n with
    | zero => intro c y i hi; omega
    | succ n ih =>
      intro c y i hi
      rw [← co_tl y]
      generalize y 0 = b
      generalize tl y = u
      cases i with
      | zero => cases c <;> cases b <;> simp [co]
      | succ i =>
        have hi : i < n := by omega
        cases c
        · rw [g_co,C_co,g_co,C_co]
          simpa [co] using ih b u i hi
        · rw [g_co,C_co,g_co,C_co]
          simp only [Bool.not_not,ite_true,co]
          exact (g_congr (ih b (g b u)) i hi).trans (ih b u i hi)
  funext i
  exact key (i+1) c y i (by omega)

/-- g_c⁻¹ = C g_c C. -/
lemma g_inv (c : Bool) (y : Ray) : g c (C (g c (C y))) = y := by rw [g_C_g,C_C]
lemma inv_g (c : Bool) (y : Ray) : C (g c (C (g c y))) = y := by rw [g_C_g,C_C]
lemma g_inj : Function.Injective (g c) := fun x y h => by rw [← inv_g c x,h,inv_g]

/-- a = g₁⁻¹g₂. -/
def a (y : Ray) : Ray := C (g false (C (g true y)))
@[simp] lemma af (u : Ray) : a (co false u) = co false (g false u) := by simp [a]
@[simp] lemma at' (u : Ray) : a (co true u) = co true (g true u) := by simp [a]

/-- **Lemma 5**: d = g₂⁻¹g₁² is an involution. -/
def dd (y : Ray) : Ray := C (g true (C (g false (g false y))))
theorem dd_dd (y : Ray) : dd (dd y) = y := by
  obtain ⟨u,rfl⟩ | ⟨u,rfl⟩ := split y
  · have h : g true (C (g false (g false u))) = C (dd u) := by simp [dd]
    simp only [dd,g1f,g1t,C_co,g2t,g2f,Bool.not_false,Bool.not_true]
    simp
  · simp only [dd,g1f,g1t,C_co,g2t,g2f,Bool.not_false,Bool.not_true]
    simp

/-! ### Mass functions -/

/-- The expansion of a mass function. -/
noncomputable def T (f : Ray → ℝ) (y : Ray) : ℝ :=
  if y 0 then f (tl y)+f (a (tl y)) else f (tl y)
/-- S at level n. -/
noncomputable def S (f : Ray → ℝ) : ℕ → Ray → ℝ
  | 0 => f
  | n+1 => T (S f n)
/-- L at level n. -/
noncomputable def L (f : Ray → ℝ) (n : ℕ) (y : Ray) : ℝ := S f n y+S f n (a y)

variable {f : Ray → ℝ} {q r s : ℝ}

@[simp] lemma Sf (f : Ray → ℝ) (n : ℕ) (u : Ray) : S f (n+1) (co false u) = S f n u := rfl
@[simp] lemma St (f : Ray → ℝ) (n : ℕ) (u : Ray) : S f (n+1) (co true u) = L f n u := rfl
@[simp] lemma Lf (f : Ray → ℝ) (n : ℕ) (u : Ray) :
    L f (n+1) (co false u) = S f n u+S f n (g false u) := by simp [L]
@[simp] lemma Lt (f : Ray → ℝ) (n : ℕ) (u : Ray) :
    L f (n+1) (co true u) = L f n u+L f n (g true u) := by
  rw [L,at',St,St]

/-- A positive function with the reflection rule. -/
structure Mass (f : Ray → ℝ) : Prop where
  pos : ∀ y, 0 < f y
  refl : ∀ y, f (C (g false y)) = f y

lemma Mass.L_refl0 (h : ∀ y, f (C (g false y)) = f y) (y : Ray) :
    f (C (g true y))+f (a (C (g true y))) = f y+f (a y) := by
  have e1 : a (C (g true y)) = C (g false y) := by simp [a]
  have e2 : C (g false (a y)) = C (g true y) := by simp [a]
  rw [e1,h,← e2,h]; ring

lemma Mass.next (h : Mass f) : Mass (T f) := by
  constructor
  · intro y
    unfold T
    split
    · exact add_pos (h.pos _) (h.pos _)
    · exact h.pos _
  · intro y
    obtain ⟨u,rfl⟩ | ⟨u,rfl⟩ := split y
    · simp only [g1f,C_co]; exact h.refl u
    · simp only [g1t,C_co]; exact Mass.L_refl0 h.refl u

lemma Mass.S (h : Mass f) (n : ℕ) : Mass (S f n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.next

lemma Mass.S_pos (h : Mass f) (n : ℕ) (y : Ray) : 0 < Lc.S f n y := (h.S n).pos y
lemma Mass.L_pos (h : Mass f) (n : ℕ) (y : Ray) : 0 < L f n y :=
  add_pos (h.S_pos n _) (h.S_pos n _)
lemma Mass.S_lt_L (h : Mass f) (n : ℕ) (y : Ray) : Lc.S f n y < L f n y := by
  have := h.S_pos n (a y); unfold L; linarith
/-- **Lemma 1**, second half. -/
lemma Mass.S_refl (h : Mass f) (n : ℕ) (y : Ray) : Lc.S f n (C (g false y)) = Lc.S f n y :=
  (h.S n).refl y
lemma Mass.L_refl (h : Mass f) (n : ℕ) (y : Ray) : L f n (C (g true y)) = L f n y :=
  Mass.L_refl0 (h.S n).refl y

/-- (2.3). -/
lemma Mass.two_C (h : Mass f) (n : ℕ) (x : Ray) :
    L f (n+1) (co true (C (g true x))) = L f n x+L f n (C x) := by
  rw [Lt,h.L_refl,g_C_g]

/-- All masses near one cut are within the factor r. -/
structure Near (r : ℝ) (f : Ray → ℝ) : Prop where
  one : 1 ≤ r
  C : ∀ y, f (C y) ≤ r*f y
  g : ∀ c y, f (g c y) ≤ r*f y

lemma Near.a (h : Near r f) (y : Ray) : f (a y) ≤ r^4*f y := by
  have p : 0 ≤ r := zero_le_one.trans h.one
  calc f (Lc.a y) ≤ r*f (Lc.g false (Lc.C (Lc.g true y))) := h.C _
    _ ≤ r*(r*f (Lc.C (Lc.g true y))) := by gcongr; exact h.g _ _
    _ ≤ r*(r*(r*f (Lc.g true y))) := by gcongr; exact h.C _
    _ ≤ r*(r*(r*(r*f y))) := by gcongr; exact h.g _ _
    _ = r^4*f y := by ring

/-- A constant for the next level. -/
noncomputable def nx (r : ℝ) : ℝ := (1+r^4)*r^2
lemma Near.next (hf : Mass f) (h : Near r f) : Near (nx r) (T f) := by
  have p : 1 ≤ r := h.one
  have p0 : 0 ≤ r := zero_le_one.trans p
  have r2 : 1 ≤ r^2 := one_le_pow₀ p
  have r4 : 0 ≤ r^4 := by positivity
  have r12 : r ≤ r^2 := by nlinarith
  have M (y : Ray) : f y+f (Lc.a y) ≤ (1+r^4)*f y := by have := h.a y; linarith
  have M' (y : Ray) : 0 ≤ f y+f (Lc.a y) := (add_pos (hf.pos _) (hf.pos _)).le
  have le (y : Ray) : f y ≤ f y+f (Lc.a y) := by have := hf.pos (Lc.a y); linarith
  have g2' (c c' : Bool) (y : Ray) : f (Lc.g c (Lc.g c' y)) ≤ r^2*f y := by
    calc _ ≤ r*f (Lc.g c' y) := h.g _ _
      _ ≤ r*(r*f y) := by gcongr; exact h.g _ _
      _ = _ := by ring
  have up {v u : Ray} (k : f v ≤ r^2*f u) : f v+f (Lc.a v) ≤ nx r*f u := by
    calc _ ≤ (1+r^4)*f v := M v
      _ ≤ (1+r^4)*(r^2*f u) := by gcongr
      _ = _ := by unfold nx; ring
  have dn {v u : Ray} (k : f v ≤ r^2*f u) : f v ≤ nx r*(f u+f (Lc.a u)) := by
    calc _ ≤ r^2*f u := k
      _ ≤ r^2*(f u+f (Lc.a u)) := by gcongr; exact le u
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (M' u)
        unfold nx; nlinarith
  have g1' {v u : Ray} (k : f v ≤ r*f u) : f v ≤ r^2*f u :=
    k.trans (mul_le_mul_of_nonneg_right r12 (hf.pos u).le)
  refine ⟨by unfold nx; nlinarith,fun y => ?_,fun c y => ?_⟩
  · obtain ⟨u,rfl⟩ | ⟨u,rfl⟩ := split y
    · rw [C_co]; exact up (g1' (h.C u))
    · rw [C_co]; exact dn (g1' (h.C u))
  · obtain ⟨u,rfl⟩ | ⟨u,rfl⟩ := split y <;> cases c
    · rw [g1f]; exact up (g1' (h.g _ u))
    · rw [g2f]; exact up (g2' _ _ u)
    · rw [g1t]; exact dn (g1' (h.g _ u))
    · rw [g2t]; exact dn (g2' _ _ u)

/-- The starting functions used below: a mass function with small oscillation. -/
structure Good (f : Ray → ℝ) : Prop extends Mass f where
  near : Near (21/20) f

/-- Constants for the lowest levels. -/
noncomputable def lowK (n : ℕ) : ℝ := nx^[n] (21/20)
lemma Good.level (h : Good f) (n : ℕ) : Near (lowK n) (Lc.S f n) := by
  induction n with
  | zero => exact h.near
  | succ n ih => rw [lowK,Function.iterate_succ_apply']; exact ih.next (h.S n)

/-- **Lemma 3.** -/
theorem Good.three (h : Good f) (n : ℕ) : ∀ e,
    L f n e < Lc.S f n e+L f n (g false e)+Lc.S f n (g true (g false e)) ∧
    L f n e < Lc.S f n e+Lc.S f n (g false e)+L f n (g false (g false e)) := by
  have M := h.toMass
  induction n with
  | zero =>
    intro e
    have p := h.near
    have q0 := h.pos (g false e)
    have q1 := h.pos (a (g false e))
    have q2 := h.pos (a (g false (g false e)))
    have q3 := h.pos (g true (g false e))
    have q4 := h.pos (g false (g false e))
    have q5 := h.pos e
    have a1 := p.a e
    -- f e ≤ r³ f (g₁ e), f (g₁ e) ≤ r³ f (g₁² e), f (g₁ e) ≤ r³ f (g₂ g₁ e)
    have back (c : Bool) (y : Ray) : f y ≤ (21/20)^3*f (g c y) := by
      have b1 := p.C (g c (C (g c y)))
      have b2 := p.g c (C (g c y))
      have b3 := p.C (g c y)
      rw [inv_g] at b1
      linarith
    have b1 := back false e
    have b2 := back false (g false e)
    have b3 := back true (g false e)
    simp only [L,Lc.S]
    constructor <;> linarith
  | succ n ih =>
    intro e
    obtain ⟨f',rfl⟩ | ⟨f',rfl⟩ := split e
    · have p1 := M.S_pos n f'
      have p2 := M.L_pos n (g true (g false f'))
      have p3 := M.S_lt_L n (g false f')
      constructor
      · simp only [g1f,g2t,Sf,Lf,Lt]
        have := M.S_pos n (g true (g true (g false f')))
        linarith
      · simp only [g1f,g1t,Sf,St,Lf]
        have := M.S_pos n (g true (g false f'))
        have := M.S_pos n (g false (g true (g false f')))
        linarith
    · constructor
      · simp only [g1t,g2f,St,Lf,Lt]
        have := (ih (g true f')).2
        linarith
      · simp only [g1t,g1f,Sf,St,Lt]
        have := (ih (g true f')).1
        have := M.S_lt_L n (g true (g false (g true f')))
        linarith

/-- **Theorem 2.** Level n+1 is height n+2. -/
theorem Good.order (h : Good f) (n : ℕ) (v : Ray) :
    L f (n+1) (co false v) < L f (n+1) (co true v) := by
  have M := h.toMass
  cases n with
  | zero =>
    have p := h.near
    have a1 := h.pos (a v)
    have a2 := h.pos (a (g true v))
    have a3 := p.g false v
    have a4 := h.pos (g true v)
    have b1 := p.C (g false (C (g true v)))
    have b2 := p.g false (C (g true v))
    have b3 := p.C (g true v)
    have b4 := p.g false (a v)
    rw [show g false (a v) = g true v by simp [a]] at b4
    -- f v ≤ r³ f (g₂ v)
    have c1 := p.C (g true (C (g true v)))
    have c2 := p.g true (C (g true v))
    rw [inv_g] at c1
    have c3 := h.pos v
    rw [Lf f 0,Lt f 0]
    simp only [L,Lc.S]
    linarith
  | succ n =>
    obtain ⟨r,rfl⟩ | ⟨r,rfl⟩ := split v
    · have := (h.three n (g false r)).1
      have := M.S_lt_L n (g true (g false (g false r)))
      simp only [g1f,g2f,Sf,St,Lf,Lt]
      linarith
    · have := M.S_lt_L n (g true r)
      have := M.L_pos (n+1) (g true (co true r))
      simp only [g1t,Sf,St,Lf]
      rw [Lt f (n+1),Lt f n]
      linarith

/-- **Lemma 2.** -/
theorem Mass.lemma_two (h : Mass f) (n : ℕ) (w : Ray) :
    L f (n+2) (co false (co true w)) ≤ L f (n+1) (co true w) := by
  have := h.S_lt_L n (g true w)
  simp only [g1t,Sf,St,Lf,Lt]
  linarith

/-! ### The lengths -/

lemma good_one : Good fun _ => 1 where
  pos _ := one_pos
  refl _ := rfl
  near := ⟨by norm_num,fun _ => by norm_num,fun _ _ => by norm_num⟩

open Kol.FS (ell Lx Ex)

/-- Crossing a letter. -/
lemma ell_cons (n : ℕ) : ∀ (c : Bool) (v : List Bool) (x : Ray),
    ell n (c::v) x = ell n [c] x+ell n v (g c x) := by
  induction n with
  | zero => intro c v x; simp [ell,Ex]; omega
  | succ n ih =>
    intro c v x
    rw [← co_tl x]
    generalize x 0 = i
    generalize tl x = u
    rw [g_co]
    cases c
    · change ell n (i::E (!i) v) u = ell n [i] u+ell n (E (!i) v) (g i u)
      exact ih _ _ _
    · change ell n (i::i::E (!i) v) u = ell n [i,i] u+ell n (E (!i) v) (g i (g i u))
      rw [ih,ih i (E (!i) v),ih i [i]]; omega

lemma ell_eq (n : ℕ) : ∀ y, (ell (n+1) [false] y : ℝ) = S (fun _ => 1) n y ∧
    (ell (n+1) [true] y : ℝ) = L (fun _ => 1) n y := by
  induction n with
  | zero =>
    intro y
    constructor
    · change ((1 : ℕ) : ℝ) = 1; norm_num
    · change ((2 : ℕ) : ℝ) = 1+1; norm_num
  | succ n ih =>
    intro y
    obtain ⟨u,rfl⟩ | ⟨u,rfl⟩ := split y
    · rw [Sf,Lf]
      refine ⟨(ih u).1,?_⟩
      change ((ell (n+1) [false,false] u : ℕ) : ℝ) = _
      rw [ell_cons]; push_cast; rw [(ih _).1,(ih _).1]
    · rw [St,Lt]
      refine ⟨(ih u).2,?_⟩
      change ((ell (n+1) [true,true] u : ℕ) : ℝ) = _
      rw [ell_cons]; push_cast; rw [(ih _).2,(ih _).2]

/-- S_n. -/
def Sx (n : ℕ) (x : Ray) : ℕ := ell n [false] x
lemma Lx_eq (n : ℕ) (y : Ray) : (Lx (n+1) y : ℝ) = L (fun _ => 1) n y := (ell_eq n y).2
lemma Sx_eq (n : ℕ) (y : Ray) : (Sx (n+1) y : ℝ) = S (fun _ => 1) n y := (ell_eq n y).1

/-- **Theorem 2** for the lengths. -/
theorem order (h : 2 ≤ n) (v : Ray) : Lx n (co false v) < Lx n (co true v) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' h
  have := good_one.order m v
  rw [← Lx_eq,← Lx_eq] at this
  exact_mod_cast this

/-- **Lemma 3** for the lengths. -/
theorem lemma_three (n : ℕ) (e : Ray) :
    Lx n e < Sx n e+Lx n (g false e)+Sx n (g true (g false e)) ∧
    Lx n e < Sx n e+Sx n (g false e)+Lx n (g false (g false e)) := by
  cases n with
  | zero => constructor <;> (change 1 < 1+1+1; norm_num)
  | succ n =>
    have := good_one.three n e
    simp only [← Lx_eq,← Sx_eq] at this
    exact_mod_cast this

/-- **Lemma 1** for the lengths. -/
theorem lemma_one (n : ℕ) (y : Ray) : Lx n (C (g true y)) = Lx n y ∧
    Sx n (C (g false y)) = Sx n y := by
  cases n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n =>
    have p := good_one.L_refl n y
    have q := good_one.S_refl n y
    rw [← Lx_eq,← Lx_eq] at p
    rw [← Sx_eq,← Sx_eq] at q
    exact ⟨by exact_mod_cast p,by exact_mod_cast q⟩

/-- **Lemma 4.** -/
theorem lemma_four (n : ℕ) (y : Ray) : Lx (n+1) y = Sx (n+1) y+Sx (n+1) (a y) := by
  have : (Lx (n+1) y : ℝ) = Sx (n+1) y+Sx (n+1) (a y) := by rw [Lx_eq,Sx_eq,Sx_eq]; rfl
  exact_mod_cast this

/-- **Lemma 2** for the lengths. -/
theorem lemma_two (n : ℕ) (w : Ray) : Lx (n+2) (co false (co true w)) ≤ Lx (n+1) (co true w) := by
  cases n with
  | zero =>
    change (Kol.FS.Ex 2 [true] _).length ≤ (Kol.FS.Ex 1 [true] _).length
    simp [Ex,co,E,val]
  | succ n =>
    have := good_one.lemma_two n w
    rw [← Lx_eq,← Lx_eq] at this
    exact_mod_cast this

end Kol.Lc
#print axioms Kol.Lc.order
#print axioms Kol.Lc.lemma_three
#print axioms Kol.Lc.lemma_one
#print axioms Kol.Lc.dd_dd
