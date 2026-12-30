import LcTen

/-!
# one-height: tiles, Lemma 1, Lemma 2 and Theorem 1

* `del m` is δ_m: the largest |#2-#1|/length over the m-tiles. The m-tile with first letters y is
  `ex m y`; it depends only on the first m letters of the ray y.
* `Tl k w`: w is a k-tile, that is w ∈ W_k. `W_two`, `W_three` are the two lists.
* `D n w y`, `M n w y`: discrepancy and length of the word below w, n levels down, with the first
  letters y at the cut to the left of w.
-/

namespace Kol.Oh
open List Kol.Lc Kol.Lc.Cut Kol.FS

/-- δ_m. -/
noncomputable def del (m : ℕ) : ℝ := ⨆ y : Ray, |psi m y|

lemma psi_del (m : ℕ) (y : Ray) : |psi m y| ≤ del m :=
  le_ciSup (f := fun y : Ray => |psi m y|) ⟨1,by rintro _ ⟨y,rfl⟩; exact abs_psi m y⟩ y
lemma del_le {m : ℕ} {c : ℝ} (h : ∀ y, |psi m y| ≤ c) : del m ≤ c := ciSup_le h
lemma del_nonneg (m : ℕ) : 0 ≤ del m := (abs_nonneg _).trans (psi_del m fun _ => true)
lemma del_le_one (m : ℕ) : del m ≤ 1 := del_le (abs_psi m)

/-- Discrepancy of the word below w. -/
noncomputable def D (n : ℕ) (w : List Bool) (y : Ray) : ℝ := (d (Ex n w y) : ℝ)
/-- Length of the word below w. -/
noncomputable def M (n : ℕ) (w : List Bool) (y : Ray) : ℝ := ((Ex n w y).length : ℝ)

variable {n k m : ℕ} {w v u : List Bool} {y z : Ray}

lemma D_app (n : ℕ) (u v : List Bool) (y : Ray) : D n (u++v) y = D n u y+D n v (cr u y) := by
  unfold D; rw [Ex_append,d_append]; push_cast; rfl
lemma M_app (n : ℕ) (u v : List Bool) (y : Ray) : M n (u++v) y = M n u y+M n v (cr u y) := by
  unfold M; rw [Ex_append,length_append]; push_cast; rfl
lemma M_nonneg (n : ℕ) (w : List Bool) (y : Ray) : 0 ≤ M n w y := Nat.cast_nonneg _
lemma D_nil (n : ℕ) (y : Ray) : D n [] y = 0 := by unfold D; rw [Ex_nil]; simp [d]
lemma M_nil (n : ℕ) (y : Ray) : M n [] y = 0 := by unfold M; rw [Ex_nil]; simp
lemma D_le_M (n : ℕ) (w : List Bool) (y : Ray) : |D n w y| ≤ M n w y := DZ.Ray.abs_dR _
lemma M_one (n : ℕ) (c : Bool) (y : Ray) : M n [c] y ≤ 2^n := by
  unfold M; exact_mod_cast len_le n c y
lemma M_le (n : ℕ) : ∀ (w : List Bool) (y : Ray), M n w y ≤ w.length*2^n
  | [],y => by simp [M_nil]
  | c::w,y => by
    rw [show c::w = [c]++w from rfl,M_app]
    have a := M_one n c y
    have b := M_le n w (cr [c] y)
    rw [length_append,length_singleton]; push_cast; linarith

/-! ### Tiles -/

/-- The letters z in front of the ray y. -/
def jn : List Bool → Ray → Ray
  | [],y => y
  | c::z,y => co c (jn z y)

/-- w is a k-tile. -/
def Tl (k : ℕ) (w : List Bool) : Prop := ∃ z : List Bool, z.length = k ∧ Wf [true] z = w

lemma Ex_jn (n : ℕ) (y : Ray) : ∀ (z v : List Bool), Ex (z.length+n) v (jn z y) = Ex n (Wf v z) y
  | [],v => by rw [length_nil,Nat.zero_add]; rfl
  | c::z,v => by
    rw [length_cons,Nat.add_right_comm]; exact Ex_jn n y z (E c v)

/-- **The Principle**: the word below a k-tile is a (k+n)-tile. -/
theorem principle (h : Tl k w) (n : ℕ) (y : Ray) : ∃ z, Ex n w y = ex (k+n) z := by
  obtain ⟨z,rfl,rfl⟩ := h; exact ⟨_,(Ex_jn n y z _).symm⟩

theorem tl_bound (h : Tl k w) (n : ℕ) (y : Ray) : |D n w y| ≤ del (k+n)*M n w y := by
  obtain ⟨z,e⟩ := principle h n y
  unfold D M
  rw [e,d_ex,abs_mul,Nat.abs_cast]
  exact mul_le_mul_of_nonneg_right (psi_del _ _) (Nat.cast_nonneg _)

/-- The 2-tiles are 12, 21, 1122 and 2211. -/
theorem W_two : Tl 2 w ↔ w ∈ [[false,true],[true,false],[false,false,true,true],
    [true,true,false,false]] := by
  constructor
  · rintro ⟨z,h,rfl⟩
    match z,h with
    | [a,b],_ => revert a b; decide
  · simp only [mem_cons,not_mem_nil,or_false]
    rintro (rfl | rfl | rfl | rfl)
    exacts [⟨[false,false],rfl,rfl⟩,⟨[false,true],rfl,rfl⟩,⟨[true,false],rfl,rfl⟩,
      ⟨[true,true],rfl,rfl⟩]

/-- The 3-tiles are 112, 122, 211, 221, 121122, 212211, 112212 and 221121. -/
theorem W_three : Tl 3 w ↔ w ∈ [[false,false,true],[false,true,true],[true,false,false],
    [true,true,false],[false,true,false,false,true,true],[true,false,true,true,false,false],
    [false,false,true,true,false,true],[true,true,false,false,true,false]] := by
  constructor
  · rintro ⟨z,h,rfl⟩
    match z,h with
    | [a,b,c],_ => revert a b c; decide
  · intro h
    have : ∀ w ∈ [[false,false,true],[false,true,true],[true,false,false],
        [true,true,false],[false,true,false,false,true,true],[true,false,true,true,false,false],
        [false,false,true,true,false,true],[true,true,false,false,true,false]],
        ∃ a b c, Wf [true] [a,b,c] = w := by decide
    obtain ⟨a,b,c,e⟩ := this w h
    exact ⟨_,rfl,e⟩

/-! ### Lemma 1 -/

lemma SL (n : ℕ) (y : Ray) : Sx n y ≤ Lx n y := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    have := good_one.toMass.S_lt_L n y
    rw [← Sx_eq,← Lx_eq] at this; exact_mod_cast this.le

/-- **Lemma 1.** -/
theorem lemma_one (n : ℕ) (y : Ray) (h : w.length = 3) (h' : w ≠ [false,false,false]) :
    M n [false] y ≤ M n [true] y ∧ M n [true] y ≤ M n w y := by
  refine ⟨Nat.cast_le.2 (SL n y),?_⟩
  have L := lemma_three n y
  suffices ell n [true] y ≤ ell n w y from Nat.cast_le.2 this
  match w,h with
  | [a,b,c],_ =>
    have e : ell n [a,b,c] y = ell n [a] y+(ell n [b] (Lc.g a y)+ell n [c] (Lc.g b (Lc.g a y))) := by
      rw [ell_cons,ell_cons n b]
    rw [e]
    have s := SL n (Lc.g true (Lc.g false y))
    unfold Lx Sx at *
    cases a <;> cases b <;> cases c <;> first | omega | exact absurd rfl h'

/-! ### Lemma 2 -/

/-- 121 beside 121de, on the right. -/
theorem lemma_two_a (n : ℕ) (y : Ray) {a b : Bool} (h : [false,a,b] ≠ [false,false,false]) :
    |D n [false,true,false] y| ≤ del (3+n)*(M n [false,true,false] y+
      2*M n [false,true,false,a,b] (cr [false,true,false] y)) := by
  set y' := cr [false,true,false] y with hy
  have t1 := tl_bound (W_three.2 (by decide : [false,true,false,false,true,true] ∈ _)) n y
  have t2 := tl_bound (W_three.2 (by decide : [false,true,true] ∈ _)) n y'
  rw [show [false,true,false,false,true,true] = [false,true,false]++[false,true,true] from rfl,
    D_app,M_app,← hy] at t1
  have V : M n [false,true,true] y' ≤ M n [false,true,false,a,b] y' := by
    rw [show [false,true,true] = [false,true]++[true] from rfl,
      show [false,true,false,a,b] = [false,true]++[false,a,b] from rfl,M_app,M_app]
    linarith [(lemma_one n (cr [false,true] y') (w := [false,a,b]) rfl h).2]
  have := mul_le_mul_of_nonneg_left V (del_nonneg (3+n))
  have := abs_le.1 t1
  have := abs_le.1 t2
  rw [abs_le]; constructor <;> linarith

/-- 212 beside 212, on the right. -/
theorem lemma_two_b (n : ℕ) (y : Ray) :
    |D n [true,false,true] y| ≤ del (3+n)*(M n [true,false,true] y+
      2*M n [true,false,true] (cr [true,false,true] y)) := by
  set y' := cr [true,false,true] y with hy
  have t1 := tl_bound (W_three.2 (by decide : [true,false,true,true,false,false] ∈ _)) n y
  have t2 := tl_bound (W_three.2 (by decide : [true,false,false] ∈ _)) n y'
  rw [show [true,false,true,true,false,false] = [true,false,true]++[true,false,false] from rfl,
    D_app,M_app,← hy] at t1
  have V : M n [true,false,false] y' ≤ M n [true,false,true] y' := by
    rw [show [true,false,false] = [true,false]++[false] from rfl,
      show [true,false,true] = [true,false]++[true] from rfl,M_app,M_app]
    linarith [(lemma_one n (cr [true,false] y') (w := [true,true,true]) rfl (by decide)).1]
  have := mul_le_mul_of_nonneg_left V (del_nonneg (3+n))
  have := abs_le.1 t1
  have := abs_le.1 t2
  rw [abs_le]; constructor <;> linarith

lemma cr_rev : ∀ (v : List Bool) (y : Ray), cr v.reverse (C (cr v y)) = C y
  | [],y => rfl
  | c::v,y => by
    rw [reverse_cons,cr_append,show cr (c::v) y = cr v (Lc.g c y) from rfl,cr_rev v]
    exact g_C_g c y

lemma D_rev (n : ℕ) (v : List Bool) (y : Ray) : D n v.reverse (C (cr v y)) = D n v y := by
  unfold D; rw [Ex_rev]; simp [d]
lemma M_rev (n : ℕ) (v : List Bool) (y : Ray) : M n v.reverse (C (cr v y)) = M n v y := by
  unfold M; rw [Ex_rev,length_reverse]

/-- 121 beside ed121, on the left. -/
theorem lemma_two_a' (n : ℕ) (y : Ray) {a b : Bool} (h : [false,a,b] ≠ [false,false,false]) :
    |D n [false,true,false] (cr [b,a,false,true,false] y)| ≤ del (3+n)*
      (M n [false,true,false] (cr [b,a,false,true,false] y)+
        2*M n [b,a,false,true,false] y) := by
  set y' := cr [b,a,false,true,false] y with hy
  have h1 := lemma_two_a n (C (cr [false,true,false] y')) h
  have e1 := D_rev n [false,true,false] y'
  have e2 := M_rev n [false,true,false] y'
  have e3 := M_rev n [b,a,false,true,false] y
  have e4 := cr_rev [false,true,false] y'
  change cr [false,true,false] _ = _ at e4
  change D n [false,true,false] _ = _ at e1
  change M n [false,true,false] _ = _ at e2
  change M n [false,true,false,a,b] _ = _ at e3
  rw [e4,e1,e2,hy,e3,← hy] at h1
  exact h1

/-- 212 beside 212, on the left. -/
theorem lemma_two_b' (n : ℕ) (y : Ray) :
    |D n [true,false,true] (cr [true,false,true] y)| ≤ del (3+n)*
      (M n [true,false,true] (cr [true,false,true] y)+2*M n [true,false,true] y) := by
  set y' := cr [true,false,true] y with hy
  have h1 := lemma_two_b n (C (cr [true,false,true] y'))
  have e1 := D_rev n [true,false,true] y'
  have e2 := M_rev n [true,false,true] y'
  have e3 := M_rev n [true,false,true] y
  have e4 := cr_rev [true,false,true] y'
  change cr [true,false,true] _ = _ at e4
  change D n [true,false,true] _ = _ at e1
  change M n [true,false,true] _ = _ at e2
  change M n [true,false,true] _ = _ at e3
  rw [e4,e1,e2,hy,e3,← hy] at h1
  exact h1

/-! ### From a smooth word to a row n levels above -/

theorem above {u : List Bool} (h : DB.Smooth u) (n : ℕ) : (u.length : ℝ) ≤ 2^n ∨
    ∃ v z, DB.Smooth v ∧ M n v z ≤ u.length ∧ |(d u : ℝ)| ≤ |D n v z|+2*2^n := by
  obtain ⟨T,c,x,hx⟩ := tile h
  by_cases hT : T < n
  · left
    have := (hx.length_le.trans (len_le T c x)).trans (Nat.pow_le_pow_right two_pos hT.le)
    exact_mod_cast this
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 hT)
  rw [Ex_add] at hx
  obtain ⟨b,z,hb⟩ | ⟨v1,v,v2,A,B,a',b,z,z',e,rfl,hA,hB⟩ := cover n _ u _ hx
  · left; exact_mod_cast hb.length_le.trans (len_le n b z)
  right
  have hv : DB.Smooth v := DB.smooth_infix ⟨v1,v2,e.symm⟩ (smooth_Ex (smooth_one c) a x)
  refine ⟨v,cr v1 (sh a x),hv,?_,?_⟩
  · unfold M; rw [length_append,length_append]; push_cast
    linarith [Nat.cast_nonneg (α := ℝ) A.length,Nat.cast_nonneg (α := ℝ) B.length]
  · have a1 : (A.length : ℝ) ≤ 2^n := by exact_mod_cast hA.length_le.trans (len_le n _ _)
    have b1 : (B.length : ℝ) ≤ 2^n := by exact_mod_cast hB.length_le.trans (len_le n _ _)
    have a2 := abs_le.1 (DZ.Ray.abs_dR A)
    have b2 := abs_le.1 (DZ.Ray.abs_dR B)
    rw [d_append,d_append]; push_cast
    have := abs_le.1 (le_refl |D n v (cr v1 (sh a x))|)
    change |(d A : ℝ)+D n v (cr v1 (sh a x))+d B| ≤ _
    rw [abs_le]; constructor <;> linarith

/-! ### Theorem 1 -/

lemma no_three (a : Bool) (h : DB.Smooth (a::a::a::w)) : False := by
  have := (DB.smooth_infix (u := [a,a,a]) ⟨[],w,rfl⟩ h) 0
  revert this; cases a <;> decide

/-- Cutting a word into tiles of the heights 2 and 3. -/
lemma greedy (n : ℕ) {c : ℝ} (h2 : del (2+n) ≤ c) (h3 : del (3+n) ≤ c) : ∀ (l : ℕ) (v : List Bool)
    (y : Ray), v.length ≤ l → DB.Smooth v → |D n v y| ≤ c*M n v y+2*2^n := by
  have c0 := (del_nonneg _).trans h2
  have p : (0 : ℝ) < 2^n := by positivity
  have short (v : List Bool) (y : Ray) (h : v.length ≤ 2) : |D n v y| ≤ c*M n v y+2*2^n := by
    have a := (D_le_M n v y).trans (M_le n v y)
    have : (v.length : ℝ) ≤ 2 := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_right this p.le
    have := mul_nonneg c0 (M_nonneg n v y)
    linarith
  have step {k : ℕ} (t v : List Bool) (y : Ray) (ht : Tl k t) (hk : del (k+n) ≤ c)
      (h : |D n v (cr t y)| ≤ c*M n v (cr t y)+2*2^n) :
      |D n (t++v) y| ≤ c*M n (t++v) y+2*2^n := by
    have a := (tl_bound ht n y).trans (mul_le_mul_of_nonneg_right hk (M_nonneg n t y))
    rw [D_app,M_app]
    have := abs_add_le (D n t y) (D n v (cr t y))
    linarith
  intro l
  induction l with
  | zero => intro v y h _; exact short v y (by omega)
  | succ l ih =>
    intro v y h hv
    match v,h,hv with
    | [],h,_ => exact short _ y (by simp)
    | [a],h,_ => exact short _ y (by simp)
    | [a,b],h,_ => exact short _ y (by simp)
    | a::b::e::v,h,hv =>
      simp only [length_cons] at h
      by_cases g1 : a = b
      · subst g1
        have g2 : e = !a := by
          by_contra g
          have : e = a := by revert g; cases a <;> cases e <;> decide
          subst this; exact no_three _ hv
        subst g2
        refine step [a,a,!a] v y (k := 3) (W_three.2 (by cases a <;> decide)) h3
          (ih v _ (by omega) (DB.smooth_infix ⟨[a,a,!a],[],by simp⟩ hv))
      · obtain rfl : b = !a := by revert g1; cases a <;> cases b <;> decide
        refine step [a,!a] (e::v) y (k := 2) (W_two.2 (by cases a <;> decide)) h2
          (ih _ _ (by simp only [length_cons]; omega) (DB.smooth_infix ⟨[a,!a],[],by simp⟩ hv))

/-- **Theorem 1 (two heights).** -/
theorem theorem_one (hm : 2 ≤ m) (hu : DB.Smooth u) :
    |(d u : ℝ)| ≤ max (del m) (del (m+1))*u.length+2^m := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hm
  set c := max (del (2+n)) (del (2+n+1))
  have h2 : del (2+n) ≤ c := le_max_left _ _
  have h3 : del (3+n) ≤ c := by rw [show 3+n = 2+n+1 by omega]; exact le_max_right _ _
  have c0 := (del_nonneg _).trans h2
  have p : (0 : ℝ) < 2^n := by positivity
  have e : (2 : ℝ)^(2+n) = 4*2^n := by rw [pow_add]; norm_num
  rw [e]
  have q := mul_nonneg c0 (Nat.cast_nonneg (α := ℝ) u.length)
  obtain h | ⟨v,z,hv,h1,h4⟩ := above hu n
  · linarith [DZ.Ray.abs_dR u]
  · linarith [greedy n h2 h3 _ v z le_rfl hv,mul_le_mul_of_nonneg_left h1 c0]

lemma pairs (n : ℕ) {c : ℝ} (h1 : del (1+n) ≤ c) (h2 : del (2+n) ≤ c) : ∀ (v : List Bool)
    (y : Ray), |D n v y| ≤ c*M n v y+2^n
  | [],y => by simp [D_nil,M_nil]
  | [a],y => by
    have := (D_le_M n [a] y).trans (M_one n a y)
    have := mul_nonneg ((del_nonneg _).trans h1) (M_nonneg n [a] y)
    linarith
  | a::b::v,y => by
    have ih := pairs n h1 h2 v (cr [a,b] y)
    have t : |D n [a,b] y| ≤ c*M n [a,b] y := by
      by_cases g : a = b
      · subst g
        exact (tl_bound (k := 1) ⟨[a],rfl,by cases a <;> rfl⟩ n y).trans
          (mul_le_mul_of_nonneg_right h1 (M_nonneg _ _ _))
      · exact (tl_bound (W_two.2 (by revert g; cases a <;> cases b <;> decide)) n y).trans
          (mul_le_mul_of_nonneg_right h2 (M_nonneg _ _ _))
    rw [show a::b::v = [a,b]++v from rfl,D_app,M_app]
    have := abs_add_le (D n [a,b] y) (D n v (cr [a,b] y))
    linarith

/-- The variant after Theorem 1, for every m ≥ 1. -/
theorem variant (n : ℕ) (hu : DB.Smooth u) :
    |(d u : ℝ)| ≤ max (del (n+1)) (del (n+2))*u.length+3*2^n := by
  set c := max (del (n+1)) (del (n+2))
  have h1 : del (1+n) ≤ c := by rw [Nat.add_comm]; exact le_max_left _ _
  have h2 : del (2+n) ≤ c := by rw [Nat.add_comm]; exact le_max_right _ _
  have c0 := (del_nonneg _).trans h1
  have p : (0 : ℝ) < 2^n := by positivity
  have q := mul_nonneg c0 (Nat.cast_nonneg (α := ℝ) u.length)
  obtain h | ⟨v,z,-,h3,h4⟩ := above hu n
  · linarith [DZ.Ray.abs_dR u]
  · linarith [pairs n h1 h2 v z,mul_le_mul_of_nonneg_left h3 c0]

end Kol.Oh
#print axioms Kol.Oh.theorem_one
#print axioms Kol.Oh.variant
#print axioms Kol.Oh.lemma_two_a'
#print axioms Kol.Oh.lemma_two_b'
