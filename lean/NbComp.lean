import NbEn

/-!
# extreme-neighbours, the remark on comparable lengths (end of §5)

If the tiles with opposite columns have comparable lengths at every height, then infinitely many
unpaired heights force uniform balance. The note proves this in outline. Here comparable lengths give
comparable neighbours (`step`), so in every 13 letters of a row the poor half of a 22 holds a fixed
share of the length.
-/

namespace Kol.Nb
open List Kol.Lc Kol.Lc.Cut Kol.FS Kol.Oh Filter Topology

variable {θ R : ℝ} {n t : ℕ}

/-- (CR) with the factor R. -/
def Cmp (R : ℝ) : Prop := ∀ (t : ℕ) (w : Ray), M t [true] w ≤ R*M t [true] (C w)

/-- This is (CR) of local-comparison. -/
theorem cmp_iff : CR ↔ ∃ R : ℝ, Cmp R := by
  constructor
  · rintro ⟨Q,h⟩
    exact ⟨Q,fun t w => by
      have : (Lx t w : ℝ) ≤ (Q*Lx t (neg' w) : ℕ) := Nat.cast_le.2 (h t w)
      rw [Nat.cast_mul] at this; exact this⟩
  · rintro ⟨R,h⟩
    refine ⟨⌈R⌉₊,fun t w => ?_⟩
    have a := (h t w).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil R) (M_nonneg t _ _))
    have : (Lx t w : ℝ) ≤ (⌈R⌉₊*Lx t (neg' w) : ℕ) := by rw [Nat.cast_mul]; exact a
    exact Nat.cast_le.1 this

lemma M_tt (n : ℕ) (u : Ray) :
    M (n+1) [true] (co true u) = M n [true] u+M n [true] (Lc.g true u) :=
  M_app n [true] [true] u
lemma M_tf (n : ℕ) (u : Ray) :
    M (n+1) [true] (co false u) = M n [false] u+M n [false] (Lc.g false u) :=
  M_app n [false] [false] u
lemma M_f (n : ℕ) (a : Bool) (u : Ray) : M (n+1) [false] (co a u) = M n [a] u := by
  cases a <;> rfl
lemma M_ft : ∀ (n : ℕ) (y : Ray), M n [false] y ≤ M n [true] y
  | 0,y => le_of_eq (by simp [M,Ex])
  | n+1,y => by
    rw [← co_tl y,M_f]
    cases y 0
    · rw [M_tf]; exact le_add_of_nonneg_right (M_nonneg _ _ _)
    · rw [M_tt]; exact le_add_of_nonneg_right (M_nonneg _ _ _)
lemma M_ord (h : 2 ≤ n) (v : Ray) : M n [true] (co false v) ≤ M n [true] (co true v) :=
  Nat.cast_le.2 (order h v).le

section
variable (hR : Cmp R) (R1 : 1 ≤ R)
include hR

lemma two_step (t : ℕ) (y : Ray) : M t [true] (Lc.g true y) ≤ R*M t [true] y := by
  have a := hR t (Lc.g true y)
  have b : M t [true] (C (Lc.g true y)) = M t [true] y := by
    change ((ex t (C (Lc.g true y))).length : ℝ) = ((ex t y).length : ℝ)
    rw [ex_rev,length_reverse]
  rwa [b] at a

include R1

lemma one_step_t (h : 1 ≤ n) (u : Ray) :
    M (n+1) [true] (Lc.g false (co true u)) ≤ R*(1+R)*M (n+1) [true] (co true u) := by
  have e : Lc.g false (co true u) = co false (Lc.g true u) := g_co false true u
  rw [e]
  refine (M_ord (by omega) _).trans ?_
  rw [M_tt,M_tt]
  have a := two_step hR n u
  have b := two_step hR n (Lc.g true u)
  have c := mul_le_mul_of_nonneg_left a (by linarith : 0 ≤ R)
  have q := mul_nonneg (by nlinarith : 0 ≤ R*(1+R)) (M_nonneg n [true] (Lc.g true u))
  linarith

lemma one_step (h : 3 ≤ t) (y : Ray) :
    M t [true] (Lc.g false y) ≤ R*(1+R)^3*M t [true] y := by
  have R0 : 0 ≤ R := by linarith
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ t by omega)
  rw [← co_tl y]
  generalize tl y = u
  cases y 0
  · have e : Lc.g false (co false u) = co true (Lc.g false u) := g_co false false u
    rw [e,M_tt (m+1),M_tf (m+1)]
    have a := two_step hR (m+1) (Lc.g false u)
    have s1 := M_nonneg (m+1) [false] u
    have s2 := M_nonneg (m+1) [false] (Lc.g false u)
    have key : M (m+1) [true] (Lc.g false u) ≤ R*(1+R)^2*
        (M (m+1) [false] u+M (m+1) [false] (Lc.g false u)) := by
      have r1 : 0 ≤ R*(1+R)^2 := by positivity
      rw [← co_tl u] at s1 s2 ⊢
      generalize tl u = w at s1 s2 ⊢
      generalize u 0 = q at s1 s2 ⊢
      cases q
      · have e : Lc.g false (co false w) = co true (Lc.g false w) := g_co false false w
        rw [e] at s2 ⊢
        rw [M_tt m]
        rw [M_f] at s2 ⊢
        rw [M_f]
        rw [M_f] at s1
        have b := two_step hR m (Lc.g false w)
        have c : 1+R ≤ R*(1+R)^2 := by nlinarith [mul_nonneg R0 R0,mul_nonneg R0 (mul_nonneg R0 R0)]
        have c' := mul_le_mul_of_nonneg_right c s2
        have := mul_nonneg r1 s1
        linarith
      · have b := one_step_t hR R1 (show 1 ≤ m by omega) w
        rw [M_tt m] at b
        rw [M_f] at s1 ⊢
        have c := two_step hR m w
        have c' := mul_le_mul_of_nonneg_left c (by positivity : 0 ≤ R*(1+R))
        have := mul_nonneg r1 s2
        linarith
    have k := mul_le_mul_of_nonneg_left key (by linarith : 0 ≤ 1+R)
    linarith
  · refine (one_step_t hR R1 (show 1 ≤ m+1 by omega) u).trans
      (mul_le_mul_of_nonneg_right ?_ (M_nonneg _ _ _))
    have : 0 ≤ R*(1+R) := by positivity
    have : 1 ≤ (1+R)^2 := one_le_pow₀ (by linarith)
    calc R*(1+R) = R*(1+R)*1 := (mul_one _).symm
      _ ≤ R*(1+R)*(1+R)^2 := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring

/-- **Neighbouring tiles of a 2 are comparable**, across a letter 1 or a letter 2. -/
theorem step (h : 3 ≤ t) (c : Bool) (y : Ray) :
    M t [true] (Lc.g c y) ≤ R^3*(1+R)^3*M t [true] y ∧
    M t [true] y ≤ R^3*(1+R)^3*M t [true] (Lc.g c y) := by
  have R0 : 0 ≤ R := by linarith
  have up (y : Ray) : M t [true] (Lc.g c y) ≤ R*(1+R)^3*M t [true] y := by
    cases c
    · exact one_step hR R1 h y
    · refine (two_step hR t y).trans (mul_le_mul_of_nonneg_right ?_ (M_nonneg _ _ _))
      exact le_mul_of_one_le_right R0 (one_le_pow₀ (by linarith))
  constructor
  · refine (up y).trans (mul_le_mul_of_nonneg_right ?_ (M_nonneg _ _ _))
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc R = R*1 := (mul_one R).symm
      _ ≤ R*R^2 := mul_le_mul_of_nonneg_left (one_le_pow₀ R1) R0
      _ = R^3 := by ring
  · have a := hR t y
    have b := up (C (Lc.g c y))
    rw [g_C_g] at b
    have e := hR t (C (Lc.g c y))
    rw [C_C] at e
    have b' := mul_le_mul_of_nonneg_left b R0
    have e' := mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ R*(R*(1+R)^3))
    linarith

end

/-- The same along a word. -/
lemma steps {Q : ℝ} (Q1 : 1 ≤ Q) (hQ : ∀ c y, M t [true] (Lc.g c y) ≤ Q*M t [true] y ∧
    M t [true] y ≤ Q*M t [true] (Lc.g c y)) : ∀ (v : List Bool) (y : Ray),
    M t [true] y ≤ Q^v.length*M t [true] (cr v y) ∧
    M t v y ≤ v.length*Q^v.length*M t [true] y
  | [],y => by simp [cr,M_nil]
  | c::v,y => by
    have Q0 : 0 ≤ Q := by linarith
    obtain ⟨i,j⟩ := steps Q1 hQ v (Lc.g c y)
    obtain ⟨a,b⟩ := hQ c y
    have y0 := M_nonneg t [true] y
    constructor
    · refine b.trans ((mul_le_mul_of_nonneg_left i Q0).trans (le_of_eq ?_))
      change Q*(Q^v.length*M t [true] (cr v (Lc.g c y))) =
        Q^(v.length+1)*M t [true] (cr v (Lc.g c y))
      ring
    · rw [show c::v = [c]++v from rfl,M_app,length_append,length_singleton]
      have s : M t [c] y ≤ M t [true] y := by
        cases c
        · exact M_ft t y
        · exact le_rfl
      have p : 1 ≤ Q^(1+v.length) := one_le_pow₀ Q1
      have p' := mul_le_mul_of_nonneg_right p y0
      have a' := mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ (v.length : ℝ)*Q^v.length)
      have e : (v.length : ℝ)*Q^v.length*(Q*M t [true] y) =
        v.length*Q^(1+v.length)*M t [true] y := by ring
      rw [e] at a'
      change _+M t v (Lc.g c y) ≤ _
      push_cast
      linarith

/-- The distance of a row from the bias F, with A for every tile. -/
noncomputable def df (F A : ℝ) (t : ℕ) (v : List Bool) (y : Ray) : ℝ :=
  F*M t v y+A*v.length-Oh.D t v y
lemma df_app (F A : ℝ) (t : ℕ) (u v : List Bool) (y : Ray) :
    df F A t (u++v) y = df F A t u y+df F A t v (cr u y) := by
  unfold df; rw [M_app,D_app,length_append]; push_cast; ring
lemma df_nonneg {F A : ℝ} (h : ∀ a y, Oh.D t [a] y ≤ F*M t [a] y+A) :
    ∀ (v : List Bool) (y : Ray), 0 ≤ df F A t v y
  | [],y => by simp [df,M_nil,D_nil]
  | c::v,y => by
    rw [show c::v = [c]++v from rfl,df_app]
    refine add_nonneg ?_ (df_nonneg h v _)
    unfold df; rw [length_singleton]; push_cast; linarith [h c y]

/-- 13 letters contain a 22, and its poor half holds a fixed share. -/
lemma block {F A g Q : ℝ} (Q1 : 1 ≤ Q) (hQ : ∀ c y, M t [true] (Lc.g c y) ≤ Q*M t [true] y ∧
    M t [true] y ≤ Q*M t [true] (Lc.g c y)) (h : ∀ a y, Oh.D t [a] y ≤ F*M t [a] y+A)
    (A0 : 0 ≤ A) (g0 : 0 ≤ g) (dp : 0 < θ*del t) (hg : θ*del t ≤ F-g) (hp : ¬Pair θ t)
    {v : List Bool} (sv : DB.Smooth v) (hv : v.length = 13) (y : Ray) :
    g/(13*Q^26)*M t v y ≤ df F A t v y := by
  have Q0 : 0 < Q := by linarith
  have gv := mem_gr sv
  rw [hv] at gv
  obtain ⟨a,b,hab⟩ := grid _ gv
  have nn := df_nonneg h
  have poor (z : Ray) (hz : Poor θ t z) : g*M t [true] z ≤ df F A t [true] z := by
    have e : Oh.D t [true] z = psi t z*M t [true] z := d_ex t z
    have := mul_le_mul_of_nonneg_right (hz.le.trans hg) (M_nonneg t [true] z)
    unfold df; rw [e,length_singleton]; push_cast; linarith
  have key : ∃ p : List Bool, p.length ≤ 13 ∧ g*M t [true] (cr p y) ≤ df F A t v y := by
    have la : a.length+2+b.length = 13 := by
      rw [← hv,← hab]; simp only [length_append,length_cons,length_nil]
    have s : df F A t v y = df F A t a y+df F A t [true] (cr a y)+
        df F A t [true] (cr (a++[true]) y)+df F A t b (cr (a++[true,true]) y) := by
      rw [← hab,df_app,df_app,show [true,true] = [true]++[true] from rfl,df_app,cr_append a [true]]
      ring
    have n1 := nn a y
    have n2 := nn [true] (cr a y)
    have n3 := nn [true] (cr (a++[true]) y)
    have n4 := nn b (cr (a++[true,true]) y)
    obtain k | k := one_poor dp hp (cr a y)
    · exact ⟨a,by omega,by linarith [poor _ k]⟩
    · refine ⟨a++[true],by rw [length_append,length_singleton]; omega,?_⟩
      have e : cr (a++[true]) y = Lc.g true (cr a y) := by rw [cr_append]; rfl
      rw [← e] at k
      linarith [poor _ k]
  obtain ⟨p,lp,hp'⟩ := key
  have i := (steps Q1 hQ p y).1
  have j := (steps Q1 hQ v y).2
  rw [hv] at j; push_cast at j
  have zz := M_nonneg t [true] (cr p y)
  have i' := i.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ Q1 lp) zz)
  have j' := j.trans (mul_le_mul_of_nonneg_left i' (by positivity))
  refine le_trans ?_ hp'
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_left j' g0
  refine this.trans (le_of_eq ?_)
  ring

/-- The same for a long row, up to fewer than 13 letters. -/
lemma blocks {F A k B : ℝ} (k0 : 0 ≤ k) (nn : ∀ v y, 0 ≤ df F A t v y)
    (hB : ∀ (v : List Bool) y, v.length < 13 → M t v y ≤ B)
    (one : ∀ v, DB.Smooth v → v.length = 13 → ∀ y, k*M t v y ≤ df F A t v y) (l : ℕ) :
    ∀ (v : List Bool) (y : Ray), v.length ≤ l → DB.Smooth v → k*(M t v y-B) ≤ df F A t v y := by
  induction l with
  | zero =>
    intro v y h _
    exact (mul_nonpos_of_nonneg_of_nonpos k0 (by linarith [hB v y (by omega)])).trans (nn v y)
  | succ l ih =>
    intro v y h hv
    obtain q | q := lt_or_ge v.length 13
    · exact (mul_nonpos_of_nonneg_of_nonpos k0 (by linarith [hB v y q])).trans (nn v y)
    · have e := take_append_drop 13 v
      have a := one (v.take 13) (DB.smooth_infix (take_prefix _ _).isInfix hv)
        (by rw [length_take]; omega) y
      have r := ih (v.drop 13) (cr (v.take 13) y) (by rw [length_drop]; omega)
        (DB.smooth_infix (drop_suffix _ _).isInfix hv)
      rw [← e,M_app,df_app]
      linarith

/-- **The remark of §5**: under (CR), infinitely many unpaired heights for one θ give uniform
balance. -/
theorem remark_five (hc : CR) (h0 : 0 < θ) (h1 : θ < 1) (hU : ∃ᶠ h in atTop, ¬Pair θ h) :
    DX = 0 := by
  by_contra hd
  have d0 : 0 < DX := lt_of_le_of_ne DX_nonneg (Ne.symm hd)
  obtain ⟨R',hR'⟩ := cmp_iff.1 hc
  obtain ⟨R,R1,hR⟩ : ∃ R : ℝ, 1 ≤ R ∧ Cmp R := ⟨max R' 1,le_max_right _ _,fun t w =>
    (hR' t w).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (M_nonneg _ _ _))⟩
  obtain ⟨Q,hQ⟩ : ∃ Q : ℝ, Q = R^3*(1+R)^3 := ⟨_,rfl⟩
  have Q1 : 1 ≤ Q := by
    rw [hQ]; exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ R1) (one_le_pow₀ (by linarith))
  obtain ⟨g,hg⟩ : ∃ g : ℝ, g = (1-θ)*DX := ⟨_,rfl⟩
  have g0 : 0 < g := by rw [hg]; exact mul_pos (by linarith) d0
  obtain ⟨k,hk⟩ : ∃ k : ℝ, k = g/(13*Q^26) := ⟨_,rfl⟩
  have k0 : 0 < k := by rw [hk]; positivity
  have e0 : 0 < k/8 := by positivity
  obtain ⟨A,hA⟩ := long_words (show DX < DX+k/8 by linarith)
  have hC : ∀ u, DB.Smooth u → (d u : ℝ) ≤ (DX+k/8)*u.length+A := fun u hu => by
    have q := mul_nonneg (add_pos d0 e0).le (Nat.cast_nonneg (α := ℝ) u.length)
    obtain k | k := le_total A u.length
    · linarith [(abs_le.1 (hA u hu k)).2,Nat.cast_nonneg (α := ℝ) A]
    · linarith [(abs_le.1 (DZ.Ray.abs_dR u)).2,(Nat.cast_le (α := ℝ)).2 k]
  have A0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  obtain ⟨Cp,G⟩ := gr_hand
  obtain ⟨H2,hH2⟩ := pow_unbounded_of_one_lt (10*A/k) (show (1 : ℝ) < 1.4766 by norm_num)
  obtain ⟨t,ht,h3,hdel,hH⟩ := (hU.and_eventually ((eventually_ge_atTop 3).and
    ((del_ev (show DX < DX+k/8 by linarith)).and (eventually_ge_atTop H2)))).exists
  have dp : 0 < θ*del t := mul_pos h0 (by have := corollary_three_c hd h3; linarith)
  have hg' : θ*del t ≤ DX+k/8-g := by
    have a := mul_le_mul_of_nonneg_left hdel h0.le
    have b := mul_le_mul_of_nonneg_right h1.le e0.le
    rw [hg]; linarith
  have lt : A ≤ k/10*1.4766^t := by
    have a := hH2.le.trans (pow_le_pow_right₀ (by norm_num) hH)
    rw [div_le_iff₀ k0] at a; linarith
  have tD (a : Bool) (y : Ray) : Oh.D t [a] y ≤ (DX+k/8)*M t [a] y+A :=
    hC _ (smooth_Ex (smooth_one a) t y)
  have bl := blocks (t := t) (B := 13*2^t) k0.le (df_nonneg tD) (fun v y hv => by
    refine (M_le t v y).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact_mod_cast hv.le) (fun v sv hv y => by
      rw [hk]
      rw [hk] at tD hg'
      exact block Q1 (fun c y => by rw [hQ]; exact step hR R1 h3 c y) tD A0 g0.le dp hg' ht sv hv y)
  obtain ⟨N1,low⟩ := G.grow (by norm_num) t
    (show 4/5*(1.4766 : ℝ)^t < 1.4766^t by linarith [pow_pos (show (0 : ℝ) < 1.4766 by norm_num) t])
  obtain ⟨N,hN⟩ := tall (max (max 1 (8*(13*2^t)+1)) (N1 : ℝ))
  obtain ⟨T,hT,x,hx⟩ := high e0 (N+t)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show t ≤ T by omega)
  have hm := hN m (by omega) x
  simp only [max_le_iff] at hm
  obtain ⟨⟨_,hm1⟩,hm2⟩ := hm
  have sv : DB.Smooth (ex m x) := smooth_Ex (smooth_one true) m x
  have eT : ex (m+t) x = Ex t (ex m x) (sh m x) := Ex_add m t [true] x
  have eD : Oh.D t (ex m x) (sh m x) = psi (m+t) x*M t (ex m x) (sh m x) := by
    unfold Oh.D M; rw [← eT]; exact d_ex _ _
  have b := bl _ (ex m x) (sh m x) le_rfl sv
  have lo := low (ex m x) sv (Nat.cast_le.1 hm2) (sh m x)
  have ge := M_ge (ex m x) (sh m x) t
  unfold df at b
  rw [eD] at b
  have M0 : 0 ≤ M t (ex m x) (sh m x) := M_nonneg _ _ _
  have p := mul_le_mul_of_nonneg_right hx.le M0
  have q := mul_le_mul_of_nonneg_right lt (Nat.cast_nonneg (α := ℝ) (ex m x).length)
  have r := mul_le_mul_of_nonneg_left lo k0.le
  have s := mul_le_mul_of_nonneg_left (hm1.trans ge) k0.le
  have u := mul_pos k0 (show (0 : ℝ) < M t (ex m x) (sh m x) by
    have : (0 : ℝ) ≤ 8*(13*2^t) := by positivity
    linarith)
  linarith

end Kol.Nb
#print axioms Kol.Nb.remark_five
