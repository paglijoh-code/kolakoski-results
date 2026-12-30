import NbBase

/-!
# extreme-neighbours, Lemma 2 and the finite form of the counting argument

`kp θ H j a y` counts the tiles of height H below a tile of height H+j that lie in no poor tile of a
height between H and H+j. `kp_le` is the count of Lemma 2, `mass` the loss of bias in poor tiles.
-/

namespace Kol.Nb
open List Kol.Lc Kol.Lc.Cut Kol.FS Kol.Oh Filter Topology

variable {θ : ℝ} {H j h m n : ℕ} {c w y z : Ray} {u v : List Bool}

lemma rho_ex : ∃ r : ℝ, r ∈ Set.Icc (1.3247179 : ℝ) 1.324718 ∧ r^3-r = 1 := by
  have c : ContinuousOn (fun r : ℝ => r^3-r) (Set.Icc 1.3247179 1.324718) := by fun_prop
  exact intermediate_value_Icc (by norm_num) c ⟨by norm_num,by norm_num⟩

/-- ρ = 1.3247179…, the real root of ρ³ = ρ+1. -/
noncomputable def rho : ℝ := rho_ex.choose
lemma rho_low : 1.3247179 ≤ rho := rho_ex.choose_spec.1.1
lemma rho_high : rho ≤ 1.324718 := rho_ex.choose_spec.1.2
theorem rho_eq : rho^3 = rho+1 := by linarith [show rho^3-rho = 1 from rho_ex.choose_spec.2]
/-- It is the only real root. -/
theorem rho_unique {r : ℝ} (e : r^3 = r+1) : r = rho := by
  have : (r-rho)*(r^2+r*rho+rho^2-1) = 0 := by linear_combination e-rho_eq
  obtain k | k := mul_eq_zero.1 this
  · linarith
  · nlinarith [sq_nonneg (r+rho/2),rho_low]
lemma rho_pos : 0 < rho := by linarith [rho_low]
/-- σ = 2/ρ. -/
noncomputable def sig : ℝ := 2/rho
lemma sig_one : 1 < sig := by
  unfold sig; rw [lt_div_iff₀ rho_pos]; linarith [rho_high]
lemma rho_sig : rho*sig = 2 := by unfold sig; field_simp [rho_pos.ne']

/-- The tile of a letter 2 is poor: its bias is less than θf_h. -/
def Poor (θ : ℝ) (h : ℕ) (y : Ray) : Prop := psi h y < θ*del h

/-- Sum of f over the letters of a word, with the first letters y at the cut to its left. -/
def ext (f : Bool → Ray → ℝ) : List Bool → Ray → ℝ
  | [],_ => 0
  | a::v,y => f a y+ext f v (Lc.g a y)

open Classical in
/-- The number of tiles of height H below, outside all poor tiles of the heights H, …, H+j. -/
noncomputable def kp (θ : ℝ) (H : ℕ) : ℕ → Bool → Ray → ℝ
  | 0,a,y => if a = true ∧ Poor θ H y then 0 else 1
  | j+1,a,y => if a = true ∧ Poor θ (H+j+1) y then 0 else ext (kp θ H j) (E (y 0) [a]) (tl y)

open Classical in
/-- The number of paired heights h with H ≤ h < H+n. -/
noncomputable def pc (θ : ℝ) (H n : ℕ) : ℕ := ((Finset.range n).filter fun i => Pair θ (H+i)).card

lemma pc_succ (θ : ℝ) (H n : ℕ) [Decidable (Pair θ (H+n))] :
    pc θ H (n+1) = pc θ H n+if Pair θ (H+n) then 1 else 0 := by
  classical
  unfold pc
  rw [Finset.range_add_one,Finset.filter_insert]
  split_ifs with p
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl
lemma pc_mono (θ : ℝ) (H n : ℕ) : pc θ H n ≤ pc θ H (n+1) := by
  classical rw [pc_succ]; exact Nat.le_add_right _ _

lemma ext_nonneg {f : Bool → Ray → ℝ} (h : ∀ a y, 0 ≤ f a y) : ∀ v y, 0 ≤ ext f v y
  | [],_ => le_rfl
  | a::v,y => add_nonneg (h a y) (ext_nonneg h v _)
lemma kp_nonneg (θ : ℝ) (H : ℕ) : ∀ j a y, 0 ≤ kp θ H j a y
  | 0,a,y => by unfold kp; split_ifs <;> norm_num
  | j+1,a,y => by
    unfold kp; split_ifs
    · exact le_rfl
    · exact ext_nonneg (kp_nonneg θ H j) _ _
lemma kp_zero (a : Bool) (y : Ray) : kp θ H 0 a y ≤ 1 := by unfold kp; split_ifs <;> norm_num

lemma kp_one (y : Ray) : kp θ H (j+1) false y = kp θ H j (y 0) (tl y) := by
  have : kp θ H (j+1) false y = ext (kp θ H j) (E (y 0) [false]) (tl y) := by
    conv_lhs => unfold kp
    exact ite_eq_right (by simp)
  rw [this]
  change ext (kp θ H j) [y 0] (tl y) = _
  simp [ext]
lemma kp_two (y : Ray) : kp θ H (j+1) true y ≤
    kp θ H j (y 0) (tl y)+kp θ H j (y 0) (Lc.g (y 0) (tl y)) := by
  rw [kp]; split_ifs
  · exact add_nonneg (kp_nonneg _ _ _ _ _) (kp_nonneg _ _ _ _ _)
  · change ext (kp θ H j) [y 0,y 0] (tl y) ≤ _
    simp [ext]
lemma kp_poor (p : Poor θ (H+j) y) : kp θ H j true y = 0 := by
  cases j <;> (unfold kp; exact ite_eq_left ⟨rfl,p⟩)

/-- At an unpaired height one of two neighbouring tiles is poor. -/
lemma one_poor (hd : 0 < θ*del h) (hp : ¬Pair θ h) (c : Ray) :
    Poor θ h c ∨ Poor θ h (Lc.g true c) := by
  by_contra! k
  obtain ⟨a,b⟩ := k
  unfold Poor at a b
  rw [not_lt] at a b
  exact hp ⟨c,Or.inl ⟨by linarith,by linarith⟩,a.trans (le_abs_self _),b.trans (le_abs_self _)⟩

/-- The weights of Lemma 2. -/
noncomputable def wt (a : Bool) : ℝ := if a then rho else 1
lemma wt_le (a : Bool) : wt a ≤ rho := by
  cases a <;> simp [wt]; linarith [rho_low]

/-- **Lemma 2**, with the poor tiles deleted and E the set of paired heights. -/
theorem kp_le (hd : ∀ h, H ≤ h → 0 < θ*del h) :
    ∀ j a y, kp θ H j a y ≤ 2*wt a*rho^j*sig^pc θ H j := by
  have r1 := rho_low
  have rp := rho_pos
  have s0 : 0 < sig := by linarith [sig_one]
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro a y
  match j,ih with
  | 0,_ =>
    refine (kp_zero a y).trans ?_
    have : pc θ H 0 = 0 := by simp [pc]
    rw [this]
    cases a <;> simp [wt]; linarith
  | j+1,ih =>
    have P := ih j (by omega)
    have sm := pow_le_pow_right₀ sig_one.le (pc_mono θ H j)
    have rj : 0 < rho^j := by positivity
    have sj : 0 < sig^pc θ H j := by positivity
    cases a with
    | false =>
      rw [kp_one]
      refine (P _ _).trans ?_
      have := wt_le (y 0)
      calc 2*wt (y 0)*rho^j*sig^pc θ H j ≤ 2*rho*rho^j*sig^pc θ H (j+1) := by gcongr
        _ = _ := by simp only [wt,Bool.false_eq_true,ite_false]; ring
    | true =>
      refine (kp_two y).trans ?_
      have w2 : wt true = rho := by simp [wt]
      cases hy : y 0 with
      | true =>
        have a1 := P true (tl y)
        have a2 := P true (Lc.g true (tl y))
        rw [w2] at a1 a2 ⊢
        by_cases p : Pair θ (H+j)
        · have e : pc θ H (j+1) = pc θ H j+1 := by classical rw [pc_succ,ite_eq_left p]
          rw [e,pow_succ,pow_succ]
          calc _ ≤ 2*(2*rho*rho^j*sig^pc θ H j) := by linarith
            _ = (rho*sig)*(2*rho*rho^j*sig^pc θ H j) := by rw [rho_sig]
            _ = _ := by ring
        · have b : 2*rho*rho^j*sig^pc θ H j ≤ 2*rho*rho^(j+1)*sig^pc θ H (j+1) := by
            gcongr
            · linarith
            · omega
          obtain q | q := one_poor (hd _ (Nat.le_add_right _ _)) p (tl y)
          · rw [kp_poor q]; linarith
          · rw [kp_poor q]; linarith
      | false =>
        rw [w2]
        match j,ih,sm,rj,sj with
        | 0,_,_,_,_ =>
          have a1 := kp_zero (θ := θ) (H := H) false (tl y)
          have a2 := kp_zero (θ := θ) (H := H) false (Lc.g false (tl y))
          have s1 : 1 ≤ sig^pc θ H (0+1) := one_le_pow₀ sig_one.le
          have : 2*1 ≤ 2*rho*rho^(0+1)*sig^pc θ H (0+1) := by
            have a : 1 ≤ rho*rho^(0+1) := by rw [Nat.zero_add,pow_one]; nlinarith
            have := one_le_mul_of_one_le_of_one_le a s1
            linarith
          linarith
        | i+1,ih,sm,_,_ =>
          have Q := ih i (by omega)
          rw [kp_one,kp_one,show Lc.g false (tl y) 0 = !(tl y 0) from rfl]
          have w1 : wt false = 1 := by simp [wt]
          have key : kp θ H i (tl y 0) (tl (tl y))+
              kp θ H i (!(tl y 0)) (tl (Lc.g false (tl y))) ≤ 2*(1+rho)*rho^i*sig^pc θ H i := by
            have a1 := Q (tl y 0) (tl (tl y))
            have a2 := Q (!(tl y 0)) (tl (Lc.g false (tl y)))
            generalize tl y 0 = b at a1 a2 ⊢
            cases b
            · rw [w1] at a1; rw [show wt (!false) = rho from w2] at a2; linarith
            · rw [w2] at a1; rw [show wt (!true) = 1 from w1] at a2; linarith
          refine key.trans ?_
          have m2 := pow_le_pow_right₀ sig_one.le ((pc_mono θ H i).trans (pc_mono θ H (i+1)))
          calc 2*(1+rho)*rho^i*sig^pc θ H i ≤ 2*(1+rho)*rho^i*sig^pc θ H (i+1+1) := by gcongr
            _ = 2*rho^3*rho^i*sig^pc θ H (i+1+1) := by rw [rho_eq]; ring
            _ = _ := by ring

lemma ext_le {f : Bool → Ray → ℝ} {B : ℝ} (h : ∀ a y, f a y ≤ B) :
    ∀ v y, ext f v y ≤ v.length*B
  | [],_ => by simp [ext]
  | a::v,y => by
    have := ext_le h v (Lc.g a y)
    rw [ext,length_cons]; push_cast; linarith [h a y]

lemma kp_le_two (hd : ∀ h, H ≤ h → 0 < θ*del h) (n : ℕ) (a : Bool) (y : Ray) :
    kp θ H n a y ≤ 2*rho*rho^n*sig^pc θ H n := by
  refine (kp_le hd n a y).trans ?_
  have := wt_le a
  have := rho_pos
  have : 0 < sig := by linarith [sig_one]
  gcongr

/-! ### The loss in poor tiles -/

lemma ext_mass {f : Bool → Ray → ℝ} {N k : ℕ} {C g A X : ℝ}
    (h : ∀ a y, Oh.D N [a] y ≤ C*M N [a] y-g*(M N [a] y-f a y*X)+A*M k [a] y) :
    ∀ v y, Oh.D N v y ≤ C*M N v y-g*(M N v y-ext f v y*X)+A*M k v y
  | [],y => by simp [D_nil,M_nil,ext]
  | a::v,y => by
    have i := ext_mass h v (Lc.g a y)
    have b := h a y
    rw [show a::v = [a]++v from rfl,D_app,M_app,M_app]
    change _ ≤ C*(M N [a] y+M N v (Lc.g a y))-g*(M N [a] y+M N v (Lc.g a y)-
      (f a y+ext f v (Lc.g a y))*X)+A*(M k [a] y+M k v (Lc.g a y))
    change _+Oh.D N v (Lc.g a y) ≤ _
    linarith

/-- Every tile outside the poor ones has bias at most C+A/length; a poor tile falls short of this
by g times its length. -/
theorem mass {C g A X : ℝ} (A0 : 0 ≤ A) (g0 : 0 ≤ g)
    (hC : ∀ u, DB.Smooth u → (d u : ℝ) ≤ C*u.length+A) (hX : ∀ a y, M H [a] y ≤ X)
    (hg : ∀ h, H ≤ h → θ*del h ≤ C-g) : ∀ j a y, Oh.D (H+j) [a] y ≤
      C*M (H+j) [a] y-g*(M (H+j) [a] y-kp θ H j a y*X)+A*M j [a] y := by
  have poor (j : ℕ) (y : Ray) (p : Poor θ (H+j) y) : Oh.D (H+j) [true] y ≤
      C*M (H+j) [true] y-g*(M (H+j) [true] y-kp θ H j true y*X)+A*M j [true] y := by
    rw [kp_poor p]
    have e : Oh.D (H+j) [true] y = psi (H+j) y*M (H+j) [true] y := d_ex _ _
    have q := mul_le_mul_of_nonneg_right (p.le.trans (hg _ (Nat.le_add_right H j)))
      (M_nonneg (H+j) [true] y)
    have := mul_nonneg A0 (M_nonneg j [true] y)
    rw [e]; linarith
  intro j
  induction j with
  | zero =>
    intro a y
    by_cases p : a = true ∧ Poor θ H y
    · obtain ⟨rfl,p⟩ := p; exact poor 0 y p
    have k : kp θ H 0 a y = 1 := by unfold kp; exact ite_eq_right p
    have e : M 0 [a] y = 1 := by simp [M,Ex]
    have b := hC _ (smooth_Ex (smooth_one a) H y)
    have x := mul_le_mul_of_nonneg_left (hX a y) g0
    rw [k,e,Nat.add_zero]
    change Oh.D H [a] y ≤ C*M H [a] y+A at b
    linarith
  | succ j ih =>
    intro a y
    by_cases p : a = true ∧ Poor θ (H+j+1) y
    · obtain ⟨rfl,p⟩ := p; exact poor (j+1) y p
    have k : kp θ H (j+1) a y = ext (kp θ H j) (E (y 0) [a]) (tl y) := by
      conv_lhs => unfold kp
      exact ite_eq_right p
    rw [k]
    exact ext_mass ih (E (y 0) [a]) (tl y)

end Kol.Nb
