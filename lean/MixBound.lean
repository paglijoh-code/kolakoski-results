import MixMatrix
import MixDecimals

/-! mixed-alphabets, Theorem 1: bounds, irrationality and decimals of the frequency, x is morphic;
Theorem 2(a) and (b). -/
namespace Kol.MA
open Finset Matrix Kol.Perron
variable {k P : ℕ}

lemma sig_sum (t : Symb) (q : Symb → ℝ) :
    (Mx k *ᵥ q) t = (if isCap t then (k:ℝ) else 1)*((w t).map q).sum := by
  rw [← mx_sigma]
  cases h : isCap t
  · rw [sigma_small h]; simp
  · rw [sigma_cap h,List.map_flatten,List.sum_flatten,List.map_replicate,List.map_replicate,
      List.sum_replicate,nsmul_eq_mul,ite_eq_left rfl]

/-- The indicator of one symbol. -/
def ind (s t : Symb) : ℝ := if t = s then 1 else 0

lemma ind_nn (s t : Symb) : 0 ≤ ind s t := by unfold ind; split <;> norm_num

lemma ind_pos (hk : 1 ≤ k) (s : Symb) : 0 < mean hk (ind s) :=
  mean_pos hk (ind_nn s) s (by unfold ind; rw [ite_eq_left rfl]; exact one_pos)

/-- The test column of the upper bound, with z = 1/ℓ and K = 8k. -/
def rv (K z : ℝ) : Symb → ℝ
  | .A => 1 | .J => 1 | .B => 3 | .I => 3 | .C => K | .G => K | .D => K+3 | .H => K+3
  | .E => K+6 | .F => K+4
  | .a => z | .e => K*z | .c => 3*z | .g => (K+3)*z | .i => (K+6)*z | .k => (K+4)*z
  | .b => K*z^2 | .d => z^2 | .n => 3*z^2 | .f => z^3 | .m => K*z^3 | .j => 3*z^3
  | .l => z^4 | .h => K*z^4

lemma rv_le (hk : 1 ≤ k) (z : ℝ) (hz : z*(8*k+1) = 2) (t : Symb) :
    (Mx k *ᵥ rv (8*k) z) t ≤ (8*k+1)/2*rv (8*k) z t+(-1)*ind .A t := by
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have z0 : 0 < z := by by_contra! w; nlinarith
  have z1 : z ≤ 2/9 := by nlinarith
  have e : (k:ℝ)*z = (2-z)/8 := by linarith
  have z2 : 0 < z^2 := by positivity
  have z4 : 0 < z^3 := by positivity
  have z3 : z^2 ≤ 4/81 := by nlinarith
  rw [sig_sum]
  cases t <;> simp only [isCap,w,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,rv,ind,
    reduceCtorEq,ite_true,ite_false,Bool.false_eq_true]
  case A | J =>
    have : (k:ℝ)*(z+(8*k*z^2+(3*z+(z^2+(z+(8*k*z^2+(3*z+(z^2+0)))))))) = 3/2*(2-z) := by
      linear_combination (8+16*(k*z)+2*(2-z)+2*z)*e
    nlinarith
  case B | I =>
    have : (k:ℝ)*(8*k*z+((8*k+3)*z+(8*k+6)*z+(8*k+4)*z)+z^3+8*k*z^4+3*z^3+z^4) =
        8*k+(9*(2-z)+6*(2-z)*z^2)/8 := by
      linear_combination (32*k+9+4*z^2+8*(k*z)*z^2+(2-z)*z^2+z^3)*e
    nlinarith
  case a => exact le_of_eq (by linear_combination -((1)/2)*hz)
  case b => exact le_of_eq (by linear_combination -((8*k*z)/2)*hz)
  case c => exact le_of_eq (by linear_combination -((3)/2)*hz)
  case d => exact le_of_eq (by linear_combination -((z)/2)*hz)
  case e => exact le_of_eq (by linear_combination -((8*k)/2)*hz)
  case f => exact le_of_eq (by linear_combination -((z^2)/2)*hz)
  case g => exact le_of_eq (by linear_combination -((8*k+3)/2)*hz)
  case h => exact le_of_eq (by linear_combination -((8*k*z^3)/2)*hz)
  case i => exact le_of_eq (by linear_combination -((8*k+6)/2)*hz)
  case j => exact le_of_eq (by linear_combination -((3*z^2)/2)*hz)
  case k => exact le_of_eq (by linear_combination -((8*k+4)/2)*hz)
  case l => exact le_of_eq (by linear_combination -((z^3)/2)*hz)
  case m => exact le_of_eq (by linear_combination -((8*k*z^2)/2)*hz)
  case n => exact le_of_eq (by linear_combination -((3*z)/2)*hz)
  all_goals nlinarith

theorem lam_lt (hk : 1 ≤ k) : lam hk < 4*k+1/2 := by
  have p : (0:ℝ) < 8*k+1 := by positivity
  have hz : 2/(8*k+1)*(8*(k:ℝ)+1) = 2 := div_mul_cancel₀ _ p.ne'
  have a := mean_mono hk (rv_le hk _ hz)
  rw [mean_step,mean_lin] at a
  have b := ind_pos hk .A
  have c : 0 < mean hk (rv (8*k) (2/(8*k+1))) := mean_pos hk
    (fun t => by cases t <;> simp only [rv] <;> positivity) .A one_pos
  by_contra! w
  nlinarith

theorem lam_gt (hk : 1 ≤ k) : 4*k < lam hk := by
  have a : mean hk (fun t => 4*k*ind .C t+1*ind .e t) ≤ mean hk (Mx k *ᵥ ind .C) :=
    mean_mono hk fun t => by
      rw [sig_sum]
      have : (0:ℝ) ≤ k := Nat.cast_nonneg k
      cases t <;> simp [isCap,w,ind] <;> linarith
  rw [mean_step,mean_lin] at a
  have b := ind_pos hk .C
  have c := ind_pos hk .e
  by_contra! w
  nlinarith

/-- Theorem 1(c), the bounds. -/
theorem fb_bounds (hk : 1 ≤ k) : (4*k-1)/(8*k-1) < fb hk ∧ fb hk < 1/2 := by
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have a := lam_lt hk
  have b := lam_gt hk
  rw [lam_eq] at a b
  constructor
  · rw [div_lt_iff₀ (by linarith)]; linarith
  · by_contra! w; nlinarith

lemma mean_sum (hk : 1 ≤ k) (S : Finset Symb) (c : Symb → ℝ) :
    mean hk (fun t => ∑ s ∈ S, c s*ind s t) = ∑ s ∈ S, c s*mean hk (ind s) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    have := mean_lin hk 0 0 (fun _ => 1) (fun _ => 1)
    simpa using this
  | insert x S hx ih =>
    simp only [sum_insert hx]
    have := mean_lin hk (c x) 1 (ind x) (fun t => ∑ s ∈ S, c s*ind s t)
    rw [ih] at this
    simpa using this

/-- λ is an algebraic integer. -/
lemma lam_integral (hk : 1 ≤ k) : IsIntegral ℤ (lam hk) := by
  let G : Submodule ℤ ℝ := Submodule.span ℤ (Set.range fun s => mean hk (ind s))
  refine isIntegral_of_smul_mem_submodule (M := ℝ) G ?_
    (Submodule.fg_span (Set.finite_range _)) _ fun x hx => ?_
  · intro h
    have : mean hk (ind .A) ∈ G := Submodule.subset_span ⟨.A,rfl⟩
    rw [h,Submodule.mem_bot] at this
    exact (ind_pos hk .A).ne' this
  · induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨s,rfl⟩ := h
      show lam hk*mean hk (ind s) ∈ G
      rw [← mean_step]
      have e : (Mx k *ᵥ ind s) = fun t => ∑ z ∈ univ, Mx k z s*ind z t := by
        funext t
        show ∑ z, Mx k t z*ind s z = _
        simp [ind]
      rw [e,mean_sum]
      refine G.sum_mem fun z _ => ?_
      have := G.smul_mem ((sigma k z).count s : ℤ) (Submodule.subset_span ⟨z,rfl⟩)
      simpa [Mx] using this
    | zero => rw [smul_zero]; exact G.zero_mem
    | add x y _ _ a b => rw [smul_add]; exact G.add_mem a b
    | smul n x _ a => rw [smul_comm]; exact G.smul_mem n a

theorem lam_irrational (hk : 1 ≤ k) : Irrational (lam hk) := by
  rintro ⟨q,hq⟩
  have h := lam_integral hk
  rw [← hq] at h
  have h' : IsIntegral ℤ q := (isIntegral_algebraMap_iff (A := ℚ) (B := ℝ)).mp h
  obtain ⟨n,hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp h'
  have e : (n:ℝ) = lam hk := by rw [← hq,← hn]; simp
  have a := lam_lt hk
  have b := lam_gt hk
  rw [← e] at a b
  have b' : 4*(k:ℤ) < n := by exact_mod_cast b
  have a' : (n:ℝ) < ((4*(k:ℤ)+1 : ℤ) : ℝ) := by push_cast; linarith
  have a'' : n < 4*(k:ℤ)+1 := by exact_mod_cast a'
  omega

/-- Theorem 1(c), irrationality. -/
theorem fb_irrational (hk : 1 ≤ k) : Irrational (fb hk) := by
  rintro ⟨q,hq⟩
  exact lam_irrational hk ⟨1+(8*k-1)*q,by push_cast; rw [hq,lam_eq]⟩

/-- Theorem 1(d) from a table of integers. -/
lemma decimals (hk : 1 ≤ k) {l : List ℕ} (h : Bounds k P l) :
    (P:ℝ)/10^12 ≤ fb hk ∧ fb hk < ((P:ℝ)+1)/10^12 := by
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  let q : Symb → ℝ := fun t => look l t
  have e t : (Mx k *ᵥ q) t = (((sigma k t).map (look l)).sum : ℕ) := by
    rw [← mx_sigma,Nat.cast_list_sum,List.map_map]; rfl
  have c : ((8*k-1 : ℕ) : ℝ) = 8*k-1 := by rw [Nat.cast_sub (by omega)]; push_cast; rfl
  have q0 t : 0 < q t := by
    show (0:ℝ) < (look l t : ℝ)
    exact_mod_cast (h t).1
  have m0 := mean_pos hk (fun t => (q0 t).le) .A (q0 _)
  have lo : mean hk (fun t => (10^12+(8*k-1)*P)*q t+0*q t) ≤
      mean hk (fun t => 10^12*(Mx k *ᵥ q) t+0*q t) := mean_mono hk fun t => by
    rw [e,← c]; have := (h t).2.1; simp only [zero_mul,add_zero]
    show _*(look l t : ℝ) ≤ _
    exact_mod_cast this
  have hi : 0 < mean hk (fun t => (10^12+(8*k-1)*(P+1))*q t+(-10^12)*(Mx k *ᵥ q) t) := by
    have pos t : 0 < (10^12+(8*k-1)*(P+1))*q t+(-10^12)*(Mx k *ᵥ q) t := by
      have := (h t).2.2
      have r : (10^12:ℝ)*(((sigma k t).map (look l)).sum : ℕ) <
          (10^12+((8*k-1 : ℕ):ℝ)*(P+1))*look l t := by exact_mod_cast this
      rw [e,← c]; show 0 < _*(look l t : ℝ)+_; linarith
    exact mean_pos hk (fun t => (pos t).le) .A (pos _)
  rw [mean_lin,mean_lin,mean_step,lam_eq] at lo
  rw [mean_lin,mean_step,lam_eq] at hi
  constructor
  · rw [div_le_iff₀ (by norm_num)]; by_contra! w; nlinarith [mul_pos m0 (show (0:ℝ) < 8*k-1 by linarith)]
  · rw [lt_div_iff₀ (by norm_num)]; by_contra! w; nlinarith [mul_pos m0 (show (0:ℝ) < 8*k-1 by linarith)]

/-- Theorem 1(d). -/
theorem decimals_four :
    ((464968565494:ℝ)/10^12 ≤ fb (le_refl 1) ∧ fb (le_refl 1) < 464968565495/10^12) ∧
    ((475589812657:ℝ)/10^12 ≤ fb (show 1 ≤ 2 by omega) ∧
      fb (show 1 ≤ 2 by omega) < 475589812658/10^12) ∧
    ((482105219752:ℝ)/10^12 ≤ fb (show 1 ≤ 3 by omega) ∧
      fb (show 1 ≤ 3 by omega) < 482105219753/10^12) ∧
    ((485989080229:ℝ)/10^12 ≤ fb (show 1 ≤ 4 by omega) ∧
      fb (show 1 ≤ 4 by omega) < 485989080230/10^12) := by
  have a := decimals (le_refl 1) dec1
  have b := decimals (show 1 ≤ 2 by omega) dec2
  have c := decimals (show 1 ≤ 3 by omega) dec3
  have d := decimals (show 1 ≤ 4 by omega) dec4
  norm_num at a b c d ⊢
  exact ⟨a,b,c,d⟩

/-- x is the image under a coding of the limit of the iterates of a substitution on a letter. -/
def Morphic (x : ℕ → ℕ) : Prop := ∃ (S : Type) (_ : Fintype S) (θ : S → List S) (z : S) (g : S → ℕ)
  (y : ℕ → S), (∃ l, θ z = z :: l) ∧ (∀ n, n < ((fun l => l.flatMap θ)^[n] [z]).length) ∧
  (∀ n, Pre ((fun l => l.flatMap θ)^[n] [z]) y) ∧ ∀ n, x n = g (y n)

/-- Theorem 1(a). -/
theorem x_morphic (hk : 1 ≤ k) : Morphic (xs k) := by
  have e : (fun l : List Symb => l.flatMap fun t => tsW k [t]) = tsW k := by
    funext l
    induction l with
    | nil => rfl
    | cons x l ih => rw [List.flatMap_cons,ih,← tsW_cons]
  refine ⟨Symb,inferInstance,fun t => tsW k [t],.A,pi k,u k,tsW_A hk,?_,?_,fun _ => rfl⟩
  · intro n; rw [e]; exact lt_length_f hk n
  · intro n; rw [e]; exact pre_u hk n

/-- Theorem 1(c), the uniform frequency. -/
theorem x_freq (hk : 1 ≤ k) : UFreq (8*k) (xs k) (fb hk) := ufreq hk (mean_lim hk cap)

lemma UFreq.bar {b : ℕ} {x : ℕ → ℕ} {f : ℝ} (h : UFreq b x f) (hb : b ≠ 1)
    (two : ∀ n, x n = 1 ∨ x n = b) : UFreq b (fun n => MA.bar b (x n)) (1-f) := fun ε he => by
  obtain ⟨N,h⟩ := h ε he
  refine ⟨N,fun l hl a => ?_⟩
  have e := card_filter_add_card_filter_not (s := range l) fun j => x (a+j) = b
  have s : ((range l).filter fun j => MA.bar b (x (a+j)) = b) =
      (range l).filter fun j => ¬ x (a+j) = b := by
    refine filter_congr fun j _ => ?_
    unfold MA.bar
    rcases two (a+j) with w | w <;> rw [w] <;> simp [hb,Ne.symm hb]
  rw [card_range] at e
  have e' : (((range l).filter fun j => ¬ x (a+j) = b).card : ℝ) =
      l-((range l).filter fun j => x (a+j) = b).card := by
    rw [eq_sub_iff_add_eq,add_comm]; exact_mod_cast e
  dsimp only
  rw [s,e',← abs_neg]
  convert h l hl a using 2
  ring

/-- Every word of x is a word of y. -/
def Sub (x y : ℕ → ℕ) : Prop := ∀ n a, ∃ e, ∀ j < n, x (a+j) = y (e+j)

lemma UFreq.sub {b : ℕ} {x y : ℕ → ℕ} {f g : ℝ} (F : UFreq b x f) (G : UFreq b y g)
    (h : Sub x y) : f = g := by
  refine F.unique fun ε he => ?_
  obtain ⟨N,hN⟩ := G ε he
  refine ⟨N,fun l hl a => ?_⟩
  obtain ⟨e,h⟩ := h l a
  rw [filter_congr fun j hj => by rw [h j (mem_range.mp hj)]]
  exact hN l hl e

/-- Theorem 2(a) and (b). -/
theorem theorem_two (hk : 1 ≤ k) :
    Smooth (8*k) (fun n => bar (8*k) (xs k n)) ∧
    UFreq (8*k) (fun n => bar (8*k) (xs k n)) (1-fb hk) ∧ 1/2 < 1-fb hk ∧
    ¬ Sub (xs k) (fun n => bar (8*k) (xs k n)) ∧ ¬ Sub (fun n => bar (8*k) (xs k n)) (xs k) := by
  have b := (fb_bounds hk).2
  have F := x_freq hk
  have G := F.bar (show 8*k ≠ 1 by omega) fun n => lt_two k _
  exact ⟨(x_smooth hk).bar (by omega),G,by linarith,fun h => by have := F.sub G h; linarith,
    fun h => by have := G.sub F h; linarith⟩

#print axioms fb_bounds
#print axioms fb_irrational
#print axioms decimals_four
#print axioms x_morphic
#print axioms x_freq
#print axioms theorem_two
end Kol.MA
