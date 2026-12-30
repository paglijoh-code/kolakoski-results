import WmTest
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# structure/self-reading-model, Sections 3 and 5: the word

The numbers of the construction can be chosen, and the levels are written one after the other.
`exists_word`: for each D there is a word with all levels finished and all tests passed.
-/

namespace Kol.Wm
open Filter

variable {p : Par}

lemma rd_le (j : ℕ) : rd p j ≤ j := Nat.findGreatest_le j

lemma mm_le (q : ℕ) : mm p q ≤ 130*(q+1)^(p.E+1) := by
  have : q^(p.E+1) ≤ (q+1)^(p.E+1) := Nat.pow_le_pow_left (Nat.le_succ q) (p.E+1)
  have : 0 < (q+1)^(p.E+1) := by positivity
  unfold mm; omega

lemma two_clog {m : ℕ} (h : 1 < m) : 2^Nat.clog 2 m ≤ 2*m := by
  have a := Nat.pow_pred_clog_lt_self 2 h
  have b : 1 ≤ Nat.clog 2 m := Nat.clog_pos (by norm_num) (by omega)
  calc 2^Nat.clog 2 m = 2*2^(Nat.clog 2 m).pred := by
        rw [← pow_succ']; congr 1; simp only [Nat.pred_eq_sub_one]; omega
    _ ≤ _ := by omega

/-- Upper bound for the lengths of the blocks. -/
lemma hi_le (j : ℕ) : hi p j ≤ (j+2)^(7*(p.E+1)+41) := by
  obtain ⟨-,r2⟩ := rd_spec p (j+1)
  set q := rd p (j+1) with hq
  have qj : q ≤ j+1 := rd_le _
  have a : 2^(j+1-J p q) ≤ 4*(2*(4*mm p (q+1)))^3 := by
    have e : j+1-J p q ≤ hh p q := by rw [J] at r2; omega
    refine (Nat.pow_le_pow_right (by norm_num) e).trans ?_
    unfold hh
    rw [pow_add,pow_mul']
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (two_clog (by have := mm_ge (p := p) (q+1); omega)) 3)
  set y := (j+2)^(p.E+1) with hy
  have m1 : mm p q ≤ 130*y := (mm_le q).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have m2 : mm p (q+1) ≤ 130*y^2 := by
    refine (mm_le _).trans (Nat.mul_le_mul_left _ ?_)
    rw [hy,← pow_mul,mul_comm,pow_mul]; exact Nat.pow_le_pow_left (by nlinarith) _
  have k : 2^41 ≤ (j+2)^41 := Nat.pow_le_pow_left (by omega) _
  calc hi p j ≤ 2*(130*y)*(4*(2*(4*(130*y^2)))^3) := by
        refine Nat.mul_le_mul (Nat.mul_le_mul_left _ m1) (a.trans ?_)
        gcongr
    _ = 4096*130^4*y^7 := by ring
    _ ≤ (j+2)^41*y^7 := Nat.mul_le_mul_right _ (le_trans (by norm_num) k)
    _ = _ := by rw [hy]; ring

lemma num_two {j : ℕ} (hK : p.K = 7*(p.E+1)+50) : hi p j*(2*j+24)+30 ≤ (j+2)^p.K := by
  set x := j+2 with hx
  have x2 : 2 ≤ x := by omega
  have a := hi_le (p := p) j
  rw [← hx] at a
  have b : 2*j+24 ≤ x^5 := by
    have : 2^4 ≤ x^4 := Nat.pow_le_pow_left x2 _
    have : 16*x ≤ x^4*x := Nat.mul_le_mul_right _ this
    calc _ ≤ 16*x := by omega
      _ ≤ _ := this.trans_eq (by ring)
  have c := Nat.mul_le_mul a b
  have d : 1*2^5 ≤ x^(7*(p.E+1)+41)*x^5 :=
    Nat.mul_le_mul (Nat.one_le_iff_ne_zero.2 (by positivity)) (Nat.pow_le_pow_left x2 _)
  have e : 2^4 ≤ x^4 := Nat.pow_le_pow_left x2 _
  have f := Nat.mul_le_mul_left (x^(7*(p.E+1)+41)*x^5) e
  have g : x^p.K = x^(7*(p.E+1)+41)*x^5*x^4 := by rw [hK]; ring
  rw [g]; omega

lemma num_one (D k : ℕ) : ∀ᶠ j : ℕ in atTop, ∀ M h : ℕ, ((4:ℝ)/3)^j ≤ M → M ≤ 2^(j+10) → 0 < h →
    h ≤ (j+2)^k → (((D*Nat.clog 2 (j+2)+1)*(2*2^(D*Nat.clog 2 (j+2)+1))*(M+1) : ℕ) : ℝ)*
      (2*Real.exp (-(((M:ℝ)/((j:ℝ)+1)^D)^2/(2*(h*M))))) < 1/2 := by
  have e1 := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) (k+2*D+2)
    (show (1:ℝ) < 4/3 by norm_num)).bound (show (0:ℝ) < 1/(2*3^(k+2*D+2)) by positivity)
  have e2 := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) (2*D)
    (show (1:ℝ) < 2 by norm_num)).bound (show (0:ℝ) < 1/(2^(4*D)*3^(2*D)) by positivity)
  filter_upwards [e1,e2,eventually_ge_atTop 6] with j h1 h2 h3 M h M1 M2 h0 hh
  have j1 : (1:ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
  have j6 : (6:ℝ) ≤ j := by exact_mod_cast h3
  have x3 : (j:ℝ)+2 ≤ 3*j := by linarith
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),div_mul_eq_mul_div,one_mul,
    le_div_iff₀ (by positivity)] at h1 h2
  have M0 : (0:ℝ) < M := lt_of_lt_of_le (by positivity) M1
  have h0' : (0:ℝ) < h := by exact_mod_cast h0
  -- the exponent
  have big : (j:ℝ)^2 ≤ ((M:ℝ)/((j:ℝ)+1)^D)^2/(2*(h*M)) := by
    have e : ((M:ℝ)/((j:ℝ)+1)^D)^2/(2*(h*M)) = M/(2*h*((j:ℝ)+1)^(2*D)) := by
      rw [pow_mul']; field_simp
    rw [e,le_div_iff₀ (by positivity)]
    have hh' : (h:ℝ) ≤ (3*j)^k := by
      refine le_trans ?_ (pow_le_pow_left₀ (by positivity) x3 k)
      exact_mod_cast hh
    have hj : ((j:ℝ)+1)^(2*D) ≤ (3*j)^(2*D) := pow_le_pow_left₀ (by positivity) (by linarith) _
    calc (j:ℝ)^2*(2*h*((j:ℝ)+1)^(2*D)) ≤ (3*(j:ℝ))^2*(2*(3*(j:ℝ))^k*(3*(j:ℝ))^(2*D)) := by
          gcongr; linarith
      _ = (j:ℝ)^(k+2*D+2)*(2*3^(k+2*D+2)) := by rw [mul_pow,mul_pow,mul_pow]; ring
      _ ≤ (4/3)^j := h1
      _ ≤ (M:ℝ) := M1
  -- the number of tests
  set c := D*Nat.clog 2 (j+2) with hc
  have c1 : 2^c ≤ (4*j)^D := by
    rw [hc,mul_comm,pow_mul]
    refine Nat.pow_le_pow_left ((two_clog (by omega)).trans (by omega)) _
  have c2 : c+1 ≤ 2^c := Nat.lt_two_pow_self
  have T1 : (c+1)*(2*2^(c+1))*(M+1) ≤ (4*j)^(2*D)*2^(j+13) := by
    have p10 : 0 < 2^(j+10) := by positivity
    calc _ ≤ 2^c*(2*(2^c*2))*(2*2^(j+10)) := by
          rw [pow_succ]; gcongr; omega
      _ = (2^c)*(2^c)*2^(j+13) := by ring
      _ ≤ (4*j)^D*(4*j)^D*2^(j+13) := by gcongr
      _ = _ := by ring
  have T2 : (((c+1)*(2*2^(c+1))*(M+1) : ℕ) : ℝ) ≤ 2^j*2^(j+13) := by
    calc _ ≤ (((4*j)^(2*D)*2^(j+13) : ℕ) : ℝ) := by exact_mod_cast T1
      _ = (j:ℝ)^(2*D)*2^(4*D)*2^(j+13) := by
        push_cast; rw [mul_pow,show (4:ℝ) = 2^2 by norm_num,← pow_mul]; ring_nf
      _ ≤ _ := by
        gcongr
        refine le_trans ?_ h2
        rw [← mul_assoc]
        exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  have ex : Real.exp (-(((M:ℝ)/((j:ℝ)+1)^D)^2/(2*(h*M)))) ≤ ((2:ℝ)^(j^2))⁻¹ := by
    rw [Real.exp_neg]
    refine inv_anti₀ (by positivity) ?_
    calc (2:ℝ)^(j^2) ≤ Real.exp 1^(j^2) :=
          pow_le_pow_left₀ (by norm_num) (by have := Real.add_one_le_exp (1:ℝ); linarith) _
      _ = Real.exp ((j:ℝ)^2) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
      _ ≤ _ := Real.exp_le_exp.2 big
  refine (mul_le_mul T2 (mul_le_mul_of_nonneg_left ex zero_le_two) (by positivity) (by positivity)).trans_lt ?_
  clear ex T2 T1 big e1 e2 h1 h2
  generalize hs : j^2 = s
  calc (2^j*2^(j+13))*(2*((2:ℝ)^s)⁻¹) = 2^(2*j+14)/2^s := by rw [div_eq_mul_inv]; ring
    _ < 1/2 := by
      rw [div_lt_iff₀ (by positivity)]
      have : 6*j ≤ s := by rw [← hs]; nlinarith
      obtain ⟨r,rfl⟩ : ∃ r, s = r+1 := ⟨s-1,by omega⟩
      calc (2:ℝ)^(2*j+14) < 2^r := pow_lt_pow_right₀ (by norm_num) (by omega)
        _ = 1/2*2^(r+1) := by rw [pow_succ]; ring

/-- The numbers of the construction for the exponent D. -/
def par (D j1 : ℕ) : Par := ⟨2*D,D,7*(2*D+1)+50,j1⟩

theorem exists_num (D : ℕ) : ∃ j1, Num (par D j1) := by
  obtain ⟨j1,h⟩ := eventually_atTop.1 (num_one D (7*(2*D+1)+41))
  exact ⟨j1,fun j hj M a b => h j hj M _ a b (hi_pos _ j) (hi_le (p := par D j1) j),
    fun j _ => num_two (p := par D j1) rfl⟩

/-- The first level. -/
def X0 : St := ⟨st,fun b => b = 256 ∨ b = 384,fun _ => false⟩

lemma pre0 : Pre p X0 0 := ⟨⟨fun _ _ => rfl,fun _ _ => Iff.rfl⟩,fun j hj => absurd hj (Nat.not_lt_zero j)⟩

lemma Bas.PW_gt {X : St} (h : Bas X) {x : ℕ} (hx : 2 ≤ x) : x+1 ≤ PW X.W x := by
  have e : PW X.W 2 = 3 := by
    rw [PW_congr (X := 2) (fun i hi => h.w i (by omega)) le_rfl]; decide
  have := (PW_grow (W := X.W) hx).1
  have := PW_strict.monotone (f := PW X.W) hx
  omega

lemma Bas.A_ge {X : St} (h : Bas X) (i : ℕ) : 256+i ≤ A X.W i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [A_succ]; have := h.PW_gt (x := A X.W i) (by omega); omega

/-- A word with all levels finished and all tests passed. -/
structure Full (p : Par) (X : St) : Prop where
  pre : ∀ n, Pre p X n
  tst : ∀ j ≥ p.j1, Tst p X j

/-- Section 3 and Section 5: the word exists. -/
theorem exists_full (hp : Num p) : ∃ X, Full p X := by
  have step : ∀ n (X : St), ∃ X', Pre p X n → Ag (A X.W (n+1)) X X' ∧ Pre p X' (n+1) ∧ (p.j1 ≤ n → Tst p X' n) := by
    intro n X
    by_cases h : Pre p X n
    · by_cases hn : p.j1 ≤ n
      · obtain ⟨X',a,b,c⟩ := h.choose_bits hp hn
        exact ⟨X',fun _ => ⟨a,b,fun _ => c⟩⟩
      · obtain ⟨F,kap,lam,ex⟩ := h.next
        obtain ⟨X',a,b,-⟩ := ex fun _ => false
        exact ⟨X',fun _ => ⟨a,b,fun f => absurd f hn⟩⟩
    · exact ⟨X,fun f => absurd f h⟩
  choose nx hnx using step
  let Xs : ℕ → St := fun n => n.rec X0 fun n X => nx n X
  have P : ∀ n, Pre p (Xs n) n := fun n => by
    induction n with
    | zero => exact pre0
    | succ n ih => exact (hnx n _ ih).2.1
  have G : ∀ n, Ag (A (Xs n).W (n+1)) (Xs n) (Xs (n+1)) := fun n => (hnx n _ (P n)).1
  have Ae : ∀ n, A (Xs (n+1)).W (n+1) = A (Xs n).W (n+1) := fun n => ((G n).A_eq' le_rfl).symm
  -- all later words agree
  have GG : ∀ n k, A (Xs (n+k)).W (n+1) = A (Xs n).W (n+1) ∧ Ag (A (Xs n).W (n+1)) (Xs n) (Xs (n+k)) := by
    intro n k
    induction k with
    | zero => exact ⟨rfl,fun _ _ => ⟨rfl,rfl⟩,fun _ _ => Iff.rfl⟩
    | succ k ih =>
      have m : A (Xs n).W (n+1) ≤ A (Xs (n+k)).W (n+k+1) := by rw [← ih.1]; exact A_mono _ (by omega)
      have g := G (n+k)
      refine ⟨?_,fun z hz => ?_,fun z hz => ?_⟩
      · rw [← ih.1]; exact (g.A_eq' (A_mono _ (by omega))).symm
      · have a := ih.2.1 z hz; have b := g.1 z (by omega)
        exact ⟨a.1.trans b.1,a.2.trans b.2⟩
      · exact (ih.2.2 z hz).trans (g.2 z (by omega))
  set Z : St := ⟨fun z => (Xs z).W z,fun z => (Xs z).B z,fun z => (Xs z).β z⟩ with hZ
  have L : ∀ n, Ag (A (Xs n).W (n+1)) (Xs n) Z := by
    intro n
    have rel : ∀ z ≤ A (Xs n).W (n+1), ((z < A (Xs n).W (n+1) → (Xs n).W z = (Xs z).W z ∧
        (Xs n).β z = (Xs z).β z) ∧ ((Xs n).B z ↔ (Xs z).B z)) := by
      intro z hz
      rcases Nat.le_total n z with f | f
      · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le f
        exact ⟨(GG n k).2.1 _,(GG n k).2.2 _ hz⟩
      · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le f
        have := (P z).1.A_ge (z+1)
        have a := (GG z k).2.1 z (by omega)
        exact ⟨fun _ => ⟨a.1.symm,a.2.symm⟩,((GG z k).2.2 z (by omega)).symm⟩
    exact ⟨fun z hz => (rel z hz.le).1 hz,fun z hz => (rel z hz).2⟩
  refine ⟨Z,fun n => (P n).congr (L n),fun j hj => ?_⟩
  exact ((hnx j _ (P j)).2.2 hj).congr (L (j+1)) ((P (j+1)).bA (by omega))

end Kol.Wm
