import LcBase

/-! local-comparison, §3: Theorems 1 and 3, for all mass functions with small oscillation, with
constants that do not depend on the function. -/
namespace Kol.Lc
variable {i c : Bool} {u v w x y z e : Ray} {n k m : ℕ} {f : Ray → ℝ} {K K' X Y Z X' : ℝ}

def CRf (K : ℝ) (f : Ray → ℝ) : Prop := ∀ n y, L f n y ≤ K*L f n (C y)
def SCf (K : ℝ) (f : Ray → ℝ) : Prop := ∀ n y, S f n y ≤ K*L f n (C y)
def FCf (K : ℝ) (f : Ray → ℝ) : Prop := ∀ n v, L f n (co true v) ≤ K*L f n (co false v)
def CHf (K : ℝ) (f : Ray → ℝ) : Prop := ∀ n z, L f n z ≤ K*(S f n z+L f n (C z))
def OPf (K : ℝ) (f : Ray → ℝ) : Prop := ∀ n x, L f n (co false x) ≤ K*L f n (co true (C x))

/-- X ≤ K^m·Y; the exponents are bookkeeping. -/
structure B (K : ℝ) (m : ℕ) (X Y : ℝ) : Prop where
  two : 2 ≤ K
  nn : 0 ≤ Y
  le : X ≤ K^m*Y

lemma B.tr (h : B K m X Y) (h' : B K k Y Z) : B K (m+k) X Z :=
  ⟨h.two,h'.nn,h.le.trans (by
    have : 0 ≤ K := by linarith [h.two]
    rw [pow_add,mul_assoc]; gcongr; exact h'.le)⟩
lemma B.ad (h : B K m X Z) (h' : B K k Y Z) : B K (m+k+1) (X+Y) Z :=
  ⟨h.two,h.nn,by
    have t := h.two
    have k1 : 1 ≤ K := by linarith
    have a := one_le_pow₀ (n := m) k1
    have b := one_le_pow₀ (n := k) k1
    have : K^m+K^k ≤ K^(m+k+1) := by
      rw [pow_succ,pow_add]
      have : 1 ≤ K^m*K^k := one_le_mul_of_one_le_of_one_le a b
      nlinarith [mul_nonneg (sub_nonneg.2 a) (sub_nonneg.2 b)]
    calc X+Y ≤ (K^m+K^k)*Z := by linarith [h.le,h'.le]
      _ ≤ _ := mul_le_mul_of_nonneg_right this h.nn⟩
lemma B.of (t : 2 ≤ K) (n : 0 ≤ Y) (h : X ≤ Y) : B K 0 X Y := ⟨t,n,by simpa⟩
lemma B.k1 (t : 2 ≤ K) (n : 0 ≤ Y) (h : X ≤ K*Y) : B K 1 X Y := ⟨t,n,by simpa⟩
lemma B.up (h : B K m X Y) (l : m ≤ k) : X ≤ K^k*Y :=
  h.le.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [h.two]) l) h.nn)

/-! ### Low levels -/

noncomputable def lowB (n : ℕ) : ℝ := 2*lowK n^10
/-- The constant that covers the lowest levels. -/
noncomputable def K0 : ℝ := 2+(lowB 0+lowB 1+lowB 2+lowB 3)

lemma lowK_one (n : ℕ) : 1 ≤ lowK n := (good_one.level n).one
lemma lowB_nn (n : ℕ) : 0 ≤ lowB n := by have := lowK_one n; unfold lowB; positivity
lemma K0_two : 2 ≤ K0 := by
  have := lowB_nn 0; have := lowB_nn 1; have := lowB_nn 2; have := lowB_nn 3
  unfold K0; linarith

lemma Good.low (h : Good f) (n : ℕ) (y : Ray) : L f n y ≤ lowB n*L f n (C y) ∧
    L f n (co true y) ≤ lowB n*L f n (co false y) := by
  have N := h.level n
  have r1 := N.one
  have M := h.toMass
  set r := lowK n with hr
  have p0 : 0 ≤ r := by linarith
  have r4 : 1 ≤ r^4 := one_le_pow₀ r1
  have key {x y : Ray} (k : S f n x ≤ r^5*S f n y) : L f n x ≤ lowB n*L f n y := by
    have a := N.a x
    have s := M.S_pos n x
    have t := M.S_pos n y
    have : L f n y ≥ S f n y := (M.S_lt_L n y).le
    calc L f n x ≤ (2*r^4)*S f n x := by unfold L; nlinarith
      _ ≤ (2*r^4)*(r^5*S f n y) := by gcongr
      _ = (2*r^9)*S f n y := by ring
      _ ≤ (2*r^10)*S f n y := by
        have := pow_le_pow_right₀ r1 (show 9 ≤ 10 by norm_num)
        exact mul_le_mul_of_nonneg_right (by linarith) t.le
      _ ≤ _ := by unfold lowB; rw [← hr]; gcongr
  constructor
  · refine key ?_
    have a := N.C (C y)
    rw [C_C] at a
    have t := M.S_pos n (C y)
    exact a.trans (mul_le_mul_of_nonneg_right (by
      calc r = r^1 := (pow_one r).symm
        _ ≤ r^5 := pow_le_pow_right₀ r1 (by norm_num)) t.le)
  · refine key ?_
    have e : co true y = g false (C (g true (C (g false (co false y))))) := by simp
    rw [e]
    calc _ ≤ r*S f n (C (g true (C (g false (co false y))))) := N.g _ _
      _ ≤ r*(r*S f n (g true (C (g false (co false y))))) := by gcongr; exact N.C _
      _ ≤ r*(r*(r*S f n (C (g false (co false y))))) := by gcongr; exact N.g _ _
      _ ≤ r*(r*(r*(r*S f n (g false (co false y))))) := by gcongr; exact N.C _
      _ ≤ r*(r*(r*(r*(r*S f n (co false y))))) := by gcongr; exact N.g _ _
      _ = _ := by ring

lemma low_le (h : n ≤ 3) : lowB n ≤ K0 := by
  have := lowB_nn 0; have := lowB_nn 1; have := lowB_nn 2; have := lowB_nn 3
  unfold K0
  interval_cases n <;> linarith

lemma low_pow (k0 : K0 ≤ K) (h : n ≤ 3) (m1 : 1 ≤ m) : lowB n ≤ K^m := by
  have := K0_two
  calc lowB n ≤ K := (low_le h).trans k0
    _ = K^1 := (pow_one K).symm
    _ ≤ K^m := pow_le_pow_right₀ (by linarith) m1

/-! ### Theorem 1 -/

theorem cr_of_sc (h : Good f) (k0 : K0 ≤ K) (sc : SCf K f) : CRf (K^5) f := by
  have M := h.toMass
  have t := K0_two
  have k2 : 2 ≤ K := t.trans k0
  have p0 : 0 ≤ K := by linarith
  have e31 (n : ℕ) (w : Ray) : L f n (C w) ≤ K*(S f n w+S f n (g false w)) := by
    simpa using sc (n+1) (co true (C w))
  have main (n : ℕ) (u : Ray) :
      L f (n+1) (co true (C u)) ≤ K^5*L f (n+1) (co false u) := by
    obtain ⟨q,rfl⟩ : ∃ q, u = g true q := ⟨C (g true (C u)),(g_inv true u).symm⟩
    set X := S f n (g true q)+S f n (g false (g true q)) with hX
    have X0 : 0 ≤ X := (add_pos (M.S_pos _ _) (M.S_pos _ _)).le
    have a1 : L f n q ≤ K*X := by
      have := e31 n (g true q); rwa [M.L_refl] at this
    have a2 : S f n (C q) ≤ K*L f n q := by simpa using sc n (C q)
    have a3 : L f n (g false q) ≤ K*(S f n q+S f n (C q)) := by
      have := e31 n (C (g false q))
      rwa [C_C,M.S_refl,g_C_g] at this
    have a4 := e31 n q
    have a5 := (M.S_lt_L n q).le
    have a6 := (M.S_lt_L n (g false q)).le
    have b1 : S f n (C q) ≤ K*(K*X) := a2.trans (by gcongr)
    have b2 : L f n (g false q) ≤ K*(K*X+K*(K*X)) := a3.trans (by gcongr; linarith)
    have b3 : L f n (C q) ≤ K*(K*X+K*(K*X+K*(K*X))) := a4.trans (by gcongr <;> linarith)
    rw [M.two_C,Lf]
    have : K+K^2+K^3+K^4 ≤ K^5 := by
      have h2 : 0 ≤ K-2 := by linarith
      have : K^5-(K+K^2+K^3+K^4) = (K-2)*(K^4+K^3+K^2+K+1)+2 := by ring
      have : 0 ≤ (K-2)*(K^4+K^3+K^2+K+1) := by positivity
      linarith
    calc _ ≤ (K+K^2+K^3+K^4)*X := by nlinarith
      _ ≤ _ := by gcongr
  intro n y
  cases n with
  | zero => exact (h.low 0 y).1.trans (mul_le_mul_of_nonneg_right
      (low_pow k0 (by norm_num) (by norm_num)) (M.L_pos _ _).le)
  | succ n =>
    obtain ⟨u,rfl⟩ | ⟨u,rfl⟩ := split y
    · have a := main n (C u)
      have b := h.order n u
      have c := h.order n (C u)
      have : 0 ≤ K^5 := by positivity
      rw [C_C] at a
      rw [C_co]
      exact b.le.trans (a.trans (mul_le_mul_of_nonneg_left c.le this))
    · have a := main n (C u)
      rw [C_C] at a
      rwa [C_co]

/-! ### Theorem 3 -/

lemma sc_of_cr (h : Good f) (cr : CRf K f) : SCf K f := fun n y =>
  (h.S_lt_L n y).le.trans (cr n y)
lemma ch_of_cr (h : Good f) (k : 0 ≤ K) (cr : CRf K f) : CHf K f := fun n z =>
  (cr n z).trans (by gcongr; linarith [h.S_pos n z])
lemma op_of_cr (cr : CRf K f) : OPf K f := fun n x => by simpa using cr n (co false x)

lemma fc_of_cr (h : Good f) (k0 : K0 ≤ K) (cr : CRf K f) : FCf (K^2) f := by
  have := K0_two
  have p0 : 0 ≤ K := by linarith
  intro n v
  cases n with
  | zero => exact (h.low 0 v).2.trans (mul_le_mul_of_nonneg_right
      (low_pow k0 (by norm_num) (by norm_num)) (h.L_pos _ _).le)
  | succ n =>
    have a := cr (n+1) (co true v)
    have b := (h.order n (C v)).le
    have c := cr (n+1) (co true (C v))
    simp only [C_co,C_C,Bool.not_true] at a c
    calc _ ≤ K*L f (n+1) (co false (C v)) := a
      _ ≤ K*(K*L f (n+1) (co false v)) := by gcongr; exact b.trans c
      _ = _ := by ring

theorem cr_of_fc (h : Good f) (k0 : K0 ≤ K) (fc : FCf K f) : CRf (K^3) f := by
  have M := h.toMass
  have := K0_two
  have p0 : 0 ≤ K := by linarith
  have k1 : 1 ≤ K := by linarith
  have main (n : ℕ) (u : Ray) : L f n (co false (C u)) ≤ K*L f n (co true u) := by
    cases n with
    | zero =>
      have := (h.low 0 (co false (C u))).1
      simp only [C_co,C_C,Bool.not_false] at this
      exact this.trans (mul_le_mul_of_nonneg_right ((low_le (by norm_num)).trans k0)
        (M.L_pos _ _).le)
    | succ n =>
      have a := fc (n+2) (C (g true (co true u)))
      rw [M.two_C,Lf] at a
      simp only [g2t,C_co,Bool.not_false,Bool.not_true,St,g1t,Sf,g_C_g] at a
      rw [M.L_refl] at a
      have b := (M.S_lt_L n (C (g true u))).le
      rw [M.L_refl] at b
      have c := M.L_pos (n+1) (co true u)
      calc _ ≤ K*(L f n (g true u)+S f n (C (g true u))) := by linarith
        _ ≤ K*L f (n+1) (co true u) := by
          rw [Lt]; exact mul_le_mul_of_nonneg_left (by linarith) p0
  intro n y
  obtain ⟨u,rfl⟩ | ⟨u,rfl⟩ := split y
  · have a := main n (C u)
    rw [C_C] at a
    rw [C_co]
    exact a.trans (mul_le_mul_of_nonneg_right (by
      calc K = K^1 := (pow_one K).symm
        _ ≤ K^3 := pow_le_pow_right₀ k1 (by norm_num)) (M.L_pos _ _).le)
  · have a := fc n u
    have b := main n (C u)
    have c := fc n (C u)
    rw [C_C] at b
    rw [C_co]
    calc _ ≤ K*(K*(K*L f n (co false (C u)))) := by
          refine a.trans ?_; gcongr; refine b.trans ?_; gcongr
      _ = _ := by rw [Bool.not_true]; ring

/-- §3.4. -/
theorem fc_of_ch (h : Good f) (k0 : K0 ≤ K) (ch : CHf K f) : FCf (K^40) f := by
  have M := h.toMass
  have k2 : 2 ≤ K := K0_two.trans k0
  have p0 : 0 ≤ K := by linarith
  have s (n : ℕ) (y : Ray) : 0 ≤ S f n y := (M.S_pos n y).le
  have l (n : ℕ) (y : Ray) : 0 ≤ L f n y := (M.L_pos n y).le
  have sl (n : ℕ) (y : Ray) : S f n y ≤ L f n y := (M.S_lt_L n y).le
  have CH (n : ℕ) (y : Ray) : B K 1 (L f n y) (S f n y+L f n (C y)) :=
    .k1 k2 (add_nonneg (s _ _) (l _ _)) (ch n y)
  -- (3.2)
  have e32 (n : ℕ) (v : Ray) :
      B K 2 (L f (n+1) (co true v)) (L f n v+S f n (g true v)) := by
    have a := CH n (g true v)
    rw [M.L_refl] at a
    have nn := add_nonneg (l n v) (s n (g true v))
    have b : B K 0 (S f n (g true v)+L f n v) (L f n v+S f n (g true v)) :=
      .of k2 nn (add_comm _ _).le
    rw [Lt]
    exact (B.of k2 nn (by linarith [s n (g true v)])).ad (a.tr b)
  have step0 (n : ℕ) : ∀ q, S f n (g true q) ≤ K*(L f n q+L f n (C q)) := by
    induction n with
    | zero =>
      intro q
      have a := h.near.g true q
      have b := h.pos q
      have c := sl 0 q
      have d := l 0 (C q)
      change f (g true q) ≤ _
      change f q ≤ _ at c
      nlinarith
    | succ m ih =>
      intro q
      obtain ⟨u,rfl⟩ | ⟨u,rfl⟩ := split q
      · have a := ch (m+2) (co true (co false u))
        rw [Lt,St,C_co,C_co] at a
        have b := M.lemma_two m (C u)
        have c := sl (m+1) (g true (co false u))
        have d := l (m+1) (co false u)
        rw [C_co]
        calc _ ≤ K*(L f (m+1) (co false u)+L f (m+2) (co false (co true (C u)))) := by
              simp only [Bool.not_false,Bool.not_true] at a; linarith
          _ ≤ _ := by gcongr; exact b
      · have a := ih (g true u)
        rw [M.L_refl] at a
        have b := l (m+1) (C (co true u))
        rw [g2t,Sf,Lt]
        exact a.trans (mul_le_mul_of_nonneg_left (by linarith) p0)
  intro n v
  have low (n3 : n ≤ 3) : L f n (co true v) ≤ K^40*L f n (co false v) :=
    (h.low n v).2.trans (mul_le_mul_of_nonneg_right (low_pow k0 n3 (by norm_num)) (l _ _))
  obtain n3 | ⟨n,rfl⟩ : n ≤ 3 ∨ ∃ j, n = j+4 := by
    by_cases q : n ≤ 3
    · exact .inl q
    · exact .inr ⟨n-4,by omega⟩
  · exact low n3
  clear low
  obtain ⟨t,rfl⟩ | ⟨t,rfl⟩ := split v
  · -- Step 2
    set J := L f (n+4) (co false (co false t)) with hJ
    have J0 : 0 ≤ J := l _ _
    have hJ' : J = S f (n+2) t+L f (n+2) (g false t) := by rw [hJ]; simp
    have a := e32 (n+3) (co false t)
    rw [g2f,St,Lf] at a
    have b1 : S f (n+2) t+S f (n+2) (g false t) ≤ J := by
      rw [hJ']; linarith [sl (n+2) (g false t)]
    suffices q : B K 20 (S f (n+2) (g false (g false t))+L f (n+2) (C (g false (g false t)))) J from
      (a.tr ((B.of k2 J0 b1).ad ((CH _ _).tr q))).up (by norm_num)
    obtain ⟨r,rfl⟩ | ⟨r,rfl⟩ := split t
    · set A := g false r with hA
      have e : J = S f (n+1) r+(L f (n+1) A+L f (n+1) (g true A)) := by rw [hJ']; simp [hA]
      have c1 : S f (n+2) (g false (g false (co false r))) ≤ J := by
        rw [g1f,g1t,Sf,e]; linarith [sl (n+1) (g true A),s (n+1) r,l (n+1) A]
      have c2 := CH (n+1) (C A)
      rw [C_C,hA,M.S_refl,← hA] at c2
      have c3 : L f (n+2) (C (g false (g false (co false r)))) =
          L f (n+1) A+L f (n+1) (C A) := by
        rw [g1f,g1t,C_co]; exact M.two_C _ _
      have c4 : S f (n+1) r+L f (n+1) A ≤ J := by rw [e]; linarith [l (n+1) (g true A)]
      have c5 : L f (n+1) A ≤ J := by linarith [s (n+1) r]
      rw [c3]
      have := (B.of k2 J0 c1).ad ((B.of k2 J0 c5).ad (c2.tr (.of k2 J0 c4)))
      exact ⟨k2,J0,this.up (by norm_num)⟩
    · set b := g true r with hb
      set H := g false b with hH
      have e : J = L f (n+1) r+(S f (n+1) b+S f (n+1) H) := by rw [hJ']; simp [hb,hH]
      have g11 : g false (g false (co true r)) = co true H := by simp [hb,hH]
      have c1 : L f (n+2) (C (co true H)) = S f (n+1) b+S f (n+1) (C b) := by
        rw [C_co]; change L f (n+2) (co false (C H)) = _
        rw [Lf,hH,M.S_refl,g_C_g]
      have c2 : S f (n+1) (C b) ≤ L f (n+1) r := by
        have := sl (n+1) (C b); rwa [hb,M.L_refl,← hb] at this
      have c3 : S f (n+1) b+S f (n+1) (C b) ≤ J := by rw [e]; linarith [s (n+1) H]
      have c4 := CH (n+1) H
      rw [g11,St,c1]
      have c6 : L f (n+1) r+S f (n+1) b ≤ J := by rw [e]; linarith [s (n+1) H]
      have c7 : S f (n+1) H ≤ J := by rw [e]; linarith [s (n+1) b,l (n+1) r]
      suffices q : B K 6 (L f (n+1) (C H)) (L f (n+1) r+S f (n+1) b) by
        have := (c4.tr ((B.of k2 J0 c7).ad (q.tr (.of k2 J0 c6)))).ad (B.of k2 J0 c3)
        exact ⟨k2,J0,this.up (by norm_num)⟩
      have nn := add_nonneg (l (n+1) r) (s (n+1) b)
      obtain ⟨o,rfl⟩ | ⟨o,rfl⟩ := split r
      · set E := g false (g false o) with hE
        have d1 : L f (n+1) (C H) = L f n E+L f n (C E) := by
          rw [hH,hb,g2f,g1t,C_co]; exact M.two_C _ _
        have d2 : S f (n+1) b = L f n E := by rw [hb,g2f,St]
        have d3 := CH n (C E)
        rw [C_C,hE,M.S_refl,← hE] at d3
        have d4 : S f n (g false o)+L f n E ≤ L f (n+1) (co false o)+S f (n+1) b := by
          rw [d2,Lf]; linarith [s n o]
        rw [d1]
        have := (B.of k2 nn (show L f n E ≤ _ by rw [← d2]; linarith [l (n+1) (co false o)])).ad
          (d3.tr (.of k2 nn d4))
        exact ⟨k2,nn,this.up (by norm_num)⟩
      · set E := g true (g true o) with hE
        have d1 : L f (n+1) (C H) = S f n E+S f n (C E) := by
          rw [hH,hb,g2t,g1f,C_co]; change L f (n+1) (co false _) = _
          rw [Lf,M.S_refl,g_C_g]
        have d2 : S f (n+1) b = S f n E := by rw [hb,g2t,Sf]
        have d3 : S f n (C E) ≤ L f n (g true o) := by
          have := sl n (C E); rwa [hE,M.L_refl,← hE] at this
        have := B.of k2 nn (show L f (n+1) (C H) ≤ _ by rw [d1,d2,Lt]; linarith [l n o])
        exact ⟨k2,nn,this.up (by norm_num)⟩
  · -- Step 1
    have nn := l (n+4) (co false (co true t))
    have a := e32 (n+3) (co true t)
    have b1 := step0 (n+2) (g true t)
    rw [M.L_refl] at b1
    have b2 : B K 1 (S f (n+3) (g true (co true t))) (L f (n+3) (co true t)) :=
      .k1 k2 (l _ _) (by rw [g2t,Sf,Lt]; linarith)
    have b3 := B.of k2 (l (n+3) (co true t)) le_rfl
    have c1 := CH (n+2) (g true t)
    rw [M.L_refl] at c1
    have c2 : L f (n+4) (co false (co true t)) = L f (n+2) t+S f (n+2) (g true t) := by simp
    have c3 : B K 2 (L f (n+3) (co true t)) (L f (n+4) (co false (co true t))) := by
      rw [Lt]
      exact (B.of k2 nn (by rw [c2]; linarith [s (n+2) (g true t)])).ad
        (c1.tr (.of k2 nn (by rw [c2,add_comm])))
    exact (a.tr ((b3.ad b2).tr c3)).up (by norm_num)

lemma op_one (h : Good f) (k2 : 2 ≤ K) (op : OPf K f) (n : ℕ) {w v : Ray}
    (e : g true w = co false v) : B K 1 (L f n (g true w)) (L f n w) := by
  have M := h.toMass
  have := op n v
  rw [show co true (C v) = C (co false v) by simp,← e,M.L_refl] at this
  exact .k1 k2 (M.L_pos _ _).le this

lemma op_two (h : Good f) (k2 : 2 ≤ K) (op : OPf K f) (n : ℕ) (w : Ray) :
    B K 1 (S f n w+S f n (g false w)) (L f n (C w)+L f n (g true (C w))) :=
  .k1 k2 (add_nonneg (h.L_pos _ _).le (h.L_pos _ _).le) (by simpa using op (n+1) w)

/-- §3.5, first bound: x = 1y. -/
lemma op_step1 (h : Good f) (k2 : 2 ≤ K) (op : OPf K f) (n : ℕ) (y : Ray) :
    B K 12 (L f (n+2) (g true (co false y))) (L f (n+2) (co false y)+L f (n+2) (C (co false y))) := by
  have M := h.toMass
  have s (n : ℕ) (y : Ray) : 0 ≤ S f n y := (M.S_pos n y).le
  have l (n : ℕ) (y : Ray) : 0 ≤ L f n y := (M.L_pos n y).le
  have Q0 := add_nonneg (l (n+2) (co false y)) (l (n+2) (C (co false y)))
  have JQ := op_two h k2 op (n+2) (g true (co false y))
  rw [M.L_refl,g_C_g] at JQ
  obtain ⟨q,hq⟩ : ∃ q, q = g false (g false y) := ⟨_,rfl⟩
  have gx : g true (co false y) = co true q := by rw [hq,g2f]
  have J' : S f (n+2) (g true (co false y))+S f (n+2) (g false (g true (co false y))) =
      L f (n+1) q+S f (n+1) (g true q) := by rw [gx,g1t,St,Sf]
  have J0 := add_nonneg (l (n+1) q) (s (n+1) (g true q))
  have d1 := B.of k2 J0 (le_add_of_nonneg_right (s (n+1) (g true q)))
  have d2 := B.of k2 J0 (le_add_of_nonneg_left (l (n+1) q))
  have goal : L f (n+2) (g true (co false y)) = L f (n+1) q+L f (n+1) (g true q) := by rw [gx,Lt]
  have JQ' := JQ
  rw [J'] at JQ'
  rw [goal]
  obtain ⟨p,rfl⟩ | ⟨p,rfl⟩ := split y
  · obtain ⟨δ,hδ⟩ : ∃ δ, g true q = co true δ := ⟨_,by rw [hq,g1f,g1t,g2f]⟩
    have w' : g false (g false (g true (co false (co false p)))) = co true (co false (g true δ)) := by
      rw [gx,g1t,hδ,g1f,g1t]
    obtain ⟨W,hW⟩ : ∃ W, W = g true (g false (co true (co false (co false p)))) := ⟨_,rfl⟩
    have e1 : S f (n+3) W = L f (n+2) (co true (co false (g true δ))) := by
      rw [hW,g1t,g2f,St,w']
    have e2 : L f n (g true δ) ≤ S f (n+3) W+S f (n+3) (g false W) := by
      have a := (h.three n (g true δ)).2
      have b := l n (g true (g false (g false (g true δ))))
      have c := s (n+3) (g false W)
      rw [e1,Lt,g2f,Lt,Lf]
      linarith
    have e3 := op_two h k2 op (n+3) W
    have e4 : L f (n+3) (C W) = L f (n+1) q+S f (n+1) (g true q) := by
      rw [hW,M.L_refl,g1t,Lf,J']
    have e5 : L f (n+3) (g true (C W)) =
        L f (n+2) (co false (co false p))+L f (n+2) (C (co false (co false p))) := by
      rw [hW,g_C_g,g1t,C_co]; exact M.two_C _ _
    rw [e4,e5] at e3
    have e7 := (e3.tr (JQ'.ad (.of k2 Q0 le_rfl)))
    have e8 : B K 3 (L f n (g true δ)) (L f (n+2) (co false (co false p))+
        L f (n+2) (C (co false (co false p)))) := ⟨k2,Q0,e2.trans e7.le⟩
    have e9 : L f (n+1) (g true q) = S f (n+1) (g true q)+L f n (g true δ) := by rw [hδ,Lt,St]
    have r := (d1.tr JQ').ad ((d2.tr JQ').ad e8)
    rw [← e9] at r
    exact ⟨k2,Q0,r.up (by norm_num)⟩
  · obtain ⟨δ,hδ⟩ : ∃ δ, g true q = co false δ := ⟨_,by rw [hq,g1t,g1f,g2t]⟩
    have r := (d1.ad ((op_one h k2 op (n+1) hδ).tr d1)).tr JQ'
    exact ⟨k2,Q0,r.up (by norm_num)⟩

/-- §3.5, second bound. -/
lemma op_step2 (h : Good f) (k2 : 2 ≤ K) (op : OPf K f) (n : ℕ) (y : Ray) :
    B K 20 (L f (n+2) (C (co false y)))
      (L f (n+2) (co false y)+L f (n+3) (C (co true (co false y)))) := by
  have M := h.toMass
  have s (n : ℕ) (y : Ray) : 0 ≤ S f n y := (M.S_pos n y).le
  have l (n : ℕ) (y : Ray) : 0 ≤ L f n y := (M.L_pos n y).le
  have nn := add_nonneg (l (n+2) (co false y)) (l (n+3) (C (co true (co false y))))
  have cx : C (co false y) = co true (C y) := C_co _ _
  have dD : L f (n+3) (C (co true (co false y))) = L f (n+1) (C y)+S f (n+1) (g true (C y)) := by
    rw [C_co,cx]; change L f (n+3) (co false _) = _
    rw [Lf,g1t,St,Sf]
  have o1 : L f (n+1) (C y) ≤ L f (n+2) (co false y)+L f (n+3) (C (co true (co false y))) := by
    rw [dD]; linarith [l (n+2) (co false y),s (n+1) (g true (C y))]
  have O := B.of k2 nn o1
  rw [cx,Lt]
  obtain ⟨t,rfl⟩ | ⟨t,rfl⟩ := split y
  · have r := O.ad ((op_one h k2 op (n+1) (w := C (co false t)) (v := g true (g true (C t)))
      (by rw [C_co]; exact g2t _)).tr O)
    exact ⟨k2,nn,r.up (by norm_num)⟩
  · obtain ⟨k,hk⟩ : ∃ k, k = g false (g false (C t)) := ⟨_,rfl⟩
    obtain ⟨e,he⟩ : ∃ e, e = g true k := ⟨_,rfl⟩
    have gη : g true (C (co true t)) = co true k := by rw [C_co,hk]; exact g2f _
    have D2 : L f (n+3) (C (co true (co false (co true t)))) =
        S f n (C t)+S f n (g false (C t))+L f n k := by
      rw [dD,gη,St,C_co]; change L f (n+1) (co false _)+_ = _; rw [Lf]
    have I0 := add_nonneg (l n k) (l n (C k))
    have FI := op_two h k2 op n e
    rw [he,M.L_refl,g_C_g,← he] at FI
    have b1 := (h.three n e).2
    obtain ⟨W,hW⟩ : ∃ W, W = g true (co false e) := ⟨_,rfl⟩
    have b2 := op_two h k2 op (n+1) W
    have b3 : L f (n+1) (C W) = S f n e+S f n (g false e) := by rw [hW,M.L_refl,Lf]
    have b4 : L f (n+1) (g true (C W)) = L f n k+L f n (C k) := by
      rw [hW,g_C_g,C_co]; change L f (n+1) (co true _) = _
      rw [Lt,he,M.L_refl,g_C_g]
    rw [b3,b4] at b2
    have b5 : L f n (g false (g false e)) ≤ S f (n+1) W+S f (n+1) (g false W) := by
      rw [hW,g2f,St]; exact le_add_of_nonneg_right (s _ _)
    have r0 := B.of k2 I0 le_rfl
    have b7 : B K 3 (L f n (g false (g false e))) (L f n k+L f n (C k)) :=
      ⟨k2,I0,b5.trans (b2.tr (FI.ad r0)).le⟩
    have b8 : B K 5 (L f n e) (L f n k+L f n (C k)) := ⟨k2,I0,b1.le.trans (FI.ad b7).le⟩
    have c1 := (h.three n (C k)).2
    rw [hk,M.S_refl,g_C_g,M.S_refl,g_C_g,C_C,← hk] at c1
    have c2 : L f n t ≤ L f (n+2) (co false (co true t)) := by
      rw [Lf,g1t,St,Sf]; exact le_add_of_nonneg_right (s _ _)
    have c3 := B.of k2 nn (show L f n k+L f n (C k) ≤ _ by rw [D2]; linarith)
    have c4 := B.of k2 nn (show L f n k ≤ _ by
      rw [D2]; linarith [s n (C t),s n (g false (C t)),l (n+2) (co false (co true t))])
    have r := O.ad (c4.ad (b8.tr c3))
    rw [gη,Lt,← he]
    exact ⟨k2,nn,r.up (by norm_num)⟩

/-- §3.5. -/
theorem ch_of_op (h : Good f) (k0 : K0 ≤ K) (op : OPf K f) : CHf (K^40) f := by
  have M := h.toMass
  have k2 : 2 ≤ K := K0_two.trans k0
  have p0 : 0 ≤ K := by linarith
  have s (n : ℕ) (y : Ray) : 0 ≤ S f n y := (M.S_pos n y).le
  have l (n : ℕ) (y : Ray) : 0 ≤ L f n y := (M.L_pos n y).le
  intro n z
  have nn := add_nonneg (s n z) (l n (C z))
  obtain n3 | ⟨n,rfl⟩ : n ≤ 3 ∨ ∃ j, n = j+3 := by
    by_cases q : n ≤ 3
    · exact .inl q
    · exact .inr ⟨n-3,by omega⟩
  · have a := (h.low n z).1
    have b := low_pow k0 n3 (m := 40) (by norm_num)
    have c : 0 ≤ K^40 := by positivity
    calc _ ≤ lowB n*L f n (C z) := a
      _ ≤ K^40*L f n (C z) := mul_le_mul_of_nonneg_right b (l _ _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [s n z]) c
  obtain ⟨x,rfl⟩ | ⟨x,rfl⟩ := split z
  · have a := op (n+3) x
    rw [C_co] at nn ⊢
    exact (B.k1 k2 nn (a.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (s _ _)) p0))).up (by norm_num)
  have dl := l (n+3) (C (co true x))
  rw [St] at nn ⊢
  have X1 := B.of k2 nn (le_add_of_nonneg_right dl)
  suffices q : B K 38 (L f (n+2) (g true x)) (L f (n+2) x+L f (n+3) (C (co true x))) by
    rw [Lt]
    exact (X1.ad q).up (by norm_num)
  obtain ⟨y,rfl⟩ | ⟨y,rfl⟩ := split x
  · have r := (op_step1 h k2 op n y).tr (X1.ad (op_step2 h k2 op n y))
    exact ⟨k2,nn,r.up (by norm_num)⟩
  · have r := (op_one h k2 op (n+2) (w := co true y) (g2t y)).tr X1
    exact ⟨k2,nn,r.up (by norm_num)⟩

end Kol.Lc
#print axioms Kol.Lc.cr_of_sc
#print axioms Kol.Lc.cr_of_fc
#print axioms Kol.Lc.fc_of_ch
#print axioms Kol.Lc.ch_of_op
