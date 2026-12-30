import KolakoskiCore.DZFair

/-! structure/cut-averages, Sections 1.1 and 1.2: the lengths `S`, `L`, the maps `g₁`, `g₂`, `C` on
strings, the recursions (1.1), (1.2), and the masses `σ[w]`, `ν[w]` with (1.3), (1.4).
Letters are `Bool` (`true` is the letter 2). -/
namespace Kol.Ca
open List
open DZ.Ray (Sg)

/-- S_{m+1}(w), m = |w|: the sum of the letters of the row after m steps from a 1. -/
def S (w : List Bool) : ℕ := valsum (W false w)
/-- L_{m+1}(w), m = |w|. -/
def L (w : List Bool) : ℕ := valsum (W true w)
/-- The crossing map g_c on strings. -/
def g (c : Bool) (w : List Bool) : List Bool := Bf [c] w

/-- S_{m+1} is the length after m+1 steps, for each last first letter. -/
lemma S_length (w : List Bool) (b : Bool) : (W false (w++[b])).length = S w := by
  rw [W,Wf_snoc,length_E]; rfl
lemma L_length (w : List Bool) (b : Bool) : (W true (w++[b])).length = L w := by
  rw [W,Wf_snoc,length_E]; rfl

@[simp] lemma S_nil : S [] = 1 := rfl
@[simp] lemma L_nil : L [] = 2 := rfl
lemma S_false (u : List Bool) : S (false::u) = S u := rfl
lemma S_true (u : List Bool) : S (true::u) = L u := rfl
lemma Wf_pair (a b : Bool) (u : List Bool) : Wf [a,b] u = Wf [a] u++Wf [b] (g a u) := by
  rw [show [a,b] = [a]++[b] from rfl,Wf_append]; rfl
lemma valsum_app (u v : List Bool) : valsum (u++v) = valsum u+valsum v := by
  simp [valsum]
lemma L_false (u : List Bool) : L (false::u) = S u+S (g false u) := by
  change valsum (Wf [false,false] u) = _
  rw [Wf_pair,valsum_app]; rfl
lemma L_true (u : List Bool) : L (true::u) = L u+L (g true u) := by
  change valsum (Wf [true,true] u) = _
  rw [Wf_pair,valsum_app]; rfl

/-- (1.1), the maps g_c. -/
lemma g_cons (c i : Bool) (u : List Bool) :
    g c (i::u) = (!i)::(if c then g i (g i u) else g i u) := by
  have h (i : Bool) : Bf [i,i] u = Bf [i] (Bf [i] u) := by
    rw [show [i,i] = [i]++[i] from rfl,Bf_append]
  cases c <;> cases i <;> first | rfl | exact congrArg _ (h _)
lemma J_cons (i : Bool) (u : List Bool) : J (i::u) = (!i)::J u := rfl
@[simp] lemma g_nil (c : Bool) : g c [] = [] := rfl
@[simp] lemma J_nil : J [] = [] := rfl
@[simp] lemma g_length (c : Bool) (w : List Bool) : (g c w).length = w.length := Bf_length _ _
@[simp] lemma J_length (w : List Bool) : (J w).length = w.length := by simp [J]
@[simp] lemma J_J (w : List Bool) : J (J w) = w := by simp [J,Function.comp_def]

lemma valsum_rev (w : List Bool) : valsum w.reverse = valsum w := by
  simp [valsum]
/-- (1.2): S(Cg₁w) = S(w), L(Cg₂w) = L(w). -/
lemma S_refl (w : List Bool) : S (J (g false w)) = S w := by
  have h := Wf_reverse [false] w
  rw [S,S,W,W,← valsum_rev (Wf [false] w),← h]; rfl
lemma L_refl (w : List Bool) : L (J (g true w)) = L w := by
  have h := Wf_reverse [true] w
  rw [L,L,W,W,← valsum_rev (Wf [true] w),← h]; rfl

/-- (1.2): Cg_cCg_c = 1. -/
lemma JgJg (c : Bool) (w : List Bool) : J (g c (J (g c w))) = w := by
  have h : ∀ n, ∀ c w, w.length ≤ n → J (g c (J (g c w))) = w := by
    intro n
    induction n with
    | zero => intro c w h; rw [length_eq_zero_iff.1 (Nat.le_zero.1 h)]; rfl
    | succ n ih =>
      intro c w h
      cases w with
      | nil => rfl
      | cons i u =>
        have hu : u.length ≤ n := by simpa using h
        rw [g_cons,J_cons,g_cons,J_cons]
        simp only [Bool.not_not]
        congr 1
        cases c
        · exact ih i u hu
        · change J (g i (g i (J (g i (g i u))))) = u
          have e : g i (J (g i (g i u))) = J (g i u) := by
            have := ih i (g i u) (by simpa using hu)
            rw [← this,J_J,this]
          rw [e,ih i u hu]
  exact h _ c w le_rfl

lemma gJgJ (c : Bool) (w : List Bool) : g c (J (g c (J w))) = w := by
  have h := congrArg J (JgJg c (J w)); rwa [J_J,J_J] at h

lemma valsum_E (b : Bool) (w : List Bool) :
    valsum (E true w)+valsum (E false w) = 3*valsum w ∧ valsum (E b w) ≤ 2*valsum w := by
  have h (b) : valsum (E b w) = valsum w+(E b w).count true := by
    rw [valsum_eq,length_E]
  have c (b) : (E b w).count true ≤ valsum w := by
    rw [← length_E b w]; exact count_le_length
  have e : E true w = (E false w).map (!·) := E_not_map w false
  have f : (E true w).count true+(E false w).count true = valsum w := by
    have a := DZ.count_add (E false w)
    have q : (E true w).count true = (E false w).count false := by
      rw [e]; exact count_map_of_injective _ _ Bool.not_injective false
    rw [length_E] at a; omega
  exact ⟨by rw [h,h]; omega,by rw [h]; have := c b; omega⟩

/-- Consistency: the lengths of the two continuations add up to 3S(w). -/
lemma S_snoc (w : List Bool) : S (w++[true])+S (w++[false]) = 3*S w := by
  simp only [S,W,Wf_snoc]; exact (valsum_E true _).1
lemma L_snoc (w : List Bool) : L (w++[true])+L (w++[false]) = 3*L w := by
  simp only [L,W,Wf_snoc]; exact (valsum_E true _).1
lemma S_snoc_le (w : List Bool) (b : Bool) : S (w++[b]) ≤ 2*S w := by
  simp only [S,W,Wf_snoc]; exact (valsum_E b _).2
lemma L_snoc_le (w : List Bool) (b : Bool) : L (w++[b]) ≤ 2*L w := by
  simp only [L,W,Wf_snoc]; exact (valsum_E b _).2

lemma S_pos (w : List Bool) : 0 < S w ∧ 0 < L w := by
  have h (c : Bool) : 0 < valsum (W c w) :=
    (Nat.lt_of_lt_of_le Nat.zero_lt_one (DZ.Ray.W_pos c w)).trans_le (length_le_valsum _)
  exact ⟨h _,h _⟩
/-- (1.2): S ≤ L. -/
lemma S_le_L (w : List Bool) : S w ≤ L w := by
  cases w with
  | nil => simp
  | cons i u => cases i
                · rw [S_false,L_false]; omega
                · rw [S_true,L_true]; omega
/-- (1.2): L_n ≤ 2ⁿ. -/
lemma L_le (w : List Bool) : L w ≤ 2^(w.length+1) := by
  induction w using reverseRecOn with
  | nil => simp
  | append_singleton w b ih =>
    have := L_snoc_le w b
    rw [length_append,length_singleton,pow_succ]; omega

/-! ### The laws -/

/-- σ[w] = S_{m+1}(w)/3^m. -/
noncomputable def sg (w : List Bool) : ℝ := S w/3^w.length
/-- ν[w] = L_{m+1}(w)/(2·3^m). -/
noncomputable def nu (w : List Bool) : ℝ := L w/(2*3^w.length)

lemma sg_pos (w : List Bool) : 0 < sg w :=
  div_pos (Nat.cast_pos.2 (S_pos w).1) (by positivity)
lemma nu_pos (w : List Bool) : 0 < nu w :=
  div_pos (Nat.cast_pos.2 (S_pos w).2) (by positivity)
@[simp] lemma sg_nil : sg [] = 1 := by simp [sg]
@[simp] lemma nu_nil : nu [] = 1 := by simp [nu]
/-- (1.4) -/
lemma sg_false (u : List Bool) : sg (false::u) = sg u/3 := by
  rw [sg,sg,S_false,length_cons,pow_succ]; field_simp
lemma sg_true (u : List Bool) : sg (true::u) = 2*nu u/3 := by
  rw [sg,nu,S_true,length_cons,pow_succ]; field_simp
lemma nu_false (u : List Bool) : nu (false::u) = (sg u+sg (g false u))/6 := by
  rw [nu,sg,sg,L_false,length_cons,g_length,pow_succ]; push_cast; field_simp; ring
lemma nu_true (u : List Bool) : nu (true::u) = (nu u+nu (g true u))/3 := by
  rw [nu,nu,nu,L_true,length_cons,g_length,pow_succ]; push_cast; field_simp
/-- (1.3) -/
lemma sg_refl (w : List Bool) : sg (J (g false w)) = sg w := by
  rw [sg,sg,S_refl,J_length,g_length]
lemma nu_refl (w : List Bool) : nu (J (g true w)) = nu w := by
  rw [nu,nu,L_refl,J_length,g_length]
lemma sg_le (w : List Bool) : sg w ≤ 2*nu w := by
  have h : (S w:ℝ) ≤ L w := Nat.cast_le.2 (S_le_L w)
  rw [sg,nu,mul_div_assoc',mul_div_mul_left _ _ two_ne_zero]; gcongr
lemma sg_snoc (w : List Bool) : sg (w++[true])+sg (w++[false]) = sg w := by
  have h : (S (w++[true]):ℝ)+S (w++[false]) = 3*S w := by exact_mod_cast S_snoc w
  simp only [sg,length_append,length_singleton,pow_succ]
  rw [← add_div,h]; field_simp
lemma nu_snoc (w : List Bool) : nu (w++[true])+nu (w++[false]) = nu w := by
  have h : (L (w++[true]):ℝ)+L (w++[false]) = 3*L w := by exact_mod_cast L_snoc w
  simp only [nu,length_append,length_singleton,pow_succ]
  rw [← add_div,h]; field_simp

/-! ### Sums over strings -/

lemma Sg_g (n : ℕ) (c : Bool) (F : List Bool → ℝ) : Sg n (fun w => F (g c w)) = Sg n F :=
  DZ.Ray.Sg_Bf n [c] F
lemma Sg_J (n : ℕ) (F : List Bool → ℝ) : Sg n (fun w => F (J w)) = Sg n F := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    simp only [Sg,J_cons,Bool.not_true,Bool.not_false]
    rw [ih fun w => F (false::w),ih fun w => F (true::w),add_comm]
lemma Sg_nonneg {n : ℕ} {F : List Bool → ℝ} (h : ∀ w : List Bool, w.length = n → 0 ≤ F w) :
    0 ≤ Sg n F := by
  have := DZ.Ray.Sg_mono (F := fun _ => 0) h
  rwa [DZ.Ray.Sg_const,mul_zero] at this
lemma Sg_term {F : List Bool → ℝ} (h : ∀ w, 0 ≤ F w) (w : List Bool) : F w ≤ Sg w.length F := by
  induction w generalizing F with
  | nil => exact le_rfl
  | cons i u ih =>
    have a := Sg_nonneg (n := u.length) (F := fun w => F (true::w)) fun w _ => h _
    have b := Sg_nonneg (n := u.length) (F := fun w => F (false::w)) fun w _ => h _
    have c := ih (F := fun w => F (i::w)) fun w => h _
    simp only [length_cons,Sg]
    cases i <;> linarith
/-- The sum of a consistent mass function over the strings of each length. -/
lemma Sg_mass {p : List Bool → ℝ} (h : ∀ w, p (w++[true])+p (w++[false]) = p w) (n : ℕ) :
    Sg n p = p [] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [DZ.Ray.Sg_snoc]; simp only [h,ih]
lemma sg_sum (n : ℕ) : Sg n sg = 1 := by rw [Sg_mass sg_snoc,sg_nil]
lemma nu_sum (n : ℕ) : Sg n nu = 1 := by rw [Sg_mass nu_snoc,nu_nil]

/-- On two letters 11, 12, 21, 22: σ = (1,2,2,4)/9 and ν = (1,1,2,2)/6. -/
theorem two_letters :
    sg [false,false] = 1/9 ∧ sg [false,true] = 2/9 ∧ sg [true,false] = 2/9 ∧
    sg [true,true] = 4/9 ∧ nu [false,false] = 1/6 ∧ nu [false,true] = 1/6 ∧
    nu [true,false] = 2/6 ∧ nu [true,true] = 2/6 := by
  have g1 (c i : Bool) : g c [i] = [!i] := by rw [g_cons]; cases c <;> rfl
  simp only [sg_false,sg_true,nu_false,nu_true,sg_nil,nu_nil,g1,Bool.not_true,Bool.not_false,g_nil]
  norm_num
end Kol.Ca
