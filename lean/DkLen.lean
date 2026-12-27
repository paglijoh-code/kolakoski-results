import DkMass

/-! dekking-law, (4.1) and (4.2): the length of a smooth word against its degree. -/
namespace Kol.Dk
open List Kol.CX
variable {w v : List Bool}

/-- The length of a word from its derivative: δ letters are deleted. -/
lemma len_deriv (hw : DB.Smooth w) (h : 2 ≤ w.length) : ∃ δ ≤ 2,
    w.length = (DB.Dw w).length+(DB.Dw w).count true+δ ∧ 1 ≤ (DB.Dw w).count true+δ := by
  obtain ⟨a,t,rfl⟩ : ∃ a t, w = a :: t := by
    cases w with
    | nil => simp at h
    | cons a t => exact ⟨a,t,rfl⟩
  obtain ⟨s,hs⟩ := runs (a :: t) (hw 0) a t rfl
  rw [hs] at h ⊢
  clear hs hw t
  cases s with
  | nil => simp [E] at h
  | cons x s =>
    rcases s.eq_nil_or_concat' with rfl | ⟨u,y,rfl⟩
    · cases x with
      | false => simp [E,val] at h
      | true => exact ⟨0,by omega,by cases a <;> decide,by cases a <;> decide⟩
    · cases x <;> cases y
      · refine ⟨2,le_rfl,?_,by omega⟩
        rw [CX.Dw_ff,length_E,valsum_eq]; simp; omega
      · refine ⟨1,by omega,?_,by omega⟩
        rw [CX.Dw_ft,length_E,valsum_eq]; simp; omega
      · refine ⟨1,by omega,?_,by omega⟩
        rw [CX.Dw_tf,length_E,valsum_eq]; simp; omega
      · refine ⟨0,by omega,?_,?_⟩
        · rw [CX.Dw_tt,length_E,valsum_eq]; simp
        · rw [CX.Dw_tt]; simp

lemma len_up (hw : DB.Smooth w) (h : 2 ≤ w.length) :
    3*(w.length+7) ≤ 5*((DB.Dw w).length+7) := by
  obtain ⟨δ,d,e,-⟩ := len_deriv hw h
  have c := (IG.count_ge false _ (smooth_nt _ (Dek.smooth_Dw hw)))
  have k := List.count_true_add_count_false (DB.Dw w)
  omega

lemma len_down (hw : DB.Smooth w) (h : 2 ≤ w.length) :
    (DB.Dw w).length+max 1 ((DB.Dw w).length/3) ≤ w.length := by
  obtain ⟨δ,-,e,f⟩ := len_deriv hw h
  have c := (IG.count_ge true _ (smooth_nt _ (Dek.smooth_Dw hw)))
  omega

/-- **(4.1)**: |w|+7 ≤ 7·(5/3)^{D+1} for a word of degree D. -/
theorem degree_ge : ∀ (n : ℕ) {w : List Bool}, DB.Smooth w → (DB.Dw^[n] w).length ≤ 1 →
    (∀ j < n, 2 ≤ (DB.Dw^[j] w).length) → (w.length+7 : ℝ) ≤ 7*(5/3)^(n+1)
  | 0,w,_,h,_ => by
    have : (w.length : ℝ) ≤ 1 := by exact_mod_cast h
    norm_num; linarith
  | n+1,w,hw,h,k => by
    have i := degree_ge n (Dek.smooth_Dw hw) h fun j hj => k (j+1) (by omega)
    have u : (3*(w.length+7) : ℝ) ≤ 5*((DB.Dw w).length+7) := by
      exact_mod_cast len_up hw (k 0 (by omega))
    rw [pow_succ]; linarith

/-- **(4.2)**: |w| ≥ 2+(4/3)^{H-2} for a word of mass 1/(2·3^H), H ≥ 2. -/
theorem degree_le : ∀ (n : ℕ) {w : List Bool}, DB.Smooth w → (DB.Dw^[n+2] w).length = 1 →
    (∀ j < n+2, 2 ≤ (DB.Dw^[j] w).length) → (2+(4/3)^n : ℝ) ≤ w.length
  | 0,w,hw,h,k => by
    have a := len_down hw (k 0 (by omega))
    have b : (DB.Dw (DB.Dw w)).length+max 1 ((DB.Dw (DB.Dw w)).length/3) ≤ (DB.Dw w).length :=
      len_down (Dek.smooth_Dw hw) (k 1 (by omega))
    have h : (DB.Dw (DB.Dw w)).length = 1 := h
    have : 3 ≤ w.length := by omega
    norm_num; exact this
  | n+1,w,hw,h,k => by
    have i := degree_le n (Dek.smooth_Dw hw) h fun j hj => k (j+1) (by omega)
    have a := len_down hw (k 0 (by omega))
    have u : (4*((DB.Dw w).length:ℝ)) ≤ 3*w.length+2 := by
      exact_mod_cast (by omega : 4*(DB.Dw w).length ≤ 3*w.length+2)
    rw [pow_succ]; linarith

/-- Long words have small mass. -/
lemma mass_small (N : ℕ) : ∃ L, ∀ w : List Bool, L ≤ w.length → m w ≤ (1/3)^N := by
  obtain ⟨L,hL⟩ := exists_nat_ge (7*(5/3:ℝ)^(N+1))
  refine ⟨L,fun w h => ?_⟩
  by_cases hw : DB.Smooth w
  · obtain ⟨n,a,b⟩ := exists_depth _ w le_rfl hw
    have g := degree_ge n hw b a
    have hl : (L:ℝ) ≤ w.length := by exact_mod_cast h
    have nN : N ≤ n := by
      by_contra! q
      have := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 5/3) (by omega : n+1 ≤ N+1)
      linarith
    rw [mass hw a b]
    calc _ ≤ 1/(3:ℝ)^n := by
          refine one_div_le_one_div_of_le (by positivity) ?_
          have : (0:ℝ) ≤ (DB.Dw^[n] w).length := Nat.cast_nonneg _
          nlinarith [pow_pos (by norm_num : (0:ℝ) < 3) n]
      _ = (1/3)^n := by rw [div_pow,one_pow]
      _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) nN
  · rw [m_null hw]; positivity

end Kol.Dk
#print axioms Kol.Dk.degree_ge
#print axioms Kol.Dk.degree_le
