import KolakoskiCore.RangeF4
import KolakoskiCore.FCThmB

/-! prefix-restart: the coupling of the two readings of a cut. -/
namespace Kol.Couple
open Function
variable {x y u v h : ℕ} {f : ℕ → ℝ} {C : ℝ}

/-- a(y): the last x with P(x) ≤ y. -/
def a (y : ℕ) : ℕ := Nat.findGreatest (fun x => P x ≤ y) y

lemma a_spec (y : ℕ) : P (a y) ≤ y ∧ y < P (a y+1) := by
  constructor
  · exact Nat.findGreatest_spec (P := fun x => P x ≤ y) (Nat.zero_le y) (by rw [P_zero]; omega)
  · by_contra! l
    have := le_P (a y+1)
    have g : a y+1 ≤ a y := Nat.le_findGreatest (P := fun x => P x ≤ y) (by omega) l
    omega

lemma a_eq (l : P x ≤ y) (r : y < P (x+1)) : a y = x := by
  obtain ⟨l',r'⟩ := a_spec y
  by_contra ne
  rcases lt_or_gt_of_ne ne with g|g
  · have := P_mono (show a y+1 ≤ x by omega); omega
  · have := P_mono (show x+1 ≤ a y by omega); omega

/-- The defining property: a(y) is the maximum. -/
theorem a_max (y : ℕ) : IsGreatest {x | P x ≤ y} (a y) := by
  refine ⟨(a_spec y).1,fun x hx => ?_⟩
  by_contra! l
  have := P_mono (show a y+1 ≤ x by omega)
  have := (a_spec y).2
  change P x ≤ y at hx
  omega

lemma a_mono : Monotone a := by
  intro x y h
  exact (a_max y).2 ((a_spec x).1.trans h)

lemma a_step (y : ℕ) : (P (a (y+1)) = y+1 ∧ a (y+1) = a y+1) ∨
    (P (a (y+1)) ≠ y+1 ∧ a (y+1) = a y) := by
  obtain ⟨l,r⟩ := a_spec y
  by_cases e : P (a y+1) = y+1
  · have : a (y+1) = a y+1 := a_eq e.le (by rw [← e]; exact P_lt_succ _)
    exact Or.inl ⟨by rw [this,e],this⟩
  · have : a (y+1) = a y := a_eq (by omega) (by omega)
    exact Or.inr ⟨by rw [this]; omega,this⟩

lemma a_pos (h : 1 ≤ y) : 1 ≤ a y := (a_max y).2 (by change P 1 ≤ y; rw [P_succ,P_zero]; exact h)
  
noncomputable def L (f : ℕ → ℝ) (y : ℕ) : ℝ := (f (a y)+f (a (y+1)))/2
def J (f : ℕ → ℝ) (y : ℕ) : ℝ := f y-f (y-1)

/-- Cut y is a positive image of P. -/
def Hit (y : ℕ) := P (a y) = y
instance (y : ℕ) : Decidable (Hit y) := inferInstanceAs (Decidable (P (a y) = y))

/-- The nonnegative operator acting on jumps. -/
noncomputable def R (g : ℕ → ℝ) (y : ℕ) : ℝ :=
  ((if Hit y then g (a y) else 0)+(if Hit (y+1) then g (a (y+1)) else 0))/2

lemma jump (f : ℕ → ℝ) (y : ℕ) : (if Hit (y+1) then J f (a (y+1)) else 0) =
    f (a (y+1))-f (a y) := by
  rcases a_step y with ⟨p,q⟩|⟨p,q⟩
  · rw [ite_eq_left (show Hit (y+1) from p),J,q,Nat.add_sub_cancel]
  · rw [ite_eq_right (show ¬ Hit (y+1) from p),q,sub_self]

/-- Step 1 of the proof. -/
theorem J_L (f : ℕ → ℝ) (h : 1 ≤ y) : J (L f) y = R (J f) y := by
  obtain ⟨z,rfl⟩ : ∃ z, y = z+1 := ⟨y-1,by omega⟩
  unfold R
  rw [jump,jump,J,L,L,Nat.add_sub_cancel]
  ring

lemma R_eq (g : ℕ → ℝ) (y : ℕ) : R g y =
    ((if Hit y then g (a y) else 0)+(if Hit (y+1) then g (a (y+1)) else 0))/2 := rfl

lemma J_iter (f : ℕ → ℝ) (h : ℕ) : ∀ y ≥ 1, J (L^[h] f) y = R^[h] (J f) y := by
  induction h with
  | zero => intro y _; rfl
  | succ h ih =>
    intro y hy
    rw [iterate_succ_apply',iterate_succ_apply',J_L _ hy]
    rw [R_eq (J (L^[h] f)),R_eq (R^[h] (J f)),ih _ (a_pos hy),ih _ (a_pos (by omega))]

/-- One application of R: full size only when both rows branch. -/
lemma R_le {g : ℕ → ℝ} {A B : ℝ} (ha : Hit y → |g (a y)| ≤ A)
    (hb : Hit (y+1) → |g (a (y+1))| ≤ B) (hA : 0 ≤ A) (hB : 0 ≤ B) : |R g y| ≤ (A+B)/2 := by
  unfold R
  rw [abs_div,abs_of_pos (two_pos : (0 : ℝ) < 2)]
  refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add ?_ ?_)) two_pos.le
  · split_ifs with c
    · exact ha c
    · rwa [abs_zero]
  · split_ifs with c
    · exact hb c
    · rwa [abs_zero]

lemma R_bound {g : ℕ → ℝ} (b : ∀ y ≥ 1, |g y| ≤ C) : ∀ y ≥ 1, |R g y| ≤ C := by
  intro y hy
  have C0 : 0 ≤ C := (abs_nonneg _).trans (b 1 le_rfl)
  have := R_le (g := g) (y := y) (fun _ => b _ (a_pos hy)) (fun _ => b _ (a_pos (by omega))) C0 C0
  linarith

lemma R_half {g : ℕ → ℝ} (b : ∀ y ≥ 1, |g y| ≤ C) (hy : 1 ≤ y) (n : ¬ (Hit y ∧ Hit (y+1))) :
    |R g y| ≤ C/2 := by
  have C0 : 0 ≤ C := (abs_nonneg _).trans (b 1 le_rfl)
  by_cases c : Hit y
  · have := R_le (g := g) (y := y) (B := 0) (fun _ => b _ (a_pos hy))
      (fun d => (n ⟨c,d⟩).elim) C0 le_rfl
    linarith
  · have := R_le (g := g) (y := y) (A := 0) (fun d => (c d).elim)
      (fun _ => b _ (a_pos (by omega))) le_rfl C0
    linarith

lemma next (h : Hit (y+1)) : a (y+1) = a y+1 := by
  rcases a_step y with ⟨-,q⟩|⟨p,-⟩
  · exact q
  · exact (p h).elim

lemma R_two {g : ℕ → ℝ} (b : ∀ y ≥ 1, |g y| ≤ C) (hy : 1 ≤ y)
    (n : ¬ (Hit y ∧ Hit (y+1) ∧ Hit (a y) ∧ Hit (a y+1) ∧ Hit (a y+2))) :
    |R (R g) y| ≤ 3/4*C := by
  have C0 : 0 ≤ C := (abs_nonneg _).trans (b 1 le_rfl)
  have b' := R_bound b
  by_cases c : Hit y ∧ Hit (y+1)
  · have e := next c.2
    by_cases d : Hit (a y) ∧ Hit (a y+1)
    · have q : ¬ (Hit (a (y+1)) ∧ Hit (a (y+1)+1)) := by
        rw [e]; exact fun w => n ⟨c.1,c.2,d.1,d.2,w.2⟩
      have := R_le (g := R g) (y := y) (fun _ => b' _ (a_pos hy))
        (fun _ => R_half b (a_pos (by omega)) q) C0 (by linarith)
      linarith
    · have := R_le (g := R g) (y := y) (fun _ => R_half b (a_pos hy) d)
        (fun _ => b' _ (a_pos (by omega))) (by linarith) C0
      linarith
  · have := R_half b' hy c
    linarith

/-- Step 2: three applications contract by 7/8. -/
theorem R_three {g : ℕ → ℝ} (b : ∀ y ≥ 1, |g y| ≤ C) : ∀ y ≥ 1, |R (R (R g)) y| ≤ 7/8*C := by
  intro y hy
  have C0 : 0 ≤ C := (abs_nonneg _).trans (b 1 le_rfl)
  have b2 := R_bound (R_bound b)
  by_cases c : Hit y ∧ Hit (y+1)
  · have e := next c.2
    by_cases p : Hit (a y) ∧ Hit (a y+1) ∧ Hit (a (a y)) ∧ Hit (a (a y)+1) ∧ Hit (a (a y)+2)
    · have q : ¬ (Hit (a (y+1)) ∧ Hit (a (y+1)+1) ∧ Hit (a (a (y+1))) ∧ Hit (a (a (y+1))+1) ∧
          Hit (a (a (y+1))+2)) := by
        rw [e,next p.2.1]
        rintro ⟨-,-,-,-,h3⟩
        obtain ⟨-,-,h0,h1,h2⟩ := p
        generalize a (a y) = w at h0 h1 h2 h3
        have n1 := next h1
        have n2 := next (y := w+1) h2
        have n3 := next (y := w+2) (by simpa [Nat.add_assoc] using h3)
        have e0 : P (a w) = w := h0
        have e1 : P (a (w+1)) = w+1 := h1
        have e2 : P (a (w+2)) = w+2 := h2
        have e3 : P (a (w+3)) = w+3 := by simpa [Hit,Nat.add_assoc] using h3
        rw [show w+1+1 = w+2 by omega] at n2
        rw [show w+2+1 = w+3 by omega] at n3
        rw [n3,n2,n1] at e3
        rw [n2,n1] at e2
        rw [n1] at e1
        have t := no_111 (a w)
        have s1 := P_succ (a w)
        have s2 := P_succ (a w+1)
        have s3 := P_succ (a w+1+1)
        rw [show a w+2 = a w+1+1 by omega] at t
        have o (c : Bool) (h : val c = 1) : c = false := by cases c <;> [rfl; exact absurd h (by decide)]
        have q1 : k (a w) = false := o _ (by omega)
        have q2 : k (a w+1) = false := o _ (by omega)
        have q3 : k (a w+1+1) = false := o _ (by omega)
        rw [q1,q2,q3] at t
        simp at t
      have := R_le (g := R (R g)) (y := y) (fun _ => b2 _ (a_pos hy))
        (fun _ => R_two b (a_pos (by omega)) q) C0 (by linarith)
      linarith
    · have := R_le (g := R (R g)) (y := y) (fun _ => R_two b (a_pos hy) p)
        (fun _ => b2 _ (a_pos (by omega))) (by linarith) C0
      linarith
  · have := R_half b2 hy c
    linarith

lemma R_iter {g : ℕ → ℝ} (b : ∀ y ≥ 1, |g y| ≤ C) (h : ℕ) :
    ∀ y ≥ 1, |R^[h] g y| ≤ (7/8)^(h/3)*C := by
  induction h using Nat.strong_induction_on with
  | _ h ih =>
  by_cases l : h < 3
  · rw [Nat.div_eq_of_lt l,pow_zero,one_mul]
    obtain rfl|rfl|rfl : h = 0 ∨ h = 1 ∨ h = 2 := by omega
    · exact b
    · exact R_bound b
    · exact R_bound (R_bound b)
  · obtain ⟨m,rfl⟩ : ∃ m, h = m+3 := ⟨h-3,by omega⟩
    intro y hy
    have := R_three (ih m (by omega)) y hy
    rw [show (m+3)/3 = m/3+1 by omega,pow_succ]
    rw [iterate_succ_apply',iterate_succ_apply',iterate_succ_apply']
    linarith

/-- The coupling estimate: |J Lʰ f| ≤ (7/8)^⌊h/3⌋ sup |J f| at all positive cuts. -/
theorem contraction (b : ∀ y ≥ 1, |J f y| ≤ C) (h : ℕ) :
    ∀ y ≥ 1, |J (L^[h] f) y| ≤ (7/8)^(h/3)*C := by
  intro y hy
  rw [J_iter f h y hy]
  exact R_iter b h y hy

lemma sum_jumps {g : ℕ → ℝ} {A : ℝ} (b : ∀ y ≥ 1, |J g y| ≤ A) (u n : ℕ) :
    |g (u+n)-g u| ≤ n*A := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := b (u+n+1) (by omega)
    rw [J,Nat.add_sub_cancel] at this
    have t := abs_sub_le (g (u+n+1)) (g (u+n)) (g u)
    rw [← Nat.add_assoc]
    push_cast
    linarith

lemma a_one : a 1 = 1 := a_eq (by decide +kernel) (by decide +kernel)
lemma a_two : a 2 = 1 := a_eq (by decide +kernel) (by decide +kernel)

lemma L_one (f : ℕ → ℝ) (h : ℕ) : L^[h] f 1 = f 1 := by
  induction h with
  | zero => rfl
  | succ h ih => rw [iterate_succ_apply',L,show 1+1 = 2 by rfl,a_one,a_two,ih]; ring_nf

lemma powers : Filter.Tendsto (fun h : ℕ => ((7 : ℝ)/8)^(h/3)) Filter.atTop (nhds 0) := by
  refine (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp ?_
  exact Nat.tendsto_div_const_atTop (by norm_num)

/-- Lʰ f(y) tends to f(1), for bounded jumps. -/
theorem limit (b : ∀ y ≥ 1, |J f y| ≤ C) (y : ℕ) :
    Filter.Tendsto (fun h => L^[h] f y) Filter.atTop (nhds (f 1)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have C0 : 0 ≤ C := (abs_nonneg _).trans (b 1 le_rfl)
  have z : Filter.Tendsto (fun h : ℕ => ((y : ℝ)+1)*(((7 : ℝ)/8)^(h/3)*C)) Filter.atTop (nhds 0) := by
    have := (powers.mul_const C).const_mul ((y : ℝ)+1)
    simpa using this
  refine squeeze_zero (fun _ => norm_nonneg _) (fun h => ?_) z
  have c := contraction b h
  have pos : 0 ≤ ((7 : ℝ)/8)^(h/3)*C := by positivity
  rw [Real.norm_eq_abs,← L_one f h]
  rcases Nat.eq_zero_or_pos y with rfl|hy
  · have := c 1 le_rfl
    rw [J] at this
    rw [abs_sub_comm]
    simpa using this
  · obtain ⟨n,rfl⟩ : ∃ n, y = 1+n := ⟨y-1,by omega⟩
    refine (sum_jumps c 1 n).trans (mul_le_mul_of_nonneg_right ?_ pos)
    push_cast; linarith

/-! ### The random maps -/

/-- The map with bit B. -/
def T (B : Bool) (y : ℕ) : ℕ := a (y+B.toNat)

/-- The cut reached from y with the bits B₀, …, B_{h-1}. -/
def run : (h : ℕ) → (Fin h → Bool) → ℕ → ℕ
  | 0, _, y => y
  | h+1, B, y => run h (fun i => B i.succ) (T (B 0) y)

lemma run_mono (h : ℕ) (B : Fin h → Bool) : Monotone (run h B) := by
  induction h with
  | zero => exact monotone_id
  | succ h ih => exact (ih _).comp fun x y l => a_mono (by omega)

/-- Lʰ f is the average of f over the 2ʰ bit strings. -/
lemma average (f : ℕ → ℝ) (h : ℕ) : ∀ y, ∑ B : Fin h → Bool, f (run h B y) = 2^h*L^[h] f y := by
  induction h with
  | zero => intro y; simp [run]
  | succ h ih =>
    intro y
    rw [← (Fin.consEquiv fun _ : Fin (h+1) => Bool).sum_comp,Fintype.sum_prod_type]
    have e (b : Bool) : ∑ B : Fin h → Bool, f (run (h+1) (Fin.consEquiv (fun _ => Bool) (b,B)) y) =
        2^h*L^[h] f (T b y) := by
      rw [← ih]; rfl
    rw [Fintype.sum_bool,e,e,iterate_succ_apply',L,pow_succ]
    change 2^h*L^[h] f (a (y+1))+2^h*L^[h] f (a (y+0)) = _
    rw [Nat.add_zero]
    ring_nf

/-- The bit strings for which the images of [u,v] have not all coalesced. -/
noncomputable def apart (u v h : ℕ) : Finset (Fin h → Bool) := by
  classical exact Finset.univ.filter fun B =>
    ∃ x y, u ≤ x ∧ x ≤ v ∧ u ≤ y ∧ y ≤ v ∧ (run h B x ≠ run h B y)

/-- Step 3: with fair bits, the probability that [u,v] has not coalesced by step h is at most
(v-u)(7/8)^⌊h/3⌋. -/
theorem coalesce (uv : u ≤ v) (h : ℕ) :
    ((apart u v h).card : ℝ)/2^h ≤ ((v-u : ℕ) : ℝ)*(7/8)^(h/3) := by
  classical
  have two : (0 : ℝ) < 2^h := by positivity
  rw [div_le_iff₀ two]
  have jb : ∀ y ≥ 1, |J (fun y => (y : ℝ)) y| ≤ 1 := by
    intro y hy
    rw [J,Nat.cast_sub hy]
    simp
  have s := sum_jumps (contraction jb h) u (v-u)
  rw [Nat.add_sub_cancel' uv,mul_one] at s
  have p : ((apart u v h).card : ℝ) ≤
      ∑ B : Fin h → Bool, ((run h B v : ℝ)-(run h B u : ℝ)) := by
    rw [Finset.card_eq_sum_ones,Nat.cast_sum]
    refine (Finset.sum_le_sum fun B hB => ?_).trans (Finset.sum_le_univ_sum_of_nonneg fun B => ?_)
    · have hB : ∃ x y, u ≤ x ∧ x ≤ v ∧ u ≤ y ∧ y ≤ v ∧ run h B x ≠ run h B y := by
        simpa [apart] using hB
      obtain ⟨x,y,a1,a2,a3,a4,ne⟩ := hB
      have m := run_mono h B
      have b1 := m a1
      have b2 := m a2
      have b3 := m a3
      have b4 := m a4
      have : run h B u+1 ≤ run h B v := by omega
      have : ((run h B u+1 : ℕ) : ℝ) ≤ (run h B v : ℕ) := by exact_mod_cast this
      push_cast at this ⊢
      linarith
    · exact sub_nonneg.2 (by exact_mod_cast run_mono h B uv)
  rw [Finset.sum_sub_distrib] at p
  have av := average (fun y => (y : ℝ)) h v
  have au := average (fun y => (y : ℝ)) h u
  rw [av,au,← mul_sub] at p
  have := (le_abs_self _).trans s
  nlinarith

end Kol.Couple
#print axioms Kol.Couple.a_max
#print axioms Kol.Couple.contraction
#print axioms Kol.Couple.coalesce
#print axioms Kol.Couple.limit
