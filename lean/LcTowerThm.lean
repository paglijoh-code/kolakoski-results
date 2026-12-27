import LcTower
import KolakoskiCore.FGRow

/-! local-comparison, §4: Theorem 5, its corollary for K, and Lemma 6. -/
namespace Kol.Lc
open List Kol.FS

/-! ### Choosing the rows below a given row -/

/-- The run boundaries of the expansion of y, with 0 at the cut b. -/
def pz (y : ℤ → Bool) (b z : ℤ) : ℤ :=
  if b ≤ z then ∑ j ∈ Finset.range (z-b).toNat, (val (y (b+j)) : ℤ)
  else -∑ j ∈ Finset.range (b-z).toNat, (val (y (b-1-j)) : ℤ)

lemma pz_step (y : ℤ → Bool) (b z : ℤ) : pz y b (z+1) = pz y b z+val (y z) := by
  unfold pz
  rcases lt_or_ge z b with h | h
  · rw [ite_eq_right (show ¬b ≤ z by omega)]
    obtain ⟨m,hm⟩ : ∃ m : ℕ, b-z = m+1 := ⟨(b-z).toNat-1,by omega⟩
    rw [show (b-z).toNat = m+1 by omega,Finset.sum_range_succ,show b-1-(m : ℤ) = z by omega]
    by_cases q : b ≤ z+1
    · rw [ite_eq_left q]
      obtain rfl : m = 0 := by omega
      rw [show (z+1-b).toNat = 0 by omega]; simp
    · rw [ite_eq_right q,show (b-(z+1)).toNat = m by omega]; ring
  · rw [ite_eq_left h,ite_eq_left (show b ≤ z+1 by omega),
      show (z+1-b).toNat = (z-b).toNat+1 by omega,Finset.sum_range_succ,
      show b+((z-b).toNat : ℤ) = z by omega]

lemma pz_self (y : ℤ → Bool) (b : ℤ) : pz y b b = 0 := by simp [pz]
lemma pz_lt (y : ℤ → Bool) (b z : ℤ) : pz y b z < pz y b (z+1) := by
  rw [pz_step]; have := (Tower.val_bd (y z)).1; omega

lemma exists_run' {p : ℤ → ℤ} (h : ∀ z, p z < p (z+1)) (w : ℤ) : ∃ z, p z ≤ w ∧ w < p (z+1) := by
  induction w using Int.inductionOn' (b := p 0) with
  | zero => exact ⟨0,le_rfl,h 0⟩
  | succ w _ ih =>
    obtain ⟨z,h1,h2⟩ := ih
    by_cases q : w+1 < p (z+1)
    · exact ⟨z,by omega,q⟩
    · exact ⟨z+1,by omega,by have := h (z+1); omega⟩
  | pred w _ ih =>
    obtain ⟨z,h1,h2⟩ := ih
    by_cases q : p z ≤ w-1
    · exact ⟨z,q,by omega⟩
    · have := h (z-1)
      rw [sub_add_cancel] at this
      exact ⟨z-1,by omega,by rw [sub_add_cancel]; omega⟩

lemma run_unique {p : ℤ → ℤ} (h : ∀ z, p z < p (z+1)) {w y z : ℤ} (h1 : p z ≤ w)
    (h2 : w < p (z+1)) (h3 : p y ≤ w) (h4 : w < p (y+1)) : y = z := by
  have m := (strictMono_int_of_lt_succ h).monotone
  by_contra q
  rcases lt_or_gt_of_ne q with q | q
  · have := m (show y+1 ≤ z by omega); omega
  · have := m (show z+1 ≤ y by omega); omega

/-- The expansion of y whose run at the cut b has the letter c. -/
noncomputable def ez (y : ℤ → Bool) (b : ℤ) (c : Bool) (w : ℤ) : Bool :=
  c ^^ ((exists_run' (pz_lt y b) w).choose-b).bodd

lemma ez_eq (y : ℤ → Bool) (b : ℤ) (c : Bool) {w z : ℤ} (h1 : pz y b z ≤ w)
    (h2 : w < pz y b (z+1)) : ez y b c w = (c ^^ (z-b).bodd) := by
  have q := (exists_run' (pz_lt y b) w).choose_spec
  rw [ez,run_unique (pz_lt y b) h1 h2 q.1 q.2]

/-- The cut that carries the prescribed letters: a in the first row, 0 later. -/
def off (a : ℤ) : ℕ → ℤ
  | 0 => a
  | _+1 => 0

/-- New rows below y, with prescribed first letters x at the cut a. -/
noncomputable def low (y : ℤ → Bool) (a : ℤ) (x : Ray) : ℕ → ℤ → Bool
  | 0 => y
  | n+1 => ez (low y a x n) (off a n) (x n)

namespace Tower
variable (T : Tower) {i a b c d s t u v z w : ℤ} {n m : ℕ}

/-- The rows of T down to R i, and new rows below it with first letters x at the cut a. -/
noncomputable def regrow (i a : ℤ) (x : Ray) : Tower where
  R j := if j ≤ i then T.R j else low (T.R i) a x (j-i).toNat
  p j := if j < i then T.p j else pz (low (T.R i) a x (j-i).toNat) (off a (j-i).toNat)
  step j z := by
    rcases lt_trichotomy j i with h | h | h
    · rw [ite_eq_left h,ite_eq_left h.le]; exact T.step j z
    · subst h
      rw [ite_eq_right (lt_irrefl _),ite_eq_left le_rfl,sub_self]
      exact pz_step _ _ _
    · rw [ite_eq_right h.not_gt,ite_eq_right h.not_ge]; exact pz_step _ _ _
  letter j z w h1 h2 := by
    rcases lt_or_ge j i with h | h
    · rw [ite_eq_left h] at h1 h2 ⊢
      rw [ite_eq_left (show j+1 ≤ i by omega)]
      exact T.letter j z w h1 h2
    · rw [ite_eq_right h.not_gt] at h1 h2 ⊢
      rw [ite_eq_right (show ¬j+1 ≤ i by omega),show (j+1-i).toNat = (j-i).toNat+1 by omega]
      change ez _ _ _ w = (ez _ _ _ _ ^^ _)
      rw [ez_eq _ _ _ h1 h2,ez_eq _ _ _ le_rfl (pz_lt _ _ _),zero_sub,sub_eq_add_neg z,
        Int.bodd_add]
      cases x (j-i).toNat <;> cases z.bodd <;> cases (-off a (j-i).toNat).bodd <;> rfl

lemma regrow_R (h : a ≤ i) (x : Ray) : (T.regrow i b x).R a = T.R a := ite_eq_left h

lemma regrow_ray (i a : ℤ) (x : Ray) : (T.regrow i a x).ray i a = x := by
  have key (n : ℕ) : ∀ m : ℕ, (T.regrow i a x).rayF n (i+m) (off a m) = x (n+m) := by
    have hp (m : ℕ) : (T.regrow i a x).p (i+m) (off a m) = 0 := by
      change (if i+(m : ℤ) < i then _ else _ : ℤ → ℤ) _ = 0
      rw [ite_eq_right (by omega),show (i+(m : ℤ)-i).toNat = m by omega]; exact pz_self _ _
    induction n with
    | zero =>
      intro m
      change (T.regrow i a x).R (i+m+1) _ = _
      rw [hp]
      change (if i+(m : ℤ)+1 ≤ i then _ else _ : ℤ → Bool) 0 = _
      rw [ite_eq_right (by omega),show (i+(m : ℤ)+1-i).toNat = m+1 by omega,zero_add]
      change ez _ _ _ 0 = _
      have q := pz_lt (low (T.R i) a x m) (off a m) (off a m)
      rw [pz_self] at q
      rw [ez_eq _ _ _ (pz_self _ _).le q,sub_self]; simp
    | succ n ih =>
      intro m
      change (T.regrow i a x).rayF n (i+m+1) ((T.regrow i a x).p (i+m) (off a m)) = _
      rw [hp,show i+(m : ℤ)+1 = i+(m+1 : ℕ) by push_cast; ring,show (0 : ℤ) = off a (m+1) from rfl,ih]
      congr 1; omega
  funext n
  change (T.regrow i a x).rayF n i a = x n
  simpa [off] using key n 0

/-! ### Sliding a block, and Lemma 6 -/

/-- Local comparison in one tower with constants b and A: condition (c). -/
def LC (b : ℕ) (A : ℤ) : Prop := ∀ (n : ℕ) (i s : ℤ),
  T.M n i s (s+1) ≤ A*T.M n i (s+1) (s+1+b) ∧ T.M n i s (s+1) ≤ A*T.M n i (s-b) s

variable {T} {β : ℕ} {A : ℤ}

lemma LC.pos (h : T.LC β A) : 0 < A ∧ 1 ≤ β := by
  have a := (h 0 0 0).1
  change (0+1-0 : ℤ) ≤ A*(0+1+β-(0+1)) at a
  have : 0 < A*(β : ℤ) := by linarith
  have q : (0 : ℤ) < β := by
    rcases Nat.eq_zero_or_pos β with e | e
    · rw [e] at this; simp at this
    · exact_mod_cast e
  exact ⟨pos_of_mul_pos_left this q.le,by omega⟩

lemma LC.slide (h : T.LC β A) (n : ℕ) (i a : ℤ) (r : ℕ) :
    T.M n i a (a+β) ≤ (1+A)^r*T.M n i (a+r) (a+r+β) ∧
    T.M n i a (a+β) ≤ (1+A)^r*T.M n i (a-r) (a-r+β) := by
  have A0 := h.pos.1
  have up (a : ℤ) : T.M n i a (a+β) ≤ (1+A)*T.M n i (a+1) (a+1+β) := by
    have := (h n i a).1
    have m := T.M_mono (n := n) (i := i) (le_refl a) (show a+β ≤ a+1+β by omega)
    have := T.M_add n i a (a+1) (a+1+β)
    linarith
  have dn (a : ℤ) : T.M n i a (a+β) ≤ (1+A)*T.M n i (a-1) (a-1+β) := by
    have := (h n i (a-1+β)).2
    rw [show a-1+β-(β : ℤ) = a-1 by ring,show a-1+(β : ℤ)+1 = a+β by ring] at this
    have m := T.M_mono (n := n) (i := i) (show a-1 ≤ a by omega) (le_refl (a+(β : ℤ)))
    have := T.M_add n i (a-1) (a-1+β) (a+β)
    linarith
  induction r with
  | zero => simp
  | succ r ih =>
    have p : (0 : ℤ) ≤ (1+A)^r := by positivity
    constructor
    · refine ih.1.trans ((mul_le_mul_of_nonneg_left (up _) p).trans_eq ?_)
      rw [show a+((r+1 : ℕ) : ℤ) = a+r+1 by push_cast; ring]; ring
    · refine ih.2.trans ((mul_le_mul_of_nonneg_left (dn _) p).trans_eq ?_)
      rw [show a-((r+1 : ℕ) : ℤ) = a-r-1 by push_cast; ring]; ring

lemma LC.slides (h : T.LC β A) (n : ℕ) (i : ℤ) {r : ℕ} (h1 : a ≤ c+r) (h2 : c ≤ a+r) :
    T.M n i a (a+β) ≤ (1+A)^r*T.M n i c (c+β) := by
  have A0 := h.pos.1
  have mono {j : ℕ} (q : j ≤ r) : (1+A)^j*T.M n i c (c+β) ≤ (1+A)^r*T.M n i c (c+β) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by omega) q) (T.M_nonneg (by omega))
  rcases le_total a c with q | q
  · have := (h.slide n i a (c-a).toNat).1
    rw [show a+((c-a).toNat : ℤ) = c by omega] at this
    exact this.trans (mono (by omega))
  · have := (h.slide n i a (a-c).toNat).2
    rw [show a-((a-c).toNat : ℤ) = c by omega] at this
    exact this.trans (mono (by omega))

variable (T) in
lemma M_anc (d n : ℕ) (i a b : ℤ) :
    T.M (d+n) i a b = T.M n (i+d) (T.pos d i a) (T.pos d i b) := by
  unfold M; rw [T.pos_add,T.pos_add]

/-- The constant of Lemma 6. -/
def Bc (β : ℕ) (A : ℤ) (ρ : ℕ) : ℤ := 2^(3+β)*(1+A)^((ρ+1)*2^(3+β))

/-- **Lemma 6.** A letter against a letter 2 at distance at most ρ. -/
theorem LC.lemma_six (h : T.LC β A) {ρ : ℕ} (n : ℕ) (i : ℤ) (h1 : s ≤ t+ρ) (h2 : t ≤ s+ρ)
    (two : T.R i t = true) : T.M n i s (s+1) ≤ Bc β A ρ*T.M n i t (t+1) := by
  obtain ⟨A0,β1⟩ := h.pos
  set D := 3+β with hD
  have q1 : (1 : ℤ) ≤ (1+A)^((ρ+1)*2^D) := one_le_pow₀ (by omega)
  have p0 : (0 : ℤ) < 2^D := by positivity
  rcases lt_or_ge n D with q | q
  · have a := T.M_high n i s (s+1) (by omega)
    have b := T.one_le n i t
    have c : (2 : ℤ)^n ≤ 2^D := pow_le_pow_right₀ (by norm_num) q.le
    have e : (2 : ℤ)^D ≤ Bc β A ρ := le_mul_of_one_le_right p0.le q1
    have := mul_le_mul_of_nonneg_left b (p0.le.trans e)
    rw [show (s+1-s : ℤ) = 1 by ring] at a
    linarith
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le q
    rw [T.M_anc,T.M_anc]
    have tl := T.two_low β two
    rw [← hD] at tl
    have sh := T.M_high D i s (s+1) (by omega)
    rw [show (s+1-s : ℤ) = 1 by ring] at sh
    have R1 : T.M D i s (t+1) ≤ 2^D*(ρ+1) ∧ T.M D i t (s+1) ≤ 2^D*(ρ+1) := by
      have g (x y : ℤ) (hx : x ≤ y+ρ) (hy : y ≤ x+ρ) : T.M D i x (y+1) ≤ 2^D*(ρ+1) := by
        rcases le_total x (y+1) with q | q
        · exact (T.M_high D i _ _ q).trans (mul_le_mul_of_nonneg_left (by omega) p0.le)
        · have := (T.pos_mono D i).monotone q
          have : T.M D i x (y+1) ≤ 0 := by unfold M; omega
          exact this.trans (by positivity)
      exact ⟨g s t h1 h2,g t s h2 h1⟩
    have m1 := T.pos_mono D i (show s < s+1 by omega)
    have m2 := T.pos_mono D i (show t < t+1 by omega)
    have cast : (((ρ+1)*2^D : ℕ) : ℤ) = 2^D*(ρ+1) := by push_cast; ring
    rw [← cast] at R1
    rw [Bc,← hD]
    generalize (ρ+1)*2^D = r at R1 q1 ⊢
    unfold M at tl R1 sh
    have each (u : ℤ) (u1 : T.pos D i s ≤ u) (u2 : u < T.pos D i (s+1)) :
        T.M m (i+D) u (u+1) ≤
          (1+A)^r*T.M m (i+D) (T.pos D i t) (T.pos D i (t+1)) := by
      have a := T.M_mono (n := m) (i := i+D) (le_refl u) (show u+1 ≤ u+β by omega)
      have b := h.slides (a := u) (c := T.pos D i t) (r := r) m (i+D) (by omega) (by omega)
      have c := T.M_mono (n := m) (i := i+D) (le_refl (T.pos D i t))
        (show T.pos D i t+β ≤ T.pos D i (t+1) by omega)
      exact a.trans (b.trans (mul_le_mul_of_nonneg_left c (by positivity)))
    have := T.M_sum m (i+D) (T.pos D i s) (T.pos D i (s+1)-T.pos D i s).toNat
      fun u u1 u2 => each u u1 (by omega)
    rw [show T.pos D i s+((T.pos D i (s+1)-T.pos D i s).toNat : ℤ) = T.pos D i (s+1) by omega] at this
    refine this.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_right (by omega) ?_
    exact mul_nonneg (by positivity) (T.M_nonneg m2.le)

lemma LC.mirror (h : T.LC β A) : T.mirror.LC β A := by
  intro n i s
  have := h n i (-(s+1))
  rw [show -(s+1)+1 = -s by ring] at this
  rw [M_mirror,M_mirror,M_mirror]
  refine ⟨?_,?_⟩
  · rw [show -(s+1+β) = -(s+1)-(β : ℤ) by ring]; exact this.2
  · rw [show -(s-β) = -s+(β : ℤ) by ring]; exact this.1

variable (T) in
/-- The first and the second letter 2 to the right of a. -/
lemma two_twos (i a : ℤ) : ∃ e t, a < e ∧ e ≤ a+3 ∧ e < t ∧ t ≤ e+3 ∧ T.R i e = true ∧
    T.R i t = true := by
  have g (a : ℤ) : ∃ e, a < e ∧ e ≤ a+3 ∧ T.R i e = true := by
    rcases T.has_two i (a+1) with h | h | h
    · exact ⟨_,by omega,by omega,h⟩
    · exact ⟨_,by omega,by omega,h⟩
    · exact ⟨_,by omega,by omega,h⟩
  obtain ⟨e,h1,h2,h3⟩ := g a
  obtain ⟨t,h4,h5,h6⟩ := g e
  exact ⟨e,t,h1,h2,h4,h5,h3,h6⟩

variable (T) in
lemma cover_pos (d : ℕ) (i s : ℤ) : ∃ a, T.pos d i a ≤ s ∧ s < T.pos d i (a+1) :=
  exists_run' (fun z => T.pos_mono d i (show z < z+1 by omega)) s

/-- A letter against a far interval to its right. -/
lemma LC.far (h : T.LC β A) (n x : ℕ) (i s : ℤ) :
    T.M n i s (s+1) ≤ Bc β A 6*T.M n i (s+1+x) (s+1+x+(7*2^(3+x) : ℕ)) := by
  obtain ⟨A0,-⟩ := h.pos
  obtain ⟨j,rfl⟩ : ∃ j, i = j+(3+x : ℕ) := ⟨i-(3+x : ℕ),by ring⟩
  obtain ⟨a,h1,h2⟩ := T.cover_pos (3+x) j s
  obtain ⟨e,t,e1,e2,t1,t2,e3,t3⟩ := T.two_twos j a
  have l6 := h.lemma_six (ρ := 6) (3+x+n) j (s := a) (t := t) (by push_cast; omega)
    (by push_cast; omega) t3
  rw [T.M_anc,T.M_anc] at l6
  have B0 : 0 ≤ Bc β A 6 := by unfold Bc; positivity
  have m := (T.pos_mono (3+x) j).monotone
  have low := T.two_low x e3
  have hi := T.M_high (3+x) j a (t+1) (by omega)
  have hi' : (2 : ℤ)^(3+x)*(t+1-a) ≤ 2^(3+x)*7 := mul_le_mul_of_nonneg_left (by omega) (by positivity)
  have m1 := m (show a+1 ≤ e by omega)
  have m2 := m (show e+1 ≤ t by omega)
  unfold M at low hi
  refine (T.M_mono h1 (by omega)).trans (l6.trans (mul_le_mul_of_nonneg_left ?_ B0))
  exact T.M_mono (by omega) (by push_cast; omega)

end Tower
end Kol.Lc
#print axioms Kol.Lc.Tower.LC.far
#print axioms Kol.Lc.Tower.regrow_ray
