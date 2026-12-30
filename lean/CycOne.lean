import CycSub

/-! different-means, Theorem 1: four sequences over {1,3}. A symbol (e,s) has the phase e (false for
the table A, true for B) and the state s: 0, 1, 2, 3 for 1₁, 1₃, 3₁, 3₃. -/
namespace Kol.Cy
open Finset
open Kol.MA (IsD UFreq)
namespace One

abbrev S := Bool × Fin 4

/-- The table A (mark kept). -/
def tA : Fin 4 → List (Fin 4) := ![[0],[3],[0,1,0],[3,2,3]]

/-- The table B (mark exchanged). -/
def tB : Fin 4 → List (Fin 4) := ![[1],[2],[1,0,1],[2,3,2]]

def sg (x : S) : List S := (if x.1 then tB x.2 else tA x.2).map fun s => (!x.1,s)

/-- The letter of a state. -/
def lt (s : Fin 4) : ℕ := if s.val < 2 then 1 else 3

/-- The mark of a state: the letter of the run below. -/
def mk (s : Fin 4) : Bool := s.val % 2 = 1

def p (x : S) : ℕ := lt x.2

def h (x : S) : ℕ := if mk x.2 then 3 else 1

def bt (i : ℕ) : Bool := i % 2 = 1

def A (i : ℕ) : Finset S := univ.filter fun x => x.1 = bt i

def z0 : Fin 4 → S := ![(false,1),(true,3),(false,2),(true,0)]

def z (i : ℕ) : S := z0 ⟨i % 4,Nat.mod_lt _ (by decide)⟩

def R (x y : S) : Prop := x.1 = y.1 ∧ mk x.2 ≠ mk y.2

instance : DecidableRel R := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

lemma per4 {q : ℕ → Prop} (per : ∀ i, q (i+4) ↔ q i) (h : ∀ i < 4, q i) (i : ℕ) : q i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    by_cases w : i < 4
    · exact h i w
    · have := (per (i-4)).mpr (ih (i-4) (by omega))
      rwa [Nat.sub_add_cancel (by omega)] at this

lemma z4 (i : ℕ) : z (i+4) = z i := by unfold z; simp

lemma bt2 (i : ℕ) : bt (i+2) = bt i := by unfold bt; simp

lemma A2 (i : ℕ) : A (i+2) = A i := by unfold A; rw [bt2]

lemma A4 (i : ℕ) : A (i+4) = A i := (A2 (i+2)).trans (A2 i)

theorem cyc : Cyc sg p h 8 A z R where
  P0 := by decide
  zA := per4 (fun i => by rw [z4,A4]) (by decide)
  zP := fun i => (z4 (i+4)).trans (z4 i)
  AP := fun i => (A4 (i+4)).trans (A4 i)
  mem := per4 (fun i => by rw [show i+4+1 = i+1+4 by omega,A4,A4])
    (fun i hi => by interval_cases i <;> decide)
  len := by decide
  pos := by decide
  letter := by decide
  first := per4 (fun i => by rw [show i+4+1 = i+1+4 by omega,z4,z4]) (by decide)
  chain := by decide
  joint := by decide
  alt := by decide
  two := per4 (fun i => by rw [A4]) (by decide)
  all := per4 (fun i => by rw [A4]) (fun i hi => by interval_cases i <;> decide +kernel)

/-- The four sequences. -/
noncomputable def Y (i : ℕ) : ℕ → ℕ := Row sg p 8 z i

lemma Y4 (i : ℕ) : Y (i+4) = Y i := row_of (z4 i)

lemma p_two (x : S) : p x = 1 ∨ p x = 3 := by revert x; decide

/-! The frequencies. -/

/-- The weights: twice p in the even rows, twice pA in the odd rows. -/
noncomputable def w (a : ℝ) (i : ℕ) (x : S) : ℝ :=
  if bt i then ![1+2*a*(1+a),2*a*(1+a),a,1+a] x.2 else ![1-2*a*(1+a),1-a,2*a*(1+a),a] x.2

noncomputable def c (a : ℝ) (i : ℕ) : ℝ := if bt i then (1+a)/a else 1

lemma sum_A (i : ℕ) (g : S → ℝ) : ∑ x ∈ A i, g x =
    g (bt i,0)+g (bt i,1)+g (bt i,2)+g (bt i,3) := by
  unfold A
  rw [sum_filter,Fintype.sum_prod_type,Fintype.sum_bool]
  cases bt i <;> simp [Fin.sum_univ_four]

lemma bt_succ (i : ℕ) : bt (i+1) = !bt i := by
  unfold bt
  rcases Nat.mod_two_eq_zero_or_one i with e | e
  · rw [Nat.add_mod,e]; rfl
  · rw [Nat.add_mod,e]; rfl

variable {a : ℝ}

lemma step (a0 : 0 < a) (r : 2*a^3+5*a^2+a-1 = 0) (i : ℕ) (g : S → ℝ) :
    ∑ x ∈ A i, w a i x*((sg x).map g).sum = c a i*∑ y ∈ A (i+1), w a (i+1) y*g y := by
  rw [sum_A,sum_A]
  unfold w c
  rw [bt_succ]
  cases bt i
  · simp [sg,tA]; ring
  · simp [sg,tB]
    field_simp
    linear_combination (g (false,0)+g (false,1))*r

lemma pos (a0 : 0 < a) (r : 2*a^3+5*a^2+a-1 = 0) : 0 < 1-2*a*(1+a) ∧ a < 1 := by
  have : 0 < a^2 := by positivity
  have : 0 < a^3 := by positivity
  constructor
  · by_contra q
    push Not at q
    nlinarith
  · nlinarith

lemma w_pos (a0 : 0 < a) (r : 2*a^3+5*a^2+a-1 = 0) (i : ℕ) : ∀ x ∈ A i, 0 < w a i x := by
  obtain ⟨u,v⟩ := pos a0 r
  rintro ⟨e,s⟩ -
  unfold w
  cases bt i
  · fin_cases s
    · simpa using u
    · simpa using v
    · simp; positivity
    · simpa using a0
  · fin_cases s <;> simp <;> positivity

lemma mean (a0 : 0 < a) (r : 2*a^3+5*a^2+a-1 = 0) {i : ℕ} {f : ℝ}
    (F : Mean sg 8 A i (ib p 3) f) : f = if bt i then 1/(2+2*a) else (1+2*a)/(2+2*a) := by
  have m := cyc.mean_wt (w a) (c a) (fun i => by unfold c; split <;> positivity) (w_pos a0 r)
    (fun i => by
      have : bt (i+8) = bt i := by unfold bt; simp [Nat.add_mod]
      unfold w; rw [this]) (step a0 r) F
  rw [sum_A,sum_A] at m
  unfold w ib p lt at m
  cases e : bt i
  · rw [e] at m
    simp at m
    simp only [Bool.false_eq_true,ite_false]
    rw [eq_div_iff (by positivity)]
    linear_combination (1+a)*m+r
  · rw [e] at m
    simp at m
    simp only [ite_true]
    rw [eq_div_iff (by positivity)]
    have k : (1+a+2*a*(1+a)) ≠ 0 := by positivity
    have : f*(2+2*a)*((1+a)*(1+2*a)) = 1*((1+a)*(1+2*a)) := by
      linear_combination (1+a)*m
    exact mul_right_cancel₀ (by positivity) this

theorem root : ∃! a : ℝ, 0 < a ∧ 2*a^3+5*a^2+a-1 = 0 := by
  have ct : Continuous fun a : ℝ => 2*a^3+5*a^2+a-1 := by fun_prop
  obtain ⟨a,ha,e⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num) ct.continuousOn
    (show (0:ℝ) ∈ Set.Icc _ _ by norm_num)
  have a0 : 0 < a := lt_of_le_of_ne ha.1 fun q => by rw [← q] at e; norm_num at e
  refine ⟨a,⟨a0,e⟩,fun b ⟨b0,hb⟩ => ?_⟩
  have e' : 2*a^3+5*a^2+a-1 = 0 := e
  have k : (b-a)*(2*(b^2+a*b+a^2)+5*(a+b)+1) = 0 := by linear_combination hb-e'
  rcases mul_eq_zero.mp k with q | q
  · linarith
  · exact absurd q (by positivity)

theorem root_value (a0 : 0 < a) (r : 2*a^3+5*a^2+a-1 = 0) : 0.340665 < a ∧ a < 0.340666 := by
  constructor
  · by_contra q
    push Not at q
    have h2 : a^2 ≤ 0.340665^2 := by gcongr
    have h3 : a^3 ≤ 0.340665^3 := by gcongr
    norm_num at h2 h3 q
    linarith
  · by_contra q
    push Not at q
    have h2 : 0.340666^2 ≤ a^2 := by gcongr
    have h3 : 0.340666^3 ≤ a^3 := by gcongr
    norm_num at h2 h3 q
    linarith

theorem freq (a0 : 0 < a) (r : 2*a^3+5*a^2+a-1 = 0) (i : ℕ) :
    UFreq 3 (Y i) (if bt i then 1/(2+2*a) else (1+2*a)/(2+2*a)) := by
  obtain ⟨f,F⟩ := cyc.mean_ex i (ib p 3)
  rw [← mean a0 r F]
  exact cyc.ufreq F

/-- A cycle of four derivatives over {1,3} with the first letters 1, 3, 3, 1. -/
def Is (Y : ℕ → ℕ → ℕ) : Prop := (∀ i, Y (i+4) = Y i) ∧ (∀ i r, Y i r = 1 ∨ Y i r = 3) ∧
  (∀ i, IsD (Y (i+1)) (Y i)) ∧ Y 0 0 = 1 ∧ Y 1 0 = 3 ∧ Y 2 0 = 3 ∧ Y 3 0 = 1

lemma is_Y : Is Y := by
  have e : ∀ i, Y i 0 = p (z i) := row_zero cyc
  exact ⟨Y4,fun i r => p_two _,cyc.der,by rw [e]; rfl,by rw [e]; rfl,by rw [e]; rfl,by rw [e]; rfl⟩

theorem unique {Y' : ℕ → ℕ → ℕ} (h : Is Y') : Y' = Y := by
  obtain ⟨a1,a2,a3,b0,b1,b2,b3⟩ := h
  obtain ⟨c1,c2,c3,d0,d1,d2,d3⟩ := is_Y
  refine cycle_unique (by decide) a1 c1 a3 c3 a2 c2 (per4 (fun i => by rw [a1,c1]) ?_)
  intro i hi
  interval_cases i
  · rw [b0,d0]
  · rw [b1,d1]
  · rw [b2,d2]
  · rw [b3,d3]

/-- Every word of x is a word of y. -/
def Sub (x y : ℕ → ℕ) : Prop := ∀ a l, ∃ b, ∀ t < l, x (a+t) = y (b+t)

lemma sub {i j : ℕ} (e : A i = A j) : Sub (Y i) (Y j) := fun a l => by
  obtain ⟨b,hb⟩ := cyc.same e a l
  exact ⟨b,fun t ht => congrArg p (hb t ht)⟩

end One

open Kol.Cy.One in
/-- **Theorem 1.** Rows are indexed by ℕ with period 4. -/
theorem theorem_one : ∃ Y : ℕ → ℕ → ℕ, Is Y ∧ (∀ Y', Is Y' → Y' = Y) ∧
    (∀ i, MA.Smooth 3 (Y i) ∧ MA.Morphic (Y i)) ∧
    (Sub (Y 0) (Y 2) ∧ Sub (Y 2) (Y 0) ∧ Sub (Y 1) (Y 3) ∧ Sub (Y 3) (Y 1)) ∧
    ∀ a : ℝ, 0 < a → 2*a^3+5*a^2+a-1 = 0 →
      UFreq 3 (Y 0) ((1+2*a)/(2+2*a)) ∧ UFreq 3 (Y 2) ((1+2*a)/(2+2*a)) ∧
      UFreq 3 (Y 1) (1/(2+2*a)) ∧ UFreq 3 (Y 3) (1/(2+2*a)) :=
  ⟨Y,is_Y,fun _ => unique,fun i => ⟨cyc.smooth p_two i,cyc.morphic i⟩,
    ⟨sub rfl,sub rfl,sub rfl,sub rfl⟩,
    fun _ a0 r => ⟨freq a0 r 0,freq a0 r 2,freq a0 r 1,freq a0 r 3⟩⟩

#print axioms theorem_one
#print axioms One.root
#print axioms One.root_value
end Kol.Cy
