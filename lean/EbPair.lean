import SrWord
import ScaleMass
import KolakoskiCore.FGHalf

/-! equal-types-phases, Lemma 9: the finite step. A place of a word is fixed, and the words between
this place and the other places are followed down the rows. In two steps at least a third of the
copies with a number of runs ≡ 2 mod 4 is lost on average. -/
namespace Kol.Eb
open Finset Kol.Sr

/-- The word U_m, m = |s|. -/
def dn (U s : List Bool) : List Bool := run (Od.X val) U s

lemma dn_snoc (U s : List Bool) (c : Bool) : dn U (s++[c]) = Od.X val c (dn U s) := by
  unfold dn; rw [run_append]; rfl

/-- L₀(U), …, L_{|s|+1}(U) are even. -/
def Bc (U s : List Bool) : Prop := 2 ∣ U.length ∧ ∀ l ≤ s.length, 2 ∣ Od.S val (dn U (s.take l))

instance (U s : List Bool) : Decidable (Bc U s) := by unfold Bc; infer_instance

lemma Bc.top {U s : List Bool} (h : Bc U s) : 2 ∣ Od.S val (dn U s) := by
  have := h.2 s.length le_rfl
  rwa [List.take_length] at this

lemma bc_snoc (U s : List Bool) (c : Bool) : Bc U (s++[c]) ↔ Bc U s ∧ 2 ∣ Od.S val (dn U (s++[c])) := by
  constructor
  · intro h
    refine ⟨⟨h.1,fun l hl => ?_⟩,h.top⟩
    have := h.2 l (by simp; omega)
    rwa [List.take_append_of_le_length hl] at this
  · rintro ⟨h,t⟩
    refine ⟨h.1,fun l hl => ?_⟩
    rcases (show l ≤ s.length ∨ l = s.length+1 by simp at hl; omega) with q | q
    · rw [List.take_append_of_le_length q]; exact h.2 l q
    · rw [List.take_of_length_le (by simp; omega)]; exact t

/-- Crossing U does not change the first letters exactly if the lengths are even. -/
lemma bc_fix (U s : List Bool) (e e' : Bool) :
    Od.g val U (s++[e,e']) = s++[e,e'] ↔ Bc U s := by
  rw [g_eq_iff]
  have k (l : ℕ) (hl : l ≤ s.length) : Ln val U (s++[e,e']) (l+1) = Od.S val (dn U (s.take l)) := by
    rw [Ln_succ _ _ (by simp; omega),Wd,List.take_append_of_le_length hl]; rfl
  constructor
  · intro h
    exact ⟨h 0 (by simp),fun l hl => by rw [← k l hl]; exact h _ (by simp; omega)⟩
  · rintro ⟨a,b⟩ m hm
    cases m with
    | zero => exact a
    | succ l => rw [k l (by simp at hm; omega)]; exact b l (by simp at hm; omega)

/-- The weight: the letter sum of the word under the letter c with the first letters s. -/
def wt (c : Bool) (s : List Bool) : ℕ := valsum (Wty (c::s))

lemma wt_snoc (c : Bool) (s : List Bool) (a : Bool) : wt c (s++[a]) = valsum (E a (Wty (c::s))) := by
  unfold wt; rw [← List.cons_append,FG.Wty_snoc (by simp)]

lemma wt_two (c : Bool) (s : List Bool) : wt c (s++[false])+wt c (s++[true]) = 3*wt c s := by
  rw [wt_snoc,wt_snoc]; exact Scale.two_readings _

lemma wt_le (c : Bool) (s : List Bool) (a : Bool) : wt c s ≤ wt c (s++[a]) := by
  rw [wt_snoc,valsum_eq,length_E]; exact Nat.le_add_right _ _

lemma wt_pos (c : Bool) (s : List Bool) : 0 < wt c s := by
  have := FG.Lty_pos (c::s) (by simp)
  unfold wt; rw [valsum_eq]; unfold Lty at this; omega

lemma lty_two (c : Bool) (s : List Bool) (a : Bool) : Lty (c::(s++[a])) = wt c s := by
  rw [← List.cons_append]; exact Lty_snoc (by simp) a

/-- For a word with N ≡ 2 mod 4 runs below, one of the two letters makes the later length odd. -/
lemma odd_one {U p : List Bool} (h : 2 ∣ Od.S val (dn U p)) (n : ¬ 4 ∣ Od.S val (dn U p)) (b : Bool) :
    ¬ 2 ∣ Od.S val (dn U (p++[false]++[b])) ∨ ¬ 2 ∣ Od.S val (dn U (p++[true]++[b])) := by
  have := two_up (v := val) false b (dn U p) h
  rw [dn_snoc,dn_snoc,dn_snoc,dn_snoc]
  change 2*(_+Od.S val (Od.X val b (Od.X val true (dn U p)))) = 3^2*_ at this
  omega

/-- One pair of places. -/
lemma one_pair (c : Bool) (U p : List Bool) :
    (∑ a : Bool, ∑ b : Bool, if Bc U (p++[a]++[b]) then wt c (p++[a]++[b]) else 0)+
      (if Bc U p ∧ ¬ 4 ∣ Od.S val (dn U p) then 3*wt c p else 0) ≤ if Bc U p then 9*wt c p else 0 := by
  by_cases h : Bc U p
  swap
  · have q : ∀ a b, ¬ Bc U (p++[a]++[b]) := fun a b k => h ((bc_snoc _ _ _).1 ((bc_snoc _ _ _).1 k).1).1
    have q' : ¬ (Bc U p ∧ ¬ 4 ∣ Od.S val (dn U p)) := fun k => h k.1
    rw [Fintype.sum_bool,Fintype.sum_bool,Fintype.sum_bool,ite_eq_right h,ite_eq_right q',
      ite_eq_right (q _ _),ite_eq_right (q _ _),ite_eq_right (q _ _),ite_eq_right (q _ _)]
    exact le_rfl
  have w := wt_two c p
  have w0 := wt_two c (p++[false])
  have w1 := wt_two c (p++[true])
  have l0 := wt_le c p false
  have l1 := wt_le c p true
  have m0 := wt_le c (p++[false]) false
  have m1 := wt_le c (p++[false]) true
  have m2 := wt_le c (p++[true]) false
  have m3 := wt_le c (p++[true]) true
  rw [ite_eq_left h,Fintype.sum_bool,Fintype.sum_bool,Fintype.sum_bool]
  by_cases n : 4 ∣ Od.S val (dn U p)
  · have q' : ¬ (Bc U p ∧ ¬ 4 ∣ Od.S val (dn U p)) := fun k => k.2 n
    rw [ite_eq_right q']
    split_ifs <;> omega
  · have q' : Bc U p ∧ ¬ 4 ∣ Od.S val (dn U p) := ⟨h,n⟩
    rw [ite_eq_left q']
    have q : ∀ a b, ¬ 2 ∣ Od.S val (dn U (p++[a]++[b])) → ¬ Bc U (p++[a]++[b]) := fun a b u k => u k.top
    rcases odd_one h.top n false with a | a <;> rcases odd_one h.top n true with b | b <;>
    · have a := q _ _ a
      have b := q _ _ b
      rw [ite_eq_right a,ite_eq_right b]
      split_ifs <;> omega

variable {ι : Type*} (J : Finset ι) (U : ι → List Bool)

/-- K: the places with the same type. -/
def Kc (s : List Bool) : ℕ := (J.filter fun j => Bc (U j) s).card
/-- V: those with a number of runs ≡ 2 mod 4. -/
def Vc (s : List Bool) : ℕ := (J.filter fun j => Bc (U j) s ∧ ¬ 4 ∣ Od.S val (dn (U j) s)).card

lemma Kc_anti (s : List Bool) (c : Bool) : Kc J U (s++[c]) ≤ Kc J U s :=
  card_le_card fun j h => by
    rw [mem_filter] at h ⊢; exact ⟨h.1,((bc_snoc _ _ _).1 h.2).1⟩

lemma Kc_pos {i : ι} (hi : i ∈ J) (h : U i = []) (s : List Bool) : 1 ≤ Kc J U s := by
  have e : ∀ t, dn [] t = [] := fun t => by
    induction t using List.reverseRecOn with
    | nil => rfl
    | append_singleton t c ih => rw [dn_snoc,ih]; rfl
  refine card_pos.2 ⟨i,mem_filter.2 ⟨hi,?_⟩⟩
  rw [h]
  exact ⟨by simp,fun l _ => by rw [e]; simp [Od.S]⟩

/-- 𝔼[K_{n+2} | 𝒢_n] ≤ K_n − V_n/3. -/
theorem count_step (c : Bool) (p : List Bool) :
    (∑ a : Bool, ∑ b : Bool, wt c (p++[a]++[b])*Kc J U (p++[a]++[b]))+3*wt c p*Vc J U p ≤
      9*wt c p*Kc J U p := by
  have h := sum_le_sum fun j (_ : j ∈ J) => one_pair c (U j) p
  rw [sum_add_distrib,sum_comm,← sum_filter,← sum_filter,sum_const,sum_const] at h
  rw [show ∑ a : Bool, ∑ b : Bool, wt c (p++[a]++[b])*Kc J U (p++[a]++[b]) = ∑ a : Bool, ∑ j ∈ J, ∑ b : Bool,
      if Bc (U j) (p++[a]++[b]) then wt c (p++[a]++[b]) else 0 from sum_congr rfl fun a _ => by
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]; rfl]
  simp only [smul_eq_mul] at h
  unfold Kc Vc
  linarith [h]

/-- The same for the logarithms. -/
theorem log_step {i : ι} (hi : i ∈ J) (h : U i = []) (c : Bool) (p : List Bool) :
    ∑ a : Bool, ∑ b : Bool, (wt c (p++[a]++[b]):ℝ)*Real.log (Kc J U (p++[a]++[b])) ≤
      9*wt c p*(Real.log (Kc J U p)-(Vc J U p:ℝ)/Kc J U p/3) := by
  have k : (0:ℝ) < Kc J U p := by exact_mod_cast Kc_pos J U hi h p
  have s : ((∑ a : Bool, ∑ b : Bool, wt c (p++[a]++[b])*Kc J U (p++[a]++[b]) : ℕ):ℝ)+3*wt c p*Vc J U p ≤
      9*wt c p*Kc J U p := by exact_mod_cast count_step J U c p
  have m : ∑ a : Bool, ∑ b : Bool, (wt c (p++[a]++[b]):ℝ) = 9*wt c p := by
    have w := wt_two c p
    have w0 := wt_two c (p++[false])
    have w1 := wt_two c (p++[true])
    simp only [Fintype.sum_bool]
    have : wt c (p++[true]++[true])+wt c (p++[true]++[false])+(wt c (p++[false]++[true])+
      wt c (p++[false]++[false])) = 9*wt c p := by omega
    exact_mod_cast this
  have e : ∑ a : Bool, ∑ b : Bool, (wt c (p++[a]++[b]):ℝ)*Real.log (Kc J U (p++[a]++[b])) ≤
      ∑ a : Bool, ∑ b : Bool, (wt c (p++[a]++[b]):ℝ)*
        (Real.log (Kc J U p)+((Kc J U (p++[a]++[b]):ℝ)/Kc J U p-1)) := by
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have q : (0:ℝ) < Kc J U (p++[a]++[b]) := by exact_mod_cast Kc_pos J U hi h _
    have := Real.log_le_sub_one_of_pos (div_pos q k)
    rw [Real.log_div q.ne' k.ne'] at this
    linarith
  refine e.trans ?_
  have f : ∑ a : Bool, ∑ b : Bool, (wt c (p++[a]++[b]):ℝ)*
        (Real.log (Kc J U p)+((Kc J U (p++[a]++[b]):ℝ)/Kc J U p-1)) =
      (∑ a : Bool, ∑ b : Bool, (wt c (p++[a]++[b]):ℝ))*(Real.log (Kc J U p)-1)+
      ((∑ a : Bool, ∑ b : Bool, wt c (p++[a]++[b])*Kc J U (p++[a]++[b]) : ℕ):ℝ)/Kc J U p := by
    push_cast
    simp only [Fintype.sum_bool]; field_simp; ring
  rw [f,m]
  have g := div_le_div_of_nonneg_right s k.le
  rw [add_div,mul_div_cancel_right₀ _ k.ne'] at g
  have : (3*wt c p*Vc J U p:ℝ)/Kc J U p = 9*wt c p*((Vc J U p:ℝ)/Kc J U p/3) := by ring
  rw [this] at g
  linarith

end Kol.Eb
#print axioms Kol.Eb.log_step
