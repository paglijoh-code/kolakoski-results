import BreakRealize
import KolakoskiCore.DZGrow

/-! # The path of left and right choices (results/structure/stopped-runs, sections 1 and 3)

A site e is the cut after e letters, so the letter at site e is `k (e-1)`, with `false` for 1 and
`true` for 2. `left e = P e - 1` and `right e = P e + 1` are the two neighbours. -/
namespace Kol.Stop
open List Kol.Seeds Kol.ReturnGaps Kol.Breaks

/-- The set E: even sites that carry 1 and have an odd prefix sum. -/
def Elig (e : ℕ) : Prop := e.bodd = false ∧ k (e-1) = false ∧ (P e).bodd = true

instance (e : ℕ) : Decidable (Elig e) := by unfold Elig; infer_instance

/-- The neighbour of e that lies in E. -/
def G (e : ℕ) : ℕ := if Elig (left e) then left e else right e

/-- The choice at e: `false` is L, `true` is R. -/
def turn (e : ℕ) : Bool := !decide (Elig (left e))

/-- The path from e in E starts with the given choices. -/
def Follows : List Bool → ℕ → Prop
  | [], e => Elig e
  | c::s, e => Elig e ∧ turn e = c ∧ Follows s (G e)

def go (c : Bool) (e : ℕ) : ℕ := if c then right e else left e

variable {e x : ℕ}

lemma Elig.two_lt (h : Elig e) : 2 < e := by
  obtain ⟨a,b,c⟩ := h
  by_contra! q
  interval_cases e
  · simp [P_zero] at c
  · simp at a
  · revert b; decide

/-- At an even site with letter 1, the left neighbour carries 1. -/
lemma letter_left (h : 1 ≤ e) (a : e.bodd = false) (b : k (e-1) = false) :
    k (left e-1) = false ∧ left e = P (e-1) := by
  obtain ⟨x,rfl⟩ : ∃ x, e = x+1 := ⟨e-1,by omega⟩
  rw [Nat.add_sub_cancel] at b ⊢
  have x1 : 1 ≤ x := by by_contra q; obtain rfl : x = 0 := by omega
                        simp at a
  have p : left (x+1) = P x := by unfold left; rw [P_succ,b]; rfl
  refine ⟨?_,p⟩
  rw [p,SQ.k_pred_P x1]
  simpa [Nat.bodd_succ] using a

lemma letter_right (a : e.bodd = false) : k (right e-1) = false := by
  unfold right; rw [Nat.add_sub_cancel,k_P,a]

/-- The prefix sums of the two neighbours differ by three. -/
lemma sums (h : 1 ≤ e) (a : e.bodd = false) (b : k (e-1) = false) :
    P (right e) = P (left e)+3 := by
  have l := (letter_left h a b).2
  have pe : P e = P (e-1)+1 := by
    have := P_succ (e-1); rw [Nat.sub_add_cancel h,b] at this; exact this
  have o : (e-1).bodd = true := by
    have : e.bodd = !(e-1).bodd := by rw [← Nat.bodd_succ]; congr 1; omega
    rw [a] at this; simpa using this.symm
  unfold right
  rw [l,P_succ,k_P,a,pe,P_succ,k_P,o]
  rfl

lemma even_left (h : 1 ≤ e) : (left e).bodd = !(P e).bodd := by
  have : P e = left e+1 := by have := le_P e; unfold left; omega
  rw [this,Nat.bodd_succ,Bool.not_not]

lemma even_right : (right e).bodd = !(P e).bodd := by unfold right; exact Nat.bodd_succ _

/-- Exactly one neighbour of a site in E is in E. -/
theorem exactly_one (h : Elig e) : Elig (left e) ↔ ¬ Elig (right e) := by
  have e1 : 1 ≤ e := by have := h.two_lt; omega
  obtain ⟨a,b,c⟩ := h
  have l := even_left e1
  have r := even_right (e := e)
  rw [c] at l r
  have s := congrArg Nat.bodd (sums e1 a b)
  rw [Nat.bodd_add] at s
  simp only [Elig,l,r,(letter_left e1 a b).1,letter_right a,s]
  cases (P (left e)).bodd <;> simp

lemma turn_iff (h : Elig e) (c : Bool) : turn e = c ↔ Elig (go c e) := by
  cases c
  · simp [turn,go]
  · simp [turn,go,exactly_one h]

lemma G_go {c : Bool} (h : turn e = c) : G e = go c e := by
  cases c <;> simp [turn] at h <;> simp [G,go,h]

theorem G_mem (h : Elig e) : Elig (G e) := by
  rw [G_go rfl]; exact (turn_iff h _).1 rfl

theorem G_lt (h : Elig e) : e < G e := by
  unfold G
  split_ifs
  · exact FirstStart.grows h.two_lt 1
  · have := le_P e; unfold right; omega

theorem first_step : Elig 10 ∧ turn 10 = false ∧ G 10 = 14 := by decide

lemma Follows.elig {s : List Bool} (h : Follows s e) : Elig e := by
  cases s
  · exact h
  · exact h.1

lemma follows_cons (c : Bool) (s : List Bool) :
    Follows (c::s) e ↔ Elig e ∧ Follows s (go c e) := by
  constructor
  · rintro ⟨a,b,d⟩; rw [G_go b] at d; exact ⟨a,d⟩
  · rintro ⟨a,b⟩
    have t := (turn_iff a c).2 b.elig
    exact ⟨a,t,by rw [G_go t]; exact b⟩

lemma follows_run (c : Bool) (s : List Bool) (m : ℕ) : Follows (replicate m c++s) e ↔
    (∀ i < m, Elig ((go c)^[i] e)) ∧ Follows s ((go c)^[m] e) := by
  induction m generalizing e with
  | zero => simp
  | succ m ih =>
    rw [replicate_succ,cons_append,follows_cons,ih,← and_assoc]
    refine and_congr ⟨fun h i hi => ?_,fun h => ⟨h 0 (by omega),fun i hi => h (i+1) (by omega)⟩⟩ Iff.rfl
    cases i with
    | zero => exact h.1
    | succ i => exact h.2 i (by omega)

lemma follows_const (c : Bool) (m : ℕ) : Follows (replicate m c) e ↔
    ∀ i ≤ m, Elig ((go c)^[i] e) := by
  have := follows_run (e := e) c [] m
  rw [append_nil] at this
  rw [this]
  constructor
  · rintro ⟨a,b⟩ i hi
    rcases hi.lt_or_eq with q|rfl
    · exact a i q
    · exact b
  · exact fun h => ⟨fun i hi => h i hi.le,h m le_rfl⟩

/-- The history bits that force a prescribed string of choices. -/
lemma history (s : List Bool) : ∃ t : List Bool, t.length = s.length+1 ∧
    ∀ e, 1 ≤ e → k (e-1) = false → phs (s.length+2) e = false::t → Follows s e := by
  induction s with
  | nil =>
    refine ⟨[true],rfl,fun e _ b h => ?_⟩
    have h : phs 2 e = [false,true] := h
    simp only [phs_succ,cons.injEq] at h
    exact ⟨h.1,b,h.2.1⟩
  | cons c s ih =>
    obtain ⟨t,len,H⟩ := ih
    have lt : (false::t).length = s.length+2 := by rw [length_cons,len]
    cases c
    · refine ⟨Dek.cr (s.length+2) true (false::t),by rw [Dek.length_cr,lt,length_cons],
        fun e e1 b h => ?_⟩
      rw [show (false::s).length+2 = s.length+2+1 by simp,phs_succ,cons.injEq] at h
      have q := Dek.cr_phs (s.length+2) (P e-1)
      rw [Nat.sub_add_cancel (e1.trans (le_P e)),SQ.k_pred_P e1,h.1,h.2] at q
      have z := Dek.cr_injective _ _ q
      have f := H (left e) (by have := le_P 2; have := h.1; unfold left
                               have : 2 ≤ e := by
                                 by_contra r; obtain rfl : e = 1 := by omega
                                 simp at this
                               have := P_mono this; rw [P_two] at this; omega)
        (letter_left e1 h.1 b).1 z
      refine (follows_cons _ _).2 ⟨⟨h.1,b,?_⟩,f⟩
      have := even_left e1
      rw [f.elig.1] at this
      simpa using this.symm
    · obtain ⟨z,lz,hz⟩ := Dek.cr_surjective (s.length+2) false _ (false::t) lt
      refine ⟨z,by rw [lz,length_cons],fun e e1 b h => ?_⟩
      rw [show (true::s).length+2 = s.length+2+1 by simp,phs_succ,cons.injEq] at h
      have q := Dek.cr_phs (s.length+2) (P e)
      rw [k_P,h.1,h.2,hz] at q
      have f := H (right e) (by unfold right; omega) (letter_right h.1) q.symm
      refine (follows_cons _ _).2 ⟨⟨h.1,b,?_⟩,f⟩
      have := even_right (e := e)
      rw [f.elig.1] at this
      simpa using this.symm

/-- Under Dekking's conjecture every finite string of choices starts a path, arbitrarily late. -/
theorem every_string (h : Universal) (s : List Bool) (N : ℕ) : ∃ e ≥ N, Follows s e := by
  obtain ⟨t,len,H⟩ := history s
  obtain ⟨z,lz,hz⟩ := Dek.cr_surjective (s.length+2) false (s.length+2) (false::t)
    (by rw [length_cons,len])
  obtain ⟨x,hx,w,p⟩ := prescribe h z [false] (DZ.smooth_single false) N
  have kx : k x = false := by
    rw [show x+[false].length = x+1 from rfl,seg_single] at w
    exact (cons.inj w).1
  refine ⟨x+1,by omega,H _ (by omega) kx ?_⟩
  rw [← Dek.cr_phs,kx,← lz,p,lz,hz]

#print axioms exactly_one
#print axioms every_string
end Kol.Stop
