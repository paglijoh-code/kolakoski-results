import Mathlib

/-! Limits of ratios for a primitive nonnegative matrix, by contraction. -/
namespace Kol.Perron
open Finset Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} {p m n : ℕ}
  {q r : ι → ℝ} {f g c lam : ℝ}

structure Prim (M : Matrix ι ι ℝ) (p : ℕ) : Prop where
  nn : ∀ s t, 0 ≤ M s t
  row : ∀ s, ∃ t, 0 < M s t
  pos : ∀ s t, 0 < (M^p) s t

/-- M^m applied to a column. -/
def It (M : Matrix ι ι ℝ) (m : ℕ) (q : ι → ℝ) : ι → ℝ := (M^m) *ᵥ q

lemma it_zero (q : ι → ℝ) : It M 0 q = q := by simp [It]

lemma it_add (m n : ℕ) (q : ι → ℝ) : It M (m+n) q = It M m (It M n q) := by
  unfold It; rw [pow_add,mulVec_mulVec]

lemma it_succ (m : ℕ) (q : ι → ℝ) : It M (m+1) q = M *ᵥ It M m q := by
  unfold It; rw [pow_succ',mulVec_mulVec]

lemma it_succ' (m : ℕ) (q : ι → ℝ) : It M (m+1) q = It M m (M *ᵥ q) := by
  unfold It; rw [pow_succ,mulVec_mulVec]

lemma it_sum (m : ℕ) (q : ι → ℝ) (s : ι) : It M m q s = ∑ t, (M^m) s t*q t := rfl

lemma it_nonneg (h : Prim M p) (hq : ∀ t, 0 ≤ q t) (m : ℕ) : ∀ s, 0 ≤ It M m q s := by
  induction m with
  | zero => rw [it_zero]; exact hq
  | succ m ih =>
    intro s
    rw [it_succ]
    exact sum_nonneg fun t _ => mul_nonneg (h.nn s t) (ih t)

lemma it_pos (h : Prim M p) (hq : ∀ t, 0 < q t) (m : ℕ) : ∀ s, 0 < It M m q s := by
  induction m with
  | zero => rw [it_zero]; exact hq
  | succ m ih =>
    intro s
    rw [it_succ]
    obtain ⟨t,ht⟩ := h.row s
    exact sum_pos' (fun t _ => mul_nonneg (h.nn s t) (ih t).le) ⟨t,mem_univ _,mul_pos ht (ih t)⟩

lemma it_lin (a b : ℝ) (q r : ι → ℝ) (m : ℕ) (s : ι) :
    It M m (fun t => a*q t+b*r t) s = a*It M m q s+b*It M m r s := by
  simp only [it_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun t _ => by ring

/-- Row sums of M^m. -/
def len (M : Matrix ι ι ℝ) (m : ℕ) : ι → ℝ := It M m fun _ => 1

lemma len_pos (h : Prim M p) (m : ℕ) (s : ι) : 0 < len M m s := it_pos h (fun _ => one_pos) m s

/-- q has the ratio f in the limit, uniformly in the row. -/
def Lim (M : Matrix ι ι ℝ) (q : ι → ℝ) (f : ℝ) : Prop := ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ s,
  |It M m q s-f*len M m s| ≤ ε*len M m s

section
variable [Nonempty ι]

lemma weight (h : Prim M p) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ g : ι → ℝ, (∀ t, 0 < g t) →
    ∃ t, ∀ s, δ*It M p g s ≤ (M^p) s t*g t := by
  obtain ⟨x,hx⟩ := Finite.exists_min fun z : ι × ι => (M^p) z.1 z.2
  obtain ⟨y,hy⟩ := Finite.exists_max fun z : ι × ι => (M^p) z.1 z.2
  have a := h.pos x.1 x.2
  have b := h.pos y.1 y.2
  have n : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have d : 0 < (Fintype.card ι : ℝ)*(M^p) y.1 y.2 := by positivity
  refine ⟨(M^p) x.1 x.2/(Fintype.card ι*(M^p) y.1 y.2),by positivity,?_,fun g hg => ?_⟩
  · rw [div_le_one d]
    have := hx y
    nlinarith
  · obtain ⟨t,ht⟩ := Finite.exists_max g
    refine ⟨t,fun s => ?_⟩
    have le : It M p g s ≤ Fintype.card ι*(M^p) y.1 y.2*g t := by
      rw [it_sum]
      calc _ ≤ ∑ _i : ι, (M^p) y.1 y.2*g t := sum_le_sum fun i _ =>
            mul_le_mul (hy (s,i)) (ht i) (hg i).le b.le
        _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]; ring
    rw [div_mul_eq_mul_div,div_le_iff₀ d]
    calc _ ≤ (M^p) x.1 x.2*(Fintype.card ι*(M^p) y.1 y.2*g t) :=
          mul_le_mul_of_nonneg_left le a.le
      _ ≤ (M^p) s t*(Fintype.card ι*(M^p) y.1 y.2*g t) :=
          mul_le_mul_of_nonneg_right (hx (s,t)) (mul_nonneg d.le (hg t).le)
      _ = _ := by ring

/-- Two-sided bounds of the ratios at one time. -/
def Bd (M : Matrix ι ι ℝ) (q : ι → ℝ) (m : ℕ) (a b : ℝ) : Prop :=
  ∀ s, a*len M m s ≤ It M m q s ∧ It M m q s ≤ b*len M m s

omit [Nonempty ι] in
lemma Bd.succ (h : Prim M p) {a b : ℝ} (B : Bd M q m a b) : Bd M q (m+1) a b := fun s => by
  unfold len
  rw [it_succ,it_succ]
  constructor
  · calc _ = ∑ t, M s t*(a*len M m t) := by
          show a*∑ t, M s t*len M m t = _
          rw [mul_sum]; exact sum_congr rfl fun t _ => by ring
      _ ≤ _ := sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (B t).1 (h.nn s t)
  · calc _ ≤ ∑ t, M s t*(b*len M m t) :=
          sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (B t).2 (h.nn s t)
      _ = _ := by
          show _ = b*∑ t, M s t*len M m t
          rw [mul_sum]; exact sum_congr rfl fun t _ => by ring

omit [Nonempty ι] in
lemma Bd.mono (h : Prim M p) {a b : ℝ} (B : Bd M q m a b) (l : m ≤ n) : Bd M q n a b := by
  induction n, l using Nat.le_induction with
  | base => exact B
  | succ n _ ih => exact ih.succ h

lemma shrink (h : Prim M p) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ (q : ι → ℝ) (m : ℕ) (a b : ℝ),
    Bd M q m a b → ∃ a' b', b'-a' = (1-δ)*(b-a) ∧ Bd M q (p+m) a' b' := by
  obtain ⟨δ,d0,d1,hd⟩ := weight h
  refine ⟨δ,d0,d1,fun q m a b B => ?_⟩
  obtain ⟨t,ht⟩ := hd (len M m) (len_pos h m)
  have L := len_pos h m t
  obtain ⟨v,hv⟩ : ∃ v, It M m q t = v*len M m t := ⟨It M m q t/len M m t,by field_simp⟩
  have va : a ≤ v := by
    have := (B t).1; rw [hv] at this; exact le_of_mul_le_mul_right this L
  have vb : v ≤ b := by
    have := (B t).2; rw [hv] at this; exact le_of_mul_le_mul_right this L
  refine ⟨a+δ*(v-a),b-δ*(b-v),by ring,fun s => ?_⟩
  have e1 : len M (p+m) s = It M p (len M m) s := by unfold len; rw [it_add]
  have w := ht s
  rw [← e1] at w
  have e2 : It M (p+m) q s = ∑ t, (M^p) s t*It M m q t := by rw [it_add]; rfl
  have e3 : len M (p+m) s = ∑ t, (M^p) s t*len M m t := by rw [e1]; rfl
  constructor
  · have k := single_le_sum (f := fun t => (M^p) s t*(It M m q t-a*len M m t))
      (fun t _ => mul_nonneg (h.pos s t).le (sub_nonneg.mpr (B t).1)) (mem_univ t)
    have e : ∑ t, (M^p) s t*(It M m q t-a*len M m t) = It M (p+m) q s-a*len M (p+m) s := by
      rw [e2,e3,mul_sum,← sum_sub_distrib]; exact sum_congr rfl fun t _ => by ring
    rw [e] at k
    rw [hv] at k
    have := mul_le_mul_of_nonneg_right w (sub_nonneg.mpr va)
    nlinarith
  · have k := single_le_sum (f := fun t => (M^p) s t*(b*len M m t-It M m q t))
      (fun t _ => mul_nonneg (h.pos s t).le (sub_nonneg.mpr (B t).2)) (mem_univ t)
    have e : ∑ t, (M^p) s t*(b*len M m t-It M m q t) = b*len M (p+m) s-It M (p+m) q s := by
      rw [e2,e3,mul_sum,← sum_sub_distrib]; exact sum_congr rfl fun t _ => by ring
    rw [e] at k
    rw [hv] at k
    have := mul_le_mul_of_nonneg_right w (sub_nonneg.mpr vb)
    nlinarith

theorem lim_ex (h : Prim M p) (q : ι → ℝ) : ∃ f, Lim M q f := by
  obtain ⟨δ,d0,d1,hd⟩ := shrink h
  obtain ⟨x,hx⟩ := Finite.exists_min q
  obtain ⟨y,hy⟩ := Finite.exists_max q
  have start : Bd M q 0 (q x) (q y) := fun s => by
    unfold len
    rw [it_zero,it_zero,mul_one,mul_one]
    exact ⟨hx s,hy s⟩
  have it (n : ℕ) : ∃ m a b, b-a = (1-δ)^n*(q y-q x) ∧ Bd M q m a b := by
    induction n with
    | zero => exact ⟨0,_,_,by ring,start⟩
    | succ n ih =>
      obtain ⟨m,a,b,e,B⟩ := ih
      obtain ⟨a',b',e',B'⟩ := hd q m a b B
      exact ⟨p+m,a',b',by rw [e',e]; ring,B'⟩
  let A := {a : ℝ | ∃ m, ∀ s, a*len M m s ≤ It M m q s}
  have up {m a b} (B : Bd M q m a b) : b ∈ upperBounds A := by
    rintro a' ⟨n,ha⟩
    obtain ⟨s⟩ := ‹Nonempty ι›
    have B1 := B.mono h (le_max_left m n)
    have B2 : ∀ s, a'*len M (max m n) s ≤ It M (max m n) q s := by
      obtain ⟨z,hz⟩ := Finite.exists_max fun s => It M n q s/len M n s
      have B3 : Bd M q n a' (It M n q z/len M n z) := fun s =>
        ⟨ha s,by have := hz s; rwa [div_le_iff₀ (len_pos h n s)] at this⟩
      exact fun s => (B3.mono h (le_max_right m n) s).1
    exact le_of_mul_le_mul_right ((B2 s).trans (B1 s).2) (len_pos h _ s)
  refine ⟨sSup A,fun ε he => ?_⟩
  have small : ∃ n : ℕ, (1-δ)^n*(q y-q x) < ε := by
    have w := hx y
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (show 0 < ε/(q y-q x+1) by
      have : 0 < q y-q x+1 := by linarith
      positivity) (show 1-δ < 1 by linarith)
    refine ⟨n,?_⟩
    rw [lt_div_iff₀ (by linarith)] at hn
    have : 0 ≤ (1-δ)^n := pow_nonneg (by linarith) n
    nlinarith
  obtain ⟨n,hn⟩ := small
  obtain ⟨m,a,b,e,B⟩ := it n
  have ma : a ≤ sSup A := le_csSup ⟨b,up B⟩ ⟨m,fun s => (B s).1⟩
  have mb : sSup A ≤ b := csSup_le ⟨a,m,fun s => (B s).1⟩ (up B)
  refine ⟨m,fun k hk s => ?_⟩
  obtain ⟨l,u⟩ := B.mono h hk s
  have L := len_pos h k s
  rw [abs_le]
  constructor <;> nlinarith

/-- Limits are determined by weak inequalities. -/
lemma Lim.le (h : Prim M p) (F : Lim M q f) (G : Lim M r g)
    (l : ∃ N, ∀ m ≥ N, ∀ s, It M m q s ≤ It M m r s) : f ≤ g := by
  by_contra! w
  obtain ⟨N,hN⟩ := l
  obtain ⟨A,hA⟩ := F ((f-g)/3) (by linarith)
  obtain ⟨B,hB⟩ := G ((f-g)/3) (by linarith)
  obtain ⟨s⟩ := ‹Nonempty ι›
  have a := (abs_le.mp (hA (N+A+B) (by omega) s)).1
  have b := (abs_le.mp (hB (N+A+B) (by omega) s)).2
  have c := hN (N+A+B) (by omega) s
  have L := len_pos h (N+A+B) s
  nlinarith

lemma Lim.unique (h : Prim M p) (F : Lim M q f) (G : Lim M q g) : f = g :=
  le_antisymm (F.le h G ⟨0,fun _ _ _ => le_rfl⟩) (G.le h F ⟨0,fun _ _ _ => le_rfl⟩)

omit [Nonempty ι] in
lemma Lim.lin (h : Prim M p) (F : Lim M q f) (G : Lim M r g) (a b : ℝ) :
    Lim M (fun t => a*q t+b*r t) (a*f+b*g) := fun ε he => by
  have k : 0 < |a|+|b|+1 := by positivity
  obtain ⟨A,hA⟩ := F (ε/(|a|+|b|+1)) (by positivity)
  obtain ⟨B,hB⟩ := G (ε/(|a|+|b|+1)) (by positivity)
  refine ⟨A+B,fun m hm s => ?_⟩
  have x := hA m (by omega) s
  have y := hB m (by omega) s
  have L := len_pos h m s
  rw [it_lin]
  calc _ = |a*(It M m q s-f*len M m s)+b*(It M m r s-g*len M m s)| := by congr 1; ring
    _ ≤ (|a| * |It M m q s-f*len M m s|)+(|b| * |It M m r s-g*len M m s|) := by
        rw [← abs_mul,← abs_mul]; exact abs_add_le _ _
    _ ≤ |a| * (ε/(|a|+|b|+1)*len M m s)+|b| * (ε/(|a|+|b|+1)*len M m s) :=
        add_le_add (mul_le_mul_of_nonneg_left x (abs_nonneg _))
          (mul_le_mul_of_nonneg_left y (abs_nonneg _))
    _ = (|a|+|b|)*(ε/(|a|+|b|+1))*len M m s := by ring
    _ ≤ ε*len M m s := by
        apply mul_le_mul_of_nonneg_right _ L.le
        rw [← mul_div_assoc,div_le_iff₀ k]
        nlinarith

omit [Nonempty ι] in
lemma lim_one (h : Prim M p) : Lim M (fun _ => 1) 1 := fun ε he => ⟨0,fun m _ s => by
  show |len M m s-1*len M m s| ≤ _
  rw [one_mul,sub_self,abs_zero]
  exact mul_nonneg he.le (len_pos h m s).le⟩

#print axioms lim_ex
#print axioms Lim.lin

end
end Kol.Perron
