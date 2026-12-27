import MixPerron

/-! Sequences built from blocks at every level: uniform frequencies. -/
namespace Kol.Perron
open Finset Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M K : Matrix ι ι ℝ} {p m n a i j l : ℕ}
  {q r : ι → ℝ} {f g : ℝ} {s s' s'' : ℕ → ι} {W V : ι → List ι} {c e : ℕ → ℕ}

/-- s is the concatenation of the blocks W(s' 0), W(s' 1), …, which start at the places c, and M
counts the symbols in the blocks. -/
structure Par (M : Matrix ι ι ℝ) (s s' : ℕ → ι) (W : ι → List ι) (c : ℕ → ℕ) : Prop where
  zero : c 0 = 0
  suc : ∀ i, c (i+1) = c i+(W (s' i)).length
  at' : ∀ i, ∀ j < (W (s' i)).length, (W (s' i))[j]? = some (s (c i+j))
  cnt : ∀ t (q : ι → ℝ), ((W t).map q).sum = (M *ᵥ q) t

lemma Par.refl (s : ℕ → ι) : Par 1 s s (fun t => [t]) id where
  zero := rfl
  suc i := rfl
  at' i j hj := by
    obtain rfl : j = 0 := by simpa using hj
    rfl
  cnt t q := by simp

omit [DecidableEq ι] in
lemma Par.list (A : Par M s s' W c) (l : List ι) (a : ℕ)
    (h : ∀ j < l.length, l[j]? = some (s' (a+j))) :
    c (a+l.length) = c a+(l.flatMap W).length ∧
    ∀ j < (l.flatMap W).length, (l.flatMap W)[j]? = some (s (c a+j)) := by
  induction l generalizing a with
  | nil => exact ⟨rfl,fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | cons x l ih =>
    have hx : x = s' a := Option.some.inj (h 0 (Nat.zero_lt_succ _))
    obtain ⟨u,v⟩ := ih (a+1) fun j hj => by
      have := h (j+1) (Nat.succ_lt_succ hj)
      rw [show a+1+j = a+(j+1) by omega]
      exact this
    have k := A.suc a
    rw [← hx] at k
    rw [List.flatMap_cons]
    constructor
    · rw [List.length_cons,List.length_append,show a+(l.length+1) = a+1+l.length by omega,u]
      omega
    · intro j hj
      rw [List.length_append] at hj
      rcases Nat.lt_or_ge j (W x).length with w | w
      · rw [List.getElem?_append_left w]
        have := A.at' a j (by rw [← hx]; exact w)
        rwa [← hx] at this
      · rw [List.getElem?_append_right w,v _ (by omega)]
        congr 2
        omega

omit [Fintype ι] [DecidableEq ι] in
lemma sum_flat (l : List ι) (W : ι → List ι) (q : ι → ℝ) :
    ((l.flatMap W).map q).sum = (l.map fun x => ((W x).map q).sum).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,
      List.sum_cons]

omit [DecidableEq ι] in
lemma Par.comp (A : Par M s s' W c) (B : Par K s' s'' V e) :
    Par (K*M) s s'' (fun t => (V t).flatMap W) (fun i => c (e i)) where
  zero := by rw [B.zero,A.zero]
  suc i := by
    rw [B.suc]
    exact (A.list _ _ (B.at' i)).1
  at' i := (A.list _ _ (B.at' i)).2
  cnt t q := by
    rw [sum_flat,← mulVec_mulVec,← B.cnt]
    congr 1
    exact List.map_congr_left fun x _ => A.cnt x q

section Fam
variable {κ : Type*} {sq : κ → ℕ → ι}

/-- Every sequence of the family is built from blocks along another one. -/
def Fam (M : Matrix ι ι ℝ) (sq : κ → ℕ → ι) : Prop := ∀ a, ∃ a' W c, Par M (sq a) (sq a') W c

lemma Fam.pow (h : Fam M sq) (m : ℕ) : Fam (M^m) sq := by
  induction m with
  | zero => intro a; rw [pow_zero]; exact ⟨a,_,_,Par.refl _⟩
  | succ m ih =>
    intro a
    obtain ⟨a',W,c,A⟩ := ih a
    obtain ⟨b,V,e,B⟩ := h a'
    rw [pow_succ']
    exact ⟨b,_,_,A.comp B⟩

end Fam

lemma Par.length (A : Par (M^m) s s' W c) (t : ι) : ((W t).length : ℝ) = len M m t := by
  have := A.cnt t fun _ => 1
  rw [List.map_const',List.sum_replicate,nsmul_eq_mul,mul_one] at this
  exact this

lemma Par.pos (h : Prim M p) (A : Par (M^m) s s' W c) (t : ι) : 0 < (W t).length := by
  have := len_pos h m t
  rw [← A.length] at this
  exact_mod_cast this

omit [DecidableEq ι] in
lemma Par.mono (A : Par M s s' W c) (ij : i ≤ j) : c i ≤ c j := by
  induction j, ij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [A.suc]; omega

/-- The block that contains the place a. -/
lemma Par.floor (h : Prim M p) (A : Par (M^m) s s' W c) (a : ℕ) :
    ∃ i, c i ≤ a ∧ a < c (i+1) := by
  induction a with
  | zero => exact ⟨0,A.zero.le,by have := A.suc 0; have := A.pos h (s' 0); omega⟩
  | succ a ih =>
    obtain ⟨i,x,y⟩ := ih
    rcases Nat.lt_or_ge (a+1) (c (i+1)) with w | w
    · exact ⟨i,by omega,w⟩
    · exact ⟨i+1,w,by have := A.suc (i+1); have := A.pos h (s' (i+1)); omega⟩

/-- Partial sums. -/
def Ps (g : ι → ℝ) (s : ℕ → ι) (n : ℕ) : ℝ := ∑ j ∈ range n, g (s j)

omit [Fintype ι] [DecidableEq ι] in
lemma Ps_add (g : ι → ℝ) (s : ℕ → ι) (n l : ℕ) :
    Ps g s (n+l) = Ps g s n+∑ j ∈ range l, g (s (n+j)) := sum_range_add _ _ _

omit [Fintype ι] [DecidableEq ι] in
lemma Ps_lip {g : ι → ℝ} {B : ℝ} (hB : ∀ t, |g t| ≤ B) (s : ℕ → ι) (n l : ℕ) :
    |Ps g s (n+l)-Ps g s n| ≤ l*B := by
  rw [Ps_add,add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _j ∈ range l, B := sum_le_sum fun _ _ => hB _
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

omit [Fintype ι] [DecidableEq ι] in
lemma list_sum (g : ι → ℝ) (l : List ι) (a : ℕ) (h : ∀ j < l.length, l[j]? = some (s (a+j))) :
    ∑ j ∈ range l.length, g (s (a+j)) = (l.map g).sum := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih =>
    have hx : x = s a := Option.some.inj (h 0 (Nat.zero_lt_succ _))
    rw [List.length_cons,sum_range_succ',List.map_cons,List.sum_cons,← ih (a+1) fun j hj => by
      have := h (j+1) (Nat.succ_lt_succ hj)
      rw [show a+1+j = a+(j+1) by omega]
      exact this]
    rw [hx,Nat.add_zero,add_comm]
    congr 1
    exact sum_congr rfl fun j _ => by rw [show a+(j+1) = a+1+j by omega]

omit [DecidableEq ι] in
lemma Par.step (A : Par M s s' W c) (g : ι → ℝ) (i : ℕ) :
    Ps g s (c (i+1)) = Ps g s (c i)+(M *ᵥ g) (s' i) := by
  rw [A.suc,Ps_add,list_sum g _ _ (A.at' i),A.cnt]

omit [DecidableEq ι] in
lemma Par.blocks (A : Par M s s' W c) {g : ι → ℝ} {ε : ℝ}
    (h : ∀ t, |(M *ᵥ g) t| ≤ ε*(W t).length) (ij : i ≤ j) :
    |Ps g s (c j)-Ps g s (c i)| ≤ ε*((c j : ℝ)-c i) := by
  induction j, ij using Nat.le_induction with
  | base => rw [sub_self,sub_self,abs_zero,mul_zero]
  | succ j _ ih =>
    rw [A.step,A.suc,Nat.cast_add]
    have := h (s' j)
    calc _ = |Ps g s (c j)-Ps g s (c i)+(M *ᵥ g) (s' j)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := add_le_add ih this
      _ = _ := by ring

/-- g has the mean f in s, uniformly over all windows. -/
def Freq (s : ℕ → ι) (g : ι → ℝ) (f : ℝ) : Prop := ∀ ε > 0, ∃ N : ℕ, ∀ l ≥ N, ∀ a,
  |∑ j ∈ range l, g (s (a+j))-f*l| ≤ ε*l

theorem freq [Nonempty ι] {κ : Type*} {sq : κ → ℕ → ι} (h : Prim M p) (T : Fam M sq)
    (F : Lim M q f) (z : κ) : Freq (sq z) q f := fun ε he => by
  obtain ⟨m,hm⟩ := F (ε/2) (half_pos he)
  obtain ⟨z',W,c,A⟩ := T.pow m z
  let g : ι → ℝ := fun t => q t-f
  obtain ⟨x,hx⟩ := Finite.exists_max fun t => |g t|
  obtain ⟨y,hy⟩ := Finite.exists_max fun t => (W t).length
  have small t : |((M^m) *ᵥ g) t| ≤ ε/2*(W t).length := by
    rw [A.length]
    have e : ((M^m) *ᵥ g) t = It M m q t-f*len M m t := by
      show ∑ i, (M^m) t i*(q i-f) = ∑ i, (M^m) t i*q i-f*∑ i, (M^m) t i*1
      rw [mul_sum,← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [e]
    exact hm m le_rfl t
  have B0 : 0 ≤ |g x| := abs_nonneg _
  have Y0 : (0 : ℝ) ≤ (W y).length := Nat.cast_nonneg _
  have near a : ∃ i, c i ≤ a ∧ a < c (i+1) ∧
      |Ps g (sq z) a-Ps g (sq z) (c i)| ≤ (W y).length* |g x| ∧ a ≤ c i+(W y).length := by
    obtain ⟨i,u,v⟩ := A.floor h a
    have w := hy (sq z' i)
    have k := A.suc i
    have d := Ps_lip hx (sq z) (c i) (a-c i)
    rw [Nat.add_sub_of_le u] at d
    refine ⟨i,u,v,d.trans (mul_le_mul_of_nonneg_right ?_ B0),by omega⟩
    exact_mod_cast (show a-c i ≤ (W y).length by omega)
  obtain ⟨N,hN⟩ := exists_nat_ge ((2*((W y).length* |g x|)+ε/2*(W y).length)/(ε/2))
  refine ⟨N,fun l hl a => ?_⟩
  rw [div_le_iff₀ (half_pos he)] at hN
  have hl' : (N : ℝ) ≤ l := by exact_mod_cast hl
  obtain ⟨i,i1,i2,i3,i4⟩ := near a
  obtain ⟨j,j1,j2,j3,j4⟩ := near (a+l)
  have ij : i ≤ j := by
    by_contra! w
    have := A.mono (show j+1 ≤ i by omega)
    omega
  have b := A.blocks small ij
  have e : ∑ j ∈ range l, q (sq z (a+j))-f*l = Ps g (sq z) (a+l)-Ps g (sq z) a := by
    rw [Ps_add,add_sub_cancel_left,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_comm f]
  rw [e]
  have k1 : (c j : ℝ) ≤ a+l := by exact_mod_cast j1
  have k2 : (a : ℝ) ≤ c i+(W y).length := by exact_mod_cast i4
  have k3 : ε/2*((c j : ℝ)-c i) ≤ ε/2*(l+(W y).length) :=
    mul_le_mul_of_nonneg_left (by linarith) (half_pos he).le
  have k4 : (N : ℝ)*(ε/2) ≤ l*(ε/2) := mul_le_mul_of_nonneg_right hl' (half_pos he).le
  rw [abs_le] at *
  constructor <;> nlinarith [b.1,b.2,i3.1,i3.2,j3.1,j3.2]

#print axioms freq
end Kol.Perron
