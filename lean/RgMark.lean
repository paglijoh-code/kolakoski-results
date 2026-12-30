import RgMean

/-!
# structure/decoding-group-random-elements, §9: marked fixed leaves

N_{n,e}(g) counts the k-tuples x₁ < … < x_k of fixed strings such that the common prefix of x_i and
x_{i+1} has length exactly e_i. This file has the definition, admissible and doubled vectors, and the
recursion (13).
-/

namespace Kol.Rg
open Finset
open Kol.Fx

variable {n : ℕ}

/-- x < y in the lexicographic order, with a common prefix of length exactly e. -/
def Sl (e : ℕ) (x y : St n) : Prop :=
  ∃ i : Fin n, i.val = e ∧ x i = false ∧ y i = true ∧ ∀ j, j < i → x j = y j

open Classical in
/-- The number of ways to continue x to a chain x < x₂ < … < x_k of fixed strings with split depths
e₁, …, e_{k−1}. -/
noncomputable def ch (g : Pn n) : List ℕ → St n → ℕ
  | [],_ => 1
  | e::es,x => ∑ y : St n, if g y = y ∧ Sl e x y then ch g es y else 0
open Classical in
/-- **N_{n,e}**: the number of k-tuples x₁ < … < x_k of fixed strings with split depths e. -/
noncomputable def Nv (n : ℕ) (es : List ℕ) (g : Pn n) : ℕ := ∑ x : St n, if g x = x then ch g es x else 0

/-- **Admissible**: empty, or the minimum e is attained once and both parts are admissible. -/
inductive Adm : List ℕ → Prop
  | nil : Adm []
  | mk {l r : List ℕ} {e : ℕ} (hl : ∀ x ∈ l, e < x) (hr : ∀ x ∈ r, e < x) (al : Adm l) (ar : Adm r) :
      Adm (l++e::r)
/-- **Doubled**: some split at depth e has a further split on both sides, both at depth e + 1. -/
inductive Dbl : List ℕ → Prop
  | here {l r : List ℕ} {e : ℕ} (hl : ∀ x ∈ l, e < x) (hr : ∀ x ∈ r, e < x) (ml : e+1 ∈ l)
      (mr : e+1 ∈ r) : Dbl (l++e::r)
  | left {l r : List ℕ} {e : ℕ} (hl : ∀ x ∈ l, e < x) (hr : ∀ x ∈ r, e < x) (h : Dbl l) : Dbl (l++e::r)
  | right {l r : List ℕ} {e : ℕ} (hl : ∀ x ∈ l, e < x) (hr : ∀ x ∈ r, e < x) (h : Dbl r) : Dbl (l++e::r)

/-! ### Shifting -/

lemma Adm_up {s : List ℕ} (h : Adm s) (a : ℕ) : Adm (s.map (·+a)) := by
  induction h with
  | nil => exact Adm.nil
  | @mk l r e hl hr al ar il ir =>
    rw [List.map_append,List.map_cons]
    refine Adm.mk (fun x hx => ?_) (fun x hx => ?_) il ir
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.1 hx
      exact Nat.add_lt_add_right (hl y hy) a
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.1 hx
      exact Nat.add_lt_add_right (hr y hy) a
lemma Adm_down (a : ℕ) {t : List ℕ} (h : Adm t) : ∀ s : List ℕ, t = s.map (·+a) → Adm s := by
  induction h with
  | nil => intro s hs; rw [List.map_eq_nil_iff.1 hs.symm]; exact Adm.nil
  | @mk l r e hl hr al ar il ir =>
    intro s hs
    obtain ⟨l',q,rfl,rfl,hq⟩ := List.map_eq_append_iff.1 hs.symm
    obtain ⟨e',r',rfl,rfl,rfl⟩ := List.map_eq_cons_iff.1 hq
    refine Adm.mk (fun x hx => ?_) (fun x hx => ?_) (il _ rfl) (ir _ rfl)
    · exact Nat.lt_of_add_lt_add_right (hl _ (List.mem_map_of_mem hx))
    · exact Nat.lt_of_add_lt_add_right (hr _ (List.mem_map_of_mem hx))
lemma Dbl_up {s : List ℕ} (h : Dbl s) (a : ℕ) : Dbl (s.map (·+a)) := by
  have mv : ∀ {l : List ℕ} {e : ℕ}, (∀ x ∈ l, e < x) → ∀ x ∈ l.map (·+a), e+a < x := fun hl x hx => by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.1 hx
    exact Nat.add_lt_add_right (hl y hy) a
  induction h with
  | @here l r e hl hr ml mr =>
    rw [List.map_append,List.map_cons]
    refine Dbl.here (mv hl) (mv hr) ?_ ?_
    · rw [Nat.add_right_comm]; exact List.mem_map_of_mem (f := (·+a)) ml
    · rw [Nat.add_right_comm]; exact List.mem_map_of_mem (f := (·+a)) mr
  | left hl hr _ ih => rw [List.map_append,List.map_cons]; exact Dbl.left (mv hl) (mv hr) ih
  | right hl hr _ ih => rw [List.map_append,List.map_cons]; exact Dbl.right (mv hl) (mv hr) ih

/-- A list with entries at least a is a shifted list. -/
lemma down (a : ℕ) : ∀ l : List ℕ, (∀ x ∈ l, a ≤ x) → ∃ s : List ℕ, l = s.map (·+a)
  | [],_ => ⟨[],rfl⟩
  | b::l,h => by
    obtain ⟨s,hs⟩ := down a l fun x hx => h x (List.mem_cons_of_mem _ hx)
    refine ⟨(b-a)::s,?_⟩
    rw [List.map_cons,← hs,Nat.sub_add_cancel (h b List.mem_cons_self)]

/-! ### The recursion -/

lemma Sl_cons (k : ℕ) (c d : Bool) (z w : St n) :
    Sl (k+1) (Fin.cons c z : St (n+1)) (Fin.cons d w) ↔ c = d ∧ Sl k z w := by
  constructor
  · rintro ⟨i,hi,h,h',hj⟩
    obtain ⟨i,rfl⟩ := Fin.eq_succ_of_ne_zero (show i ≠ 0 from fun q => by
      rw [q] at hi; exact absurd hi (by simp))
    refine ⟨hj 0 (Fin.succ_pos i),i,by simpa using hi,by simpa using h,by simpa using h',
      fun j q => ?_⟩
    have := hj j.succ (Fin.succ_lt_succ_iff.2 q)
    simpa using this
  · rintro ⟨rfl,i,hi,h,h',hj⟩
    refine ⟨i.succ,by simp [hi],by simpa using h,by simpa using h',fun j => ?_⟩
    refine Fin.cases (fun _ => rfl) (fun j q => ?_) j
    simpa using hj j (Fin.succ_lt_succ_iff.1 q)
lemma Sl_zero (c d : Bool) (z w : St n) :
    Sl 0 (Fin.cons c z : St (n+1)) (Fin.cons d w) ↔ c = false ∧ d = true := by
  constructor
  · rintro ⟨i,hi,h,h',-⟩
    obtain rfl : i = 0 := Fin.ext hi
    exact ⟨h,h'⟩
  · rintro ⟨h,h'⟩
    exact ⟨0,rfl,h,h',fun j q => absurd q (Fin.not_lt_zero j)⟩

lemma Nv_nil (g : Pn n) : Nv n [] g = fx n g := by unfold Nv fx; rfl

lemma ch_up (p : Pn n×Pn n) : ∀ (es : List ℕ) (c : Bool) (z : St n),
    ch (Jn n p) (es.map (·+1)) (Fin.cons c z) = ch (if c then p.2 else p.1) es z
  | [],_,_ => rfl
  | e::es,c,z => by
    classical
    rw [List.map_cons]
    unfold ch
    rw [sum_cons]
    simp only [Jn_eq,Sl_cons,ch_up p es]
    cases c <;> simp

lemma Nv_up (es : List ℕ) (p : Pn n×Pn n) :
    Nv (n+1) (es.map (·+1)) (Jn n p) = Nv n es p.1+Nv n es p.2 := by
  classical
  unfold Nv
  rw [sum_cons]
  simp only [Jn_eq,ch_up]; rfl

lemma ch_join (p : Pn n×Pn n) (r : List ℕ) : ∀ (l : List ℕ) (c : Bool) (z : St n),
    ch (Jn n p) (l.map (·+1)++0::r.map (·+1)) (Fin.cons c z) =
      if c then 0 else ch p.1 l z*Nv n r p.2
  | [],c,z => by
    classical
    rw [List.map_nil,List.nil_append]
    unfold ch
    rw [sum_cons]
    simp only [Jn_eq,Sl_zero,ch_up p r]
    cases c
    · simp [Nv]
    · simp
  | e::l,c,z => by
    classical
    rw [List.map_cons,List.cons_append]
    unfold ch
    rw [sum_cons]
    simp only [Jn_eq,Sl_cons,ch_join p r l]
    cases c
    · simp [sum_mul,ite_mul]
    · simp

lemma Nv_join (l r : List ℕ) (p : Pn n×Pn n) :
    Nv (n+1) (l.map (·+1)++0::r.map (·+1)) (Jn n p) = Nv n l p.1*Nv n r p.2 := by
  classical
  unfold Nv
  rw [sum_cons]
  simp only [Jn_eq,ch_join]
  simp [sum_mul,ite_mul,Nv]

lemma Nv_off {g : Pn n} (es : List ℕ) (h : fx n g = 0) : Nv n es g = 0 := by
  classical
  unfold fx at h
  unfold Nv
  refine sum_eq_zero fun z _ => ite_eq_right fun e => ?_
  have := (sum_eq_zero_iff.1 h) z (mem_univ _)
  rw [ite_eq_left e] at this
  exact one_ne_zero this

/-! ### The recursion for functions on the group -/

/-- N as a real function. -/
noncomputable def Rn (n : ℕ) (es : List ℕ) (g : Pn n) : ℝ := Nv n es g
/-- **The lift** L. -/
noncomputable def Li (R : Pn n → ℝ) (w : Pn (n+1)) : ℝ := jo R (fun _ => 1) w+jo (fun _ => 1) R w

lemma Rn_nonneg (es : List ℕ) (g : Pn n) : 0 ≤ Rn n es g := Nat.cast_nonneg _
lemma Rn_V (es : List ℕ) : Van (n+1) (Rn (n+1) es) := fun g hg h => by
  unfold Rn; rw [Nv_off es (fx_off hg h),Nat.cast_zero]

/-- **(13)**, no split at depth 0. -/
theorem Rn_up (es : List ℕ) {g : Pn (n+1)} (hg : g ∈ Ga (n+1)) :
    Rn (n+1) (es.map (·+1)) g = Li (Rn n es) g := by
  by_cases h : g ∈ Lk (n+1)
  · obtain ⟨p,hp,rfl⟩ := mem_Lg.1 h
    unfold Li Rn
    rw [jo_J _ _ hp,jo_J _ _ hp,Nv_up]
    push_cast; ring
  · unfold Li
    rw [Rn_V _ g hg h,jo_off _ _ h,jo_off _ _ h,add_zero]
/-- **(13)**, a split at depth 0. -/
theorem Rn_join (l r : List ℕ) {g : Pn (n+1)} (hg : g ∈ Ga (n+1)) :
    Rn (n+1) (l.map (·+1)++0::r.map (·+1)) g = jo (Rn n l) (Rn n r) g := by
  by_cases h : g ∈ Lk (n+1)
  · obtain ⟨p,hp,rfl⟩ := mem_Lg.1 h
    rw [jo_J _ _ hp]
    unfold Rn
    rw [Nv_join]
    push_cast; ring
  · rw [Rn_V _ g hg h,jo_off _ _ h]

end Kol.Rg
