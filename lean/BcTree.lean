import OaExp
import BcFlow
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Int.GCD

/-!
# structure/balanced-columns, Lemma 2: the two maps on strings of k digits are transitive

A letter is a `Bool`: `true` is b and `false` is a. `Oa.sh a b x s` is the string of digits after the
word x is crossed, if it is s before. For one letter it is the map g of the note.

* `transitive`: if b − a is odd, then the only nonempty set of strings of k digits that is closed
  under both maps is the set of all of them.
-/

namespace Kol.Bc
open Oa

variable {a b k : ℕ}

lemma sh_length (x s : List Bool) : (sh a b x s).length = s.length := by
  induction s generalizing x with
  | nil => rfl
  | cons q s ih => simp [sh,ih]

lemma sh_nil (s : List Bool) : sh a b [] s = s := by
  induction s with
  | nil => rfl
  | cons q s ih => simpa [sh,ex,wr] using ih

lemma sh_append (x y s : List Bool) : sh a b (x++y) s = sh a b y (sh a b x s) := by
  induction s generalizing x y with
  | nil => rfl
  | cons q s ih =>
    simp only [sh,List.length_append,Nat.bodd_add]
    rw [ex_app,ih,Bool.xor_assoc]

lemma sh_inj {x s t : List Bool} (h : sh a b x s = sh a b x t) : s = t := by
  induction s generalizing x t with
  | nil =>
    cases t with
    | nil => rfl
    | cons r t => simp [sh] at h
  | cons q s ih =>
    cases t with
    | nil => simp [sh] at h
    | cons r t =>
      simp only [sh,List.cons.injEq] at h
      have e : q = r := by
        have := h.1
        revert this
        cases q <;> cases r <;> cases x.length.bodd <;> decide
      subst e
      rw [ih h.2]

lemma sh_rep (x : List Bool) (n : ℕ) :
    ∃ y, ∀ s, sh a b y s = (sh a b x)^[n] s := by
  induction n with
  | zero => exact ⟨[],fun s => sh_nil s⟩
  | succ n ih =>
    obtain ⟨y,hy⟩ := ih
    exact ⟨x++y,fun s => by rw [sh_append,hy,Function.iterate_succ_apply]⟩

lemma sh_replicate (c : Bool) (n : ℕ) (s : List Bool) :
    sh a b (List.replicate n c) s = (sh a b [c])^[n] s := by
  induction n generalizing s with
  | zero => exact sh_nil s
  | succ n ih =>
    rw [List.replicate_succ,← List.singleton_append,sh_append,ih,Function.iterate_succ_apply]

lemma sh_even {x : List Bool} (h : x.length.bodd = false) (q : Bool) (n : ℕ) (s : List Bool) :
    (sh a b x)^[n] (q::s) = q::(sh a b (ex a b q x))^[n] s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply,sh,h,Bool.xor_false,ih,Function.iterate_succ_apply]

/-- The order is a power of 2. -/
lemma sh_period (x s : List Bool) : (sh a b x)^[2^s.length] s = s := by
  induction s generalizing x with
  | nil => rfl
  | cons q s ih =>
    have e : (sh a b x)^[2] = sh a b (x++x) := by funext s; rw [sh_append]; rfl
    rw [List.length_cons,pow_succ,mul_comm,Function.iterate_mul,e,
      sh_even (by rw [List.length_append,Nat.bodd_add]; simp),ih]

/-- Crossing one letter. -/
lemma sh_one (c q : Bool) (s : List Bool) : sh a b [c] (q::s) = (!q)::(sh a b [q])^[vl a b c] s := by
  rw [sh,ex_one,sh_replicate]; simp

lemma closed_iter {S : Set (List Bool)} {f : List Bool → List Bool} (h : ∀ s ∈ S, f s ∈ S) (n : ℕ) :
    ∀ s ∈ S, f^[n] s ∈ S := by
  induction n with
  | zero => exact fun _ h => h
  | succ n ih => intro s hs; rw [Function.iterate_succ_apply]; exact ih _ (h s hs)

/-- A closed set is closed under the inverse. -/
lemma closed_inv {S : Set (List Bool)} {x : List Bool} (h : ∀ s ∈ S, sh a b x s ∈ S) {s : List Bool}
    (hs : s ∈ S) : ∃ t ∈ S, sh a b x t = s := by
  refine ⟨(sh a b x)^[2^s.length-1] s,closed_iter h _ s hs,?_⟩
  rw [← Function.iterate_succ_apply' (sh a b x),Nat.succ_eq_add_one,
    Nat.sub_add_cancel Nat.one_le_two_pow,sh_period]

/-- Odd powers generate. -/
lemma closed_odd {S : Set (List Bool)} {c : Bool} {n : ℕ} (hn : Odd n)
    (h : ∀ s ∈ S, (sh a b [c])^[n] s ∈ S) : ∀ s ∈ S, sh a b [c] s ∈ S := by
  intro s hs
  have cp : Nat.Coprime n (2^s.length) := Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr hn)
  rcases Nat.eq_zero_or_pos s.length with z | z
  · rw [List.length_eq_zero_iff.mp z] at hs ⊢; exact hs
  obtain ⟨m,hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime cp (Nat.one_lt_two_pow z.ne')
  have e : (sh a b [c])^[n*m] s = sh a b [c] s := by
    have p := sh_period (a := a) (b := b) [c] s
    rw [← Nat.mod_add_div (n*m) (2^s.length),hm.2,Function.iterate_add_apply,Function.iterate_mul,
      Function.iterate_fixed p]
    rfl
  rw [← e,Function.iterate_mul]
  exact closed_iter h m s hs

/-- **Transitivity in Lemma 2**, for two letters with an odd sum. -/
theorem transitive (hb : a < b) (odd : Odd (b-a)) : ∀ (k : ℕ) (S : Set (List Bool)),
    (∀ s ∈ S, s.length = k) → S.Nonempty → (∀ s ∈ S, ∀ c, sh a b [c] s ∈ S) →
    ∀ t : List Bool, t.length = k → t ∈ S := by
  intro k
  induction k with
  | zero =>
    intro S hS ⟨s,hs⟩ _ t ht
    rw [List.length_eq_zero_iff.mp ht,← List.length_eq_zero_iff.mp (hS s hs)]; exact hs
  | succ k ih =>
    intro S hS ⟨s,hs⟩ cl
    let U : Set (List Bool) := {u | false::u ∈ S}
    have two : ∀ y z, ∀ u ∈ U, (sh a b [true])^[vl a b z] ((sh a b [false])^[vl a b y] u) ∈ U := by
      intro y z u hu
      have := cl _ (cl _ hu y) z
      rwa [sh_one,sh_one] at this
    have neU : U.Nonempty := by
      cases s with
      | nil => have := hS _ hs; simp at this
      | cons q s =>
        cases q
        · exact ⟨s,hs⟩
        · have := cl _ hs false
          rw [sh_one] at this
          exact ⟨_,this⟩
    have cA : ∀ u ∈ U, sh a b [false] u ∈ U := by
      refine closed_odd odd fun u hu => ?_
      have h1 := two true false u hu
      have cp : ∀ v ∈ U, sh a b (List.replicate a false++List.replicate a true) v ∈ U := by
        intro v hv
        rw [sh_append,sh_replicate,sh_replicate]
        exact two false false v hv
      obtain ⟨v,hv,e⟩ := closed_inv cp h1
      rw [sh_append,sh_replicate _ a] at e
      change (sh a b [true])^[a] _ = (sh a b [true])^[a] ((sh a b [false])^[b] u) at e
      rw [← sh_replicate] at e
      have e := sh_inj (e.trans (sh_replicate _ _ _).symm)
      have it : (sh a b [false])^[b] u = (sh a b [false])^[a] ((sh a b [false])^[b-a] u) := by
        rw [← Function.iterate_add_apply]; congr 2; omega
      rw [it,← sh_replicate _ a] at e
      rw [← sh_inj e]; exact hv
    have cB' : ∀ z, ∀ u ∈ U, (sh a b [true])^[vl a b z] u ∈ U := by
      intro z u hu
      have h1 : ∀ v ∈ U, sh a b (List.replicate a false) v ∈ U := by
        intro v hv; rw [sh_replicate]; exact closed_iter cA a v hv
      obtain ⟨v,hv,e⟩ := closed_inv h1 hu
      rw [sh_replicate] at e
      have := two false z v hv
      change (sh a b [true])^[vl a b z] ((sh a b [false])^[a] v) ∈ U at this
      rwa [e] at this
    have cB : ∀ u ∈ U, sh a b [true] u ∈ U := by
      rcases Nat.even_or_odd a with e | o
      · have : Odd b := by
          have : b = a+(b-a) := by omega
          rw [this]; exact e.add_odd odd
        exact closed_odd this (cB' true)
      · exact closed_odd o (cB' false)
    have allU := ih U (fun u hu => by have := hS _ hu; simpa using this) neU
      fun u hu c => by cases c; exacts [cA u hu,cB u hu]
    intro t ht
    cases t with
    | nil => simp at ht
    | cons q t =>
      have lt : t.length = k := by simpa using ht
      cases q
      · exact allU t lt
      · have h1 : ∀ v ∈ {v : List Bool | v.length = k}, sh a b (List.replicate a false) v ∈
            {v : List Bool | v.length = k} := fun v hv => (sh_length _ _).trans hv
        obtain ⟨v,hv,e⟩ := closed_inv h1 lt
        have := cl _ (allU v hv) false
        rw [sh_one] at this
        rw [← e,sh_replicate]; exact this

/-- The map of one letter on the strings of k digits. -/
def gk (a b k : ℕ) (c : Bool) (s : List.Vector Bool k) : List.Vector Bool k :=
  ⟨sh a b [c] s.1,(sh_length _ _).trans s.2⟩

theorem trans_gk (hb : a < b) (odd : Odd (b-a)) (k : ℕ) : Trans (gk a b k) := by
  intro S ⟨s,hs⟩ cl
  refine Set.eq_univ_of_forall fun t => ?_
  obtain ⟨u,hu,e⟩ := transitive hb odd k (Subtype.val '' S)
    (by rintro _ ⟨s,-,rfl⟩; exact s.2) ⟨_,s,hs,rfl⟩
    (by rintro _ ⟨s,hs,rfl⟩ c; exact ⟨_,cl s hs c,rfl⟩) t.1 t.2
  rw [← Subtype.ext e]; exact hu

end Kol.Bc
#print axioms Kol.Bc.trans_gk
