import KolakoskiCore.Defs
import KolakoskiCore.FGRow
import UqCtx

/-!
# structure/unique-or-repeated, Lemma 6: the words above a word

`Bl b o p u`: the word u, whose first letter lies in a run of the letter b with o letters of this run before
it, stands below the word p, so that its last letter lies below the last letter of p. `mem_par`: the lists
`par` of the computation contain exactly the words p above u.
-/

namespace Kol.Uq

def Bl (b : Bool) (o : ℕ) (p u : List Bool) : Prop :=
  u ≠ [] ∧ u <+: (E b p).drop o ∧ (E b p.dropLast).length < u.length+o

lemma E_nil (b : Bool) : E b [] = [] := rfl
lemma E_cons (b x : Bool) (w : List Bool) : E b (x::w) = List.replicate (val x) b ++ E (!b) w := rfl

lemma E_ne {b x : Bool} {w : List Bool} : ∃ t, E b (x::w) = b::t := by
  cases x <;> exact ⟨_,rfl⟩

lemma Bl.ne {b : Bool} {o : ℕ} {p u : List Bool} (h : Bl b o p u) : p ≠ [] := by
  rintro rfl; exact h.1 (by simpa [E_nil] using h.2.1)

/-- One more run in front: a run of length one. -/
lemma bl_one {b x : Bool} {p u : List Bool} :
    Bl b 0 (false::x::p) u ↔ ∃ v, u = b::v ∧ Bl (!b) 0 (x::p) v := by
  have e1 : E b (false::x::p) = b::E (!b) (x::p) := rfl
  have e2 : (false::x::p).dropLast = false::(x::p).dropLast := rfl
  simp only [Bl,List.drop_zero,Nat.add_zero,e1,e2]
  rw [show E b (false::(x::p).dropLast) = b::E (!b) (x::p).dropLast from rfl]
  constructor
  · rintro ⟨h,g,k⟩
    cases u with
    | nil => exact absurd rfl h
    | cons c v =>
      obtain ⟨rfl,g⟩ := List.cons_prefix_cons.1 g
      simp only [List.length_cons] at k
      exact ⟨v,rfl,by rintro rfl; simp at k,g,by omega⟩
  · rintro ⟨v,rfl,h,g,k⟩
    exact ⟨by simp,List.cons_prefix_cons.2 ⟨rfl,g⟩,by simp only [List.length_cons]; omega⟩

/-- One more run in front, read from its last letter. -/
lemma bl_last {b l x : Bool} {p u : List Bool} (o : ℕ) (ho : o+1 = val l) :
    Bl b o (l::x::p) u ↔ ∃ v, u = b::v ∧ Bl (!b) 0 (x::p) v := by
  have e (q) : (E b (l::q)).drop o = b::E (!b) q := by
    cases l
    · obtain rfl : o = 0 := by simp [val] at ho; omega
      rfl
    · obtain rfl : o = 1 := by simp [val] at ho; omega
      rfl
  have k (q) : (E b (l::q)).length = o+1+(E (!b) q).length := by rw [E_cons]; simp [ho]
  have e2 : (l::x::p).dropLast = l::(x::p).dropLast := rfl
  simp only [Bl,e,e2,k,List.drop_zero,Nat.add_zero]
  constructor
  · rintro ⟨h,g,k⟩
    cases u with
    | nil => exact absurd rfl h
    | cons c v =>
      obtain ⟨rfl,g⟩ := List.cons_prefix_cons.1 g
      simp only [List.length_cons] at k
      exact ⟨v,rfl,by rintro rfl; simp at k; omega,g,by omega⟩
  · rintro ⟨v,rfl,h,g,k⟩
    exact ⟨by simp,List.cons_prefix_cons.2 ⟨rfl,g⟩,by simp only [List.length_cons]; omega⟩

lemma bl_two {b x : Bool} {p u : List Bool} :
    Bl b 0 (true::x::p) u ↔ ∃ v, u = b::b::v ∧ Bl (!b) 0 (x::p) v := by
  have e1 : E b (true::x::p) = b::b::E (!b) (x::p) := rfl
  have e2 : (true::x::p).dropLast = true::(x::p).dropLast := rfl
  simp only [Bl,List.drop_zero,Nat.add_zero,e1,e2]
  rw [show E b (true::(x::p).dropLast) = b::b::E (!b) (x::p).dropLast from rfl]
  constructor
  · rintro ⟨h,g,k⟩
    match u,h,g,k with
    | [c],_,_,k => simp at k
    | c::d::v,_,g,k =>
      obtain ⟨rfl,g⟩ := List.cons_prefix_cons.1 g
      obtain ⟨rfl,g⟩ := List.cons_prefix_cons.1 g
      simp only [List.length_cons] at k
      exact ⟨v,rfl,by rintro rfl; simp at k,g,by omega⟩
  · rintro ⟨v,rfl,h,g,k⟩
    exact ⟨by simp,List.cons_prefix_cons.2 ⟨rfl,List.cons_prefix_cons.2 ⟨rfl,g⟩⟩,by
      simp only [List.length_cons]; omega⟩

lemma bl_single {b l : Bool} {o : ℕ} {u : List Bool} :
    Bl b o [l] u ↔ u ≠ [] ∧ u <+: (List.replicate (val l) b).drop o ∧ 0 < u.length+o := by
  have e : E b [l] = List.replicate (val l) b := by rw [E_cons,E_nil,List.append_nil]
  have f : E b [l].dropLast = [] := rfl
  rw [Bl,e,f]; rfl

lemma pre_one {b : Bool} {u : List Bool} : u ≠ [] ∧ u <+: [b] ↔ u = [b] := by
  cases u with
  | nil => simp
  | cons a t => simp [List.cons_prefix_cons]
lemma pre_two {b : Bool} {u : List Bool} : u ≠ [] ∧ u <+: [b,b] ↔ u = [b] ∨ u = [b,b] := by
  match u with
  | [] => simp
  | [a] => simp [List.cons_prefix_cons]
  | a::c::t => simp [List.cons_prefix_cons]

lemma bl_s1 {b : Bool} {u : List Bool} : Bl b 0 [false] u ↔ u = [b] := by
  rw [bl_single,← pre_one]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,by have := List.length_pos_iff.2 h.1; omega⟩⟩
lemma bl_s2 {b : Bool} {u : List Bool} : Bl b 0 [true] u ↔ u = [b] ∨ u = [b,b] := by
  rw [bl_single,← pre_two]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,by have := List.length_pos_iff.2 h.1; omega⟩⟩
lemma bl_s3 {b l : Bool} {o : ℕ} (ho : o+1 = val l) {u : List Bool} : Bl b o [l] u ↔ u = [b] := by
  have e : (List.replicate (val l) b).drop o = [b] := by rw [← ho]; simp
  rw [bl_single,e,← pre_one]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,by have := List.length_pos_iff.2 h.1; omega⟩⟩

lemma Bl.head {b : Bool} {o : ℕ} {l : Bool} {p u : List Bool} (h : Bl b o (l::p) u) (ho : o < val l) :
    u.head? = some b := by
  obtain ⟨h,g,_⟩ := h
  cases u with
  | nil => exact absurd rfl h
  | cons c v =>
    rw [E_cons,List.drop_append_of_le_length (by simp; omega),List.drop_replicate,
      show val l-o = (val l-o-1)+1 by omega,List.replicate_succ] at g
    rw [(List.cons_prefix_cons.1 g).1]; rfl

lemma mem_pr (u : List Bool) (b : Bool) (hb : u.head? = some b) (p : List Bool) : p ∈ pr u ↔ Bl b 0 p u := by
  induction u using pr.induct generalizing b p with
  | case1 => simp at hb
  | case2 a =>
    obtain rfl : a = b := by simpa using hb
    match p with
    | [] => simp only [pr]; exact ⟨by simp,fun h => absurd rfl h.ne⟩
    | [false] => simp [pr,bl_s1]
    | [true] => simp [pr,bl_s2]
    | false::x::p =>
      simp only [pr,bl_one]
      refine ⟨by simp,?_⟩
      rintro ⟨v,e,h⟩; exact absurd (by simpa using e.symm) h.1
    | true::x::p =>
      simp only [pr,bl_two]
      refine ⟨by simp,?_⟩
      rintro ⟨v,e,h⟩; simp at e
  | case3 a =>
    obtain rfl : a = b := by simpa using hb
    match p with
    | [] => simp only [pr]; exact ⟨by simp,fun h => absurd rfl h.ne⟩
    | [false] => simp [pr,bl_s1]
    | [true] => simp [pr,bl_s2]
    | false::x::p =>
      simp only [pr,bl_one]
      refine ⟨by simp,?_⟩
      rintro ⟨v,e,h⟩
      obtain rfl : v = [a] := by simpa using e.symm
      have := h.head (by cases x <;> decide)
      simp at this
    | true::x::p =>
      simp only [pr,bl_two]
      refine ⟨by simp,?_⟩
      rintro ⟨v,e,h⟩; exact absurd (by simpa using e.symm) h.1
  | case4 a c h ih =>
    obtain rfl : a = b := by simpa using hb
    obtain rfl : c = !a := by cases a <;> cases c <;> simp_all
    have ih := ih (!a) rfl
    match p with
    | [] => rw [pr]; simp only [h,ite_false,List.mem_map]; exact ⟨by simp,fun h => absurd rfl h.ne⟩
    | [false] => rw [pr]; simp [h,bl_s1,pr]
    | [true] => rw [pr]; simp [h,bl_s2]
    | false::x::p => rw [pr,bl_one]; simp [h,ih]
    | true::x::p => rw [pr,bl_two]; simp [h]
  | case5 a t =>
    obtain rfl : a = b := by simpa using hb
    rw [pr]; simp only [ite_true]
    refine ⟨by simp,fun h => ?_⟩
    exfalso
    match p with
    | [] => exact h.ne rfl
    | [false] => rw [bl_s1] at h; simp at h
    | [true] => rw [bl_s2] at h; simp at h
    | false::x::p =>
      obtain ⟨v,e,h⟩ := bl_one.1 h
      obtain rfl : v = a::a::t := by simpa using e.symm
      have := h.head (by cases x <;> decide)
      simp at this
    | true::x::p =>
      obtain ⟨v,e,h⟩ := bl_two.1 h
      obtain rfl : v = a::t := by simpa using e.symm
      have := h.head (by cases x <;> decide)
      simp at this
  | case6 a c t h ih =>
    obtain rfl : a = b := by simpa using hb
    obtain rfl : c = !a := by cases a <;> cases c <;> simp_all
    have ih := ih (!a) rfl
    rw [pr]; simp only [ite_true,h,ite_false,List.mem_map]
    match p with
    | [] => exact ⟨by simp,fun h => absurd rfl h.ne⟩
    | [false] => rw [bl_s1]; simp [ih,Bl]
    | [true] => 
      rw [bl_s2]
      refine ⟨?_,by simp⟩
      rintro ⟨q,hq,e⟩
      obtain rfl : q = [] := by simpa using e
      exact absurd rfl ((ih []).1 hq).ne
    | false::x::p =>
      refine ⟨by simp,fun h => ?_⟩
      obtain ⟨v,e,h⟩ := bl_one.1 h
      obtain rfl : v = a::(!a)::t := by simpa using e.symm
      have := h.head (by cases x <;> decide)
      simp at this
    | true::x::p => rw [bl_two]; simp [ih]
  | case7 a c d t h ih =>
    obtain rfl : a = b := by simpa using hb
    obtain rfl : c = !a := by cases a <;> cases c <;> simp_all
    have ih := ih (!a) rfl
    rw [pr]; simp only [h,ite_false,List.mem_map]
    match p with
    | [] => exact ⟨by simp,fun h => absurd rfl h.ne⟩
    | [false] =>
      rw [bl_s1]
      refine ⟨?_,by simp⟩
      rintro ⟨q,hq,e⟩
      obtain rfl : q = [] := by simpa using e
      exact absurd rfl ((ih []).1 hq).ne
    | [true] => rw [bl_s2]; simp
    | false::x::p => rw [bl_one]; simp [ih]
    | true::x::p => rw [bl_two]; simp

lemma mem_pq (l : Bool) (o : ℕ) (ho : o+1 = val l) (u : List Bool) (b : Bool) (hb : u.head? = some b)
    (p : List Bool) : p ∈ pq l u ↔ p.head? = some l ∧ Bl b o p u := by
  match u,hb with
  | [a],hb =>
    obtain rfl : a = b := by simpa using hb
    match p with
    | [] => simp [pq]
    | [m] =>
      simp only [pq,List.mem_singleton,List.head?_cons,Option.some.injEq,List.cons.injEq,and_true]
      exact ⟨by rintro rfl; exact ⟨rfl,(bl_s3 ho).2 rfl⟩,fun h => h.1⟩
    | m::x::p =>
      simp only [pq,List.mem_singleton,List.head?_cons,Option.some.injEq]
      refine ⟨by simp,?_⟩
      rintro ⟨rfl,h⟩
      obtain ⟨v,e,h⟩ := (bl_last o ho).1 h
      exact absurd (by simpa using e.symm) h.1
  | a::c::t,hb =>
    obtain rfl : a = b := by simpa using hb
    match p with
    | [] => rw [pq]; split_ifs <;> simp
    | [m] =>
      refine ⟨fun h => ?_,?_⟩
      · exfalso
        rw [pq] at h
        split_ifs at h with g
        · simp at h
        · obtain ⟨q,hq,e⟩ := List.mem_map.1 h
          obtain rfl : q = [] := by simpa using (List.cons.inj e).2
          exact absurd rfl ((mem_pr _ c rfl []).1 hq).ne
      · rintro ⟨e,h⟩
        obtain rfl : m = l := by simpa using e
        rw [bl_s3 ho] at h; simp at h
    | m::x::p =>
      simp only [pq,List.head?_cons,Option.some.injEq]
      by_cases g : a = c
      · subst g
        simp only [ite_true]
        refine ⟨by simp,?_⟩
        rintro ⟨rfl,h⟩
        obtain ⟨v,e,h⟩ := (bl_last o ho).1 h
        obtain rfl : v = a::t := by simpa using e.symm
        have := h.head (by cases x <;> decide)
        simp at this
      · obtain rfl : c = !a := by cases a <;> cases c <;> simp_all
        simp only [g,ite_false,List.mem_map]
        constructor
        · rintro ⟨q,hq,e⟩
          obtain ⟨rfl,rfl⟩ := List.cons.inj e
          exact ⟨rfl,(bl_last o ho).2 ⟨_,rfl,(mem_pr _ _ rfl _).1 hq⟩⟩
        · rintro ⟨rfl,h⟩
          obtain ⟨v,e,h⟩ := (bl_last o ho).1 h
          obtain rfl : v = (!a)::t := by simpa using e.symm
          exact ⟨_,(mem_pr _ _ rfl _).2 h,rfl⟩

/-- The offset and the letter above that belong to a digit. -/
def of (δ : Fin 3) : ℕ := if δ = 2 then 1 else 0
def lo (δ : Fin 3) : Bool := if δ = 0 then false else true

theorem mem_par (δ : Fin 3) (u : List Bool) (b : Bool) (hb : u.head? = some b) (p : List Bool) :
    p ∈ par δ u ↔ p.head? = some (lo δ) ∧ Bl b (of δ) p u := by
  match δ with
  | 0 => exact mem_pq false 0 rfl u b hb p
  | 1 =>
    show p ∈ par 1 u ↔ p.head? = some true ∧ Bl b 0 p u
    match u,hb with
    | [a],hb =>
      have := mem_pr [a] b hb p
      simp only [par,List.mem_singleton]
      rw [← this]; simp only [pr,List.mem_cons,List.not_mem_nil,or_false]
      constructor
      · rintro rfl; simp
      · rintro ⟨h,rfl | rfl⟩ <;> simp_all
    | a::c::t,hb =>
      have := mem_pr (a::c::t) b hb p
      simp only [par,List.mem_filter,this]
      rw [and_comm]; simp
  | 2 => exact mem_pq true 1 rfl u b hb p

end Kol.Uq
