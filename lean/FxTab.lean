import FxTree
import FxKer
import FxRun
import HfSound

/-!
# structure/fixed-columns, §7: Theorem E and its table

The small cases are checked by the Lean kernel. The words of length 8 in (a), the smooth words of
lengths 10 and 14 in (b), and (c) rest on runs of compiled code.
-/
namespace Kol.Fx
open List hiding cons
open Kol.Fxp
open DZ.Ray (R)
open scoped Kol.Ca

lemma ex_eq : ∀ (c : Bool) (w : List Bool), ex c w = E c w
  | _, [] => rfl
  | c, false::w => congrArg (List.cons c) (ex_eq (!c) w)
  | c, true::w => congrArg (fun t => c::c::t) (ex_eq (!c) w)
lemma ev_eq : ∀ w : List Bool, ev w = !w.length.bodd
  | [] => rfl
  | _::w => by rw [ev,ev_eq w,length_cons,Nat.bodd_succ]

/-- What the program tests. -/
lemma go_iff (n : ℕ) (w : List Bool) : go n w = true ↔ ∃ s : List Bool, s.length = n ∧ Bf w s = s := by
  induction n generalizing w with
  | zero => exact iff_of_true rfl ⟨[],rfl,rfl⟩
  | succ n ih =>
    rw [go,Bool.and_eq_true,Bool.or_eq_true,ih,ih,ex_eq,ex_eq,ev_eq,Bool.not_eq_true']
    constructor
    · rintro ⟨h,⟨s,l,e⟩ | ⟨s,l,e⟩⟩
      · exact ⟨false::s,congrArg Nat.succ l,by rw [Bf,h,e]; rfl⟩
      · exact ⟨true::s,congrArg Nat.succ l,by rw [Bf,h,e]; rfl⟩
    · rintro ⟨_ | ⟨t,s⟩,l,e⟩
      · exact absurd l (by simp)
      · rw [Bf] at e
        obtain ⟨a,b⟩ := List.cons.inj e
        have l' : s.length = n := Nat.succ.inj l
        refine ⟨by revert a; cases t <;> cases w.length.bodd <;> simp,?_⟩
        cases t
        · exact Or.inl ⟨s,l',b⟩
        · exact Or.inr ⟨s,l',b⟩

lemma mem_ws (w : List Bool) : w ∈ ws w.length := by
  induction w with
  | nil => exact mem_singleton.2 rfl
  | cons c w ih =>
    rw [length_cons,ws,mem_append]
    cases c
    · exact Or.inl (mem_map_of_mem ih)
    · exact Or.inr (mem_map_of_mem ih)
lemma rls_eq : ∀ (w : List Bool) (c : Bool) (n : ℕ), Fxp.rls c n w = Hf.rls c n w
  | [], _, _ => rfl
  | a::w, c, n => by rw [Fxp.rls,Hf.rls,rls_eq w,rls_eq w]
lemma dropL_eq : ∀ l : List ℕ, Fxp.dropL l = Hf.dropL l
  | [] => rfl
  | [_] => rfl
  | n::m::l => by rw [Fxp.dropL,Hf.dropL,dropL_eq (m::l)]
lemma dropF_eq : ∀ l : List ℕ, Fxp.dropF l = Hf.dropF l
  | [] => rfl
  | _::_ => rfl
lemma sm_eq : ∀ (f : ℕ) (w : List Bool), Fxp.sm f w = Hf.sm f w
  | 0, _ => by rw [Fxp.sm,Hf.sm]
  | _+1, [] => by rw [Fxp.sm,Hf.sm] <;> simp
  | f+1, a::w => by
    rw [Fxp.sm,Hf.sm]
    simp only [rls_eq,dropL_eq,dropF_eq,sm_eq f]
lemma mem_sl (w : List Bool) (h : DB.Smooth w) : w ∈ sl w.length := by
  induction w with
  | nil => exact mem_singleton.2 rfl
  | cons c w ih =>
    have i := ih (DB.smooth_infix (List.suffix_cons c w).isInfix h)
    rw [length_cons,sl,mem_filter,mem_append]
    refine ⟨?_,by rw [sm_eq]; exact Hf.sm_of 14 _ h⟩
    cases c
    · exact Or.inl (mem_map_of_mem i)
    · exact Or.inr (mem_map_of_mem i)

/-- V fixes no string of n digits. -/
def Nofix (n : ℕ) (V : List Bool) : Prop := ∀ s : List Bool, s.length = n → Bf V s ≠ s

lemma nofix_iff (n : ℕ) (V : List Bool) : Nofix n V ↔ go n V = false := by
  rw [← Bool.not_eq_true,go_iff]; exact ⟨fun h ⟨s,l,e⟩ => h s l e,fun h s l e => h ⟨s,l,e⟩⟩
lemma of_all {l : List (List Bool)} {n : ℕ} (h : (l.all fun w => !go n w) = true) {w : List Bool}
    (m : w ∈ l) : Nofix n w := by
  have := List.all_eq_true.1 h w m
  exact (nofix_iff _ _).2 (by simpa using this)

/-- A string that is fixed has all its beginnings fixed. -/
lemma Nofix.mono {m n : ℕ} (h : m ≤ n) {V : List Bool} (k : Nofix m V) : Nofix n V := fun s l e => by
  refine k (s.take m) (by rw [length_take]; omega) ?_
  rw [Bf_fix] at e ⊢
  intro i hi
  rw [length_take] at hi
  rw [take_take,min_eq_left (by omega)]
  exact e i (by omega)

lemma nofix_odd {V : List Bool} (h : Odd V.length) {n : ℕ} (hn : 0 < n) : Nofix n V := by
  refine Nofix.mono hn ((nofix_iff 1 V).2 ?_)
  have q : V.length.bodd = true := by
    by_contra k
    exact Nat.not_even_iff_odd.2 h (bodd_even.1 (Bool.eq_false_iff.2 k))
  rw [go,ev_eq,q]; rfl

lemma nofix_col {n : ℕ} {V : List Bool} (h : Nofix n V) (s : R) : gw V s ≠ s := fun e =>
  h (ρ n s) (DZ.Ray.length_pre _ _) (by rw [← pre_gw,e])

/-- **Theorem E(a)**: no word of length at most 8 fixes a string of 13 digits. -/
theorem theorem_E_a {V : List Bool} (h0 : V ≠ []) (h : V.length ≤ 8) : Nofix 13 V := by
  have p := length_pos_iff.2 h0
  rcases Nat.even_or_odd V.length with ⟨k,hk⟩ | o
  · have m := mem_ws V
    have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · rw [hk] at m; exact (of_all all_two m).mono (by norm_num)
    · rw [hk] at m; exact (of_all all_four m).mono (by norm_num)
    · rw [hk] at m; exact (of_all all_six m).mono (by norm_num)
    · rw [hk] at m; exact of_all all_eight m
  · exact nofix_odd o (by norm_num)

/-- So such words fix no column. -/
theorem theorem_E_a' {V : List Bool} (h0 : V ≠ []) (h : V.length ≤ 8) (s : R) : gw V s ≠ s :=
  nofix_col (theorem_E_a h0 h) s

/-- **Theorem E(b)**: no smooth word of length at most 14 fixes a string of 18 digits. -/
theorem theorem_E_b {V : List Bool} (h0 : V ≠ []) (hs : DB.Smooth V) (h : V.length ≤ 14) :
    Nofix 18 V := by
  by_cases q : V.length ≤ 8
  · exact (theorem_E_a h0 q).mono (by norm_num)
  rcases Nat.even_or_odd V.length with ⟨k,hk⟩ | o
  · have m := mem_sl V hs
    have : k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases this with rfl | rfl | rfl
    · rw [hk] at m; exact of_all sm_ten m
    · rw [hk] at m; exact (of_all sm_twelve m).mono (by norm_num)
    · rw [hk] at m; exact (of_all sm_fourteen m).mono (by norm_num)
  · exact nofix_odd o (by norm_num)

/-- **Theorem E(c)**: the words of length 10 that fix a string of 21 digits are the rotations of
1111212122, 1111221212 and 1112111222. -/
theorem theorem_E_c {V : List Bool} (h : V.length = 10) :
    (∃ s : List Bool, s.length = 21 ∧ Bf V s = s) ↔ ∃ U ∈ three, ∃ i < 10, V = U.rotate i := by
  have m := mem_ws V
  rw [h] at m
  have a := beq_iff_eq.1 (List.all_eq_true.1 run_c V m)
  rw [← go_iff,a,List.elem_iff,rots,mem_flatMap]
  refine exists_congr fun U => and_congr_right fun hU => ?_
  have l : U.length = 10 := by
    have : ∀ U ∈ three, U.length = 10 := by decide
    exact this U hU
  rw [mem_map]
  refine exists_congr fun i => ?_
  rw [mem_range]
  refine and_congr_right fun hi => ?_
  rw [rotate_eq_drop_append_take (by omega)]
  exact eq_comm
/-- There are 30 of them. -/
theorem thirty : rots.length = 30 ∧ rots.Nodup := by decide +kernel

/-! ### The table -/

/-- n is the least number for which no word of length L with the property P fixes n digits. -/
def Least (P : List Bool → Prop) (L n : ℕ) : Prop :=
  (∀ V : List Bool, V.length = L → P V → Nofix n V) ∧
  ∀ m < n, ∃ V : List Bool, V.length = L ∧ P V ∧ ¬Nofix m V

lemma least_of {P : List Bool → Prop} {L n : ℕ} (h : ∀ V : List Bool, V.length = L → P V → Nofix (n+1) V)
    (V : List Bool) (l : V.length = L) (p : P V) (s : List Bool)
    (e : s.length = n ∧ Bf V s = s) : Least P L (n+1) :=
  ⟨h,fun m hm => ⟨V,l,p,fun k => by
    exact k.mono (Nat.le_of_lt_succ hm) s e.1 e.2⟩⟩

/-- **The table, all words.** -/
theorem table_all : Least (fun _ => True) 2 4 ∧ Least (fun _ => True) 4 7 ∧
    Least (fun _ => True) 6 5 ∧ Least (fun _ => True) 8 13 :=
  ⟨least_of (fun V h _ => of_all all_two (h ▸ mem_ws V)) [true,true] rfl trivial
     [false,false,false] (by decide +kernel),
   least_of (fun V h _ => of_all all_four (h ▸ mem_ws V)) [false,false,false,false] rfl trivial
     [false,true,false,false,false,false]
     (by decide +kernel),
   least_of (fun V h _ => of_all all_six (h ▸ mem_ws V)) [false,false,true,false,false,true] rfl
     trivial
     [false,false,false,false] (by decide +kernel),
   least_of (fun V h _ => of_all all_eight (h ▸ mem_ws V))
     [false,true,false,true,true,true,true,true] rfl trivial
     [true,false,true,false,true,false,false,true,false,false,false,false] (by decide +kernel)⟩

lemma least_sm {L n : ℕ} (h : ((sl L).all fun w => !go (n+1) w) = true) (c : Bool)
    (ts : List Bool) (a : ℕ) (l : (((W c ts).drop a).take L).length = L)
    (s : List Bool) (e : s.length = n ∧ Bf (((W c ts).drop a).take L) s = s) : Least DB.Smooth L (n+1) :=
  least_of (fun V hV hs => of_all h (hV ▸ mem_sl V hs)) _ l
    (DB.smooth_infix ((take_prefix _ _).isInfix.trans (drop_suffix _ _).isInfix)
      (DZ.smooth_W c ts)) s e

/-- **The table, smooth words.** -/
theorem table_smooth : Least DB.Smooth 2 4 ∧ Least DB.Smooth 4 6 ∧ Least DB.Smooth 6 5 ∧
    Least DB.Smooth 8 8 ∧ Least DB.Smooth 10 18 ∧ Least DB.Smooth 12 7 ∧ Least DB.Smooth 14 17 :=
  ⟨least_sm sm_two true [true] 0 (by decide +kernel)
     [false,false,false] (by decide +kernel),
   least_sm sm_four true [true,false,false,false] 2 (by decide +kernel)
     [false,false,false,false,false] (by decide +kernel),
   least_sm sm_six true [true,false,true,false] 0 (by decide +kernel)
     [false,false,false,false] (by decide +kernel),
   least_sm sm_eight true [true,false,false,false,true] 1 (by decide +kernel)
     [true,true,false,false,false,false,false] (by decide +kernel),
   least_sm sm_ten true [true,false,false,false,true] 3 (by decide +kernel)
     [true,true,false,true,false,true,true,true,true,false,false,true,false,true,false,false,false] (by decide +kernel),
   least_sm sm_twelve true [true,false,true,true,true] 0 (by decide +kernel)
     [true,false,false,false,false,false] (by decide +kernel),
   least_sm sm_fourteen true [true,false,false,false,false] 0 (by decide +kernel)
     [false,true,true,false,true,true,false,false,false,false,false,false,true,false,false,false]
     (by decide +kernel)⟩

/-! ### §8: the alphabet {1,3} -/

/-- The word with run lengths w over {1,3} (`true` is the letter 3). -/
def E3 : Bool → List Bool → List Bool
  | _, [] => []
  | b, x::w => replicate (if x then 3 else 1) b++E3 (!b) w
/-- Crossing a word over {1,3}. -/
def Bf3 : List Bool → List Bool → List Bool
  | _, [] => []
  | w, t::ts => (t ^^ w.length.bodd)::Bf3 (E3 t w) ts

/-- **§8**: over {1,3} every word of even length fixes every string, so (E) is false there. -/
theorem three_fixes {V : List Bool} (h : Even V.length) (s : List Bool) : Bf3 V s = s := by
  have par : ∀ (b : Bool) (w : List Bool), (E3 b w).length % 2 = w.length % 2 := fun b w => by
    induction w generalizing b with
    | nil => rfl
    | cons x w ih =>
      have := ih (!b)
      rw [E3,length_append,length_replicate,length_cons]
      cases x <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> omega
  induction s generalizing V with
  | nil => rfl
  | cons t s ih =>
    rw [Bf3,ih (Nat.even_iff.2 ((par t V).trans (Nat.even_iff.1 h))),bodd_even.2 h,Bool.xor_false]
end Kol.Fx
#print axioms Kol.Fx.theorem_E_b
#print axioms Kol.Fx.theorem_E_c
#print axioms Kol.Fx.table_all
#print axioms Kol.Fx.table_smooth
#print axioms Kol.Fx.three_fixes
