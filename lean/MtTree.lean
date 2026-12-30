import MtFive
import DkPress
import ColBounds
import KolakoskiCore.DZDisc

/-!
# structure/matched-counts, §§1, 2: the trees of bispecial words, Lemma 2

Letters: `false` is 1, `true` is 2; history bits: `false` is 0, `true` is 1.
-/

namespace Kol.Mt
open List hiding cons
open Set MeasureTheory Filter Topology
open Kol.Dk (Sw Sw_ofFn Sw_congr Sw_mono Sw_add Sw_mul Sw_nonneg Sw_end Sw_one Sw_snoc Sw_bool
  Sw_app MM rt Pad pad_rt pad_step seeds)
open Kol.DZ.Ray (count_ge Wf_app)
open Kol.CX (Pd Pd_eq)

lemma ap_cons (s : List Bool → Bool) (i : Bool) (v : List Bool) :
    ap s (i::v) = (i ^^ s [])::ap (fun w => s (i::w)) v := by
  induction v using List.reverseRecOn with
  | nil => rfl
  | append_singleton v j ih =>
    rw [← List.cons_append,ap_snoc,ih,ap_snoc]; rfl

/-! ### The words -/

/-- P_c(u): the letter c, then E_{3-c}(u), then the letter opposite to the last one. -/
def Pc (c : Bool) (u : List Bool) : List Bool := Pd (!(c ^^ u.length.bodd)) u

lemma Pc_eq (c : Bool) (u : List Bool) :
    Pc c u = c::(E (!c) u++[!(c ^^ u.length.bodd)]) := by
  rw [Pc,Pd_eq]; cases c <;> cases u.length.bodd <;> rfl
lemma Pc_nil (c : Bool) : Pc c [] = [c,!c] := by cases c <;> rfl

/-- The word with history v, from the root r. -/
def Ut (r v : List Bool) : List Bool := v.foldl (fun u i => Pc i u) r
@[simp] lemma Ut_nil (r : List Bool) : Ut r [] = r := rfl
@[simp] lemma Ut_cons (r : List Bool) (i : Bool) (v : List Bool) : Ut r (i::v) = Ut (Pc i r) v := rfl
lemma Ut_app (r v w : List Bool) : Ut r (v++w) = Ut (Ut r v) w := by simp [Ut]
lemma Ut_snoc (r v : List Bool) (i : Bool) : Ut r (v++[i]) = Pc i (Ut r v) := by rw [Ut_app]; rfl

/-- u^a_v, for a = ε, 1, 2. -/
def ut (a : Option Bool) (v : List Bool) : List Bool := Ut (rt a) v

/-- h(u) = |u|+#₂(u)+6. -/
def hh (u : List Bool) : ℝ := (u.length:ℝ)+u.count true+6

lemma len_Pc (c : Bool) (u : List Bool) : ((Pc c u).length:ℝ)+4 = hh u := by
  rw [Pc,Kol.CX.length_Pd,valsum_eq,hh]; push_cast; ring
lemma hh_ge (u : List Bool) : 6 ≤ hh u := by rw [hh]; have := Nat.cast_nonneg (α := ℝ) u.length
                                             have := Nat.cast_nonneg (α := ℝ) (u.count true); linarith
lemma hh_pos (u : List Bool) : 0 < hh u := by linarith [hh_ge u]

lemma Pc_not (c : Bool) (u : List Bool) : Pc (!c) u = (Pc c u).map (!·) := by
  rw [Pc_eq,Pc_eq,Kol.DZ.Ray.E_not']; simp

lemma count_not (u : List Bool) : (u.map (!·)).count true+u.count true = u.length := by
  induction u with
  | nil => rfl
  | cons a u ih => cases a <;> simp <;> omega

/-- **Lemma 2(a)**: h(P₁(u))+h(P₂(u)) = 3h(u). -/
theorem two_a (u : List Bool) : hh (Pc false u)+hh (Pc true u) = 3*hh u := by
  have a := len_Pc false u
  have c := len_Pc true u
  have e : ((Pc true u).count true:ℝ)+(Pc false u).count true = (Pc false u).length := by
    have := count_not (Pc false u)
    rw [← Pc_not] at this; exact_mod_cast this
  rw [hh,hh]; linarith

lemma pad_Pc {u : List Bool} (h : Pad u) (c : Bool) : Pad (Pc c u) := h.step _
lemma pad_Ut {u : List Bool} (h : Pad u) (v : List Bool) : Pad (Ut u v) := by
  induction v generalizing u with
  | nil => exact h
  | cons i v ih => exact ih (h.step _)
lemma pad_ut (a : Option Bool) (v : List Bool) : Pad (ut a v) := pad_Ut (pad_rt a) v

/-- Fact (3). -/
lemma three_low {u : List Bool} (h : DB.Smooth u) : (u.length:ℝ) ≤ 3*u.count true+2 := by
  exact_mod_cast count_ge h
lemma three_up {u : List Bool} (h : DB.Smooth u) : 3*(u.count true:ℝ) ≤ 2*u.length+2 := by
  have := Kol.Columns.Balance.thirds u h
  rw [valsum_eq] at this
  have : 3*u.count true ≤ 2*u.length+2 := by omega
  exact_mod_cast this

lemma hh_up {u : List Bool} (h : Pad u) (c : Bool) : hh (Pc c u) ≤ 5/3*hh u := by
  have a := len_Pc c u
  have b := three_up (pad_Pc h c).smooth
  rw [hh]; linarith

lemma len_low {u : List Bool} (h : Pad u) (c : Bool) :
    4/3*((u.length:ℝ)+4) ≤ (Pc c u).length+4 := by
  rw [len_Pc,hh]; linarith [three_low h.smooth]

/-- **Lemma 2(a)**: |u^a_v|+4 ≥ 4(4/3)^n. -/
theorem two_a' (a : Option Bool) (v : List Bool) :
    4*(4/3:ℝ)^v.length ≤ ((ut a v).length:ℝ)+4 := by
  induction v using List.reverseRecOn with
  | nil => simp
  | append_singleton v i ih =>
    have := len_low (pad_ut a v) i
    rw [ut,Ut_snoc,List.length_append,List.length_singleton,pow_succ]
    change _ ≤ ((Pc i (ut a v)).length:ℝ)+4
    linarith

/-! ### Lemma 2(c) -/

/-- The part of the word before a marked letter. -/
def lf (A : List Bool) (w : List Bool) : List Bool := w.foldl (fun A i => i::E (!i) A) A
/-- The signs of τ. -/
def ta (A : List Bool) (w : List Bool) : Bool := !(lf A w).length.bodd

lemma Wf_le (A C B : List Bool) (w : List Bool) :
    (Wf C (ap (ta A) w)).length ≤ (Ut (A++C++B) w).length := by
  induction w generalizing A C B with
  | nil => simp [ap_nil]; omega
  | cons i w ih =>
    rw [ap_cons,Ut_cons]
    have e : Pc i (A++C++B) = (i::E (!i) A)++E (i ^^ ta A []) C++
        (E ((!i) ^^ (A++C).length.bodd) B++[!(i ^^ (A++C++B).length.bodd)]) := by
      rw [Pc_eq,E_append,E_append]
      have : ((!i) ^^ A.length.bodd) = (i ^^ ta A []) := by
        show _ = (i ^^ !A.length.bodd); cases i <;> cases A.length.bodd <;> rfl
      rw [this]; simp
    rw [e]
    exact ih _ _ _

/-- **Lemma 2(c)**: after k ≥ 1 steps the word contains the letter 2, and it is at least as long
as an expansion of that letter. The map w ↦ `ap s w` preserves lengths and prefixes. -/
theorem two_c (a : Option Bool) {p : List Bool} (hp : p ≠ []) :
    ∃ s : List Bool → Bool, ∀ w, ((W true (ap s w)).length:ℝ) ≤ (ut a (p++w)).length := by
  obtain ⟨p,i,rfl⟩ := (List.eq_nil_or_concat' p).resolve_left hp
  have m : true ∈ ut a (p++[i]) := by
    rw [ut,Ut_snoc,Pc]
    set u := Ut (rt a) p
    set e := !(i ^^ u.length.bodd)
    rw [Pd_eq]
    cases e with
    | true => simp
    | false =>
      -- the last letter is 1; the word has at least two runs
      have := fun h => Kol.DZ.two_mem (u := Pd false u) ((pad_Ut (pad_rt a) p).step false).smooth h
      by_contra q
      have L : (Pd false u).length < 3 := by
        by_contra z
        exact q (by rw [← Pd_eq]; exact List.count_pos_iff.1 (this (by omega)))
      rw [Kol.CX.length_Pd] at L
      have : u = [] := by
        rcases u with _ | ⟨x,u⟩
        · rfl
        · rw [valsum_eq,List.length_cons] at L; omega
      rw [this] at q; simp [E] at q
  obtain ⟨A,B,e⟩ := List.append_of_mem m
  refine ⟨ta A,fun w => ?_⟩
  have := Wf_le A [true] B w
  rw [ut,Ut_app]
  change _ ≤ ((Ut (ut a (p++[i])) w).length:ℝ)
  rw [e]
  rw [show A++[true]++B = A++true::B by simp] at this
  exact_mod_cast this

/-! ### Lemma 2(b) -/

/-- A word with its two buffers. -/
structure Bu where
  A : List Bool
  u : List Bool
  B : List Bool
  sm : DB.Smooth (A++u++B)
  a : 3 ≤ A.length
  b : 3 ≤ B.length

lemma Bu.next (q : Bu) (i : Bool) : ∃ r : Bu, r.u = Pc i q.u ∧
    E (i ^^ !q.A.length.bodd) (q.A++q.u++q.B) = r.A++r.u++r.B := by
  obtain ⟨r1,r2,h1,h2,h3,h4⟩ := pad_step q.sm q.a q.b (!(i ^^ q.u.length.bodd))
  refine ⟨⟨r1,_,r2,h4,h1,h2⟩,rfl,?_⟩
  rw [← h3]; congr 1
  cases i <;> cases q.A.length.bodd <;> cases q.u.length.bodd <;> rfl

noncomputable def Bu.st (q : Bu) (i : Bool) : Bu := (q.next i).choose
lemma Bu.st_u (q : Bu) (i : Bool) : (q.st i).u = Pc i q.u := (q.next i).choose_spec.1
lemma Bu.st_E (q : Bu) (i : Bool) : E (i ^^ !q.A.length.bodd) (q.A++q.u++q.B) =
    (q.st i).A++(q.st i).u++(q.st i).B := (q.next i).choose_spec.2

noncomputable def Bu.rn (q : Bu) (w : List Bool) : Bu := w.foldl Bu.st q
/-- The signs of θ. -/
noncomputable def Bu.th (q : Bu) (w : List Bool) : Bool := !(q.rn w).A.length.bodd

lemma Bu.rn_u (q : Bu) (w : List Bool) : (q.rn w).u = Ut q.u w := by
  induction w generalizing q with
  | nil => rfl
  | cons i w ih => exact (ih _).trans (by rw [Bu.st_u,Ut_cons])

lemma Bu.whole (q : Bu) (w : List Bool) : Wf (q.A++q.u++q.B) (ap q.th w) =
    (q.rn w).A++(q.rn w).u++(q.rn w).B := by
  induction w generalizing q with
  | nil => rfl
  | cons i w ih =>
    rw [ap_cons]
    show Wf (E (i ^^ !q.A.length.bodd) _) _ = _
    rw [Bu.st_E]; exact ih _

/-- **Lemma 2(b)**: h(u^a_v)+2 ≤ L_{n+5}(pθ(v)·), θ = `ap s`. -/
theorem two_b (a : Option Bool) : ∃ p : List Bool, p.length = 4 ∧ ∃ s : List Bool → Bool,
    ∀ v e, hh (ut a v)+2 ≤ ((W true (p++ap s v++[e])).length:ℝ) := by
  obtain ⟨p,A,B,lp,hA,hB,e0⟩ := seeds a
  let q : Bu := ⟨A,rt a,B,e0 ▸ Kol.DZ.smooth_W true p,hA,hB⟩
  refine ⟨p,lp,q.th,fun v e => ?_⟩
  have w0 := q.whole v
  have e1 : W true (p++ap q.th v++[e]) = E e ((q.rn v).A++(q.rn v).u++(q.rn v).B) := by
    rw [W,Wf_app,Wf_app,← w0]
    change E e (Wf (W true p) _) = _
    rw [e0]
  have a3 := (q.rn v).a
  have b3 := (q.rn v).b
  have a2 := three_low (u := (q.rn v).A) (DB.smooth_infix ⟨[],(q.rn v).u++(q.rn v).B,by simp⟩ (q.rn v).sm)
  have b2 := three_low (u := (q.rn v).B) (DB.smooth_infix ⟨(q.rn v).A++(q.rn v).u,[],by simp⟩ (q.rn v).sm)
  have a4 : 1 ≤ (q.rn v).A.count true := by
    have : (q.rn v).A.length ≤ 3*(q.rn v).A.count true+2 := by exact_mod_cast a2
    omega
  have b4 : 1 ≤ (q.rn v).B.count true := by
    have : (q.rn v).B.length ≤ 3*(q.rn v).B.count true+2 := by exact_mod_cast b2
    omega
  have key : (ut a v).length+(ut a v).count true+8 ≤ (W true (p++ap q.th v++[e])).length := by
    have u : (q.rn v).u = ut a v := q.rn_u v
    rw [e1,length_E,valsum_eq]
    simp only [List.length_append,List.count_append,u]
    omega
  have : (((ut a v).length+(ut a v).count true+8:ℕ):ℝ) ≤ _ := Nat.cast_le.2 key
  rw [hh]; push_cast at this; linarith

/-! ### The history laws λ_a -/

/-- λ_a[v] = h(u^a_v)/(3^|v| h(a)). -/
noncomputable def la (a : Option Bool) (v : List Bool) : ℝ := hh (ut a v)/(3^v.length*hh (rt a))

lemma la_rt (a : Option Bool) : Rt (5/9) (la a) where
  pos v := div_pos (hh_pos _) (mul_pos (by positivity) (hh_pos _))
  one := by have := (hh_pos (rt a)).ne'; simp [la,ut,this]
  add v := by
    have := (hh_pos (rt a)).ne'
    have e := two_a (ut a v)
    rw [la,la,la,ut,ut,Ut_snoc,Ut_snoc]
    simp only [List.length_append,List.length_singleton,pow_succ]
    change hh (Pc false (ut a v))/_+hh (Pc true (ut a v))/_ = _
    rw [← add_div,e]; field_simp
  le v i := by
    have p := hh_pos (rt a)
    have e := hh_up (pad_ut a v) i
    rw [la,la,ut,Ut_snoc]
    simp only [List.length_append,List.length_singleton,pow_succ]
    change hh (Pc i (ut a v))/_ ≤ _
    rw [div_le_iff₀ (by positivity)]
    refine e.trans (le_of_eq ?_)
    field_simp; ring

#print axioms two_a'
#print axioms two_b
#print axioms two_c
#print axioms la_rt
end Kol.Mt
