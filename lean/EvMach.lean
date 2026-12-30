import EvRev

/-!
# structure/even-spreading, §8: length trees made by rules, and good elements

`machine`: a set of states with lengths that obey (S1) and (S2) gives elements of the closed group whose
sections are the elements of the following states. `Good N C g`: all lengths of g are positive integers
with s_v ≤ s_{vc} ≤ 2s_v, from depth N on the differences are at most 3√s and each child is at least 6/5
of its parent, and the share of odd lengths at level n is at most C(99/100)ⁿ.
-/

namespace Kol.Ev
open Fx

/-- The state after the letters v. -/
def run {S : Type*} (nx : Bool → S → S) : List Bool → S → S
  | [],q => q
  | c::v,q => run nx v (nx c q)

lemma run_snoc {S : Type*} (nx : Bool → S → S) (v : List Bool) (c : Bool) (q : S) :
    run nx (v++[c]) q = nx c (run nx v q) := by
  induction v generalizing q with
  | nil => rfl
  | cons a v ih => exact ih _

/-- States with lengths that obey (S1) and (S2) give elements of the closed group. -/
theorem machine {S : Type*} (nx : Bool → S → S) (l : S → Z2) (V : S → Prop)
    (hV : ∀ q, V q → ∀ c, V (nx c q)) (h1 : ∀ q, V q → l (nx false q)+l (nx true q) = 3*l q)
    (h2 : ∀ q, V q → (l (nx true (nx false q))-l (nx false (nx false q)))+
      (l (nx true (nx true q))-l (nx false (nx true q))) = if od (l q) then 3 else 0) :
    ∃ G : S → Bool → Au, ∀ q, V q → ∀ b, G q b ∈ Gb ∧ p (G q b) = b ∧ X (G q b) = l q ∧
      ∀ c, sc c (G q b) = G (nx c q) (od (l q)) := by
  classical
  have vr : ∀ v q, V q → V (run nx v q) := fun v => by
    induction v with
    | nil => exact fun q h => h
    | cons c v ih => exact fun q h => ih _ (hV q h c)
  have tr : ∀ q, V q → Tree fun v => l (run nx v q) := fun q hq =>
    ⟨fun v => by simp only [run_snoc]; exact h1 _ (vr v q hq),
      fun v => by simp only [run_snoc]; exact h2 _ (vr v q hq)⟩
  have ex : ∀ q b, ∃ g : Au, V q → g ∈ Gb ∧ p g = b ∧ ∀ v, ln v g = l (run nx v q) := fun q b => by
    by_cases hq : V q
    · obtain ⟨g,hg,-⟩ := theorem_one_b (tr q hq) b
      exact ⟨g,fun _ => hg⟩
    · exact ⟨1,fun h => absurd h hq⟩
  choose G hG using ex
  refine ⟨G,fun q hq b => ?_⟩
  obtain ⟨a1,a2,a3⟩ := hG q b hq
  have a4 : X (G q b) = l q := a3 []
  refine ⟨a1,a2,a4,fun c => ?_⟩
  obtain ⟨b1,b2,b3⟩ := hG (nx c q) (od (l q)) (hV q hq c)
  refine uniq (sc_mem a1 c) b1 ?_ fun v => ?_
  · rw [p_sc a1,a4,b2]
  · rw [b3]; exact a3 (c::v)

/-- The length is a positive integer s and the difference an integer a with |a| ≤ s. -/
def Loc (g : Au) : Prop := ∃ (s : ℕ) (a : ℤ), X g = s ∧ df g = a ∧ 1 ≤ s ∧ |a| ≤ s

/-- Moreover s ≥ 2, |a| ≤ 3√s, and each child is at least 6/5 of its parent. -/
def Str (g : Au) : Prop := ∃ (s : ℕ) (a : ℤ), X g = s ∧ df g = a ∧ 2 ≤ s ∧ a^2 ≤ 9*s ∧ 5*|a| ≤ 3*s

lemma Str.loc {g : Au} (h : Str g) : Loc g := by
  obtain ⟨s,a,h1,h2,h3,-,h5⟩ := h
  exact ⟨s,a,h1,h2,by omega,by omega⟩

lemma Loc.rv {g : Au} (hg : g ∈ Gb) (h : Loc g) : Loc (rv g) := by
  obtain ⟨s,a,h1,h2,h3,h4⟩ := h
  refine ⟨s,if p g then a else -a,by rw [(rv_Gb hg).2,h1],?_,h3,?_⟩
  · rw [rv_df hg,h2]; split_ifs <;> simp
  · split_ifs
    · exact h4
    · rwa [abs_neg]

lemma Str.rv {g : Au} (hg : g ∈ Gb) (h : Str g) : Str (rv g) := by
  obtain ⟨s,a,h1,h2,h3,h4,h5⟩ := h
  refine ⟨s,if p g then a else -a,by rw [(rv_Gb hg).2,h1],?_,h3,?_,?_⟩
  · rw [rv_df hg,h2]; split_ifs <;> simp
  · split_ifs
    · exact h4
    · rwa [neg_sq]
  · split_ifs
    · exact h5
    · rwa [abs_neg]

lemma Loc.mul {g h : Au} (hg : g ∈ Gb) (hh : h ∈ Gb) (a : Loc g) (b : Loc h) : Loc (g*h) := by
  obtain ⟨s,a,h1,h2,h3,h4⟩ := a
  obtain ⟨t,b,k1,k2,k3,k4⟩ := b
  refine ⟨s+t,(if p h then -a else a)+b,by rw [X_mul hg hh,h1,k1]; push_cast; rfl,?_,by omega,?_⟩
  · rw [df_mul hg hh,h2,k2]; split_ifs <;> push_cast <;> rfl
  · rw [abs_le] at *
    push_cast
    split_ifs <;> constructor <;> omega

/-- All lengths are positive integers with s_v ≤ s_{vc} ≤ 2s_v. -/
def PL (g : Au) : Prop := g ∈ Gb ∧ ∀ v, Loc (sv v g)

lemma PL.mul {g h : Au} (a : PL g) (b : PL h) : PL (g*h) :=
  ⟨mul_mem a.1 b.1,fun v => by
    rw [sv_mul]; exact Loc.mul (sv_mem a.1 _) (sv_mem b.1 _) (a.2 _) (b.2 _)⟩

lemma PL.sc {g : Au} (a : PL g) (c : Bool) : PL (sc c g) := ⟨sc_mem a.1 c,fun v => a.2 (c::v)⟩

/-- A and B have positive integer lengths with s_v ≤ s_{vc} ≤ 2s_v. -/
lemma PL_eA (c : Bool) : PL (eA c) := by
  have e1 : eA true = ga GS.gB := Subtype.ext ac_B.symm
  have key : ∀ n, ∀ v : List Bool, v.length = n → ∀ c, Loc (sv v (eA c)) := by
    intro n
    induction n with
    | zero =>
      intro v hv c
      rw [List.length_eq_zero_iff] at hv
      subst hv
      cases c
      · exact ⟨1,1,by show X (eA false) = _; rw [X_eA]; rfl,
          by show df (eA false) = _; rw [eA_ga,df_A]; simp,by omega,by decide⟩
      · exact ⟨2,2,by show X (eA true) = _; rw [X_eA]; rfl,
          by show df (eA true) = _; rw [e1,df_B]; simp,by omega,by decide⟩
    | succ n ih =>
      intro v hv c
      match v,hv with
      | a::v,hv =>
        have hv : v.length = n := by simpa using hv
        show Loc (sv v (Ev.sc a (eA c)))
        rw [(eA_sec c a).2]
        cases c
        · simpa [val] using ih v hv a
        · simp only [val,ite_true,pow_two]
          rw [sv_mul]
          exact Loc.mul (sv_mem (eA_Gb a) _) (sv_mem (eA_Gb a) _) (ih _ (by rw [gl_length,hv]) a) (ih v hv a)
  exact ⟨eA_Gb c,fun v => key _ v rfl c⟩

/-- The share of odd lengths at level n. -/
noncomputable def sh (n : ℕ) (g : Au) : ℝ := Sr.pr n fun v => od (ln v g) = true

lemma sh_succ (n : ℕ) (g : Au) : sh (n+1) g = (sh n (sc false g)+sh n (sc true g))/2 := Sr.pr_succ n _

lemma sh_le (n : ℕ) (g : Au) : sh n g ≤ 1 := Sr.pr_le_one n _

lemma sh_rv (n : ℕ) : ∀ {g : Au}, g ∈ Gb → sh n (rv g) = sh n g := by
  induction n with
  | zero =>
    intro g hg
    refine Sr.pr_congr 0 fun v hv => ?_
    rw [List.length_eq_zero_iff] at hv
    subst hv
    show od (X (rv g)) = true ↔ od (X g) = true
    rw [(rv_Gb hg).2]
  | succ n ih =>
    intro g hg
    rw [sh_succ,sh_succ,rv_sc,rv_sc,ih (sc_mem hg _),ih (sc_mem hg _)]
    cases p g
    · exact congrArg (·/2) (add_comm _ _)
    · rfl

/-- The sections of R(g) are the images of the sections of g. -/
lemma rv_sv (v : List Bool) (g : Au) : ∃ w : List Bool, w.length = v.length ∧ sv v (rv g) = rv (sv w g) := by
  induction v generalizing g with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons c v ih =>
    obtain ⟨w,hw,e⟩ := ih (sc (!(c ^^ p g)) g)
    refine ⟨(!(c ^^ p g))::w,by simp [hw],?_⟩
    show sv v (sc c (rv g)) = _
    rw [rv_sc,e]; rfl

/-- The rate 99/100. -/
noncomputable def rh : ℝ := 99/100

structure Good (N : ℕ) (C : ℝ) (g : Au) : Prop where
  mem : g ∈ Gb
  loc : ∀ v, Loc (sv v g)
  str : ∀ v : List Bool, N ≤ v.length → Str (sv v g)
  dec : ∀ n, sh n g ≤ C*rh^n
  one : 1 ≤ C

lemma rh_pos : 0 < rh := by norm_num [rh]

lemma Good.mono {N M : ℕ} {C D : ℝ} {g : Au} (h : Good N C g) (a : N ≤ M) (b : C ≤ D) : Good M D g :=
  ⟨h.mem,h.loc,fun v hv => h.str v (a.trans hv),fun n =>
    (h.dec n).trans (mul_le_mul_of_nonneg_right b (pow_nonneg rh_pos.le n)),h.one.trans b⟩

lemma Good.pl {N : ℕ} {C : ℝ} {g : Au} (h : Good N C g) : PL g := ⟨h.mem,h.loc⟩

lemma Good.rv {N : ℕ} {C : ℝ} {g : Au} (h : Good N C g) : Good N C (rv g) := by
  refine ⟨(rv_Gb h.mem).1,fun v => ?_,fun v hv => ?_,fun n => ?_,h.one⟩
  · obtain ⟨w,-,e⟩ := rv_sv v g
    rw [e]; exact (h.loc w).rv (sv_mem h.mem w)
  · obtain ⟨w,hw,e⟩ := rv_sv v g
    rw [e]; exact (h.str w (by omega)).rv (sv_mem h.mem w)
  · rw [sh_rv n h.mem]; exact h.dec n

/-- An element with two good sections. -/
lemma Good.of_sec {N : ℕ} {C : ℝ} {g : Au} (hg : g ∈ Gb) (h : ∀ c, Good N C (sc c g)) (l : Loc g) :
    Good (N+1) (2*C) g := by
  have o := (h false).one
  refine ⟨hg,fun v => ?_,fun v hv => ?_,fun n => ?_,by linarith⟩
  · cases v with
    | nil => exact l
    | cons c v => exact (h c).loc v
  · cases v with
    | nil => simp at hv
    | cons c v => exact (h c).str v (by simpa using hv)
  · cases n with
    | zero => refine (sh_le 0 g).trans ?_; rw [pow_zero]; linarith
    | succ n =>
      have a := (h false).dec n
      have b := (h true).dec n
      have p := pow_pos rh_pos n
      rw [sh_succ,pow_succ]
      have : C*rh^n ≤ 2*C*(rh^n*rh) := by
        have : 0 < C*rh^n := by positivity
        unfold rh at *; nlinarith
      linarith

lemma Good.of_sec' {C : ℝ} {g : Au} (hg : g ∈ Gb) (h : ∀ c, Good 0 C (sc c g)) (l : Str g) :
    Good 0 (2*C) g := by
  have a := Good.of_sec hg h l.loc
  refine ⟨hg,a.loc,fun v _ => ?_,a.dec,a.one⟩
  cases v with
  | nil => exact l
  | cons c v => exact (h c).str v (Nat.zero_le _)

/-- Gluing two elements with integer data. -/
lemma glue_data {u u' : Au} {b : Bool} {z z' s : ℕ} {d d' a : ℤ} (hu : u ∈ Gb) (hu' : u' ∈ Gb)
    (x : X u = z) (x' : X u' = z') (y : df u = d) (y' : df u' = d') (q : p u = od (s:Z2))
    (q' : p u' = od (s:Z2)) (h1 : z+z' = 3*s) (h2 : (z':ℤ)-z = a)
    (h3 : d+d' = if 2 ∣ s then 0 else 3) :
    jp b u u' ∈ Gb ∧ X (jp b u u') = s ∧ df (jp b u u') = a := by
  have m : jp b u u' ∈ Gb := by
    refine jp_mem hu hu' (q.trans q'.symm) ?_
    rw [y,y',q]
    have e : od (s:Z2) = !decide ((2:ℤ) ∣ s) := od_int s
    have : ((d+d':ℤ):Z2) = if od (s:Z2) then 3 else 0 := by
      rw [h3,e]
      by_cases h : 2 ∣ s
      · have : (2:ℤ) ∣ s := by exact_mod_cast h
        simp [h,this]
      · have : ¬(2:ℤ) ∣ s := by exact_mod_cast h
        simp [h,this]
    rw [← this]; push_cast; rfl
  refine ⟨m,jp_X m ?_,?_⟩
  · rw [x,x']; exact_mod_cast congrArg (Nat.cast : ℕ → Z2) h1
  · rw [jp_df,x,x',← h2]; push_cast; rfl

end Kol.Ev
#print axioms Kol.Ev.machine
#print axioms Kol.Ev.PL_eA
#print axioms Kol.Ev.glue_data
#print axioms Kol.Ev.Good.of_sec'
