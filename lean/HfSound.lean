import KolakoskiCore.DensityBound
import KolakoskiCore.Crossing
import HfProg

/-!
# `structure/height-four-cost`, appendix: what a run of the search means

`HfProg.lean` is the program. Here: its table is right, its test of smoothness lets every smooth word
through, and a run with the answer `true` bounds both signed counts on the images of smooth words
(`bound_of_test`). No computation happens here.
-/
namespace Kol.Hf
open Kol List

/-- The signed count over an expansion of w that starts with the colour t. For kind false every
letter counts (the cut before it), for kind true every run. -/
def scr (kind : Bool) : Bool → List Bool → ℤ
  | _, [] => 0
  | t, a::w => val kind t a+sg (t && !a) (scr kind (!t) w)

/-- The signed count at the bottom level of the state ts, top level first. -/
def S (kind : Bool) : List Bool → List Bool → ℤ
  | [], _ => 0
  | [t], x => scr kind t x
  | t::u::ts, x => S kind (u::ts) (E t x)

/-- The number of 2s is odd. -/
def odd (w : List Bool) : Bool := (w.count true).bodd

lemma odd_append (u v : List Bool) : odd (u++v) = (odd u ^^ odd v) := by
  simp [odd,Nat.bodd_add]

lemma sg_sg (a b : Bool) (z : ℤ) : sg a (sg b z) = sg (a ^^ b) z := by
  cases a <;> cases b <;> simp [sg]

lemma sg_add (a : Bool) (y z : ℤ) : sg a (y+z) = sg a y+sg a z := by
  cases a <;> simp [sg]; ring

lemma odd_run (t a : Bool) : odd (List.replicate (Kol.val a) t) = (t && !a) := by
  cases t <;> cases a <;> rfl

lemma odd_E (t a : Bool) (w : List Bool) : odd (E t (a::w)) = ((t && !a) ^^ odd (E (!t) w)) := by
  rw [E,odd_append,odd_run]

lemma scr_append (kind : Bool) : ∀ (x y : List Bool) (t : Bool), scr kind t (x++y) =
    scr kind t x+sg (odd (E t x)) (scr kind (t ^^ x.length.bodd) y)
  | [], y, t => by simp [scr,E,odd,sg]
  | a::x, y, t => by
    rw [cons_append,scr,scr,scr_append kind x y,odd_E,sg_add,sg_sg,length_cons,Nat.bodd_succ]
    rw [show (!t ^^ x.length.bodd) = (t ^^ !x.length.bodd) by cases t <;> cases x.length.bodd <;> rfl]
    ring

theorem S_append (kind : Bool) : ∀ (ts x y : List Bool), S kind ts (x++y) =
    S kind ts x+sg (odd (Wf x ts)) (S kind (Bf x ts) y)
  | [], x, y => by simp [S,sg]
  | [t], x, y => by simpa [S] using scr_append kind x y t
  | t::u::ts, x, y => by
    have h := S_append kind (u::ts) (E t x) (E (t ^^ x.length.bodd) y)
    simp only [S,Bf_cons,Wf_cons] at h ⊢
    rw [E_append]
    exact h

/-- The number of a state, the top level as the lowest bit. -/
def code : List Bool → ℕ
  | [] => 0
  | t::ts => 2*code ts+(if t then 1 else 0)

lemma code_lt : ∀ ts : List Bool, code ts < 2^ts.length
  | [] => by simp [code]
  | t::ts => by
    have := code_lt ts
    rw [code,length_cons,pow_succ]; split_ifs <;> omega

lemma code_onto : ∀ (n s : ℕ), s < 2^n → ∃ ts : List Bool, ts.length = n ∧ code ts = s
  | 0, s, h => ⟨[],rfl,by simp at h; simp [code,h]⟩
  | n+1, s, h => by
    obtain ⟨ts,h1,h2⟩ := code_onto n (s/2) (by rw [pow_succ] at h; omega)
    refine ⟨(s%2 == 1)::ts,by simp [h1],?_⟩
    rw [code,h2]
    rcases Nat.mod_two_eq_zero_or_one s with e | e <;> simp [e] <;> omega

/-- The right entry for the word x at the state ts. -/
def ent (kind : Bool) (ts x : List Bool) : Ent := ⟨code (Bf x ts),(Wf x ts).length,S kind ts x,odd (Wf x ts)⟩

lemma ent_append (kind : Bool) (ts x y : List Bool) :
    ent kind ts (x++y) = join (ent kind ts x) (ent kind (Bf x ts) y) := by
  simp only [ent,join,Bf_append,Wf_append,length_append,S_append,odd_append]

lemma ent_cons (kind t u : Bool) (ts x : List Bool) (hx : x.length = 1) :
    ent kind (t::u::ts) x = (ent kind (u::ts) (E t x)).up t := by
  simp only [ent,Ent.up,Bf_cons (t := t),Wf_cons (t := t),S,hx,code]
  cases t <;> rfl

def TabOk (kind : Bool) (h : ℕ) (t : Tab) : Prop :=
  t.size = 2^(h+1) ∧ ∀ (ts : List Bool) (a : Bool), ts.length = h+1 → get t (code ts) a = ent kind ts [a]

theorem tab_ok (kind : Bool) : ∀ h, TabOk kind h (tab kind h)
  | 0 => by
    refine ⟨rfl,fun ts a h => ?_⟩
    obtain ⟨t,rfl⟩ := length_eq_one_iff.1 h
    cases kind <;> cases t <;> cases a <;> rfl
  | h+1 => by
    obtain ⟨hs,ht⟩ := tab_ok kind h
    refine ⟨by simp [tab],fun ts a hl => ?_⟩
    obtain ⟨c,ts,rfl⟩ := exists_cons_of_length_eq_add_one hl
    have hl : ts.length = h+1 := by simpa using hl
    obtain ⟨u,us,rfl⟩ := exists_cons_of_length_eq_add_one hl
    have hc : code (c::u::us) < 2^(h+2) := by have := code_lt (c::u::us); simpa [hl] using this
    have e : (tab kind (h+1))[code (c::u::us)]! = row (tab kind h) (code (c::u::us)) := by
      rw [tab]; simp [hc]
    have e1 : code (c::u::us)/2 = code (u::us) := by rw [code]; split_ifs <;> omega
    have e2 : (code (c::u::us)%2 == 1) = c := by
      rw [code]; cases c <;> simp [Nat.add_mod]
    have f1 := ht (u::us) c hl
    have f2 := ht (Bf [c] (u::us)) c (by rw [Bf_length,hl])
    rw [ent_cons _ _ _ _ _ rfl]
    unfold get
    rw [e,row]
    simp only [e1,e2,f1]
    rw [show (ent kind (u::us) [c]).nx = code (Bf [c] (u::us)) from rfl,f2]
    cases a
    · rfl
    · simp only [ite_true]
      rw [show E c [true] = [c]++[c] from rfl,ent_append]

/-! ### Smoothness -/

lemma rls_eq : ∀ (w : List Bool) (c : Bool) (n : ℕ), 1 ≤ n → rls c n w = DB.rl (replicate n c++w)
  | [], c, n, h => by
    have := DB.rl_rep_append c [] (by simp) n h
    simpa [rls,DB.rl] using this.symm
  | a::w, c, n, h => by
    rw [rls]
    by_cases e : a = c
    · subst e
      rw [rls_eq w a (n+1) (by omega),replicate_succ']
      simp
    · rw [DB.rl_rep_append c (a::w) (by simp [e]) n h,rls_eq w a 1 le_rfl]
      simp [e]

lemma dropL_eq : ∀ l : List ℕ, dropL l = DB.dl l
  | [] => rfl
  | [n] => by by_cases h : n = 1 <;> simp [dropL,DB.dl,h]
  | n::m::l => by
    rw [dropL,dropL_eq (m::l),← singleton_append (l := m::l),DB.dl_append (by simp)]; rfl

lemma dropF_eq : ∀ l : List ℕ, dropF l = DB.d1 l
  | [] => rfl
  | n::l => by by_cases h : n = 1 <;> simp [dropF,DB.d1,h]

lemma sm_of : ∀ (f : ℕ) (w : List Bool), DB.Smooth w → sm f w = true
  | 0, _, _ => rfl
  | _+1, [], _ => rfl
  | f+1, a::w, h => by
    have e : rls a 1 w = DB.rl (a::w) := rls_eq w a 1 le_rfl
    rw [sm]
    simp only [e,dropL_eq,dropF_eq]
    rw [ite_eq_left (by simpa using h 0)]
    exact sm_of f _ fun k => h (k+1)

/-! ### The search -/

/-- The excess of the word x from the state ts, the starting sign n. -/
def cost (kind : Bool) (p : ℕ) (z : List Bool × Bool) (x : List Bool) : ℤ :=
  sg z.2 (1000*S kind z.1 x)-p*(Wf x z.1).length

def next (z : List Bool × Bool) (x : List Bool) : List Bool × Bool := (Bf x z.1,z.2 ^^ odd (Wf x z.1))

lemma sg_mul (a : Bool) (c z : ℤ) : sg a (c*z) = c*sg a z := by cases a <;> simp [sg]

lemma cost_append (kind : Bool) (p : ℕ) (z : List Bool × Bool) (x y : List Bool) :
    cost kind p z (x++y) = cost kind p z x+cost kind p (next z x) y := by
  simp only [cost,next,S_append,Wf_append,length_append,mul_add,sg_add,sg_mul,sg_sg]
  push_cast; ring

theorem go_ok {kind : Bool} {h p : ℕ} {t : Tab} (ht : TabOk kind h t) :
    ∀ (f : ℕ) (ts : List Bool) (n : Bool) (y : ℤ) (w : List Bool), ts.length = h+1 →
      go p t f (code ts) n y w = true → ∀ x, DB.Smooth (x.reverse++w) →
      (∀ u v, x = u++v → u ≠ [] → 0 < y+cost kind p (ts,n) u) → x.length < f
  | 0, _, _, _, _, _, h, _, _, _ => by simp [go] at h
  | _+1, _, _, _, _, _, _, [], _, _ => by simp
  | f+1, ts, n, y, w, hl, hg, a::x, hs, hp => by
    have key : ∀ e : Ent, e = ent kind ts [a] →
        (if y+sg n (1000*e.sc)-(p*e.ln : ℕ) ≤ 0 then true else
          if sm 8 (a::w) then go p t f e.nx (n ^^ e.od) (y+sg n (1000*e.sc)-(p*e.ln : ℕ)) (a::w)
          else true) = true → x.length < f := by
      rintro _ rfl hh
      have e0 : y+sg n (1000*(ent kind ts [a]).sc)-(p*(ent kind ts [a]).ln : ℕ) =
          y+cost kind p (ts,n) [a] := by simp only [ent,cost]; push_cast; ring
      rw [e0] at hh
      have h1 := hp [a] x rfl (by simp)
      have h2 : DB.Smooth (a::w) := DB.smooth_suffix ⟨x.reverse,by simp⟩ hs
      rw [ite_eq_right (by omega),ite_eq_left (sm_of _ _ h2)] at hh
      refine go_ok ht f (Bf [a] ts) _ _ (a::w) (by rw [Bf_length,hl]) hh x (by simpa using hs) ?_
      intro u v hu hu'
      have := hp (a::u) v (by rw [hu]; rfl) (by simp)
      rw [← singleton_append,cost_append] at this
      simpa [next,ent,add_assoc] using this
    have hg' := hg
    rw [go] at hg'
    simp only [Bool.and_eq_true] at hg'
    have := ht.2 ts a hl
    have r : x.length < f := by
      cases a
      · exact key _ (by simpa [get] using this) hg'.1
      · exact key _ (by simpa [get] using this) hg'.2
    simpa using r

lemma all_ok {p : ℕ} {t : Tab} : ∀ m, all p t m = true → ∀ s < m, ∀ n, go p t 64 s n 0 [] = true
  | 0, _, _, h, _ => by omega
  | m+1, h, s, hs, n => by
    rw [all] at h
    simp only [Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hs with h' | rfl
    · exact all_ok m h.2 s h' n
    · cases n
      · exact h.1.1
      · exact h.1.2

lemma abs_sg (a : Bool) (z : ℤ) : |sg a z| = |z| := by cases a <;> simp [sg]

lemma abs_scr (kind : Bool) : ∀ (w : List Bool) (t : Bool), |scr kind t w| ≤ 2*w.length
  | [], _ => by simp [scr]
  | a::w, t => by
    have h1 := abs_scr kind w (!t)
    have h2 := abs_add_le (val kind t a) (sg (t && !a) (scr kind (!t) w))
    have h3 : |val kind t a| ≤ 2 := by cases kind <;> cases t <;> cases a <;> decide
    rw [abs_sg] at h2
    rw [scr,length_cons]; push_cast; linarith

lemma len_E (t : Bool) (w : List Bool) : (E t w).length ≤ 2*w.length := by
  rw [length_E]; exact valsum_le w

lemma abs_S (kind : Bool) : ∀ (ts x : List Bool), |S kind ts x| ≤ 2^ts.length*x.length
  | [], x => by simp [S]
  | [t], x => by simpa [S] using abs_scr kind x t
  | t::u::ts, x => by
    refine (abs_S kind (u::ts) (E t x)).trans ?_
    have : ((E t x).length:ℤ) ≤ 2*x.length := by exact_mod_cast len_E t x
    rw [length_cons (a := t),pow_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left this (by positivity)

/-- **What a run means.** The signed count over the image of a smooth word is at most p/1000 of its
length, up to a constant. -/
theorem bound_of_test {kind : Bool} {h p : ℕ} (hr : test kind h p = true) {ts x : List Bool}
    (hl : ts.length = h+1) (hx : DB.Smooth x) :
    1000*|S kind ts x| ≤ p*(Wf x ts).length+64000*2^(h+1) := by
  have key : ∀ n, cost kind p (ts,n) x ≤ 64000*2^(h+1) := by
    intro n
    refine DB.passage (cost kind p) next (fun z => z.1.length = h+1)
      (fun z u hz => by rw [next]; exact (Bf_length _ _).trans hz) (cost_append kind p) DB.Smooth
      (fun u v h => DB.smooth_suffix (suffix_append u v) h) _ ?_ (ts,n) hl x hx
    rintro ⟨us,m⟩ hu y hy hpos
    have hc : code us < 2^(h+1) := by have := code_lt us; rwa [show us.length = h+1 from hu] at this
    have hf := go_ok (tab_ok kind h) 64 us m 0 [] hu (all_ok _ hr _ hc m) y
      (by simpa using DB.smooth_reverse hy) (by simpa using hpos)
    have h1 := abs_S kind us y
    rw [show us.length = h+1 from hu] at h1
    have h2 := le_abs_self (sg m (1000*S kind us y))
    rw [abs_sg,abs_mul] at h2
    have h3 : (2:ℤ)^(h+1)*y.length ≤ 2^(h+1)*64 :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hf.le) (by positivity)
    have h4 : (0:ℤ) ≤ p*(Wf y us).length := by positivity
    simp only [cost]
    norm_num at h2
    linarith
  have h0 := key false
  have h1 := key true
  simp only [cost,sg,ite_true] at h0 h1
  norm_num at h0
  rw [show (1000:ℤ)*|S kind ts x| = |1000*S kind ts x| by rw [abs_mul]; norm_num]
  exact abs_le.2 ⟨by linarith,by linarith⟩

end Kol.Hf
