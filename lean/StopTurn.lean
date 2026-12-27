import StopRuns

/-! # A change of direction and Dekking's conjecture (results/structure/stopped-runs, section 3) -/
namespace Kol.Stop
open List Kol.Seeds Kol.ReturnGaps Kol.ReturnPads Kol.TailTwo

variable {e m n : ℕ}

lemma flip_E (b : Bool) (w : List Bool) : E (!b) w = Seeds.flip (E b w) := E_not_map w b

/-- If H is recurrent and K contains arbitrarily long exchanged prefixes of K after site 3, then K
contains every smooth word. -/
theorem of_exchange (h : TailRec)
    (ex : ∀ N, ∃ n ≥ N, Occurs (Seeds.flip (seg 3 n))) : Universal := by
  have swap {v : List Bool} (hv : Occurs v) : Occurs (Seeds.flip v) := by
    obtain ⟨a,ha,q⟩ := hv
    obtain ⟨x,y,hx,xy,w⟩ := h a _ ha (Nat.le_add_right a v.length) 3
    obtain ⟨n,hn,c,hc,r⟩ := ex y
    have i : v <:+: seg 3 n := by
      rw [← q,← w]
      exact ⟨seg 3 x,seg y n,by rw [seg_append hx xy,seg_append (hx.trans xy) hn]⟩
    obtain ⟨b,hb,t⟩ := Dek.occ_infix r (i.map Bool.not)
    exact ⟨b,hc.trans hb,t⟩
  have expand {v : List Bool} (hv : Occurs v) (c : Bool) : Occurs (E c v) := by
    obtain ⟨a,ha,q⟩ := hv
    have g := E_seg (Nat.le_add_right a v.length)
    rw [q] at g
    have o : Occurs (E a.bodd v) := ⟨P a,ha.trans (le_P a),by
      rw [g,length_seg,Nat.add_sub_of_le (P_mono (by omega))]⟩
    by_cases b : a.bodd = c
    · rwa [b] at o
    · have : c = !a.bodd := by revert b; cases c <;> cases a.bodd <;> decide
      rw [this,flip_E]; exact swap o
  have all (w : List Bool) (hw : DB.Smooth w) : Occurs w := by
    induction n : w.length using Nat.strong_induction_on generalizing w with
    | ind n ih =>
      by_cases e : w = []
      · exact ⟨2,le_rfl,by simp [e,seg_self]⟩
      obtain ⟨lt,c,embed⟩ := Dek.smooth_infix_E hw e
      obtain ⟨a,ha,eq⟩ := ih _ (lt.trans_eq n) (DB.Dw w) (Dek.smooth_Dw hw) rfl
      obtain ⟨s,t,hs,st,copy⟩ := h a _ ha (Nat.le_add_right a (DB.Dw w).length) 3
      rw [eq] at copy
      have len := congrArg List.length copy
      rw [length_seg] at len
      have border : Occurs (k (s-1) :: DB.Dw w ++ [k t]) := by
        refine ⟨s-1,by omega,?_⟩
        rw [show s-1+(k (s-1) :: DB.Dw w ++ [k t]).length = t+1 by simp; omega,
          seg_cons (by omega),Nat.sub_add_cancel (by omega),seg_snoc st,copy]
        rfl
      obtain ⟨b,hb,z⟩ := expand border c
      obtain ⟨u,hu,q⟩ := Dek.occ_infix z (embed _ _)
      exact ⟨u,hb.trans hu,q⟩
  intro w hw
  obtain ⟨a,_,s⟩ := all w hw
  exact ⟨a,s⟩

/-- m equal choices c, then the other one. -/
def Turned (c : Bool) (m : ℕ) : List Bool := replicate m c ++ [!c]

lemma turned_iff (c : Bool) : Follows (Turned c m) e ↔
    (∀ i ≤ m, Elig ((go c)^[i] e)) ∧ Elig (go (!c) ((go c)^[m] e)) := by
  rw [Turned,follows_run,follows_cons]
  constructor
  · rintro ⟨a,b,d⟩
    refine ⟨fun i hi => ?_,d⟩
    rcases hi.lt_or_eq with q|rfl
    · exact a i q
    · exact b
  · exact fun h => ⟨fun i hi => h.1 i hi.le,h.1 m le_rfl,h.2⟩

lemma runs_of_turned {c : Bool} (h : ∀ N, ∃ m ≥ N, ∃ e, Follows (Turned c m) e) : Runs c := by
  intro m
  obtain ⟨n,hn,e,he⟩ := h m
  exact ⟨e,(follows_const c m).2 fun i hi => ((turned_iff c).1 he).1 i (hi.trans hn)⟩

/-- The expansion of H in the exchanged colours. -/
lemma E_true_H {b : ℕ} (h : 2 ≤ b) : E true (seg 2 b) = Seeds.flip (seg 3 (P b)) := by
  have := E_seg h
  rw [P_two] at this
  rw [← this]
  exact flip_E false _

/-- The unchosen neighbour carries 1, is even, and has an even prefix sum. -/
lemma unchosen (h : Elig e) (c : Bool) (t : Elig (go (!c) e)) :
    (go c e).bodd = false ∧ k (go c e-1) = false ∧ (P (go c e)).bodd = false := by
  have e1 : 1 ≤ e := by have := h.two_lt; omega
  have n : ¬ Elig (go c e) := by
    cases c
    · exact fun q => (exactly_one h).1 q t
    · exact fun q => (exactly_one h).1 t q
  have o : (go c e).bodd = false := by
    cases c
    · exact (even_left e1).trans (by rw [h.2.2]; rfl)
    · exact even_right.trans (by rw [h.2.2]; rfl)
  have l : k (go c e-1) = false := by
    cases c
    · exact (letter_left e1 h.1 h.2.1).1
    · exact letter_right h.1
  refine ⟨o,l,?_⟩
  by_contra q
  exact n ⟨o,l,by simpa using q⟩

theorem dekking_of_LR (h : ∀ N, ∃ m ≥ N, ∃ e, Follows (Turned false m) e) : Universal := by
  apply of_exchange (rec_of_runs (runs_of_turned h))
  intro N
  obtain ⟨m,hm,e,he⟩ := h N
  obtain ⟨a,b⟩ := (turned_iff false).1 he
  change ∀ i ≤ m, Elig (left^[i] e) at a
  obtain ⟨u1,-,u3⟩ := unchosen (a m le_rfl) false b
  change (left (left^[m] e)).bodd = false at u1
  change (P (left (left^[m] e))).bodd = false at u3
  rw [← Function.iterate_succ_apply' left] at u1 u3
  have e2 : 2 < e := (a 0 (by omega)).two_lt
  have ev : ∀ i < m+2, (left^[i] e).bodd = false := by
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with q|rfl
    · exact (a i (by omega)).1
    · exact u1
  have f := forward_left e2 ev (m+2) le_rfl
  have od : (left^[m+2] e).bodd = true := by
    rw [Function.iterate_succ_apply',even_left (by have := FirstStart.grows e2 (m+1); omega),u3]
    rfl
  have o := iter_order (le_refl e) (m+2)
  have g := E_seg o
  have lg := long (m+2)
  rw [f,od,E_true_H (by omega)] at g
  refine ⟨P (endCut (m+2)),by have := le_P (endCut (m+2)); omega,P (left^[m+2] e),?_,?_⟩
  · have := FirstStart.grows e2 (m+2)
    have := le_P (left^[m+2] e); omega
  · rw [g,length_seg,Nat.add_sub_of_le (P_mono o)]

theorem dekking_of_RL (h : ∀ N, ∃ m ≥ N, ∃ e, Follows (Turned true m) e) : Universal := by
  have rn := runs_of_turned h
  have rows : Rows := (runs_tfae.out 2 3).1 rn
  have rc := rec_of_runs rn
  have back {v : List Bool} (hv : Occurs v) : Occurs v.reverse := by
    obtain ⟨a,ha,q⟩ := hv
    obtain ⟨x,hx,w⟩ := (rows_late rows ha (Nat.le_add_right a v.length) 2).2
    rw [q,Nat.add_sub_cancel_left] at w
    exact ⟨x,hx,by rwa [length_reverse]⟩
  apply of_exchange rc
  intro N
  obtain ⟨m,hm,e,he⟩ := h N
  obtain ⟨a,b⟩ := (turned_iff true).1 he
  change ∀ i ≤ m, Elig (right^[i] e) at a
  obtain ⟨u1,u2,u3⟩ := unchosen (a m le_rfl) true b
  change (right (right^[m] e)).bodd = false at u1
  change k (right (right^[m] e)-1) = false at u2
  change (P (right (right^[m] e))).bodd = false at u3
  have h0 : Elig e := a 0 (by omega)
  have e4 := four_le h0
  obtain ⟨v,rfl⟩ : ∃ v, e = v+1 := ⟨e-1,by omega⟩
  have ch := right_chain a
  obtain ⟨c1,c2,c3⟩ := ch m le_rfl
  obtain ⟨d1,d2,-⟩ := right_succ c2 c3
  rw [c1,d1] at u1 u3
  rw [← Function.iterate_succ_apply' right] at u1 u3 d2
  have o1 : (right^[m+1] v).bodd = true := by rw [Nat.bodd_succ] at u1; simpa using u1
  have o2 : (right^[m+2] v).bodd = false := by
    rw [Function.iterate_succ_apply',← (right_succ o1 d2).2.2]; exact u3
  have od : ∀ i < m+2, (right^[i] v).bodd = true := by
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with q|rfl
    · exact (ch i (by omega)).2.1
    · exact o1
  have f := before_right (by omega) od (m+2) le_rfl
  have o := iter_order (le_refl v) (m+2)
  have g := E_seg o
  have lg := long (m+2)
  have ub : (left^[m+2] v).bodd = (true ^^ !(seg 2 (endCut (m+2))).length.bodd) := by
    have l := congrArg List.length f
    rw [length_reverse,length_seg] at l
    have := bodd_sub o
    rw [l,o2] at this
    revert this
    cases (left^[m+2] v).bodd <;> cases (seg 2 (endCut (m+2))).length.bodd <;> decide
  rw [f,ub,← E_reverse,E_true_H (by omega)] at g
  refine ⟨P (endCut (m+2)),by have := le_P (endCut (m+2)); omega,?_⟩
  have oc : Occurs (Seeds.flip (seg 3 (P (endCut (m+2))))).reverse := by
    refine ⟨P (left^[m+2] v),?_,?_⟩
    · have := FirstStart.grows (show 3 ≤ v by omega) (m+2)
      have := le_P (left^[m+2] v); omega
    · rw [g,length_seg,Nat.add_sub_of_le (P_mono o)]
  have := back oc
  rwa [reverse_reverse] at this

/-- stopped-runs, section 3: arbitrarily long runs of one choice that are followed by the other
choice are equivalent to Dekking's conjecture. `c = false` is LᵐR and `c = true` is RᵐL. -/
theorem turned_iff_dekking (c : Bool) :
    (∀ N, ∃ m ≥ N, ∃ e, Follows (Turned c m) e) ↔ Universal := by
  constructor
  · cases c
    · exact dekking_of_LR
    · exact dekking_of_RL
  · intro h N
    obtain ⟨e,_,he⟩ := every_string h (Turned c N) 0
    exact ⟨N,le_rfl,e,he⟩

/-- If one smooth word is missing from K, every sufficiently long constant stretch continues
forever. -/
theorem forever (h : ¬ Universal) (c : Bool) : ∃ M, ∀ e, Follows (replicate M c) e →
    ∀ m, Follows (replicate m c) e := by
  rw [← turned_iff_dekking c] at h
  push Not at h
  obtain ⟨M,hM⟩ := h
  refine ⟨M,fun e he m => ?_⟩
  have z := (follows_const c M).1 he
  have all : ∀ m, ∀ i ≤ m, Elig ((go c)^[i] e) := by
    intro m
    induction m with
    | zero => exact fun i hi => z i (by omega)
    | succ m ih =>
      intro i hi
      rcases hi.lt_or_eq with q|rfl
      · exact ih i (by omega)
      by_cases l : m+1 ≤ M
      · exact z _ l
      by_contra q
      refine hM m (by omega) e ((turned_iff c).2 ⟨ih,?_⟩)
      have em := ih m le_rfl
      rw [Function.iterate_succ_apply'] at q
      have x := exactly_one em
      cases c
      · exact not_not.1 fun r => q (x.2 r)
      · exact x.2 q
  exact (follows_const c m).2 (all m)

#print axioms turned_iff_dekking
#print axioms forever
end Kol.Stop
