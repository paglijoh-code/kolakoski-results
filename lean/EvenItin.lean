import EvenSign
import EvenDouble
import NearRoute

/-! even-double, "When equal parity pairs force exact returns": the two actual occurrences, and the
removal of the gaps. -/
namespace Kol.Pairs
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.EndsTest Kol.RO Kol.FC Kol.MR Kol.FS
open List Set Function Filter
open OM (Lg cpl Yh_sub_Xs)
open DZ (BY cw)
open Near (EqCol)
variable {a b c d x y z r q n m N M B i j u v a' b' m' e e' x' t s L : ℕ} {S : ℕ → ℕ → Prop}

/-- Two equal words that end at the cuts x and x', with the marker [m,e] at the same offset. -/
structure Tw (m e x m' e' x' : ℕ) : Prop where
  me : m ≤ e
  ex : e ≤ x
  word : seg m x = seg m' x'
  dx : x+m' = x'+m
  de : e+m' = e'+m

lemma Tw.mark (h : Tw m e x m' e' x') : seg m e = seg m' e' := by
  have := h.me; have := h.ex; have := h.dx; have := h.de
  have a := congrArg (List.take (e-m)) h.word
  rwa [PL.seg_take (by omega),show e-m = e'-m' by omega,PL.seg_take (by omega),
    show m+(e'-m') = e by omega,show m'+(e'-m') = e' by omega] at a

lemma sum_seg (h : a ≤ b) : P b = P a+valsum (seg a b) := P_eq_add h

lemma Tw.sums (h : Tw m e x m' e' x') : P e+P m' = P e'+P m ∧ P x+P m' = P x'+P m := by
  have := h.me; have := h.ex; have := h.dx; have := h.de
  have a := sum_seg h.me
  have b := sum_seg (show m' ≤ e' by omega)
  have c := sum_seg (show m ≤ x by omega)
  have d := sum_seg (show m' ≤ x' by omega)
  rw [← h.mark] at b
  rw [← h.word] at d
  omega

lemma image (h : m ≤ x) : seg (P m) (right x) = Kol.E m.bodd (seg m x) ++ [x.bodd] := by
  have := P_mono h
  rw [show right x = P x+1 from rfl,seg_snoc (by omega),k_P,E_seg h]

lemma bodd_iff : a.bodd = b.bodd ↔ a%2 = b%2 := by
  rw [Nat.mod_two_of_bodd,Nat.mod_two_of_bodd]
  cases a.bodd <;> cases b.bodd <;> simp

lemma Tw.parity (h : Tw m e x m' e' x') : m.bodd = m'.bodd ↔ x.bodd = x'.bodd := by
  have := h.dx
  rw [bodd_iff,bodd_iff]; omega

/-- Equal parities at the end: the images with the first site of the next run agree again. -/
lemma Tw.same (h : Tw m e x m' e' x') (q : x.bodd = x'.bodd) :
    Tw (P m) (P e) (right x) (P m') (P e') (right x') := by
  have := h.me; have := h.ex; have := h.dx; have := h.de
  obtain ⟨s1,s2⟩ := h.sums
  refine ⟨P_mono h.me,(P_mono h.ex).trans (Nat.le_succ _),?_,?_,s1⟩
  · rw [image (by omega),image (by omega),h.word,h.parity.2 q,q]
  · unfold right; omega

/-- Different parities at the end: the images have equal lengths and offsets. -/
lemma Tw.other (h : Tw m e x m' e' x') : right x+P m' = right x'+P m := by
  have := h.sums.2; unfold right; omega

section
variable (fin : Finite (Ms FC.Yh)) (o : FC.Yh ≠ TT.Xs)
include o

/-- The marker argument. If the parities at the right ends differ now and at the next time, the
marker is in the phase before a free step with s = 1. -/
theorem no_split (hL : ∀ Y : Ms FC.Yh, flip Y.1 ≠ Y.1 → ∀ v ∈ Lg Y.1, L ≤ v.length →
      ¬ Tgt.IsFactor (cw v)) (hs : ∀ Y, flip (plus fin Y).1 = (plus fin Y).1 → Even fin Y)
    (Y : Ms FC.Yh) (h : Tw m e x m' e' x') (l : m+L ≤ e) (w : seg m e ∈ Lg Y.1)
    (n0 : x.bodd ≠ x'.bodd) : (right x).bodd = (right x').bodd := by
  have me := h.me; have ex := h.ex; have dx := h.dx; have de := h.de
  have par : m.bodd ≠ m'.bodd := fun q => n0 (h.parity.1 q)
  have mk := h.mark
  have w' : seg m' e' ∈ Lg Y.1 := mk ▸ w
  have st := stay_step fin hL Y l w
  have st' := stay_step fin hL Y (show m'+L ≤ e' by omega) w'
  have f : flip (plus fin Y).1 = (plus fin Y).1 := by
    by_contra g
    refine par (st'.2 g _ ?_)
    rw [← mk,E_seg h.me]; exact st.1
  have k := plus_locked fin o _ f
  have grow := P_step_ge h.me
  have grow' := P_step_ge (show m' ≤ e' by omega)
  obtain ⟨z,hz,wz⟩ := (DZ.Lg_iff_zero (plus fin Y).2.2.inv).1 st.1
  have c1 := col_cut fin hL _ k (show P m+L ≤ P e by omega) hz wz
  have hz' : cpl z ∈ (plus fin Y).1 := by rw [← f] at hz; exact hz
  have flipped : (seg (P m) (P e)).map (!·) = seg (P m') (P e') := by
    rw [← E_seg h.me,← E_seg (show m' ≤ e' by omega),← mk,← E_not_map]
    congr 1; revert par; cases m.bodd <;> cases m'.bodd <;> simp
  have c2 := col_cut fin hL _ k (show P m'+L ≤ P e' by omega) hz' (by
    rw [← flipped,length_map,OM.wd_cpl,wz])
  have q : (P m).bodd = (P m').bodd := by rw [← c1,← c2,hs Y f z hz]
  have := h.other
  rw [bodd_iff] at q ⊢; omega

/-- Two late even times with the same letters before the two cuts have the same later parities. -/
theorem tails (hL : ∀ Y : Ms FC.Yh, flip Y.1 ≠ Y.1 → ∀ v ∈ Lg Y.1, L ≤ v.length →
      ¬ Tgt.IsFactor (cw v)) (hs : ∀ Y, flip (plus fin Y).1 = (plus fin Y).1 → Even fin Y)
    (Y : Ms FC.Yh) (h : Tw m e x m' e' x') (l : m+L ≤ e) (w : seg m e ∈ Lg Y.1)
    (p : ∀ j, (right^[2*j] x).bodd = (right^[2*j+1] x).bodd)
    (p' : ∀ j, (right^[2*j] x').bodd = (right^[2*j+1] x').bodd) :
    ∀ t, (right^[t] x).bodd = (right^[t] x').bodd := by
  -- the state after t equal parities
  have run (t : ℕ) (eq : ∀ s < t, (right^[s] x).bodd = (right^[s] x').bodd) :
      Tw (P^[t] m) (P^[t] e) (right^[t] x) (P^[t] m') (P^[t] e') (right^[t] x') ∧
      P^[t] m+L ≤ P^[t] e ∧ seg (P^[t] m) (P^[t] e) ∈ Lg ((plus fin)^[t] Y).1 := by
    induction t with
    | zero => exact ⟨h,l,w⟩
    | succ t ih =>
      obtain ⟨a,b,c⟩ := ih fun s hs => eq s (by omega)
      simp only [iterate_succ_apply']
      have := P_step_ge a.me
      exact ⟨a.same (eq t (by omega)),by omega,(stay_step fin hL _ b c).1⟩
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_contra n0
    obtain ⟨a,b,c⟩ := run t ih
    rcases Nat.even_or_odd' t with ⟨j,hj | hj⟩
    · have := no_split fin o hL hs _ a b c n0
      rw [← iterate_succ_apply' right,← iterate_succ_apply' right] at this
      subst hj
      exact n0 ((p j).trans (this.trans (p' j).symm))
    · subst hj
      exact n0 ((p j).symm.trans ((ih (2*j) (by omega)).trans (p' j)))

/-- The claim: an actual ρ orbit whose parities eventually come in equal consecutive pairs has an
eventually periodic parity itinerary. -/
theorem pairs_periodic (hs : ∀ Y, flip (plus fin Y).1 = (plus fin Y).1 → Even fin Y)
    (p : ∃ N, ∀ j, (right^[N+2*j] u).bodd = (right^[N+2*j+1] u).bodd) :
    ∃ q ≥ 1, ∃ T, ∀ t ≥ T, (right^[t+q] u).bodd = (right^[t] u).bodd := by
  obtain ⟨N,p⟩ := p
  obtain ⟨L,hL⟩ := apart_all fin
  obtain ⟨G,hG⟩ := visits L
  let g (i : ℕ) := N+2*(G+i)
  have gG (i : ℕ) : G ≤ right^[g i] u := by have := right_far' u (g i); simp only [g] at *; omega
  let f (i : ℕ) : {w : List Bool | w.length = G} :=
    ⟨seg (right^[g i] u-G) (right^[g i] u),by have := gG i; change _ = _; rw [length_seg]; omega⟩
  have := (finite_words G).to_subtype
  obtain ⟨i,j,ij,e⟩ := Finite.exists_ne_map_eq_of_infinite f
  have e : seg (right^[g i] u-G) (right^[g i] u) = seg (right^[g j] u-G) (right^[g j] u) :=
    congrArg Subtype.val e
  -- the marker
  obtain ⟨m,m1,m2,Y,hY⟩ := hG (right^[g i] u-G)
  have a1 := gG i
  have a2 := gG j
  have H : Tw m (m+L) (right^[g i] u) (right^[g j] u-(right^[g i] u-m))
      (right^[g j] u-(right^[g i] u-m)+L) (right^[g j] u) := by
    refine ⟨Nat.le_add_right _ _,by omega,?_,by omega,by omega⟩
    have := congrArg (List.drop (m-(right^[g i] u-G))) e
    rw [PL.seg_drop,PL.seg_drop] at this
    convert this using 2 <;> omega
  have pp (i j : ℕ) : (right^[2*j] (right^[g i] u)).bodd = (right^[2*j+1] (right^[g i] u)).bodd := by
    rw [← iterate_add_apply,← iterate_add_apply]
    have := p (G+i+j)
    simp only [g]
    rwa [show 2*j+(N+2*(G+i)) = N+2*(G+i+j) by ring,
      show 2*j+1+(N+2*(G+i)) = N+2*(G+i+j)+1 by ring]
  have T := tails fin o hL hs Y H le_rfl hY (pp i) (pp j)
  have key (a b : ℕ) (ab : a < b)
      (T : ∀ t, (right^[t] (right^[g a] u)).bodd = (right^[t] (right^[g b] u)).bodd) :
      ∃ q ≥ 1, ∃ T, ∀ t ≥ T, (right^[t+q] u).bodd = (right^[t] u).bodd := by
    refine ⟨2*(b-a),by omega,g a,fun t ht => ?_⟩
    have := T (t-g a)
    rw [← iterate_add_apply,← iterate_add_apply,Nat.sub_add_cancel ht] at this
    rw [this]; congr 2; simp only [g] at *; omega
  rcases Nat.lt_or_gt_of_ne ij with l | l
  · exact key i j l T
  · exact key j i l fun t => (T t).symm

omit o in
/-- A periodic itinerary gives exact matches arbitrarily late. -/
theorem exact_late (h1 : 1 ≤ q) (h : ∀ t ≥ N, (right^[t+q] u).bodd = (right^[t] u).bodd) :
    ∀ t ≥ N, ∀ K, ∃ y ≥ K, EqCol y (right^[t] u) := by
  intro t ht K
  have mult (n s : ℕ) (hs : N ≤ s) : (right^[s+n*q] u).bodd = (right^[s] u).bodd := by
    induction n with
    | zero => simp
    | succ n ih => rw [show s+(n+1)*q = s+n*q+q by ring,h _ (by omega),ih]
  refine ⟨right^[t+K*q] u,?_,fun r => itinerary r _ _ fun s => ?_⟩
  · have a := right_far' u (t+K*q)
    have := Nat.le_mul_of_pos_right K h1
    omega
  · rw [← iterate_add_apply,← iterate_add_apply,show s+(t+K*q) = s+t+K*q by ring,
      mult _ _ (by omega)]

/-- Both statements of the first claim. -/
theorem paired_orbit (hs : ∀ Y, flip (plus fin Y).1 = (plus fin Y).1 → Even fin Y)
    (p : ∃ N, ∀ j, (right^[N+2*j] u).bodd = (right^[N+2*j+1] u).bodd) :
    ∃ q ≥ 1, ∃ T, (∀ t ≥ T, (right^[t+q] u).bodd = (right^[t] u).bodd) ∧
      ∀ t ≥ T, ∀ K, ∃ y ≥ K, EqCol y (right^[t] u) := by
  obtain ⟨q,q1,T,h⟩ := pairs_periodic fin o hs p
  exact ⟨q,q1,T,h,exact_late q1 h⟩

omit o in
/-- Along a persistent gap the parities of the left cut come in equal pairs. -/
lemma gap_pairs (s0 : ∀ i, Shape (right^[i] b) (left^[i] a')) (d : IsD b) (j : ℕ) :
    IsD (right^[2*j] b) ∧ (right^[2*j] b).bodd = (right^[2*j+1] b).bodd := by
  have two (c n r : ℕ) (d : IsD c) (h : Shape c n) (h' : Shape (right c) r) :
      c.bodd = (right c).bodd ∧ IsD (right (right c)) := by
    rw [bodd_iff]
    obtain ⟨-,-,g⟩ := kinds h
    obtain ⟨-,-,g'⟩ := kinds h'
    rcases g with ⟨_,e,g⟩ | ⟨_,e,g⟩ | ⟨g,_⟩ | ⟨g,_⟩
    · rcases g' with ⟨q,_⟩ | ⟨q,_⟩ | ⟨_,e',q⟩ | ⟨q,_⟩
      · exact (not_DX q g).elim
      · exact (not_DX q g).elim
      · exact ⟨by omega,q⟩
      · exact (not_XY g q).elim
    · rcases g' with ⟨q,_⟩ | ⟨q,_⟩ | ⟨q,_⟩ | ⟨_,e',q⟩
      · exact (not_DY q g).elim
      · exact (not_DY q g).elim
      · exact (not_XY q g).elim
      · exact ⟨by omega,q⟩
    · exact (not_DX d g).elim
    · exact (not_DY d g).elim
  have st (j : ℕ) (d : IsD (right^[2*j] b)) := two _ _ _ d (s0 (2*j)) (by
    have := s0 (2*j+1)
    rwa [iterate_succ_apply' right] at this)
  have all : IsD (right^[2*j] b) := by
    induction j with
    | zero => exact d
    | succ j ih =>
      have := (st j ih).2
      rwa [← iterate_succ_apply' right,← iterate_succ_apply' right] at this
  exact ⟨all,by rw [iterate_succ_apply']; exact (st j all).1⟩

/-- Under the row bound, if s = 0 at every free step, every late cut has strong supply. -/
theorem all_strong (hs : ∀ Y, flip (plus fin Y).1 = (plus fin Y).1 → Even fin Y)
    (R : Rows Strong B) : ∃ N, ∀ x ≥ N, Strong x x := by
  by_cases A : Supply 3 3
  · obtain ⟨Z,h⟩ := all_late A 0
    exact ⟨Z,fun x hx => h _ _ hx le_rfl le_rfl⟩
  obtain ⟨M,G⟩ := good A sup_strong R
  have key {a b a' b' : ℕ} (n : Nx Strong a b a' b') (l : M ≤ a) (pos : b < a') (d : IsD b) :
      False := by
    have C := run_on G n l pos
    obtain ⟨q,q1,T,h⟩ := pairs_periodic (u := b) fin o hs ⟨0,fun j => by
      rw [zero_add]; exact (gap_pairs (fun i => (C i).2.2) d j).2⟩
    refine nonperiodic (fun s t => ?_) q1 T h
    have g := (kinds (C s).2.2).1
    have := G.four
    have a4 := (C s).1.1.2.1
    have := (C s).2.1
    exact (C s).1.cut sup_strong A (Nat.le_succ _) (Nat.lt_succ_self _) (by omega) (by omega) t
  have none {a b a' b' : ℕ} (n : Nx Strong a b a' b') (l : M ≤ a) : a' ≤ b := by
    by_contra! pos
    have C := run_on G n l pos 1
    obtain ⟨g,-,k⟩ := kinds (run_on G n l pos 0).2.2
    have g' := (kinds C.2.2).1
    rcases k with ⟨d,_⟩ | ⟨d,_⟩ | ⟨_,_,d⟩ | ⟨_,_,d⟩
    · exact key n l pos d
    · exact key n l pos d
    · exact key C.1 C.2.1 (by omega) d
    · exact key C.1 C.2.1 (by omega) d
  obtain ⟨N,hN⟩ := G.between
  refine ⟨N,fun x hx => ?_⟩
  obtain ⟨a,b,a',b',n,l,lo,hi⟩ := hN x hx
  have := none n l
  exact n.1.2.2.1.sub lo le_rfl (by omega)

end
#print axioms no_split
#print axioms paired_orbit
#print axioms all_strong
end Kol.Pairs
