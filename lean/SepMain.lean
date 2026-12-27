import SepCount

/-! separating-copies: a failure of deep copying makes the number of such words grow faster than
linearly. -/
namespace Kol.Pairs
open List Function Filter Topology
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR
variable {a b c d e x y z r q n N M B i j u v L T K s t R C : ℕ} {W w m : List Bool}

lemma seg_D (h : IsD b) : seg b (b+4) = [false,true,true,false] := by
  obtain ⟨p,q,r,s⟩ := letters_D h
  show seg b (b+1+1+1+1) = _
  rw [seg_cons (by omega),seg_cons (by omega),seg_cons (by omega),seg_cons (by omega),seg_self]
  exact congrArg₂ _ p (congrArg₂ _ q (congrArg₂ _ r (congrArg₂ _ s rfl)))

lemma right_inj (h : right x = right y) : x = y := by
  rcases Nat.lt_trichotomy x y with g | g | g
  · have := P_strictMono g; unfold right at h; omega
  · exact g
  · have := P_strictMono g; unfold right at h; omega

section
variable (G : Good Strong M) (A : ¬ Supply 3 3)
include G

/-- The labels move by a permutation, with a parity fixed by the label. -/
theorem labels (hC : ∀ R, {W | Mark M R W}.ncard ≤ C) (hne : Mark M s W) :
    ∃ R, ∃ S : Finset (List Bool), S.Nonempty ∧ (∀ U ∈ S, Mark M R U) ∧
    ∃ f : List Bool → List Bool, Set.InjOn f S ∧ (∀ U ∈ S, f U ∈ S) ∧ ∃ Y, ∀ U ∈ S,
      (∀ x ≥ Y, win R x = U → win R (Paired.nx x) = f U) ∧
      ∀ x y, Y ≤ x → Y ≤ y → win R x = U → win R y = U → phs 2 x = phs 2 y := by
  classical
  obtain ⟨R,sR,st⟩ := stable hC s
  let S := (marks_finite M R).toFinset
  have memS : ∀ U, U ∈ S ↔ Mark M R U := fun U => (marks_finite M R).mem_toFinset
  obtain ⟨uniq,rest⟩ := st (4*R+4) (by omega)
  have one : ∀ {Φ : ℕ → Prop}, (∀ U ∈ S, ∃ Y, ∀ x ≥ Y, win R x = U → Φ x) →
      ∃ Y, ∀ U ∈ S, ∀ x ≥ Y, win R x = U → Φ x := by
    intro Φ h
    have : ∀ᶠ Y in atTop, ∀ U ∈ S, ∀ x ≥ Y, win R x = U → Φ x := by
      refine (Finset.eventually_all S).2 fun U hU => ?_
      obtain ⟨Y,hY⟩ := h U hU
      exact eventually_atTop.2 ⟨Y,fun Z l x lx => hY x (by omega)⟩
    exact this.exists
  -- late marks are centres
  obtain ⟨Y1,h1⟩ := one (Φ := fun x => ∃ e, V M e ∧ IsD e ∧ x = e+2) fun U hU =>
    ((memS U).1 hU).2
  -- the next centre carries a label too
  obtain ⟨Y2,h2⟩ := one (Φ := fun x => win R (Paired.nx x) ∈ S) fun U hU => by
    by_contra! no
    obtain ⟨W',hW'⟩ := pigeon (Φ := fun x => win R x = U ∧ win R (Paired.nx x) ∉ S)
      (fun x => win (4*R+4) (Paired.nx x))
      ((win_fin (4*R+4)).subset (by rintro _ ⟨x,rfl⟩; exact ⟨_,rfl⟩))
      fun Z => by obtain ⟨x,l,a,b⟩ := no Z; exact ⟨x,l,a,b⟩
    obtain ⟨x0,l0,⟨a0,_⟩,e0⟩ := hW' (R+3)
    have mk : Mark M (4*R+4) W' := by
      refine ⟨fun N => ?_,4*R+7+Paired.nx (Y1+2)+Paired.nx (Y1+2),fun z l w => ?_⟩
      · obtain ⟨x,l,_,e⟩ := hW' (N+2)
        exact ⟨_,by have := Paired.nx_gt (show 2 ≤ x by omega); omega,e⟩
      · obtain ⟨y,y3,rfl,wy,_⟩ := pull_window (r := 0) l0 (by omega) (w.trans e0.symm) rfl
        have ly : Y1 ≤ y := by
          by_contra! q
          have a : P (P y)+1 ≤ P (P (Y1+2)) := by
            have := P_strictMono (P_strictMono (show y < Y1+2 by omega)); omega
          have b : Paired.nx y ≤ P (P y)+1 := by unfold Paired.nx; split_ifs <;> omega
          have c : P (P (Y1+2)) ≤ Paired.nx (Y1+2)+1 := by unfold Paired.nx; split_ifs <;> omega
          have := Paired.nx_gt (show 2 ≤ Y1+2 by omega)
          omega
        obtain ⟨e,v,d,rfl⟩ := h1 U hU y ly (wy.trans a0)
        exact ⟨_,v.iter G 2,(v.steps G d).2.2,(v.nx G d).2⟩
    obtain ⟨U',hU',Y,hY⟩ := rest W' mk
    obtain ⟨x,l,⟨_,nm⟩,e⟩ := hW' (Y+2)
    have := Paired.nx_gt (show 2 ≤ x by omega)
    exact nm ((memS _).2 (by rw [hY _ (by omega) e]; exact hU'))
  -- the target label determines the source label and two bits
  have un : ∃ Y, ∀ U ∈ S, ∀ x y, Y ≤ x → Y ≤ y → win R x = U → win R y = U →
      win (4*R+4) x = win (4*R+4) y := by
    have : ∀ᶠ Y in atTop, ∀ U ∈ S, ∀ x y, Y ≤ x → Y ≤ y → win R x = U → win R y = U →
        win (4*R+4) x = win (4*R+4) y := by
      refine (Finset.eventually_all S).2 fun U hU => ?_
      obtain ⟨Y,hY⟩ := uniq U ((memS U).1 hU)
      exact eventually_atTop.2 ⟨Y,fun Z l x y lx ly => hY x y (by omega) (by omega)⟩
    exact this.exists
  obtain ⟨Y3,h3⟩ := un
  let Y0 := Y1+Y2+Y3+4*R+9
  have src : ∀ U ∈ S, ∀ U' ∈ S, ∀ x y, Y0 ≤ x → Y0 ≤ y → win R x = U → win R y = U' →
      win R (Paired.nx x) = win R (Paired.nx y) → U = U' ∧ phs 2 x = phs 2 y := by
    intro U hU U' hU' x y lx ly wx wy e
    have gx := Paired.nx_gt (show 2 ≤ x by omega)
    have gy := Paired.nx_gt (show 2 ≤ y by omega)
    have e' := h3 _ (h2 U hU x (by omega) wx) _ _ (by omega) (by omega) rfl e.symm
    obtain ⟨z,z3,ez,wz,pz⟩ := pull_window (r := 0) (x := x) (R := R) (by omega) (by omega)
      e'.symm rfl
    -- the pulled cut is y itself, since the motion is injective on centres
    have lz : Y1 ≤ z := by
      by_contra! q
      have a : P (P z) + 1 ≤ P (P y) := by
        have := P_strictMono (P_strictMono (show z < y by omega)); omega
      have a2 : P (P z)+(y-z) ≤ P (P y) :=
        (Nat.add_le_add_left (by have := SQ.P_add_ge (show z ≤ y by omega); omega) _).trans
          (SQ.P_add_ge (P_mono (show z ≤ y by omega)))
      have b : Paired.nx z ≤ P (P z)+1 := by unfold Paired.nx; split_ifs <;> omega
      have c : P (P y) ≤ Paired.nx y+1 := by unfold Paired.nx; split_ifs <;> omega
      omega
    obtain ⟨a,va,da,rfl⟩ := h1 U hU z lz (wz.trans wx)
    obtain ⟨b,vb,db,rfl⟩ := h1 U' hU' y (by omega) wy
    rw [(va.nx G da).2,(vb.nx G db).2] at ez
    have ab : a = b := right_inj (right_inj (Nat.add_right_cancel ez))
    subst ab
    exact ⟨wx.symm.trans (wz.symm.trans wy),pz.symm⟩
  -- one recurrent target for each label
  have ch : ∀ U, ∃ U', U ∈ S → ∀ N, ∃ x ≥ N, win R x = U ∧ win R (Paired.nx x) = U' := by
    intro U
    by_cases h : U ∈ S
    · obtain ⟨U',h'⟩ := pigeon (fun x => win R (Paired.nx x))
        ((win_fin R).subset (by rintro _ ⟨x,rfl⟩; exact ⟨_,rfl⟩)) ((memS U).1 h).1
      exact ⟨U',fun _ => h'⟩
    · exact ⟨[],fun g => absurd g h⟩
  choose f hf using ch
  have maps : ∀ U ∈ S, f U ∈ S := fun U h => by
    obtain ⟨x,l,a,b⟩ := hf U h Y2
    rw [← b]; exact h2 U h x l a
  have inj : Set.InjOn f S := fun U h U' h' e => by
    obtain ⟨x,l,a,b⟩ := hf U h Y0
    obtain ⟨y,l',a',b'⟩ := hf U' h' Y0
    exact (src U h U' h' x y l l' a a' (b.trans (e.trans b'.symm))).1
  have surj : S.image f = S := Finset.eq_of_subset_of_card_le
    (fun U h => by obtain ⟨U',h',rfl⟩ := Finset.mem_image.1 h; exact maps U' h')
    (by rw [Finset.card_image_of_injOn inj])
  have det : ∀ U ∈ S, ∀ x ≥ Y0, win R x = U → win R (Paired.nx x) = f U := by
    intro U h x l w
    have q := h2 U h x (by omega) w
    rw [← surj] at q
    obtain ⟨U',h',e⟩ := Finset.mem_image.1 q
    obtain ⟨y,l',a',b'⟩ := hf U' h' Y0
    rw [← e,(src U h U' h' x y l l' w a' (e.symm.trans b'.symm)).1]
  refine ⟨R,S,?_,fun U h => (memS U).1 h,f,inj,maps,Y0,fun U h => ⟨det U h,?_⟩⟩
  · obtain ⟨W',h',_⟩ := exists_wide hne sR
    exact ⟨W',(memS _).2 h'⟩
  · intro x y lx ly wx wy
    exact (src U h U h x y lx ly wx wy ((det U h x lx wx).trans (det U h y ly wy).symm)).2

/-- An orbit whose signs repeat with a period makes its first gap strongly supplied. -/
theorem no_cycle (A : ¬ Supply 3 3) (v : V M e) (d : IsD e) (e4 : 4 ≤ e) (p0 : 0 < q)
    (per : ∀ i, phs 2 (Paired.nx^[i+q] (e+2)) = phs 2 (Paired.nx^[i] (e+2))) : False := by
  have sg : ∀ i, (Paired.nx^[i+q] (e+2)).bodd = (Paired.nx^[i] (e+2)).bodd := fun i =>
    (List.cons.inj (per i)).1
  have ok : ∀ i, Paired.Ok (Paired.nx^[i] (e+2)) := fun i => by
    rw [v.nx_iter G d i]; exact ((v.iter G _).nx G (v.even G d i)).1
  have mult : ∀ n i, (Paired.nx^[i+n*q] (e+2)).bodd = (Paired.nx^[i] (e+2)).bodd := by
    intro n
    induction n with
    | zero => intro i; rw [Nat.zero_mul]; rfl
    | succ n ih => intro i; rw [Nat.succ_mul,← Nat.add_assoc,sg,ih]
  refine v.fail G A (y := e+4-1) (z := e) (by omega) (by omega) (by omega) e4 ?_
  have big : Strong e (e+4) := fun r N => by
    let n := N+1
    let g := right^[2*(n*q)] e
    have vg : V M g := v.iter G _
    have dg : IsD g := v.even G d _
    have far : e+2*(n*q) ≤ g := right_far' e _
    have hn : n = N+1 := rfl
    have nq : n ≤ n*q := Nat.le_mul_of_pos_right n p0
    have c0 : Paired.nx^[n*q] (e+2) = g+2 := v.nx_iter G d _
    have bits : phs (2*r) (g+2) = phs (2*r) (e+2) := by
      refine Paired.bits (s := fun i => (Paired.nx^[i] (e+2)).bodd) (by omega) (by omega) ?_ ?_
      · intro i _
        rw [← c0,← iterate_add_apply]
        exact ⟨ok _,mult n i⟩
      · exact fun i _ => ⟨ok i,rfl⟩
    have word : seg g (g+4) = seg e (e+4) := by
      rw [seg_D dg,seg_D d]
    refine ⟨g-e,by omega,(shift_at (by omega) _ (by omega)).2 ?_⟩
    rw [Nat.add_sub_cancel' (show e ≤ g by omega)]
    refine ⟨by rw [Nat.add_sub_cancel_left]; exact word,?_⟩
    refine truncBits (show r ≤ 2*r by omega) (Kol.Place.back (n := 2) ?_ bits)
    have := congrArg (List.take 2) word
    rwa [PL.seg_take (by omega),PL.seg_take (by omega)] at this
  exact big.sub le_rfl (by omega) (by omega)

include A
/-- The claim: a finite lower limit of s(n)/n gives deep copies of every recurrent record. -/
theorem deep_of_rate (Q : Rows Strong B) (hC : ∃ᶠ n in atTop, lone n ≤ C*n) :
    ∀ w m, Recur w m → Deep w m := by
  intro w m hr
  by_contra no
  obtain ⟨m',r',c'⟩ := centred G A Q hr no
  obtain ⟨R0,W,m2,mk⟩ := ordinary G r' c'
  obtain ⟨R,S,⟨U,hU⟩,mS,f,inj,maps,Y,hY⟩ :=
    labels G (marks_le (M := M) A Q hC) (mark_of mk)
  obtain ⟨r1,Y1,h1⟩ := mS U hU
  obtain ⟨x,l,wx⟩ := r1 (Y+Y1+6)
  obtain ⟨e,v,d,rfl⟩ := h1 x (by omega) wx
  have late : ∀ i, Y ≤ Paired.nx^[i] (e+2) := fun i => by
    rw [v.nx_iter G d]; have := right_far' e (2*i); omega
  have mem : ∀ i, f^[i] U ∈ S := fun i => by
    induction i with
    | zero => exact hU
    | succ i ih => rw [iterate_succ_apply']; exact maps _ ih
  have lab : ∀ i, win R (Paired.nx^[i] (e+2)) = f^[i] U := fun i => by
    induction i with
    | zero => exact wx
    | succ i ih =>
      rw [iterate_succ_apply',iterate_succ_apply']
      exact (hY _ (mem i)).1 _ (late i) ih
  obtain ⟨q,p0,per⟩ : ∃ q, 0 < q ∧ f^[q] U = U := by
    obtain ⟨i,hi,j,hj,ij,e'⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.range (S.card+1)) (t := S) (by rw [Finset.card_range]; omega)
      (f := fun i => f^[i] U) fun i _ => mem i
    have can : ∀ i q, f^[i+q] U = f^[i] U → f^[q] U = U := by
      intro i q
      induction i with
      | zero => intro h; rwa [Nat.zero_add] at h
      | succ i ih =>
        intro h
        rw [show i+1+q = i+q+1 by omega,iterate_succ_apply',iterate_succ_apply'] at h
        exact ih (inj (mem _) (mem _) h)
    rcases Nat.lt_or_gt_of_ne ij with g | g
    · exact ⟨j-i,by omega,can i _ (by rw [Nat.add_sub_cancel' g.le]; exact e'.symm)⟩
    · exact ⟨i-j,by omega,can j _ (by rw [Nat.add_sub_cancel' g.le]; exact e')⟩
  refine no_cycle G A v d (by omega) p0 fun i => ?_
  refine (hY (f^[i] U) (mem i)).2 _ _ (late _) (late _) ?_ (lab i)
  rw [lab,iterate_add_apply,per]

/-- If one recurrent record fails the placement test then s(n)/n tends to infinity. -/
theorem rate_infinite (Q : Rows Strong B) (h : ∃ w m, Recur w m ∧ ¬ Deep w m) :
    Tendsto (fun n => (lone n : ℝ)/n) atTop atTop := by
  obtain ⟨w,m,hr,no⟩ := h
  refine tendsto_atTop.2 fun a => ?_
  obtain ⟨C,hC⟩ := exists_nat_ge a
  have ev : ∀ᶠ n in atTop, ¬ lone n ≤ C*n := by
    by_contra g
    exact no (deep_of_rate G A Q (C := C) (by
      simpa only [Filter.Frequently,not_not] using g) w m hr)
  filter_upwards [ev,eventually_gt_atTop 0] with n hn n0
  have n1 : (0 : ℝ) < n := Nat.cast_pos.2 n0
  rw [le_div_iff₀ n1]
  have : ((C*n : ℕ) : ℝ) ≤ lone n := Nat.cast_le.2 (by omega)
  rw [Nat.cast_mul] at this
  exact (mul_le_mul_of_nonneg_right hC n1.le).trans this

/-- An ordinary marker: a recurrent word whose designated 1221 is a gap at every late copy. -/
def Marked (M : ℕ) (w : List Bool) (o : ℕ) : Prop := o+4 ≤ w.length ∧ (∀ N, ∃ x ≥ N, Oc w x) ∧
  ∃ Y, ∀ x ≥ Y, Oc w x → V M (x+o) ∧ IsD (x+o)

omit A in
/-- A marker has no deep copies. -/
theorem marked_shallow (A : ¬ Supply 3 3) (h : Marked M w o) : ¬ Deep w [] := by
  intro dp
  obtain ⟨l,_,Y,hY⟩ := h
  obtain ⟨x,lx,_,⟨w',_⟩,s⟩ := dp 0 (Y+4)
  obtain ⟨v,_⟩ := hY x (by omega) w'
  exact v.fail G A (y := x+o+1) (z := x+o+1) (by omega) le_rfl (by omega) (by omega)
    (s.sub (by omega) le_rfl (by omega))

/-- The failure of deep copying is the existence of an ordinary marker. -/
theorem marker_iff (Q : Rows Strong B) :
    (∃ w m, Recur w m ∧ ¬ Deep w m) ↔ ∃ w o, Marked M w o := by
  constructor
  · rintro ⟨w,m,hr,no⟩
    obtain ⟨m',r',c'⟩ := centred G A Q hr no
    obtain ⟨R0,W,m2,mk⟩ := ordinary G r' c'
    obtain ⟨W',h',_⟩ := exists_wide (mark_of mk) (Nat.le_add_right R0 2)
    obtain ⟨rc,Y,hY⟩ := h'
    obtain ⟨x0,l0,e0⟩ := rc (R0+2)
    have len : W'.length = 2*(R0+2) := by rw [← e0]; exact length_win l0
    refine ⟨W',R0,by omega,fun N => ?_,Y,fun x l o => ?_⟩
    · obtain ⟨x,l,e⟩ := rc (N+(R0+2))
      refine ⟨x-(R0+2),by omega,?_⟩
      unfold Oc
      rw [len,show x-(R0+2)+2*(R0+2) = x+(R0+2) by omega]; exact e
    · unfold Oc at o
      rw [len] at o
      obtain ⟨e,v,d,q⟩ := hY (x+(R0+2)) (by omega) (by
        unfold win
        rw [show x+(R0+2)-(R0+2) = x by omega,show x+(R0+2)+(R0+2) = x+2*(R0+2) by omega]
        exact o)
      rw [show x+R0 = e by omega]; exact ⟨v,d⟩
  · rintro ⟨w,o,h⟩
    exact ⟨w,[],fun N => by obtain ⟨x,l,e⟩ := h.2.1 N; exact ⟨x,l,e,rfl⟩,marked_shallow G A h⟩

/-- It suffices that every recurrent word with a designated 1221 has arbitrarily late copies with
one of those four sites strongly supplied. -/
theorem enough (Q : Rows Strong B)
    (h : ∀ w o, o+4 ≤ w.length → (∀ N, ∃ x ≥ N, Oc w x ∧ IsD (x+o)) →
      ∀ N, ∃ x ≥ N, Oc w x ∧ ∃ i < 4, Strong (x+o+i) (x+o+i+1)) :
    ∀ w m, Recur w m → Deep w m := by
  by_contra! no
  obtain ⟨w,o,l,r,Y,hY⟩ := (marker_iff G A Q).1 no
  obtain ⟨x,lx,ox,i,hi,s⟩ := h w o l (fun N => by
    obtain ⟨x,lx,ox⟩ := r (N+Y)
    exact ⟨x,by omega,ox,(hY x (by omega) ox).2⟩) (Y+4)
  obtain ⟨v,_⟩ := hY x (by omega) ox
  exact v.fail G A (y := x+o+i+1) (z := x+o+i) (by omega) (by omega) (by omega) (by omega) s
end

/-- The claim as published. -/
theorem separating (A : ¬ Supply 3 3) (Q : Rows Strong B)
    (h : ∃ w m, Recur w m ∧ ¬ Deep w m) : Tendsto (fun n => (lone n : ℝ)/n) atTop atTop := by
  obtain ⟨M,G⟩ := good A sup_strong Q
  exact rate_infinite G A Q h

#print axioms separating
#print axioms deep_of_rate
#print axioms marker_iff
#print axioms enough
end Kol.Pairs
