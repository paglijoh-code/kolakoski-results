import MhObs

/-! `results/measures/matched-share`: the means of the observable at two scales. A matched share `q`
at height `t` makes the mean on very long words smaller by the factor `1-q`, up to an error that is
summable over the heights. -/
namespace Kol.Mh
open Kol.TT Kol.TZ Kol.FG Set Filter Topology
open Kol.Kc (cut cut_flat mem_cut Wty_flip Wty_mi mi)
variable {T : List Bool → ℝ} {m a K A q : ℝ} {p s u v w y : List Bool} {n t : ℕ}

lemma Wty_fz (y : List Bool) : Wty (fz y) = (Wty y).map (!·) := by
  rcases List.eq_nil_or_concat' y with rfl | ⟨u,b,rfl⟩
  · rfl
  · rw [fz_snoc,Wty_flip]

lemma Ob.nil (h : Ob T m) : T [] = 0 := by
  have := h.le []
  rw [List.length_nil,Nat.cast_zero,mul_zero] at this
  exact abs_eq_zero.1 (this.antisymm (abs_nonneg _))

lemma Ob.pos (h : Ob T m) : 0 ≤ m := (abs_nonneg _).trans (h.app [] [])

/-- Sums over a list of words. -/
lemma Ob.flat {α : Type*} (h : Ob T m) (f : α → List Bool) (l : List α) :
    |T (l.flatMap f)-(l.map fun y => T (f y)).sum| ≤ m*l.length := by
  induction l with
  | nil => simp [h.nil]
  | cons y l ih =>
    rw [List.flatMap_cons,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ]
    have := h.app (f y) (l.flatMap f)
    rw [abs_le] at *
    constructor <;> linarith [this.1,this.2,ih.1,ih.2]

lemma length_cut (w s : List Bool) : (cut w s).length = w.length := by
  rw [Kc.cut_ty,List.length_map,List.length_range]

lemma len_flat (w s : List Bool) : ((cut w s).map Lty).sum = (Wf w s).length := by
  rw [← cut_flat,List.length_flatMap]; rfl

lemma len_up (w s : List Bool) : (Wf w s).length ≤ w.length*2^s.length := by
  induction s generalizing w with
  | nil => simp [Wf]
  | cons c s ih =>
    refine (ih (E c w)).trans ?_
    rw [List.length_cons,pow_succ']
    have := TT.length_E_le c w
    nlinarith [Nat.zero_le (2^s.length)]

/-- **A smooth word grows by the factor 4/3 at every height**, up to rounding. -/
lemma len_low (hw : DB.Smooth w) (s : List Bool) :
    2+(4/3:ℝ)^s.length*((w.length:ℝ)-2) ≤ (Wf w s).length := by
  induction s generalizing w with
  | nil => simp [Wf]
  | cons c s ih =>
    have a := ih (DB.smooth_E hw c)
    have b : (4/3:ℝ)*((w.length:ℝ)-2) ≤ ((E c w).length:ℝ)-2 := by
      have := DZ.Ray.count_ge hw
      have e : (E c w).length = w.length+w.count true := by
        rw [OM.length_E_count]; have := count_true_false w; omega
      have : (w.length:ℝ) ≤ 3*w.count true+2 := by exact_mod_cast this
      rw [e]; push_cast; linarith
    have := mul_le_mul_of_nonneg_left b (by positivity : (0:ℝ) ≤ (4/3)^s.length)
    change _ ≤ ((Wf (E c w) s).length:ℝ)
    rw [List.length_cons,pow_succ]
    linarith

/-- The number of ancestor letters is a small part of the bottom length. -/
lemma few (hw : DB.Smooth w) (h : 4 ≤ w.length) (s : List Bool) :
    (w.length:ℝ) ≤ (Wf w s).length*(2*(3/4)^s.length) := by
  have a := len_low hw s
  have b : (4:ℝ) ≤ w.length := by exact_mod_cast h
  have e : (4/3:ℝ)^s.length*(3/4)^s.length = 1 := by rw [← mul_pow]; norm_num
  have p : (0:ℝ) < (4/3)^s.length := by positivity
  have p' : (0:ℝ) < (3/4)^s.length := by positivity
  have : (4/3:ℝ)^s.length*(w.length/2) ≤ (Wf w s).length := by nlinarith
  calc (w.length:ℝ) = ((4/3)^s.length*(w.length/2))*(2*(3/4)^s.length) := by linear_combination -(w.length:ℝ)*e
    _ ≤ _ := mul_le_mul_of_nonneg_right this (by positivity)

/-- The matched tiles cancel. -/
lemma cancel (h : Ob T m) {l : List (List Bool)} {σ : Equiv.Perm (Fin l.length)}
    (o : Mtch fz (rho true) l σ) : ∑ i, (if σ i ≠ i then T (Wty l[i]) else 0) = 0 := by
  have e := Equiv.sum_comp σ fun i => if σ i ≠ i then T (Wty l[i]) else 0
  have f (i : Fin l.length) : (if σ (σ i) ≠ σ i then T (Wty l[σ i]) else 0) =
      -(if σ i ≠ i then T (Wty l[i]) else 0) := by
    rw [o.inv]
    by_cases c : σ i = i
    · rw [ite_eq_right (not_not.2 c.symm),ite_eq_right (not_not.2 c),neg_zero]
    · rw [ite_eq_left (Ne.symm c),ite_eq_left c]
      rcases o.ok i c with r | r
      · rw [r,Wty_fz,h.odd]
      · rw [r,Wty_fz,h.odd]
        change -T (Wty (mi l[i])) = _
        rw [Wty_mi,h.even]
  rw [Finset.sum_congr rfl fun i _ => f i,Finset.sum_neg_distrib] at e
  linarith

/-- **One block**: the unmatched share is all that counts, up to short tiles and tile ends. -/
lemma block (h : Ob T m) (hA : ∀ w, DB.Smooth w → K ≤ w.length → |T w| ≤ A*w.length) (A0 : 0 ≤ A)
    (K0 : 0 ≤ K) (w s : List Bool) : |T (Wf w s)| ≤
      A*((1-share fz (rho true) Lty (cut w s))*(Wf w s).length)+(2*K+m)*w.length := by
  classical
  set l := cut w s with hl
  have f := h.flat Wty l
  rw [hl,cut_flat,← hl,show l.length = w.length from length_cut w s] at f
  obtain ⟨σ,hσ,b⟩ := Finset.exists_mem_eq_sup (Finset.univ.filter fun σ => Mtch fz (rho true) l σ)
    ⟨1,by simp only [Finset.mem_filter,Finset.mem_univ,true_and]
          exact ⟨fun _ => rfl,fun _ c => (c rfl).elim,fun _ c => (c rfl).elim,fun _ c => (c rfl).elim⟩⟩ (mlen Lty l)
  simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hσ
  have b : best fz (rho true) Lty l = mlen Lty l σ := by unfold best; convert b
  have L := len_flat w s
  rw [← hl] at L
  have sh : share fz (rho true) Lty l*(Wf w s).length = mlen Lty l σ := by
    unfold share
    rw [L,b]
    by_cases z : ((Wf w s).length:ℝ) = 0
    · have : mlen Lty l σ ≤ (Wf w s).length := by
        rw [← L]
        refine (Finset.sum_le_sum fun i _ => ?_).trans_eq (Fin.sum_univ_fun_getElem l Lty)
        split_ifs
        · exact le_rfl
        · exact Nat.zero_le _
      have z' : (Wf w s).length = 0 := by exact_mod_cast z
      rw [z,mul_zero,show mlen Lty l σ = 0 by omega,Nat.cast_zero]
    · exact div_mul_cancel₀ _ z
  have t (y) (hy : y ∈ l) : |T (Wty y)| ≤ A*Lty y+2*K := by
    have ne : y ≠ [] := fun e => by have := mem_cut hy; rw [e] at this; simp at this
    by_cases c : K ≤ (Wty y).length
    · have := hA _ (Sr.smooth_Wty ne) c
      change _ ≤ A*(((Wty y).length:ℕ):ℝ)+2*K
      linarith
    · have := h.le (Wty y)
      have : 0 ≤ A*(Lty y:ℝ) := by positivity
      push Not at c
      linarith
  have S : |(l.map fun y => T (Wty y)).sum| ≤ A*(((Wf w s).length:ℝ)-mlen Lty l σ)+2*K*w.length := by
    have e1 : (l.map fun y => T (Wty y)).sum = ∑ i : Fin l.length, (if σ i ≠ i then 0 else T (Wty l[i])) := by
      refine (Fin.sum_univ_fun_getElem l fun y => T (Wty y)).symm.trans ?_
      have := cancel h hσ
      refine (?_ : _ = (∑ i, (if σ i ≠ i then T (Wty l[i]) else 0))+_).trans (by rw [this,zero_add])
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    have e2 : ((Wf w s).length:ℝ)-mlen Lty l σ = ∑ i : Fin l.length, (if σ i ≠ i then 0 else (Lty l[i]:ℝ)) := by
      rw [← L,← Fin.sum_univ_fun_getElem l Lty]
      unfold mlen
      push_cast
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    rw [e1,e2,Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have e3 : 2*K*(w.length:ℝ) = ∑ _i : Fin l.length, 2*K := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,length_cut,nsmul_eq_mul]; ring
    rw [e3,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs
    · rw [abs_zero,mul_zero]; linarith
    · exact t _ (List.getElem_mem _)
  have : A*((1-share fz (rho true) Lty l)*(Wf w s).length) = A*(((Wf w s).length:ℝ)-mlen Lty l σ) := by
    rw [← sh]; ring
  rw [this]
  have := abs_sub_abs_le_abs_sub (T (Wf w s)) (l.map fun y => T (Wty y)).sum
  linarith

/-- The word over a list of blocks is cut into the words over the blocks. -/
lemma blocks (P : List (List Bool)) (s : List Bool) : ∃ Q : List (List Bool×List Bool),
    (∀ q ∈ Q, q.1 ∈ P ∧ q.2.length = s.length) ∧ Wf P.flatten s = Q.flatMap fun q => Wf q.1 q.2 := by
  induction P generalizing s with
  | nil =>
    refine ⟨[],by simp,?_⟩
    rw [List.flatten_nil,List.flatMap_nil]
    induction s with
    | nil => rfl
    | cons c s ih => exact ih
  | cons p P ih =>
    obtain ⟨Q,a,b⟩ := ih (Bf p s)
    refine ⟨(p,s)::Q,?_,by rw [List.flatten_cons,Wf_append,b,List.flatMap_cons]⟩
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨List.mem_cons_self,rfl⟩
    · exact ⟨List.mem_cons_of_mem _ (a q hq).1,(a q hq).2.trans (DB.length_Bf p s)⟩

lemma prefix_blocks {α : Type*} (f : α → List Bool) {D : ℕ} {l : List α} (h : v <+: l.flatMap f)
    (hD : ∀ y ∈ l, (f y).length ≤ D) : ∃ M : List α, ∃ e : List Bool, v = M.flatMap f++e ∧ (∀ y ∈ M, y ∈ l) ∧ e.length ≤ D := by
  induction l generalizing v with
  | nil =>
    have : v = [] := by simpa using h
    exact ⟨[],[],by simp [this],by simp,by simp⟩
  | cons y l ih =>
    rw [List.flatMap_cons] at h
    rcases List.prefix_or_prefix_of_prefix h (List.prefix_append (f y) _) with g | ⟨v',rfl⟩
    · exact ⟨[],v,by simp,by simp,g.length_le.trans (hD y List.mem_cons_self)⟩
    · obtain ⟨M,e,r,a,b⟩ := ih ((List.prefix_append_right_inj _).1 h) fun y hy => hD y (List.mem_cons_of_mem _ hy)
      refine ⟨y::M,e,by rw [r,List.flatMap_cons,List.append_assoc],?_,b⟩
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (a z hz)

lemma infix_blocks {α : Type*} (f : α → List Bool) {D : ℕ} {l : List α} (h : v <:+: l.flatMap f)
    (hD : ∀ y ∈ l, (f y).length ≤ D) : ∃ e : List Bool, ∃ M : List α, ∃ e' : List Bool, v = e++(M.flatMap f++e') ∧ (∀ y ∈ M, y ∈ l) ∧
      e.length ≤ D ∧ e'.length ≤ D := by
  induction l with
  | nil =>
    have : v = [] := by simpa using h
    exact ⟨[],[],[],by simp [this],by simp,by simp,by simp⟩
  | cons y l ih =>
    rw [List.flatMap_cons,List.infix_append_iff] at h
    rcases h with h | h | ⟨e,v',rfl,h,h'⟩
    · exact ⟨v,[],[],by simp,by simp,h.length_le.trans (hD y List.mem_cons_self),by simp⟩
    · obtain ⟨e,M,e',r,a,b⟩ := ih h fun y hy => hD y (List.mem_cons_of_mem _ hy)
      exact ⟨e,M,e',r,fun z hz => List.mem_cons_of_mem _ (a z hz),b⟩
    · obtain ⟨M,e',r,a,b⟩ := prefix_blocks f h' fun y hy => hD y (List.mem_cons_of_mem _ hy)
      exact ⟨e,M,e',by rw [r],fun z hz => List.mem_cons_of_mem _ (a z hz),
        h.length_le.trans (hD y List.mem_cons_self),b⟩

/-- A smooth word begins a concatenation of smooth words of any given positive length. -/
lemma fill (hv : DB.Smooth v) (hn : 0 < n) : ∃ P : List (List Bool), (∀ p ∈ P, DB.Smooth p ∧ p.length = n) ∧
    v <+: P.flatten := by
  obtain ⟨x,hx,a,e⟩ := DZ.mem_Lg_Xs.2 hv
  have k (j : ℕ) : ∃ P : List (List Bool), (∀ p ∈ P, DB.Smooth p ∧ p.length = n) ∧ wd x a (j*n) = P.flatten := by
    induction j with
    | zero => exact ⟨[],by simp,by simp [wd]⟩
    | succ j ih =>
      obtain ⟨P,b,c⟩ := ih
      refine ⟨P++[wd x (a+(j*n : ℕ)) n],fun p hp => ?_,?_⟩
      · rcases List.mem_append.1 hp with hp | hp
        · exact b p hp
        · rw [List.mem_singleton.1 hp]; exact ⟨hx _ _,length_wd _ _ _⟩
      · rw [add_mul,one_mul,TT.wd_add,c,List.flatten_append]; simp
  obtain ⟨P,b,c⟩ := k v.length
  refine ⟨P,b,?_⟩
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_right v.length hn)
  rw [← c,hr,TT.wd_add,e]
  exact List.prefix_append _ _

/-- **Every smooth word is made of words over blocks of `n` letters**, with a remainder at each end. -/
lemma cover (hv : DB.Smooth v) (hn : 0 < n) (t : ℕ) : ∃ e e' : List Bool, ∃ M : List (List Bool×List Bool),
    v = e++((M.flatMap fun q => Wf q.1 q.2)++e') ∧ e.length ≤ n*2^t ∧ e'.length ≤ n*2^t ∧
    ∀ q ∈ M, DB.Smooth q.1 ∧ q.1.length = n ∧ q.2.length = t := by
  obtain ⟨h₀,h⟩ := DZ.in_tile_two hv
  obtain ⟨ts,l,i⟩ := h (h₀+t) (by omega)
  obtain ⟨b,s,rfl,hs⟩ : ∃ b s, ts = b++s ∧ s.length = t :=
    ⟨ts.take h₀,ts.drop h₀,(List.take_append_drop _ _).symm,by rw [List.length_drop]; omega⟩
  obtain ⟨P,g,r⟩ := fill (DZ.smooth_W true b) hn
  obtain ⟨Q,o,w⟩ := blocks P s
  have pre : W true (b++s) <+: Q.flatMap fun q => Wf q.1 q.2 := by
    obtain ⟨z,hz⟩ := r
    rw [← w,← hz,Wf_append]
    change Wf [true] (b++s) <+: _
    rw [DZ.Ray.Wf_app]
    exact List.prefix_append _ _
  have D (q) (hq : q ∈ Q) : (Wf q.1 q.2).length ≤ n*2^t := by
    have := len_up q.1 q.2
    rwa [(o q hq).2,hs,(g _ (o q hq).1).2] at this
  obtain ⟨e,M,e',a,c,d,d'⟩ := infix_blocks (fun q : List Bool×List Bool => Wf q.1 q.2) (i.trans pre.isInfix) D
  exact ⟨e,e',M,a,d,d',fun q hq => ⟨(g _ (o q (c q hq)).1).1,(g _ (o q (c q hq)).1).2,(o q (c q hq)).2.trans hs⟩⟩

/-- **The two scales.** -/
theorem two_scales (h : Ob T m) (hA : ∀ w, DB.Smooth w → K ≤ w.length → |T w| ≤ A*w.length) (A0 : 0 ≤ A)
    (K0 : 0 ≤ K) (q1 : q ≤ 1) (hn : 4 ≤ n)
    (hq : ∀ w s, DB.Smooth w → w.length = n → s.length = t → q ≤ share fz (rho true) Lty (cut w s))
    (hv : DB.Smooth v) : |T v| ≤
      v.length*((1-q)*A+(2*K+2*m)*(2*(3/4)^t))+(4*(n*2^t)+2*m) := by
  obtain ⟨e,e',M,r,le,le',g⟩ := cover hv (by omega : 0 < n) t
  set X := (1-q)*A+(2*K+2*m)*(2*(3/4)^t)
  have m0 := h.pos
  have X0 : 0 ≤ X := add_nonneg (mul_nonneg (sub_nonneg.2 q1) A0) (by positivity)
  have b : |T (M.flatMap fun q => Wf q.1 q.2)| ≤ (M.flatMap fun q => Wf q.1 q.2).length*X := by
    clear r
    induction M with
    | nil => simp [h.nil]
    | cons z M ih =>
      have ih := ih fun q hq => g q (List.mem_cons_of_mem _ hq)
      obtain ⟨g1,g2,g3⟩ := g z List.mem_cons_self
      have b := block h hA A0 K0 z.1 z.2
      have f := few g1 (by omega) z.2
      have s := hq z.1 z.2 g1 g2 g3
      rw [g3] at f
      have L0 : (0:ℝ) ≤ (Wf z.1 z.2).length := Nat.cast_nonneg _
      have c := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (sub_le_sub_left s 1) L0) A0
      have d := mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ 2*K+2*m)
      have n1 : (1:ℝ) ≤ z.1.length := by exact_mod_cast (by omega : 1 ≤ z.1.length)
      have m1 := mul_le_mul_of_nonneg_left n1 m0
      have k := h.app (Wf z.1 z.2) (M.flatMap fun q => Wf q.1 q.2)
      rw [List.flatMap_cons,List.length_append,Nat.cast_add,add_mul]
      have y : |T (Wf z.1 z.2)|+m ≤ (Wf z.1 z.2).length*X := by
        have : ((Wf z.1 z.2).length:ℝ)*X = A*((1-q)*(Wf z.1 z.2).length)+
            (2*K+2*m)*((Wf z.1 z.2).length*(2*(3/4)^t)) := by simp only [X]; ring
        rw [this]; linarith
      rw [abs_le] at k
      have p1 := abs_le.1 (le_refl |T (Wf z.1 z.2)|)
      have p2 := abs_le.1 (le_refl |T (M.flatMap fun q => Wf q.1 q.2)|)
      rw [abs_le]; constructor <;> linarith [k.1,k.2,p1.1,p1.2,p2.1,p2.2]
  have l : ((M.flatMap fun q => Wf q.1 q.2).length:ℝ) ≤ v.length := by
    rw [r]; simp only [List.length_append]; exact_mod_cast (by omega)
  have b := b.trans (mul_le_mul_of_nonneg_right l X0)
  have c := h.app e ((M.flatMap fun q => Wf q.1 q.2)++e')
  have c' := h.app (M.flatMap fun q => Wf q.1 q.2) e'
  rw [← r] at c
  have le : (e.length:ℝ) ≤ n*2^t := by exact_mod_cast le
  have le' : (e'.length:ℝ) ≤ n*2^t := by exact_mod_cast le'
  have d := h.le e
  have d' := h.le e'
  rw [abs_le] at *
  constructor <;> linarith [b.1,b.2,c.1,c.2,c'.1,c'.2,d.1,d.2,d'.1,d'.2]

end Kol.Mh
