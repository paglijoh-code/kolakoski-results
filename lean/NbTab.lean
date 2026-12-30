import NbMain
import OhTab
import NbProg

/-!
# extreme-neighbours, §7: the ratio R_h, and what a run of the program means
-/

namespace Kol.Nb
open List Kol.Lc Kol.Lc.Cut Kol.FS Kol.Oh Filter

/-! ### R_h -/

open Classical in
/-- The value of one column in R_h. -/
noncomputable def rv (h : ℕ) (c : Ray) : ℝ :=
  if Same (psi h c) (psi h (Lc.g true c)) then min |psi h c| |psi h (Lc.g true c)|/del h else 0

/-- **R_h.** -/
noncomputable def Rh (h : ℕ) : ℝ := ⨆ c, rv h c

lemma psi_congr {h : ℕ} {y z : Ray} (a : ∀ i < h, y i = z i) : psi h y = psi h z := by
  unfold psi; rw [show ex h y = ex h z from Ex_congr h _ a]

lemma rv_fin (h : ℕ) : (Set.range (rv h)).Finite := by
  let e : (Fin h → Bool) → Ray := fun r i => if q : i < h then r ⟨i,q⟩ else false
  refine (Set.finite_range fun r => rv h (e r)).subset ?_
  rintro _ ⟨y,rfl⟩
  refine ⟨fun i => y i,?_⟩
  have a : ∀ i < h, e (fun i => y i) i = y i := fun i hi => dite_eq_left hi
  dsimp only
  unfold rv
  rw [psi_congr a,psi_congr (Lc.g_congr a)]

lemma rv_nonneg (h : ℕ) (c : Ray) : 0 ≤ rv h c := by
  unfold rv; split_ifs
  · exact div_nonneg (le_min (abs_nonneg _) (abs_nonneg _)) (del_nonneg h)
  · exact le_rfl

/-- **§7**: for f_h > 0 the height is paired for θ exactly if R_h ≥ θ. -/
theorem pair_iff_Rh {h : ℕ} {θ : ℝ} (hd : 0 < del h) (h0 : 0 < θ) : Pair θ h ↔ θ ≤ Rh h := by
  have bd := (rv_fin h).bddAbove
  constructor
  · rintro ⟨c,s,a,b⟩
    refine le_trans ?_ (le_ciSup bd c)
    unfold rv
    rw [ite_eq_left s,le_div_iff₀ hd]; exact le_min a b
  · intro k
    obtain ⟨c,hc⟩ := (Set.range_nonempty (rv h)).csSup_mem (rv_fin h)
    rw [Rh,iSup,← hc] at k
    unfold rv at k
    split_ifs at k with s
    · rw [le_div_iff₀ hd] at k
      exact ⟨c,s,k.trans (min_le_left _ _),k.trans (min_le_right _ _)⟩
    · linarith

/-- The same number from complementary columns. -/
lemma Rh_eq {h : ℕ} {r : ℝ} (r0 : 0 ≤ r)
    (up : ∀ w, Same (psi h w) (psi h (C w)) → min |psi h w| |psi h (C w)| ≤ r)
    (ex : 0 < r → ∃ w, r ≤ psi h w ∧ r ≤ psi h (C w)) : Rh h = r/del h := by
  have bd := (rv_fin h).bddAbove
  apply le_antisymm
  · refine ciSup_le fun c => ?_
    unfold rv; split_ifs with s
    · refine div_le_div_of_nonneg_right ?_ (del_nonneg h)
      have := up (Lc.g true c)
      rw [three,min_comm] at this
      exact this (s.imp And.symm And.symm)
    · exact div_nonneg r0 (del_nonneg h)
  · obtain q | q := r0.eq_or_lt
    · rw [← q,zero_div]; exact (rv_nonneg h fun _ => true).trans (le_ciSup bd _)
    obtain ⟨w,a,b⟩ := ex q
    refine le_trans ?_ (le_ciSup bd (C (Lc.g true (C w))))
    unfold rv
    have sm : Same (psi h (C w)) (psi h w) := Or.inl ⟨q.trans_le b,q.trans_le a⟩
    rw [three,g_inv,ite_eq_left sm]
    exact div_le_div_of_nonneg_right
      (le_min (b.trans (le_abs_self _)) (a.trans (le_abs_self _))) (del_nonneg h)

end Kol.Nb

namespace Kol.Np
open List Kol.Lc Kol.Lc.Cut Kol.FS Kol.Nb

variable {n k p q P Q : ℕ} {t : Tb}

/-- The code of a word. -/
def code (w : List Bool) : ℕ := w.length*2147483648+w.count true

lemma code_app (u v : List Bool) : code (u++v) = code u+code v := by
  unfold code; rw [length_append,count_append]; ring

/-- The arrays hold what they should. -/
structure Ok (n : ℕ) (t : Tb) : Prop where
  s : ∀ y, at' t.s (Oh.idx n y) = code (Ex n [false] y)
  l : ∀ y, at' t.l (Oh.idx n y) = code (Ex n [true] y)
  a : ∀ y, at' t.a (Oh.idx n y) = Oh.idx n (Lc.g false y)
  b : ∀ y, at' t.b (Oh.idx n y) = Oh.idx n (Lc.g true y)

lemma at_mk {N i : ℕ} (f : ℕ → ℕ) (h : i < N) : at' (mk N f) i = f i := by
  unfold at' mk
  rw [Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left h]; rfl

/-- The program's formula for the next word below a 2. -/
def nx (n : ℕ) (t : Tb) (i : ℕ) : ℕ := if i < 2^n then at' t.s i+at' t.s (at' t.a i)
    else at' t.l (i-2^n)+at' t.l (at' t.b (i-2^n))

lemma nx_ok (h : Ok n t) (y : Ray) : nx n t (Oh.idx (n+1) y) = code (ex (n+1) y) := by
  rw [← co_tl y]
  have := Oh.idx_lt n (tl y)
  unfold nx
  cases y 0
  · rw [Oh.idx_f,ite_eq_left this,h.a,h.s,h.s,← code_app]
    exact congrArg code (Ex_append n [false] [false] (tl y)).symm
  · rw [Oh.idx_t,ite_eq_right (by omega),Nat.add_sub_cancel_left,h.b,h.l,h.l,← code_app,
      ex_t]

lemma up_ok (h : Ok n t) : Ok (n+1) (up (2^n) t) := by
  have lt (y : Ray) : Oh.idx (n+1) y < 2^n+2^n := by have := Oh.idx_lt (n+1) y; rw [pow_succ] at this; omega
  constructor <;> intro y
  · refine (at_mk _ (lt y)).trans ?_
    rw [← co_tl y]
    have := Oh.idx_lt n (tl y)
    cases y 0
    · rw [Oh.idx_f,ite_eq_left this,h.s]; rfl
    · rw [Oh.idx_t,ite_eq_right (by omega),Nat.add_sub_cancel_left,h.l]; rfl
  · exact (at_mk _ (lt y)).trans (nx_ok h y)
  · refine (at_mk _ (lt y)).trans ?_
    rw [← co_tl y,g_co]
    have := Oh.idx_lt n (tl y)
    cases y 0
    · rw [Oh.idx_f,ite_eq_left this,h.a]; exact (Nat.add_comm _ _).trans (Oh.idx_t n _).symm
    · rw [Oh.idx_t,ite_eq_right (by omega),Nat.add_sub_cancel_left,h.b]; exact (Oh.idx_f n _).symm
  · refine (at_mk _ (lt y)).trans ?_
    rw [← co_tl y,g_co]
    have := Oh.idx_lt n (tl y)
    cases y 0
    · rw [Oh.idx_f,ite_eq_left this,h.a,h.a]; exact (Nat.add_comm _ _).trans (Oh.idx_t n _).symm
    · rw [Oh.idx_t,ite_eq_right (by omega),Nat.add_sub_cancel_left,h.b,h.b]; exact (Oh.idx_f n _).symm

lemma code_f : code [false] = 2147483648 := by unfold code; simp
lemma code_t : code [true] = 2147483649 := by unfold code; simp

lemma tab_ok : ∀ n, Ok n (tab n)
  | 0 => ⟨fun _ => code_f.symm,fun _ => code_t.symm,fun _ => rfl,fun _ => rfl⟩
  | n+1 => up_ok (tab_ok n)

lemma all_iff (f : ℕ → Bool) : ∀ n, all f n = true → ∀ i < n, f i = true
  | 0,_,i,hi => by omega
  | n+1,h,i,hi => by
    unfold all at h
    split_ifs at h with g
    obtain rfl | hi := (show i = n ∨ i < n by omega)
    · exact g
    · exact all_iff f n h i hi

lemma ex1_eq : ∀ b v, ex1 b v = E b v
  | _,[] => rfl
  | b,true::w => by unfold ex1; rw [ex1_eq]; rfl
  | b,false::w => by unfold ex1; rw [ex1_eq]; rfl

/-- A ray that starts with r. -/
def pre : List Bool → Ray → Ray
  | [],y => y
  | b::r,y => co b (pre r y)

lemma exs_eq : ∀ r v y, exs r v = Ex r.length v (pre r y)
  | [],_,_ => rfl
  | b::r,v,y => by unfold exs; rw [ex1_eq,exs_eq r _ y]; rfl
lemma sh_pre : ∀ r y, sh r.length (pre r y) = y
  | [],y => by funext i; exact congrArg y (Nat.zero_add i)
  | b::r,y => by rw [length_cons,sh_succ]; exact sh_pre r y
lemma C_pre : ∀ r y, C (pre r y) = pre (r.map not) (C y)
  | [],_ => rfl
  | b::r,y => by
    change C (co b (pre r y)) = co (!b) (pre (r.map not) (C y))
    rw [C_co,C_pre r]

lemma idx_C : ∀ n y, Oh.idx n (C y) = 2^n-1-Oh.idx n y
  | 0,_ => rfl
  | n+1,y => by
    have := Oh.idx_lt n (tl y)
    have e := idx_C n (tl y)
    change (if !y 0 then 2^n else 0)+Oh.idx n (C (tl y)) = 2^(n+1)-1-((if y 0 then 2^n else 0)+
      Oh.idx n (tl y))
    rw [e,pow_succ]; cases y 0 <;> simp <;> omega

lemma go_ok (h : Ok n t) : ∀ v y s, go t v (Oh.idx n y) s = s+code (Ex n v y)
  | [],y,s => by unfold go; rw [Ex_nil]; rfl
  | true::v,y,s => by
    unfold go
    rw [h.b,h.l,go_ok h v,show true::v = [true]++v from rfl,Ex_append,code_app,Nat.add_assoc]; rfl
  | false::v,y,s => by
    unfold go
    rw [h.a,h.s,go_ok h v,show false::v = [false]++v from rfl,Ex_append,code_app,Nat.add_assoc]; rfl

lemma row_ok (h : Ok n t) (r : List Bool) (y : Ray) :
    go t (exs r [true]) (Oh.idx n y) 0 = code (ex (r.length+n) (pre r y)) := by
  rw [go_ok h,Nat.zero_add,exs_eq r _ y]
  congr 1
  change _ = Ex (r.length+n) [true] (pre r y)
  rw [Ex_add,sh_pre]

lemma decode {w : List Bool} (h : w.length < 2147483648) :
    code w/2147483648 = w.length ∧ code w%2147483648 = w.count true := by
  have := count_le_length (a := true) (l := w)
  unfold code; omega

lemma small {m : ℕ} (hm : m ≤ 30) (y : Ray) : (ex m y).length < 2147483648 :=
  (len_le m true y).trans_lt ((Nat.pow_le_pow_right two_pos hm).trans_lt (by norm_num))

lemma d_cnt (w : List Bool) : (d w : ℝ) = 2*w.count true-w.length := by
  have := DZ.count_add w
  have : d w = 2*(w.count true : ℤ)-w.length := by unfold d; omega
  rw [this]; push_cast; ring

section
variable {m : ℕ} (hm : m ≤ 30) (hQ : 0 < Q)
include hm hQ

lemma hi_iff (y : Ray) : hi P Q (code (ex m y)) = true ↔ (P/Q : ℝ) < psi m y := by
  have q0 : (0 : ℝ) < Q := Nat.cast_pos.2 hQ
  unfold hi psi
  rw [(decode (small hm y)).1,(decode (small hm y)).2,Nat.blt_eq,div_lt_div_iff₀ q0 (ex_pos _ y),d_cnt,
    ← Nat.cast_lt (α := ℝ)]
  push_cast
  constructor <;> intro <;> linarith
lemma lw'_iff (y : Ray) : testf.lw' P Q (code (ex m y)) = true ↔ psi m y < (P/Q : ℝ) := by
  have q0 : (0 : ℝ) < Q := Nat.cast_pos.2 hQ
  unfold testf.lw' psi
  rw [(decode (small hm y)).1,(decode (small hm y)).2,Nat.blt_eq,div_lt_div_iff₀ (ex_pos _ y) q0,d_cnt,
    ← Nat.cast_lt (α := ℝ)]
  push_cast
  constructor <;> intro <;> linarith
lemma lw_iff (hP : P ≤ Q) (y : Ray) :
    lw P Q (code (ex m y)) = true ↔ psi m y < -(P/Q : ℝ) := by
  have q0 : (0 : ℝ) < Q := Nat.cast_pos.2 hQ
  unfold lw psi
  rw [(decode (small hm y)).1,(decode (small hm y)).2,Nat.blt_eq,← neg_div,
    div_lt_div_iff₀ (ex_pos _ y) q0,d_cnt,← Nat.cast_lt (α := ℝ)]
  push_cast [Nat.cast_sub hP]
  constructor <;> intro <;> linarith

end

lemma mem_wds : ∀ u : List Bool, u ∈ wds u.length
  | [] => mem_singleton.2 rfl
  | b::u => by
    change b::u ∈ (wds u.length).map (false::·) ++ (wds u.length).map (true::·)
    rw [mem_append,mem_map,mem_map]
    cases b
    · exact Or.inl ⟨u,mem_wds u,rfl⟩
    · exact Or.inr ⟨u,mem_wds u,rfl⟩

lemma pre_ofFn : ∀ k (y : Ray), pre (List.ofFn fun i : Fin k => y i) (sh k y) = y
  | 0,y => by funext i; exact congrArg y (Nat.zero_add i)
  | k+1,y => by
    rw [List.ofFn_succ,sh_succ]
    change co (y 0) (pre (List.ofFn fun i : Fin k => tl y i) (sh k (tl y))) = y
    rw [pre_ofFn k (tl y),co_tl]

/-- What a full run says about a column that starts with a 2, and its complement. -/
lemma testf_all {r : List Bool} {i : ℕ} (hk : k+1+n ≤ 30) (hq : 0 < q) (hp : p ≤ q) (hQ : 0 < Q)
    (hP : P ≤ Q) (h : testf k n p q P Q r i = true) (y : Ray) (y0 : y 0 = true) :
    (|psi (k+1+n) y| ≤ p/q ∧ |psi (k+1+n) (C y)| ≤ p/q) ∧
      ¬((P/Q : ℝ) < psi (k+1+n) y ∧ (P/Q : ℝ) < psi (k+1+n) (C y)) ∧
      ¬(psi (k+1+n) y < -(P/Q : ℝ) ∧ psi (k+1+n) (C y) < -(P/Q : ℝ)) := by
  have ok := tab_ok n
  unfold testf at h
  simp only [Bool.and_eq_true] at h
  set u := List.ofFn fun i : Fin k => tl y i with hu
  have lu : u.length = k := List.length_ofFn
  set z := sh k (tl y)
  have ey : pre (true::u) z = y := by
    change co true (pre u z) = y
    rw [pre_ofFn k (tl y),← y0,co_tl]
  have a := List.all_eq_true.1 h.1 u (lu ▸ mem_wds u)
  unfold one at a
  have b := all_iff _ _ a (Oh.idx n z) (Oh.idx_lt n z)
  have l1 : (true::u).length = k+1 := by rw [length_cons,lu]
  have l2 : ((true::u).map not).length = k+1 := by rw [length_map,l1]
  rw [← idx_C,row_ok ok,row_ok ok,← C_pre,ey,l1,l2] at b
  unfold chk at b
  simp only [Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,hi_iff hk hq,hi_iff hk hQ,
    lw_iff hk hq hp,lw_iff hk hQ hP,not_lt] at b
  obtain ⟨⟨⟨⟨⟨b1,b2⟩,b3⟩,b4⟩,b5⟩,b6⟩ := b
  exact ⟨⟨abs_le.2 ⟨b2,b1⟩,abs_le.2 ⟨b4,b3⟩⟩,b5,b6⟩

/-- **The meaning of the two runs**: f_h and R_h for h = k+1+n. -/
theorem table {r s : List Bool} {i j : ℕ} (hk : k+1+n ≤ 30) (hq : 0 < q) (hp : p ≤ q) (hQ : 0 < Q)
    (hP : P ≤ Q) (h : testf k n p q P Q r i = true) (h' : 0 < P → testp k n P Q s j = true) :
    Oh.del (k+1+n) = p/q ∧ Rh (k+1+n) = (P/Q : ℝ)/(p/q) := by
  have ok := tab_ok n
  have both (y : Ray) : (|psi (k+1+n) y| ≤ p/q) ∧
      ¬((P/Q : ℝ) < psi (k+1+n) y ∧ (P/Q : ℝ) < psi (k+1+n) (C y)) ∧
      ¬(psi (k+1+n) y < -(P/Q : ℝ) ∧ psi (k+1+n) (C y) < -(P/Q : ℝ)) := by
    cases y0 : y 0
    · have a := testf_all hk hq hp hQ hP h (C y) (by change (!y 0) = true; rw [y0]; rfl)
      rw [C_C] at a
      exact ⟨a.1.2,fun x => a.2.1 x.symm,fun x => a.2.2 x.symm⟩
    · have a := testf_all hk hq hp hQ hP h y y0
      exact ⟨a.1.1,a.2⟩
  have dl : Oh.del (k+1+n) = p/q := by
    refine le_antisymm (Oh.del_le fun y => (both y).1) ?_
    unfold testf at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨-,⟨h1,h2⟩,h3⟩ := h
    obtain ⟨y,rfl⟩ := Oh.idx_sur n i (Nat.le_of_ble_eq_true h2)
    rw [row_ok ok,Nat.eq_of_beq_eq_true h1,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
      lw'_iff hk hq,not_lt] at h3
    exact h3.trans ((le_abs_self _).trans (Oh.psi_del _ _))
  refine ⟨dl,?_⟩
  rw [← dl]
  refine Rh_eq (by positivity) (fun w e => ?_) fun e => ?_
  · by_contra! x
    obtain ⟨x1,x2⟩ := lt_min_iff.1 x
    obtain ⟨a,b⟩ | ⟨a,b⟩ := e
    · rw [abs_of_pos a] at x1; rw [abs_of_pos b] at x2; exact (both w).2.1 ⟨x1,x2⟩
    · rw [abs_of_neg a] at x1; rw [abs_of_neg b] at x2
      exact (both w).2.2 ⟨by linarith,by linarith⟩
  · have P0 : 0 < P := by
      by_contra k
      rw [show P = 0 by omega] at e; simp at e
    have h' := h' P0
    unfold testp at h'
    simp only [Bool.and_eq_true] at h'
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h'
    obtain ⟨y,rfl⟩ := Oh.idx_sur n j (Nat.le_of_ble_eq_true h2)
    have l1 := Nat.eq_of_beq_eq_true h1
    rw [row_ok ok,l1,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,lw'_iff hk hQ,not_lt] at h3
    rw [← idx_C,row_ok ok,length_map,l1,← C_pre,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
      lw'_iff hk hQ,not_lt] at h4
    exact ⟨_,h3,h4⟩

end Kol.Np
