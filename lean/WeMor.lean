import WeSub
import TrBase
import MorIff

/-! entropy/window-entropy, Theorem 2: if K is morphic, the window entropy is log n + O(1) at most. The
substitution is the one on the types of the pieces 2, 11, 12, 21 of the expansion tree. -/
namespace Kol.We
open Kol.Tr Kol.Hist
variable {v w : ℕ × ℕ} {h n N : ℕ}

/-- The children of a piece from left to right. -/
def kl (v : ℕ × ℕ) : List (ℕ × ℕ) :=
  if mid (P v.1) (P v.2) < P v.2 then [(P v.1,mid (P v.1) (P v.2)),(mid (P v.1) (P v.2),P v.2)]
  else [(P v.1,P v.2)]

lemma kl_pc (hv : Pc v) (hw : w ∈ kl v) : Pc w := by
  obtain ⟨_,_,m3,m4⟩ := mid_spec hv
  unfold kl at hw
  split_ifs at hw with l
  · rcases List.mem_cons.1 hw with rfl | hw
    · exact (m3 l).1
    · rw [List.mem_singleton.1 hw]; exact (m3 l).2
  · rw [List.mem_singleton.1 hw]; exact m4 l

lemma two (hv : Pc v) : P v.1+2 ≤ P v.2 := by
  obtain ⟨a,b⟩ := v
  have s0 := P_succ a
  have s1 : P (a+2) = _ := P_succ (a+1)
  have p0 := val_pos (k a)
  have p1 := val_pos (k (a+1))
  rcases hv with ⟨e,l⟩ | ⟨e,_⟩ <;> dsimp only at e ⊢ <;> subst e
  · dsimp only at l
    rw [l] at s0; simp [val] at s0; omega
  · omega

/-- After three expansions a piece has at least three letters. -/
lemma three (hv : Pc v) : P^[3] v.1+3 ≤ P^[3] v.2 := by
  have h2 := two hv
  change P (P (P v.1))+3 ≤ P (P (P v.2))
  generalize P v.1 = a at *
  generalize P v.2 = b at *
  have m : P (P (a+2)) ≤ P (P b) := P_mono (P_mono h2)
  refine le_trans ?_ m
  have s0 := P_succ a
  have s1 : P (a+2) = _ := P_succ (a+1)
  have p0 := val_pos (k a)
  have p1 := val_pos (k (a+1))
  by_cases c : P a+3 ≤ P (a+2)
  · have := PL.P_add_le (P a) 3
    exact this.trans (P_mono c)
  · have e : P (a+1) = P a+1 := by omega
    have e2 : P (a+2) = P a+2 := by omega
    have r0 := k_P a
    have r1 := k_P (a+1)
    rw [e] at r1
    have t0 := P_succ (P a)
    have t1 : P (P a+2) = _ := P_succ (P a+1)
    rw [e2,t1,t0,r0,r1,Nat.bodd_succ]
    cases a.bodd <;> simp [val]

lemma piece_grow (hv : Pc v) (h : ℕ) :
    (27/64:ℝ)*(4/3)^h ≤ ((P^[h] v.2-P^[h] v.1:ℕ):ℝ) := by
  have lt := (it_lt h).2 hv.lt
  have one : (1:ℝ) ≤ ((P^[h] v.2-P^[h] v.1:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ _)
  rcases le_or_gt h 3 with l | l
  · refine le_trans ?_ one
    have := pow_le_pow_right₀ (show (1:ℝ) ≤ 4/3 by norm_num) l
    norm_num at this ⊢
    linarith
  · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le' l.le
    have g := iter_growth s ((it_le 3).2 hv.lt.le)
    rw [← Function.iterate_add_apply,← Function.iterate_add_apply] at g
    have t := three hv
    have c : ((P^[s+3] v.2-P^[s+3] v.1:ℕ):ℤ) = (P^[s+3] v.2:ℤ)-P^[s+3] v.1 := by
      push_cast [lt.le]; rfl
    have p4 : (0:ℤ) < 4^s := by positivity
    have p3 : (0:ℤ) < 3^s := by positivity
    have g1 : (4:ℤ)^s ≤ 3^s*((P^[s+3] v.2-P^[s+3] v.1:ℕ):ℤ) := by
      rw [c]
      have t' : (1:ℤ) ≤ (P^[3] v.2:ℤ)-P^[3] v.1-2 := by omega
      have := mul_le_mul_of_nonneg_left t' p4.le
      nlinarith
    have g2 : (4:ℝ)^s ≤ 3^s*((P^[s+3] v.2-P^[s+3] v.1:ℕ):ℝ) := by exact_mod_cast g1
    have : (27/64:ℝ)*(4/3)^(s+3) = 4^s/3^s := by rw [pow_add,div_pow]; ring
    rw [this,div_le_iff₀ (by positivity)]
    linarith

/-- The children of pieces of one type have the same types. -/
lemma kl_ty (hv : Pc v) (hw : Pc w) (e : ty v = ty w) : (kl v).map ty = (kl w).map ty := by
  obtain ⟨i1,i2⟩ := ty_images hv hw e 1
  change P v.2-P v.1 = P w.2-P w.1 at i1
  change seg (P v.1) (P v.2) = seg (P w.1) (P w.2) at i2
  have tv := two hv
  have tw := two hw
  have c : Col (P v.1) = Col (P w.1) := Hist.col_P (congrArg Prod.snd e)
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (show P v.1 ≤ P v.2 by omega)
  have hn' : P w.2 = P w.1+n := by omega
  obtain ⟨_,m2,_⟩ := mid_spec hv
  unfold kl
  rw [hn] at tv i2 m2 ⊢
  rw [hn'] at i2 ⊢
  generalize P v.1 = a at *
  generalize P w.1 = b at *
  have g (i : ℕ) (hi : i < n) : k (a+i) = k (b+i) := by
    refine Option.some.inj ?_
    rw [← RO.seg_get a n i hi,← RO.seg_get b n i hi,i2]
  have g0 : k a = k b := g 0 (by omega)
  have g1 := g 1 (by omega)
  have c1 : Col (a+1) = Col (b+1) := (Hist.cross g0).2 c
  have c2 : Col (a+2) = Col (b+2) := (Hist.cross g1).2 c1
  obtain ⟨m,hm,ha,hb,cm⟩ : ∃ m ≤ 2, mid a (a+n) = a+m ∧ mid b (b+n) = b+m ∧ Col (a+m) = Col (b+m) := by
    unfold mid
    rw [g0,g1]
    simp only [Nat.add_left_cancel_iff]
    split_ifs with h1 h2
    · exact ⟨2,le_rfl,rfl,rfl,c2⟩
    · exact ⟨n,h2.1.le,rfl,rfl,by rw [h2.1]; exact c2⟩
    · exact ⟨1,by omega,rfl,rfl,c1⟩
  rw [ha] at m2
  have s1 : seg a (a+m) = seg b (b+m) := by
    rw [SQ.seg_eq_map,SQ.seg_eq_map]
    exact List.map_congr_left fun i hi => g i (by have := List.mem_range.1 hi; omega)
  have s2 : seg (a+m) (a+n) = seg (b+m) (b+n) := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ n by omega)
    rw [← Nat.add_assoc,← Nat.add_assoc,SQ.seg_eq_map,SQ.seg_eq_map]
    refine List.map_congr_left fun i hi => ?_
    have := List.mem_range.1 hi
    rw [Nat.add_assoc,Nat.add_assoc]
    exact g _ (by omega)
  rw [ha,hb]
  simp only [Nat.add_lt_add_iff_left]
  split_ifs <;> simp only [List.map_cons,List.map_nil,ty,s1,s2,c,cm,i2]

/-- The types of pieces. -/
abbrev Ty := {t : List Bool × (ℕ → Bool) // ∃ v, Pc v ∧ ty v = t}
/-- The type of a piece. -/
def tp (v : ℕ × ℕ) (h : Pc v) : Ty := ⟨ty v,v,h,rfl⟩
/-- The substitution on the types. -/
noncomputable def sb (t : Ty) : List Ty :=
  (kl t.2.choose).attach.map fun w => tp w.1 (kl_pc t.2.choose_spec.1 w.2)

lemma sb_tp (hv : Pc v) : sb (tp v hv) = (kl v).attach.map fun w => tp w.1 (kl_pc hv w.2) := by
  have s := (tp v hv).2.choose_spec
  refine List.map_injective_iff.2 Subtype.val_injective ?_
  unfold sb
  rw [List.map_map,List.map_map]
  have r (l : List (ℕ × ℕ)) (p : ∀ w ∈ l, Pc w) :
      l.attach.map (Subtype.val ∘ fun w : {x // x ∈ l} => tp w.1 (p w.1 w.2)) = l.map ty := by
    conv_rhs => rw [← List.attach_map_subtype_val l,List.map_map]
    rfl
  rw [r _ fun w hw => kl_pc s.1 hw,r _ fun w hw => kl_pc hv hw]
  exact kl_ty s.1 hv s.2

/-- The images of the type of a piece are the images of the piece. -/
lemma img_ty (h : ℕ) (v : ℕ × ℕ) (hv : Pc v) :
    (img sb h (tp v hv)).flatMap (fun t => t.1.1) = seg (P^[h] v.1) (P^[h] v.2) := by
  induction h generalizing v with
  | zero => exact List.append_nil _
  | succ h ih =>
    have e : (img sb (h+1) (tp v hv)).flatMap (fun t => t.1.1) =
        (kl v).attach.flatMap fun w => seg (P^[h] w.1.1) (P^[h] w.1.2) := by
      rw [img,sb_tp,List.flatMap_map,List.flatMap_assoc]
      exact congrArg (fun f => (kl v).attach.flatMap f) (funext fun w => ih w.1 _)
    have a : ((kl v).attach.flatMap fun w => seg (P^[h] w.1.1) (P^[h] w.1.2)) =
        (kl v).flatMap fun w => seg (P^[h] w.1) (P^[h] w.2) := by
      conv_rhs => rw [← List.attach_map_subtype_val (kl v),List.flatMap_map]
    obtain ⟨m1,m2,_⟩ := mid_spec hv
    rw [e,a,Function.iterate_succ_apply,Function.iterate_succ_apply]
    unfold kl
    split_ifs with l
    · simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
      exact seg_append ((it_le h).2 m1.le) ((it_le h).2 m2)
    · simp

/-- **window-entropy, Theorem 2.** If K is morphic, the entropy of the window of n letters at a uniform
place among the first N cuts is at most log n + C, for all n, N ≥ 1. -/
theorem theorem_two (hK : PL.Morphic k) :
    ∃ C, ∀ n N : ℕ, 1 ≤ n → 1 ≤ N → Hw k n N ≤ Real.log n+C := by
  have fin := Mor.columns_iff.1 hK
  have : Finite Ty := by
    refine Set.Finite.to_subtype (s := {t | ∃ v, Pc v ∧ ty v = t}) (((List.finite_length_le Bool 2).prod fin).subset ?_)
    rintro _ ⟨v,hv,rfl⟩
    refine ⟨?_,v.1,rfl⟩
    change (seg v.1 v.2).length ≤ 2
    rw [length_seg]
    have := hv.le; omega
  have le (h : ℕ) (v : ℕ × ℕ) (hv : Pc v) : ln sb (fun t => t.1.1) h (tp v hv) =
      P^[h] v.2-P^[h] v.1 := by
    unfold ln; rw [img_ty,length_seg]
  have ne (t : Ty) : sb t ≠ [] := by
    obtain ⟨_,v,hv,rfl⟩ := t
    change sb (tp v hv) ≠ []
    rw [sb_tp]
    have : kl v ≠ [] := by unfold kl; split_ifs <;> exact List.cons_ne_nil _ _
    simpa using this
  have len (t : Ty) : t.1.1.length ≤ 2 ∧ t.1.1 ≠ [] := by
    obtain ⟨_,v,hv,rfl⟩ := t
    have e : (seg v.1 v.2).length = v.2-v.1 := length_seg ..
    have := hv.le
    have := hv.lt
    exact ⟨by change (seg v.1 v.2).length ≤ 2; omega,fun q => by
      change seg v.1 v.2 = [] at q
      rw [q,List.length_nil] at e; omega⟩
  obtain ⟨C,hC⟩ := remark_words (σ := sb) (τ := fun t => t.1.1) (a := tp root root_pc) (t := 2)
    ne (fun t => (len t).2) (fun t => (len t).1) (c := 27/64) (q := 4/3) (by norm_num) (by norm_num)
    (fun m b _ h => by
      obtain ⟨_,v,hv,rfl⟩ := b
      exact (piece_grow hv h).trans_eq (congrArg Nat.cast (le h v hv).symm)) k (e := 1) le_rfl
    (fun h => by
      rw [img_ty,le]
      change seg (P^[h] 1) (P^[h] 2) = wn k 1 (P^[h] 2-P^[h] 1)
      have := (it_lt h).2 (show 1 < 2 by omega)
      rw [it_one] at this ⊢
      conv_lhs => rw [show P^[h] 2 = 1+(P^[h] 2-1) by omega]
      rw [SQ.seg_eq_map]
      rfl)
  refine ⟨max C (Real.log 2),fun n N hn hN => ?_⟩
  rcases lt_or_ge n 2 with l | l
  · obtain rfl : n = 1 := by omega
    have := ent_le_card (fun x => wn k x 1) {[false],[true]} hN fun x _ => by
      simp only [wn]
      cases k x <;> simp_all
    have c : (({[false],[true]} : Finset (List Bool)).card:ℝ) = 2 := by norm_num
    rw [c] at this
    have m := le_max_right C (Real.log 2)
    unfold Hw
    simp only [Nat.cast_one,Real.log_one]
    linarith
  · linarith [hC n N hn l hN,le_max_left C (Real.log 2)]

/-- **window-entropy, Corollary 4, first claim.** If H(n, N) − log n is unbounded over the pairs n ≤ N, then
K is not morphic. -/
theorem four_not_morphic (h : ∀ B : ℝ, ∃ n N : ℕ, 1 ≤ n ∧ n ≤ N ∧ B < Hw k n N-Real.log n) :
    ¬ PL.Morphic k := fun hK => by
  obtain ⟨C,hC⟩ := theorem_two hK
  obtain ⟨n,N,hn,hN,g⟩ := h C
  linarith [hC n N hn (hn.trans hN)]

end Kol.We
