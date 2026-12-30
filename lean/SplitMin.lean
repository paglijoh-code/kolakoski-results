import SplitWords

/-! split-measures, section 1: noninjectivity of the derivative on minimal subsystems. -/
namespace Kol.Split
open List Set TT TZ OM FG DZ Function Kol.FS

lemma E_sub {u v : List Bool} (h : u <:+: v) (H : ∀ e, F (E e v)) (e : Bool) : F (E e u) := by
  obtain ⟨s,t,rfl⟩ := h
  have := H (e ^^ s.length.bodd)
  rw [E_append,E_append,show ((e ^^ s.length.bodd) ^^ s.length.bodd) = e by
    cases e <;> cases s.length.bodd <;> rfl] at this
  exact isFactor_infix ⟨_,_,rfl⟩ this

/-- A word of a lift lies in an expansion of a central word. -/
lemma lift_word {z : ℤ → Bool} (hz : z ∈ Xs) (c : Bool) (a : ℤ) (n : ℕ) :
    ∃ (m : ℕ) (e : Bool), wd (lf c z) a n <:+: E e (wd z (-m) (2*m)) := by
  let m := a.natAbs+n
  set x := lf c z with hx
  have hxQ : x ∈ Q c := lf_mem hz c
  have hN := noTri_of_mem_Xs hxQ.1
  have h0 := hxQ.2.1
  set y := zsh (TT.rs x (-m)) x with hy
  have hyN : NoTri y := hN.zsh _
  have hy0 : IsRS y 0 := isRS_zsh.2 (by rw [zero_add]; exact isRS_rs hN h0 _)
  have e1 := wd_rs hyN hy0 (2 * m)
  rw [hy,Dz_shift hN h0,wd_zsh,wd_zsh,zero_add,zero_add,hx,Dz_lf hz,← hx,← hy] at e1
  have g1 := rs_ge hN h0 (show -(m : ℤ) ≤ 0 by omega)
  have g2 := rs_ge hN h0 (show (0 : ℤ) ≤ m by omega)
  have g3 : TT.rs y ((2 * m : ℕ) : ℤ) = TT.rs x m - TT.rs x (-m) := by
    rw [hy, rs_shift hN h0]; congr 2; push_cast; ring
  rw [rs_zero] at g1 g2
  refine ⟨m,y 0,?_⟩
  rw [← e1]
  exact wd_sub _ (by omega) (by omega)

/-- The inverse derivative of M among the points whose exchange also lies in the hull. -/
def Lift (M : Set (ℤ → Bool)) : Set (ℤ → Bool) := {x | x ∈ FC.Yh ∧ cpl x ∈ FC.Yh ∧ DD x ∈ M}

lemma lift_closed {M : Set (ℤ → Bool)} (h : IsClosed M) : IsClosed (Lift M) :=
  isClosed_Yh.inter ((isClosed_Yh.preimage continuous_cpl).inter (h.preimage continuous_DD))

lemma lift_inv {M : Set (ℤ → Bool)} (h : ∀ x, zsh 1 x ∈ M ↔ x ∈ M) (x : ℤ → Bool) :
    zsh 1 x ∈ Lift M ↔ x ∈ Lift M := by
  unfold Lift
  simp only [Set.mem_ofPred_eq,cpl_zsh,Yh_inv]
  refine and_congr_right fun hx => and_congr_right fun _ => ?_
  rcases DD_zsh_one (noTri_of_mem_Xs (Yh_sub_Xs hx)) with e | e
  · rw [e]
  · rw [e,h]

lemma hull_ne (h : ¬ Tgt.Dekking) : FC.Yh ≠ Xs := by
  intro e; apply h
  intro w hw
  have : w ∈ Lg FC.Yh := by rw [e]; exact mem_Lg_Xs.2 hw
  exact Lg_Yh this

/-- The claim of section 1. -/
theorem pair (h : ¬ Tgt.Dekking) (s : Splits) : ∃ M N, MinSub M ∧ MinSub N ∧ DD '' N = M ∧
    M ⊆ FC.Yh ∧ flip M ⊆ FC.Yh ∧ N ⊆ FC.Yh ∧ flip N ⊆ FC.Yh ∧ (M ≠ flip M ∨ N ≠ flip N) := by
  obtain ⟨M,hM,w⟩ := limit_min (fun v => F v ∧ F (cw v) ∧ ∀ e, F (E e v))
    (fun u v i ⟨a,b,c⟩ => ⟨isFactor_infix i a,isFactor_infix (cw_infix i) b,E_sub i c⟩) fun n => by
      obtain ⟨v,a,b,c,d⟩ := words s n
      exact ⟨v,⟨a,b,c⟩,d⟩
  have M1 : M ⊆ FC.Yh := fun x hx => mem_Yh_iff.2 fun a n => (w _ (wd_mem_Lg hx a n)).1
  have M2 : flip M ⊆ FC.Yh := fun x hx => mem_Yh_iff.2 fun a n => by
    have := (w _ (wd_mem_Lg (show cpl x ∈ M from hx) a n)).2.1
    rwa [wd_cpl',cw_cw] at this
  obtain ⟨z,hz⟩ := hM.ne
  have zX := Yh_sub_Xs (M1 hz)
  have ne : (Lift M).Nonempty := by
    refine ⟨lf true z,mem_Yh_iff.2 fun a n => ?_,mem_Yh_iff.2 fun a n => ?_,?_⟩
    · obtain ⟨m,e,i⟩ := lift_word zX true a n
      exact isFactor_infix i ((w _ (wd_mem_Lg hz _ _)).2.2 e)
    · obtain ⟨m,e,i⟩ := lift_word zX true a n
      have j := cw_infix i
      rw [show cw (E e (wd z (-m) (2*m))) = E (!e) (wd z (-m) (2*m)) from (E_not_map _ _).symm]
        at j
      rw [wd_cpl']
      exact isFactor_infix j ((w _ (wd_mem_Lg hz _ _)).2.2 _)
    · rwa [DD_of_mem_Q (lf_mem zX true),Dz_lf zX]
  obtain ⟨N,sub,hN⟩ := exists_minSub ne (lift_closed hM.closed) (lift_inv hM.inv)
  have N1 : N ⊆ FC.Yh := fun x hx => (sub hx).1
  let A : Ms FC.Yh := ⟨N,N1,hN⟩
  have d : DD '' N = M := eq_of_sub hM (der (dc_base BY) A).2.2 (by
    rintro _ ⟨x,hx,rfl⟩; exact (sub hx).2.2)
  refine ⟨M,N,hM,hN,d,M1,M2,N1,fun x hx => ?_,?_⟩
  · have := (sub (show cpl x ∈ N from hx)).2.1
    rwa [cpl_cpl] at this
  by_contra! q
  refine no_two (hull_ne h) A q.2.symm ?_
  change flip (DD '' N) = DD '' N
  rw [d]; exact q.1.symm

/-- The derivative is not injective on the minimal subsystems of the hull. -/
theorem not_injective (h : ¬ Tgt.Dekking) (s : Splits) :
    ¬ Injective (der (dc_base BY)) := by
  obtain ⟨M,N,hM,hN,d,M1,M2,N1,N2,q⟩ := pair h s
  intro i
  rcases q with q | q
  · exact q (congrArg Subtype.val (@i ⟨M,M1,hM⟩ ⟨flip M,M2,hM.cpl⟩
      (Subtype.ext (DD_flip M).symm)))
  · exact q (congrArg Subtype.val (@i ⟨N,N1,hN⟩ ⟨flip N,N2,hN.cpl⟩
      (Subtype.ext (DD_flip N).symm)))

#print axioms pair
#print axioms not_injective
end Kol.Split
