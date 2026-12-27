import FinCrit

/-! finitely-many-subsystems, section 1.4: long words of a minimal subsystem stay in its cycle, and
every long factor of K contains one. -/
namespace Kol.FS
open List Set TT TZ OM FG DZ Function
variable {A B Y Z : Set (ℤ → Bool)} {m n s e : ℕ}

/-- If the exchanged subsystem is not in the hull, its long words are no factors of K at all. The
bound s₀ of the text is not needed. -/
theorem apart (z : MinSub Z) (h : ¬ flip Z ⊆ FC.Yh) :
    ∃ m, ∀ v ∈ Lg Z, m ≤ v.length → ¬ Tgt.IsFactor (cw v) := by
  by_contra! H
  refine h ?_
  obtain ⟨A,hA,hw⟩ := limit_min (fun w => w ∈ Lg Z ∧ Tgt.IsFactor (cw w))
    (fun u v i hv => ⟨Lg_infix i hv.1,isFactor_infix (cw_infix i) hv.2⟩) fun n => by
      obtain ⟨v,hv,l,c⟩ := H n
      exact ⟨v,⟨hv,c⟩,l⟩
  obtain rfl := eq_of_sub z hA (sub_of_words z.closed z.inv fun w q => (hw w q).1)
  intro x hx
  refine mem_Yh_iff.2 fun a n => ?_
  have := (hw _ (Lg_flip.1 (wd_mem_Lg hx a n))).2
  rwa [cw_cw] at this

/-- The derivative permutes the minimal subsystems of the hull. -/
noncomputable def step (fin : Finite (Ms FC.Yh)) : Equiv.Perm (Ms FC.Yh) :=
  Equiv.ofBijective (der (dc_base BY))
  ⟨Finite.injective_iff_surjective.2 (der_onto BY),der_onto BY⟩

/-- Y⁺, the member whose derivative is Y. -/
noncomputable def plus (fin : Finite (Ms FC.Yh)) : Ms FC.Yh → Ms FC.Yh := (step fin).symm

lemma der_plus (fin : Finite (Ms FC.Yh)) (Y : Ms FC.Yh) : DD '' (plus fin Y).1 = Y.1 :=
  congrArg Subtype.val ((step fin).apply_symm_apply Y)

lemma flip_out (fin : Finite (Ms FC.Yh)) (Y : Ms FC.Yh) (s : flip Y.1 ≠ Y.1) : ¬ flip Y.1 ⊆ FC.Yh := fun t =>
  have : Finite (Ms BY.Z) := fin
  s (per_neg (dc_base BY) Y t (per_of_finite BY _) (per_of_finite BY _))

/-- One length for all members. -/
lemma apart_all (fin : Finite (Ms FC.Yh)) : ∃ L, ∀ Y : Ms FC.Yh, flip Y.1 ≠ Y.1 → ∀ v ∈ Lg Y.1, L ≤ v.length →
    ¬ Tgt.IsFactor (cw v) := by
  have one (Y : Ms FC.Yh) : ∃ m, flip Y.1 ≠ Y.1 → ∀ v ∈ Lg Y.1, m ≤ v.length →
      ¬ Tgt.IsFactor (cw v) := by
    by_cases s : flip Y.1 = Y.1
    · exact ⟨0,fun t => absurd s t⟩
    · obtain ⟨m,hm⟩ := apart Y.2.2 (flip_out fin Y s)
      exact ⟨m,fun _ => hm⟩
  choose f hf using one
  have := fin
  obtain ⟨N,hN⟩ := (Set.finite_range f).bddAbove
  exact ⟨N,fun Y t v hv l => hf Y t v hv ((hN ⟨Y,rfl⟩).trans l)⟩

lemma E_in_Fr (c : Bool) (v : List Bool) : E c v <:+: Fr c v :=
  ⟨[!c],[c ^^ v.length.bodd],by simp [Fr,Fx]⟩

lemma factor_seg (s e : ℕ) (h : s ≤ e) : Tgt.IsFactor (seg s e) :=
  ⟨s,by rw [length_seg,Nat.add_sub_cancel' h]⟩

lemma le_length_E (c : Bool) (v : List Bool) : v.length ≤ (E c v).length := by
  rw [length_E_count,length_count]; omega

/-- One step of Lemma 1.1. At a locked step the parity of the cut is the colour of the framed
expansion that lies in Y⁺. -/
theorem stay_step (fin : Finite (Ms FC.Yh)) {L : ℕ} (hL : ∀ Y : Ms FC.Yh, flip Y.1 ≠ Y.1 → ∀ v ∈ Lg Y.1, L ≤ v.length →
      ¬ Tgt.IsFactor (cw v)) (Y : Ms FC.Yh) (l : s+L ≤ e) (h : seg s e ∈ Lg Y.1) :
    seg (P s) (P e) ∈ Lg (plus fin Y).1 ∧
    (flip (plus fin Y).1 ≠ (plus fin Y).1 → ∀ c, E c (seg s e) ∈ Lg (plus fin Y).1 → c = s.bodd) := by
  have se : s ≤ e := by omega
  have big (c : Bool) : L ≤ (E c (seg s e)).length := by
    have := le_length_E c (seg s e)
    rw [length_seg] at this; omega
  have fac : Tgt.IsFactor (E s.bodd (seg s e)) := by
    rw [E_seg se]; exact factor_seg _ _ (P_mono se)
  have par : flip (plus fin Y).1 ≠ (plus fin Y).1 → ∀ c, E c (seg s e) ∈ Lg (plus fin Y).1 → c = s.bodd := by
    intro t c hc
    by_contra q
    refine hL _ t _ hc (big c) ?_
    have : cw (E c (seg s e)) = E s.bodd (seg s e) := by
      rw [cw,← E_not_map]; congr 1
      revert q; cases c <;> cases s.bodd <;> simp
    rw [this]; exact fac
  refine ⟨?_,par⟩
  rw [← der_plus fin Y] at h
  obtain ⟨c,hc⟩ := (Lg_DD (fun x hx => (dc_base BY).noTri x ((plus fin Y).2.1 hx)) (plus fin Y).2.2.inv).1 h
  have hc := Lg_infix (E_in_Fr c _) hc
  rw [← E_seg se]
  by_cases t : flip (plus fin Y).1 = (plus fin Y).1
  · by_cases q : c = s.bodd
    · exact q ▸ hc
    · rw [← t,Lg_flip,cw,← E_not_map]
      rwa [show (!s.bodd) = c by revert q; cases c <;> cases s.bodd <;> simp]
  · exact par t c hc ▸ hc

lemma P_step_ge (h : s ≤ e) : P s+(e-s) ≤ P e := by
  have := PL.P_add_le s (e-s)
  rwa [Nat.add_sub_cancel' h] at this

/-- Lemma 1.1 (stays). -/
theorem stays (fin : Finite (Ms FC.Yh)) : ∃ L, ∀ (Y : Ms FC.Yh) (s e : ℕ), s+L ≤ e → seg s e ∈ Lg Y.1 →
    (∀ n, seg (P^[n] s) (P^[n] e) ∈ Lg ((plus fin)^[n] Y).1) ∧
    (flip (plus fin Y).1 ≠ (plus fin Y).1 → ∀ s' e', s'+L ≤ e' → seg s' e' = seg s e →
      s'.bodd = s.bodd) := by
  obtain ⟨L,hL⟩ := apart_all fin
  refine ⟨L,fun Y s e l h => ⟨fun n => ?_,fun t s' e' l' q => ?_⟩⟩
  · suffices H : P^[n] s+L ≤ P^[n] e ∧ seg (P^[n] s) (P^[n] e) ∈ Lg ((plus fin)^[n] Y).1 from H.2
    induction n with
    | zero => exact ⟨l,h⟩
    | succ n ih =>
      simp only [iterate_succ_apply']
      have := P_step_ge (show P^[n] s ≤ P^[n] e by omega)
      exact ⟨by omega,(stay_step fin hL _ ih.1 ih.2).1⟩
  · have a := (stay_step fin hL Y l' (q ▸ h)).1
    rw [← E_seg (by omega),q] at a
    exact (stay_step fin hL Y l h).2 t _ a

/-- Remark 1.2: every long factor of K contains a word of length L of some member. -/
theorem visits (L : ℕ) : ∃ G, ∀ a, ∃ i ≥ a, i+L ≤ a+G ∧ ∃ Y : Ms FC.Yh, seg i (i+L) ∈ Lg Y.1 := by
  by_contra! H
  obtain ⟨A,hA,hw⟩ := limit_min (fun w => Tgt.IsFactor w ∧
      ∀ u, u <:+: w → u.length = L → ∀ Y : Ms FC.Yh, u ∉ Lg Y.1)
    (fun u v i hv => ⟨isFactor_infix i hv.1,fun r hr => hv.2 r (hr.trans i)⟩) fun n => by
      obtain ⟨a,ha⟩ := H n
      refine ⟨seg a (a+n),⟨factor_seg _ _ (by omega),?_⟩,by rw [length_seg]; omega⟩
      rintro u ⟨p,q,r⟩ hu Y hY
      have len := congrArg List.length r
      simp only [length_append,length_seg] at len
      have e := (FC.seg_split (p := a) (A := p) (u := u) (B := q)
        (by rw [r,length_seg,Nat.add_sub_cancel_left])).1
      rw [hu] at e
      exact ha (a+p.length) (by omega) (by omega) Y (e ▸ hY)
  obtain ⟨w,h,l⟩ := some_word hA.ne L
  exact (hw w h).2 w (infix_refl w) l ⟨A,fun x hx =>
    mem_Yh_iff.2 fun a n => (hw _ (wd_mem_Lg hx a n)).1,hA⟩ h

end Kol.FS
#print axioms Kol.FS.stays
#print axioms Kol.FS.visits
