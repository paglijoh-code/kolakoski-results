import ChFam
import ChFour
import FinStay

/-! finitely-many-subsystems, section 5.4: if X_K has finitely many minimal subsystems, their
languages form such a family. -/
namespace Kol.CH
open List Set TT TZ OM FG DZ Function Filter Topology
open Kol.ReturnGaps Kol.CX Kol.FS
variable {p i n L : ℕ} {A : ℕ → Set (List Bool)}

lemma Chain.weaken {M : ℕ} (H : Chain A p L) (h : L ≤ M) : Chain A p M :=
  { H with two := fun i => (H.two i).imp id fun q e w l => q e w (h.trans l) }

variable (fin : Finite (Ms FC.Yh))

/-- The members Y, Y⁺, Y⁺⁺, … -/
noncomputable def later (Y : Ms FC.Yh) (i : ℕ) : Set (ℤ → Bool) := ((plus fin)^[i] Y).1

/-- One period for all cycles. -/
noncomputable def turns : ℕ := orderOf (step fin)⁻¹

lemma turns_pos : 0 < turns fin := by
  have := fin
  exact orderOf_pos _

lemma later_cyc (Y : Ms FC.Yh) : Cyc (later fin Y) (turns fin) where
  min i := ((plus fin)^[i] Y).2.2
  sub i := ((plus fin)^[i] Y).2.1.trans Yh_sub_Xs
  der i := by unfold later; rw [iterate_succ_apply']; exact der_plus fin _
  per i := by
    unfold later
    rw [iterate_add_apply]
    have : (plus fin)^[turns fin] Y = Y := by
      change (⇑(step fin)⁻¹)^[turns fin] Y = Y
      rw [Equiv.Perm.iterate_eq_pow,turns,pow_orderOf_eq_one]; rfl
    rw [this]
  pos := turns_pos fin

/-- The claim of section 5.4. -/
lemma pads_stay {L : ℕ} (hL : ∀ Y : Ms FC.Yh, flip Y.1 ≠ Y.1 → ∀ v ∈ Lg Y.1, L ≤ v.length →
      ¬ Tgt.IsFactor (cw v)) (Y : Ms FC.Yh) {s e : ℕ} (hs : 2 ≤ s) (l : s+L ≤ e)
    (h : seg s e ∈ Lg Y.1) : seg (left s) (right e) ∈ Lg (plus fin Y).1 := by
  have se : s ≤ e := by omega
  obtain ⟨-,st⟩ := stay_step fin hL Y l h
  have h' := h
  rw [← der_plus fin Y] at h'
  obtain ⟨c,hc⟩ := (Lg_DD (fun x hx => noTri_of_mem_Xs (Yh_sub_Xs ((plus fin Y).2.1 hx)))
    (plus fin Y).2.2.inv).1 h'
  have good : Fr s.bodd (seg s e) ∈ Lg (plus fin Y).1 := by
    by_cases f : flip (plus fin Y).1 = (plus fin Y).1
    · by_cases q : c = s.bodd
      · exact q ▸ hc
      · rw [← f,Lg_flip,cw_Fr]
        rwa [show (!s.bodd) = c by revert q; cases c <;> cases s.bodd <;> simp]
    · exact st f c (Lg_infix (E_in_Fr c _) hc) ▸ hc
  have e1 : (s.bodd ^^ (seg s e).length.bodd) = e.bodd := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le se
    rw [length_seg,Nat.add_sub_cancel_left,Nat.bodd_add]
  rw [pad_seg (by omega) se,k_P,← e1,← Fr_Pd]
  exact good

/-- Every long factor of K contains a prescribed word of some member. -/
lemma covers (w : Ms FC.Yh → List Bool) (hw : ∀ Y, w Y ∈ Lg Y.1) :
    ∃ N, ∀ v, (∃ a, Occ v a) → N ≤ v.length → ∃ Y, w Y <:+: v := by
  by_contra! H
  obtain ⟨A,hA,q⟩ := limit_min (fun v => Tgt.IsFactor v ∧ ∀ Y, ¬ w Y <:+: v)
    (fun u v i hv => ⟨isFactor_infix i hv.1,fun Y h => hv.2 Y (h.trans i)⟩) fun n => by
      obtain ⟨v,o,l,h⟩ := H n
      exact ⟨v,⟨o,h⟩,l⟩
  have sub : A ⊆ FC.Yh := fun x hx =>
    mem_Yh_iff.2 fun a n => (q _ (wd_mem_Lg hx a n)).1
  exact (q _ (hw ⟨A,sub,hA⟩)).2 ⟨A,sub,hA⟩ infix_rfl

theorem family : ∃ L, Fam (fun Y : Ms FC.Yh => fun i => Lg (later fin Y i)) (fun _ => turns fin) L := by
  have := fin
  have := Fintype.ofFinite (Ms FC.Yh)
  obtain ⟨L0,h0⟩ := apart_all fin
  choose m hm using fun Y : Ms FC.Yh => (later_cyc fin Y).chain
  refine ⟨L0+∑ Y, m Y,fun Y => ?_,fun w hw => covers w hw⟩
  have le : m Y ≤ ∑ Y, m Y := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ Y)
  refine { (hm Y).weaken (le.trans (Nat.le_add_left _ L0)) with
    late := fun i s e hs l h => ?_
    occ := fun i w h => ?_ }
  · have := pads_stay fin h0 ((plus fin)^[i] Y) hs (by omega) h
    unfold later
    rwa [iterate_succ_apply']
  · have := Lg_mono ((plus fin)^[i] Y).2.1 h
    exact Lg_Yh this

end Kol.CH
#print axioms Kol.CH.family
