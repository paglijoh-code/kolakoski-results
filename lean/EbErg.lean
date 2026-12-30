import EbSkew

/-! equal-types-phases, Lemma 3: the components of the skew product are ergodic. -/
namespace Kol.Eb
open Kol.TT Kol.TZ Kol.FG Kol.FL Set MeasureTheory Filter Topology
variable {η : Law} {q m : ℕ} {h : m ≤ q} {g : (ℤ → Bool) → ZMod (2^q)} {κ : ZMod (2^q)}

/-- The shifts that keep a set of residues. -/
def stab (T : ZMod (2^q) → Bool) : AddSubgroup (ZMod (2^q)) where
  carrier := {c | ∀ a, T (a+c) = T a}
  zero_mem' := fun a => by rw [add_zero]
  add_mem' := fun {c d} hc hd a => by rw [← add_assoc]; exact (hd (a+c)).trans (hc a)
  neg_mem' := fun {c} hc a => by
    have := hc (a+-c)
    rw [neg_add_cancel_right] at this
    exact this.symm

lemma mem_stab {T : ZMod (2^q) → Bool} {c : ZMod (2^q)} : c ∈ stab T ↔ ∀ a, T (a+c) = T a := Iff.rfl

lemma red_self (a : ZMod (2^q)) (e : red le_rfl a = 0) : a = 0 := by
  rw [red_eq,ZMod.natCast_zmod_val] at e; exact e

/-- A measurable field of sets of residues that moves with r along an ergodic law is, up to a
measurable shift, one set, and this set is invariant under 2^m if there is no transfer mod 2^(m+1). -/
lemma field (k : Gd η) (mx : m = q ∨ ¬ Tf η (m+1)) {F : (ℤ → Bool) → ZMod (2^q) → Bool} (mF : Measurable F)
    (e : ∀ᵐ x ∂η, ∀ a, F (zsh 1 x) (a+rr q x) = F x a) :
    (∀ᵐ x ∂η, ∀ a, F x a = false) ∨
      ∀ᵐ x ∂η, (∃ a, F x a = true) ∧ ∀ a, ∀ c ∈ Ke h, F x (a+c) = F x a := by
  classical
  have := MX.prob k.1
  obtain ⟨T,hT⟩ : ∃ T, η (F ⁻¹' {T}) ≠ 0 := by
    by_contra c
    push Not at c
    have := measure_iUnion_null c
    rw [← preimage_iUnion,iUnion_of_singleton,preimage_univ,measure_univ] at this
    exact one_ne_zero this
  let R : (ZMod (2^q) → Bool) → ZMod (2^q) → Prop := fun U t => ∀ a, U a = T (a-t)
  let o : (ZMod (2^q) → Bool) → Bool := fun U => decide (∃ t, R U t)
  have mo : Measurable fun x => o (F x) := (Measurable.of_discrete (f := o)).comp mF
  obtain ⟨c,hc⟩ := inv_const k.2 mo (by
    filter_upwards [e] with x a
    refine decide_eq_decide.2 ⟨fun ⟨t,ht⟩ => ⟨t-rr q x,fun b => ?_⟩,fun ⟨t,ht⟩ => ⟨t+rr q x,fun b => ?_⟩⟩
    · rw [← a b,ht]; congr 1; ring
    · have := a (b-rr q x)
      rw [sub_add_cancel] at this
      rw [this,ht]; congr 1; ring)
  have O : ∀ᵐ x ∂η, ∃ t, R (F x) t := by
    cases c
    · refine absurd ?_ hT
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hc] with x a b
      have b : F x = T := b
      exact of_decide_eq_false a ⟨0,fun d => by rw [b,sub_zero]⟩
    · filter_upwards [hc] with x a using of_decide_eq_true a
  let τ : (ZMod (2^q) → Bool) → ZMod (2^q) := fun U => if j : ∃ t, R U t then j.choose else 0
  have hτ : ∀ {U}, (∃ t, R U t) → R U (τ U) := fun {U} j => by
    change R U (if j : ∃ t, R U t then j.choose else 0)
    rw [dite_eq_left j]; exact j.choose_spec
  have O' : ∀ᵐ x ∂η, ∃ t, R (F (zsh 1 x)) t := (mp_zsh k.1 1).quasiMeasurePreserving.ae O
  have st : ∀ᵐ x ∂η, τ (F (zsh 1 x))-τ (F x)-rr q x ∈ stab T := by
    filter_upwards [O,O',e] with x a b c d
    have a1 := hτ a (d+τ (F (zsh 1 x))-rr q x)
    have b1 := hτ b (d+τ (F (zsh 1 x)))
    have c1 := c (d+τ (F (zsh 1 x))-rr q x)
    rw [sub_add_cancel,b1,a1,add_sub_cancel_right] at c1
    rw [c1]; congr 1; ring
  have le : Ke h ≤ stab T := by
    rcases mx with rfl | mx
    · intro c hc
      rw [red_self c (mem_Ke.1 hc)]; exact zero_mem _
    · rcases h.eq_or_lt with rfl | l
      · intro c hc
        rw [red_self c (mem_Ke.1 hc)]; exact zero_mem _
      · refine (chain l (stab T)).resolve_right fun s => mx ⟨fun x => red (m := m+1) l (τ (F x)),
          (Measurable.of_discrete (f := fun U => red (m := m+1) l (τ U))).comp mF,?_⟩
        filter_upwards [st] with x a
        have := mem_Ke.1 (s a)
        rw [map_sub,map_sub,red_rr,sub_sub,sub_eq_zero] at this
        exact this
  by_cases z : ∀ a, T a = false
  · left
    filter_upwards [O] with x ⟨t,ht⟩ a
    rw [ht,z]
  · right
    push Not at z
    obtain ⟨a,ha⟩ := z
    filter_upwards [O] with x ⟨t,ht⟩
    refine ⟨⟨a+t,by rw [ht,add_sub_cancel_right]; simpa using ha⟩,fun b c hc => ?_⟩
    rw [ht,ht,← le hc (b-t)]; congr 1; ring

/-- **Lemma 3.** If m is the largest j ≤ q for which there is a transfer modulo 2^j, the laws `Co` are
ergodic for the skew product. -/
theorem lemma_three (k : Gd η) (mx : m = q ∨ ¬ Tf η (m+1)) (mg : Measurable g)
    (e : ∀ᵐ x ∂η, red h (g x+rr q x-g (zsh 1 x)) = 0) : Ergodic (St q) (Co η h g κ) := by
  classical
  have := MX.prob k.1
  refine erg_mk (Co_mp k.2.toMeasurePreserving mg e) fun S hS hi => ?_
  let F : (ℤ → Bool) → ZMod (2^q) → Bool := fun x a => decide (red h (a-(g x+κ)) = 0 ∧ (x,a) ∈ S)
  have mF : Measurable F := measurable_pi_iff.2 fun a => by
    refine measurable_to_bool ?_
    have : (fun x => F x a) ⁻¹' {true} =
        (g ⁻¹' {b | red h (a-(b+κ)) = 0}) ∩ (fun x => (x,a)) ⁻¹' S := by
      ext x; exact decide_eq_true_iff
    rw [this]
    exact (mg .of_discrete).inter ((measurable_id.prodMk measurable_const) hS)
  have eF : ∀ᵐ x ∂η, ∀ a, F (zsh 1 x) (a+rr q x) = F x a := by
    filter_upwards [e] with x ex a
    refine decide_eq_decide.2 (and_congr ?_ ?_)
    · rw [show a+rr q x-(g (zsh 1 x)+κ) = a-(g x+κ)+(g x+rr q x-g (zsh 1 x)) by ring,map_add,ex,add_zero]
    · change (x,a) ∈ St q ⁻¹' S ↔ _
      rw [hi]
  rcases field (h := h) k mx mF eF with H | H
  · left
    rw [measure_eq_zero_iff_ae_notMem,Co_ae mg hS.compl]
    filter_upwards [H] with x a s c
    refine of_decide_eq_false (a (g x+κ+s)) ⟨?_,c⟩
    rw [add_sub_cancel_left]; exact mem_Ke.1 s.2
  · right
    rw [measure_eq_zero_iff_ae_notMem,Co_ae mg (by simpa using hS)]
    filter_upwards [H] with x ⟨⟨a,ha⟩,b⟩ s c
    have ha' : red h (a-(g x+κ)) = 0 := (of_decide_eq_true ha).1
    have := b a (g x+κ+s-a) (by
      rw [mem_Ke,show g x+κ+s-a = s-(a-(g x+κ)) by ring,map_sub,ha',mem_Ke.1 s.2,sub_zero])
    rw [ha,show a+(g x+κ+s-a) = g x+κ+s by ring] at this
    exact c (of_decide_eq_true this).2

#print axioms lemma_three
end Kol.Eb
