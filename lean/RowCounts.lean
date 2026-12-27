import RowCore
import MarkedEnds

/-! row-counts: finite words, words occurring once, and disjoint failures in a row. -/
namespace Kol.Pairs
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR Finset Filter
variable {a b c x y z r q n m N t i j k : ℕ}

/-- Windows around images stopped by their own widths. -/
theorem windows {Bad F : ℕ → ℕ → Prop} {f g : ℕ → ℕ}
    (mono : ∀ x z x' z', Bad x z → x' ≤ x → z ≤ z' → Bad x' z')
    (h : Spaced F (Kol.u i) (Kol.u (i+1)) m f g)
    (high : ∀ q < m, ∃ T, ∀ t ≥ T, Bad (left^[t] (f q)) (right^[t] (g q))) :
    ∃ N, ∀ n ≥ N, ∃ T : Finset ℕ, (m-1)*(n/8) ≤ T.card ∧ ∀ s ∈ T, Bad s (s+n) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | mp
  · exact ⟨0,fun n _ => ⟨∅,by simp,by simp⟩⟩
  have three (q) (hq : q < m) : 3 ≤ f q := by have := h.lo q hq; omega
  choose! T hT using high
  let N := 16+∑ q ∈ range m, (8*width (f q) (g q) (T q)+1)
  refine ⟨N,fun n hn => ?_⟩
  have big (q) (hq : q < m) : 8*width (f q) (g q) (T q) < n := by
    have := single_le_sum (f := fun q => 8*width (f q) (g q) (T q)+1)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr hq)
    unfold N at hn; omega
  have st (q) (hq : q < m) := stopping (three q hq) (h.lt q hq) (T q) n (big q hq)
  choose! d dT dl du using st
  let A (q : ℕ) := left^[d q] (f q)
  let B (q : ℕ) := right^[d q] (g q)
  have dis (q) (hq : q < m) (s) (hs : s < m) (ne : q ≠ s) : B q ≤ A s ∨ B s ≤ A q :=
    h.disjoint hq hs (by rintro ⟨e,_⟩; exact ne e)
  have wid (q) (hq : q < m) : n ≤ 8*(B q-A q) ∧ 4*(B q-A q) ≤ n+8 := ⟨dl q hq,du q hq⟩
  obtain ⟨o,om,least⟩ := exists_min_image (range m) A ⟨0,mem_range.mpr mp⟩
  let I := (range m).erase o ×ˢ range (n/8)
  have room (q) (hq : q ∈ (range m).erase o) : n/8 ≤ A q := by
    obtain ⟨ne,l⟩ := mem_erase.mp hq
    have := least q l
    have hq' := mem_range.mp l
    have ho := mem_range.mp om
    have := wid q hq'
    have := wid o ho
    have := dis q hq' o ho ne
    omega
  have inj : Set.InjOn (fun p : ℕ × ℕ => A p.1-p.2) (I : Set (ℕ × ℕ)) := by
    rintro ⟨q,v⟩ hp ⟨s,w⟩ hr e
    obtain ⟨hq,hv⟩ := mem_product.mp (mem_coe.mp hp)
    obtain ⟨hs,hw⟩ := mem_product.mp (mem_coe.mp hr)
    have a := room q hq
    have b := room s hs
    have hq' := mem_range.mp (mem_erase.mp hq).2
    have hs' := mem_range.mp (mem_erase.mp hs).2
    have hv := mem_range.mp hv
    have hw := mem_range.mp hw
    simp only at e hv hw
    by_cases ne : q = s
    · subst ne
      exact Prod.ext rfl (by simp only; omega)
    have := dis q hq' s hs' ne
    have := wid q hq'
    have := wid s hs'
    omega
  refine ⟨I.image (fun p => A p.1-p.2),?_,?_⟩
  · rw [card_image_of_injOn inj]
    unfold I
    rw [card_product,card_erase_of_mem om,card_range,card_range]
  · intro s hs
    obtain ⟨⟨q,v⟩,hp,rfl⟩ := mem_image.mp hs
    obtain ⟨hq,hv⟩ := mem_product.mp hp
    have hq' := mem_range.mp (mem_erase.mp hq).2
    have := room q hq
    have := wid q hq'
    have hv := mem_range.mp hv
    simp only at hv ⊢
    have : 16 ≤ n := by unfold N at hn; omega
    exact mono _ _ _ _ (hT q hq' (d q) (dT q hq')) (Nat.sub_le _ _) (by
      show B q ≤ A q-v+n
      omega)

/-- F(n), the number of distinct length-n words occurring only finitely often. -/
noncomputable def F (n : ℕ) := (FinWords n).ncard

def OneWords (n : ℕ) : Set (List Bool) := {w | ∃! x, seg x (x+n) = w}
/-- U(n), the number of length-n words with exactly one occurrence. -/
noncomputable def U (n : ℕ) := (OneWords n).ncard

lemma words_finite (n : ℕ) {S : Set (List Bool)} (h : ∀ w ∈ S, ∃ x, seg x (x+n) = w) :
    S.Finite := by
  apply (List.finite_length_eq Bool n).subset
  intro w hw
  obtain ⟨x,rfl⟩ := h w hw
  simp [length_seg]

lemma count_F (n : ℕ) (T : Finset ℕ) (h : ∀ s ∈ T, ¬ Hit 0 s (s+n)) : T.card ≤ F n := by
  have b := last_bij n
  have h : (T : Set ℕ) ⊆ {x | LastStart n x} := fun s hs => h s hs
  rw [← Set.ncard_coe_finset,← (Set.InjOn.ncard_image (b.injOn.mono h))]
  exact Set.ncard_le_ncard ((Set.image_mono h).trans b.image_eq.subset)
    (words_finite n (S := FinWords n) fun w hw => hw.1)

def Single (a b : ℕ) := ∀ c, c ≠ a → ¬ At 0 a b c

lemma count_U (n : ℕ) (T : Finset ℕ) (h : ∀ s ∈ T, Single s (s+n)) : T.card ≤ U n := by
  have only {s y : ℕ} (hs : s ∈ T) (e : seg y (y+n) = seg s (s+n)) : y = s := by
    by_contra ne
    exact h s hs y ne ⟨by rwa [Nat.add_sub_cancel_left],rfl⟩
  have inj : Set.InjOn (fun x => seg x (x+n)) (T : Set ℕ) := fun s hs t ht e =>
    only (mem_coe.mp ht) e
  rw [← Set.ncard_coe_finset,← inj.ncard_image]
  apply Set.ncard_le_ncard _ (words_finite n (S := OneWords n) fun w hw => hw.exists)
  rintro w ⟨s,hs,rfl⟩
  exact ⟨s,rfl,fun y e => only (mem_coe.mp hs) e⟩

/-- The two failures. No supply, or no other marked copy at some precision. -/
def NoLater (a b : ℕ) := ¬ Supply a b
def NoOther (a b : ℕ) := ∃ r, ∀ c, c ≠ a → ¬ At r a b c

lemma noOther_iff : NoOther a b ↔ ¬ Other a b := by
  unfold NoOther Other
  push Not
  rfl

/-- The eventual lower bounds behind both row estimates. -/
theorem later_growth {S : Finset (ℕ × ℕ)} (hi : 1 ≤ i)
    (h : Family NoLater (Kol.u i) (Kol.u (i+1)) S) :
    ∃ m, S.card ≤ 7*m+12 ∧ ∀ᶠ n in atTop, (m-1)*(n/8) ≤ F n := by
  obtain ⟨m,f,g,le,s⟩ := h.spaced
  have := row_two hi
  obtain ⟨N,w⟩ := windows (Bad := fun x z => x ≤ z ∧ ¬ Hit 0 x z)
    (fun x z x' z' p l u => ⟨by have := p.1; omega,fun q => p.2 (q.sub l p.1 u)⟩) s (by
      intro q hq
      obtain ⟨T,p⟩ := no_hit (s.lt q hq).le (s.bad q hq)
      exact ⟨T,fun t l => ⟨pads_le (s.lt q hq).le t,by
        rw [full_test (by have := s.lo q hq; omega) (s.lt q hq).le,Nat.zero_add]
        exact p t l⟩⟩)
  refine ⟨m,le,eventually_atTop.mpr ⟨N,fun n hn => ?_⟩⟩
  obtain ⟨T,c,p⟩ := w n hn
  exact c.trans (count_F n T fun s hs => (p s hs).2)

theorem other_growth {S : Finset (ℕ × ℕ)} (hi : 1 ≤ i)
    (h : Family NoOther (Kol.u i) (Kol.u (i+1)) S) :
    ∃ m, S.card ≤ 7*m+12 ∧ ∀ᶠ n in atTop, (m-1)*(n/8) ≤ U n := by
  obtain ⟨m,f,g,le,s⟩ := h.spaced
  have := row_two hi
  obtain ⟨N,w⟩ := windows (Bad := fun x z => x ≤ z ∧ Single x z)
    (fun x z x' z' p l u => ⟨by have := p.1; omega,fun c ne q =>
      p.2 (c+(x-x')) (by omega) (q.sub l p.1 u)⟩) s (by
      intro q hq
      obtain ⟨T,p⟩ := s.bad q hq
      have q3 : 3 ≤ f q := by have := s.lo q hq; omega
      refine ⟨T+1,fun t l => ⟨pads_le (s.lt q hq).le t,fun c ne v => ?_⟩⟩
      obtain ⟨d,_,e,g⟩ := full_at q3 (s.lt q hq).le t 0 (Or.inr (by omega)) v
      exact p d (by rintro rfl; exact ne e.symm) (g.weaken (by omega)))
  refine ⟨m,le,eventually_atTop.mpr ⟨N,fun n hn => ?_⟩⟩
  obtain ⟨T,c,p⟩ := w n hn
  exact c.trans (count_U n T fun s hs => (p s hs).2)

/-- A finite lower limit bounds m. -/
lemma limit_bound {H : ℕ → ℕ} {L : NNReal} (m : ℕ)
    (h : liminf (fun n : ℕ => (H n : ENNReal)/n) atTop = L)
    (g : ∀ᶠ n in atTop, (m-1)*(n/8) ≤ H n) : (m : ℝ) ≤ 8*L+1 := by
  by_contra! l
  have m1 : 1 ≤ m := by
    by_contra! z
    have : (m : ℝ) = 0 := by exact_mod_cast (show m = 0 by omega)
    have := L.2
    have : (0 : ℝ) ≤ L := this
    linarith
  obtain ⟨c,lc,cu⟩ : ∃ c : NNReal, L < c ∧ 8*(c : ℝ)+1 < m := by
    let e : ℝ := (m-1-8*L)/16
    have e0 : 0 < e := by unfold e; linarith
    refine ⟨L+⟨e,e0.le⟩,?_,?_⟩
    · exact lt_add_of_pos_right _ (by exact_mod_cast e0)
    · show 8*((L : ℝ)+e)+1 < m
      unfold e; linarith
  have f := frequently_lt_of_liminf_lt (b := (c : ENNReal)) (by isBoundedDefault)
    (by rw [h]; exact_mod_cast lc)
  let d : ℝ := m-1-8*c
  have d0 : 0 < d := by unfold d; linarith
  obtain ⟨M,hM⟩ := exists_nat_gt (7*(m : ℝ)/d)
  obtain ⟨n,⟨hn,gn⟩,hmn⟩ := (f.and_eventually (g.and (eventually_ge_atTop (M+1)))).exists.imp
    fun n h => (⟨⟨h.1,h.2.1⟩,h.2.2⟩ : (_ ∧ _) ∧ _)
  have npos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hr : (H n : ℝ) < c*n := by
    have ne : (n : ENNReal) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [ENNReal.div_lt_iff (Or.inl ne) (Or.inl (ENNReal.natCast_ne_top n))] at hn
    have : (H n : NNReal) < c*n := by exact_mod_cast hn
    exact_mod_cast this
  have gr : ((m : ℝ)-1)*((n/8 : ℕ) : ℝ) ≤ H n := by
    have : (((m-1)*(n/8) : ℕ) : ℝ) ≤ H n := by exact_mod_cast gn
    rwa [Nat.cast_mul,Nat.cast_sub m1,Nat.cast_one] at this
  have fl : (n : ℝ) ≤ 8*((n/8 : ℕ) : ℝ)+7 := by exact_mod_cast (show n ≤ 8*(n/8)+7 by omega)
  have big : 7*(m : ℝ) < d*n := by
    have : 7*(m : ℝ)/d < n := hM.trans (by exact_mod_cast (show M < n by omega))
    rw [div_lt_iff₀ d0] at this
    linarith
  have m1r : (1 : ℝ) ≤ m := by exact_mod_cast m1
  have : ((m : ℝ)-1)*n ≤ ((m : ℝ)-1)*(8*((n/8 : ℕ) : ℝ)+7) :=
    mul_le_mul_of_nonneg_left fl (by linarith)
  unfold d at big
  nlinarith

/-- The row bound for F, in every row. -/
theorem row_later {L : NNReal} (h : liminf (fun n : ℕ => (F n : ENNReal)/n) atTop = L)
    (i : ℕ) {S : Finset (ℕ × ℕ)} (s : Family NoLater (Kol.u i) (Kol.u (i+1)) S) :
    (S.card : ℝ) ≤ 7*(8*L+1)+12 := by
  have pos : (0 : ℝ) ≤ L := L.2
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have : (S.card : ℝ) ≤ 12 := by exact_mod_cast first_row s
    linarith
  obtain ⟨m,le,g⟩ := later_growth hi s
  have := limit_bound m h g
  have : (S.card : ℝ) ≤ 7*m+12 := by exact_mod_cast le
  linarith

/-- The row bound for U, in every row. -/
theorem row_other {L : NNReal} (h : liminf (fun n : ℕ => (U n : ENNReal)/n) atTop = L)
    (i : ℕ) {S : Finset (ℕ × ℕ)} (s : Family NoOther (Kol.u i) (Kol.u (i+1)) S) :
    (S.card : ℝ) ≤ 7*(8*L+1)+12 := by
  have pos : (0 : ℝ) ≤ L := L.2
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have : (S.card : ℝ) ≤ 12 := by exact_mod_cast first_row s
    linarith
  obtain ⟨m,le,g⟩ := other_growth hi s
  have := limit_bound m h g
  have : (S.card : ℝ) ≤ 7*m+12 := by exact_mod_cast le
  linarith

/-- Deletion in the F version. Each remaining stretch has supply at its original place. -/
theorem delete_later {L : NNReal} (h : liminf (fun n : ℕ => (F n : ENNReal)/n) atTop = L)
    (i : ℕ) : ∃ D ⊆ Ioc (Kol.u i) (Kol.u (i+1)), (D.card : ℝ) ≤ 7*(8*L+1)+12 ∧
      ∀ x z, Kol.u i ≤ x → x < z → z ≤ Kol.u (i+1) → (∀ d ∈ D, d ≤ x ∨ z < d) → Supply x z := by
  obtain ⟨D,S,s,c,sub,p⟩ := greedy NoLater (Kol.u i) (Kol.u (i+1))
  exact ⟨D,sub,by rw [c]; exact row_later h i s,fun x z a b e d => not_not.mp (p x z a b e d)⟩

theorem delete_other {L : NNReal} (h : liminf (fun n : ℕ => (U n : ENNReal)/n) atTop = L)
    (i : ℕ) : ∃ D ⊆ Ioc (Kol.u i) (Kol.u (i+1)), (D.card : ℝ) ≤ 7*(8*L+1)+12 ∧
      ∀ x z, Kol.u i ≤ x → x < z → z ≤ Kol.u (i+1) → (∀ d ∈ D, d ≤ x ∨ z < d) → Other x z := by
  obtain ⟨D,S,s,c,sub,p⟩ := greedy NoOther (Kol.u i) (Kol.u (i+1))
  exact ⟨D,sub,by rw [c]; exact row_other h i s,fun x z a b e d => by
    have := p x z a b e d
    rwa [noOther_iff,not_not] at this⟩

/-! Divergence when no site from 5 onwards has supply. -/

lemma empty_none (hs : ∀ a ≥ 4, ¬ Supply a (a+1)) (hx : 3 ≤ x) : ¬ Supply x x := by
  intro h
  have g := left_grows hx
  have := le_P x
  apply hs (left x) (by omega)
  apply (hit_supply (by omega)).mp
  intro r
  exact ((hit_pad (by omega) le_rfl).mpr ((hit_supply le_rfl).mpr h (r+1))).sub le_rfl
    (by omega) (by unfold left right; omega)

lemma sites_other (hs : ∀ a ≥ 4, ¬ Supply a (a+1)) (ha : 4 ≤ a) : NoOther a (a+1) := by
  rw [noOther_iff]
  intro o
  have A := empty_none hs (le_refl 3)
  have no := hs a ha
  obtain ⟨R,M,f⟩ := finite_full (Nat.le_succ a) (fun s => no s.forward)
  obtain ⟨T,g⟩ := no_hit (Nat.le_succ a) no
  obtain ⟨c,ne,p⟩ := o (R+T)
  have full := (f c (p.weaken (by omega))).2
  rcases Nat.lt_or_gt_of_ne ne with l | l
  · have c4 := full.late A ha
    have back := full.symm (Nat.le_succ a)
    rw [show a.succ-a = 1 by omega] at back
    exact hs c c4 ((hit_supply (Nat.le_succ c)).mp fun r => ⟨a,l,back r⟩)
  · exact g T le_rfl ⟨c,l,full T⟩

lemma singles {G : ℕ → ℕ → Prop} (hG : ∀ a ≥ 4, G a (a+1)) (M : ℕ) :
    ∃ i ≥ 1, ∃ S, Family G (Kol.u i) (Kol.u (i+1)) S ∧ M ≤ S.card := by
  classical
  let i := 3*M+4
  have hi := u_ge i
  have e : Kol.u (i+1) = P (Kol.u i) := Function.iterate_succ_apply' _ _ _
  have g := P_extra (Kol.u i)
  let S := (Ico (Kol.u i) (Kol.u (i+1))).image fun a => (a,a+1)
  have mem {p} (h : p ∈ S) : p.2 = p.1+1 ∧ Kol.u i ≤ p.1 ∧ p.1 < Kol.u (i+1) := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact ⟨rfl,mem_Ico.mp ha⟩
  refine ⟨i,by omega,S,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · intro p h; have := mem h; omega
  · intro p h; exact (mem h).2.1
  · intro p h; have := mem h; omega
  · intro p h
    have := mem h
    rw [this.1]
    exact hG p.1 (by omega)
  · intro p h q h' ne
    have a := mem h
    have b := mem h'
    have : p.1 ≠ q.1 := fun e => ne (Prod.ext e (by omega))
    omega
  · unfold S
    rw [card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1),Nat.card_Ico]
    omega

lemma diverges {H : ℕ → ℕ} (h : ∀ M : ℕ, ∃ m ≥ M, ∀ᶠ n in atTop, (m-1)*(n/8) ≤ H n) :
    Tendsto (fun n : ℕ => (H n : ℝ)/n) atTop atTop := by
  rw [tendsto_atTop]
  intro C
  obtain ⟨D,hD⟩ := exists_nat_gt (16*C)
  obtain ⟨m,hm,g⟩ := h (D+1)
  filter_upwards [g,eventually_ge_atTop 14] with n gn hn
  have npos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [le_div_iff₀ npos]
  have a : D*n ≤ 16*H n := by
    have : D*(n/8) ≤ (m-1)*(n/8) := Nat.mul_le_mul_right _ (by omega)
    have : D*n ≤ D*(16*(n/8)) := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  have a' : (D : ℝ)*n ≤ 16*H n := by exact_mod_cast a
  nlinarith

/-- If no site from 5 onwards has supply, both ratios tend to infinity. -/
theorem divergence (hs : ∀ a ≥ 4, ¬ Supply a (a+1)) :
    Tendsto (fun n : ℕ => (F n : ℝ)/n) atTop atTop ∧
    Tendsto (fun n : ℕ => (U n : ℝ)/n) atTop atTop := by
  constructor
  · apply diverges
    intro M
    obtain ⟨i,hi,S,s,c⟩ := singles (G := NoLater) hs (7*M+12)
    obtain ⟨m,le,g⟩ := later_growth hi s
    exact ⟨m,by omega,g⟩
  · apply diverges
    intro M
    obtain ⟨i,hi,S,s,c⟩ := singles (G := NoOther) (fun a ha => sites_other hs ha) (7*M+12)
    obtain ⟨m,le,g⟩ := other_growth hi s
    exact ⟨m,by omega,g⟩

#print axioms row_later
#print axioms row_other
#print axioms delete_later
#print axioms delete_other
#print axioms divergence
end Kol.Pairs
