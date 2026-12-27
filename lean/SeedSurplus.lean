import SeedStrip

/-! Growing overlap of successive pads, and the zero-limit alternative. -/
namespace Kol.Seeds
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.RO Kol.FC
open Filter
variable {a w j t : ℕ}

lemma surplus (ha : 3 ≤ a) (h : ContactAt a w j) (le : j ≤ t) :
    left^[t+1] a + 2*(t-j) ≤ right^[t] (a+w) := by
  induction t, le using Nat.le_induction with
  | base => simpa [ContactAt] using h
  | succ i hi ih =>
    let x := left^[i+1] a
    let y := right^[i] (a+w)
    change x + 2*(i-j) ≤ y at ih
    have pos : a+(i+1) ≤ x := grows ha _
    have ge := le_P x
    have mon := P_mono (show x ≤ y by omega)
    have z := sub_le_P_sub x (y-x)
    rw [Nat.add_sub_of_le (by omega)] at z
    rw [Function.iterate_succ_apply' left (i+1),Function.iterate_succ_apply' right i]
    change P x - 1 + 2*(i+1-j) ≤ P y + 1
    omega

theorem wide_copies (pos : 0 < price) (L N : ℕ) :
    ∃ x, N ≤ x ∧ OftenExact x (P x+L-x) := by
  rw [← limit_fraction.limsup_eq,exact_test] at pos
  obtain ⟨a,w,j,ha,p,h⟩ := good_seed pos
  let i := j+L+N+1
  have le : j ≤ i := by unfold i; omega
  have q := surplus ha h le
  rw [Function.iterate_succ_apply'] at q
  change P (left^[i] a)-1+2*(i-j) ≤ _ at q
  have := grows ha i
  have b := le_P (left^[i] a)
  exact ⟨left^[i] a,by unfold i at *; omega,
    p.inside_pad ha i le_rfl (by omega) (by unfold i at *; omega)⟩

theorem all_late_widths (pos : 0 < price) (L : ℕ) : ∀ᶠ x in atTop, OftenExact x L := by
  rw [← limit_fraction.limsup_eq,exact_test] at pos
  obtain ⟨a,w,j,ha,p,h⟩ := good_seed pos
  filter_upwards [eventually_ge_atTop (left^[j+L] a)] with x hx
  have ex : ∃ i, j+L ≤ i ∧ x < left^[i+1] a :=
    ⟨x+j+L,by omega,by have := grows ha (x+j+L+1); omega⟩
  let i := Nat.find ex
  have hi : j+L ≤ i ∧ x < left^[i+1] a := Nat.find_spec ex
  have low : left^[i] a ≤ x := by
    rcases Nat.eq_or_lt_of_le hi.1 with eq|lt
    · rwa [← eq]
    by_contra! bad
    exact Nat.find_min ex (show i-1 < i by omega)
      ⟨by omega,by rwa [Nat.sub_add_cancel (by omega)]⟩
  have q := surplus ha h (show j ≤ i by omega)
  simpa using p.inside_pad ha i low (show x ≤ x+L by omega) (by omega)

lemma price_strip : 0 < price ↔ Strip := by rw [← limit_fraction.limsup_eq,strip_test]

lemma no_two (hz : price = 0) : ¬ ∃ x, 2 < x ∧ ∀ n, phs n x = phs n 2 := by
  rintro ⟨x,hx,e⟩
  have q : Twice 2 2 := by
    refine ⟨x-2,fun i => ⟨by omega,by simp [seg_self],?_⟩⟩
    rw [Nat.add_sub_of_le hx.le,e]
  have p := price_strip.mpr ⟨2,le_rfl,by rwa [show left 2 = 2 by decide]⟩
  exact (ne_of_gt p) hz

lemma opposite_pad {u : ℕ} (ha : 3 ≤ a) (au : a < u)
    (p : Match false t a (a+w) u (u+w)) (diff : phs (t+1) a ≠ phs (t+1) u) :
    (left^[t] a).bodd ≠ (left^[t] u).bodd := by
  induction t generalizing a u w with
  | zero =>
    intro e
    apply diff
    change a.bodd = u.bodd at e
    simp [e,phs]
  | succ t ih =>
    have h := p.pad (by omega) (by omega) (by omega) (by omega)
    have len := congrArg List.length h.word
    simp only [orient,Bool.false_eq_true,ite_false,length_seg] at len
    have inc : left a < left u := by
      have := P_lt_iff.mpr au
      have := le_P a
      unfold left; omega
    have bit : a.bodd = u.bodd := by
      have e : phs (t+1) u = phs (t+1) a := p.hist
      rw [phs_succ,phs_succ] at e
      exact (List.cons.inj e).1.symm
    have d : phs (t+1) (left a) ≠ phs (t+1) (left u) := by
      apply mt (lift_iff (l := 1) le_rfl (by unfold left; have := le_P a; omega)
        (by unfold left; have := le_P u; omega) bit
        (by unfold left; rw [SQ.k_pred_P (by omega),SQ.k_pred_P (by omega),bit]) (t+1)).mpr diff
    have ab := iter_order (show a ≤ a+w by omega) 1
    have uv := iter_order (show u ≤ u+w by omega) 1
    simp only [Function.iterate_one] at ab uv
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply]
    apply ih (w := right (a+w)-left a) (by have := left_grows ha; omega) inc _ d
    rwa [Nat.add_sub_of_le ab,show left u+(right (a+w)-left a) = right (u+w) by omega]

lemma disagreement (ha : 3 ≤ a) (hw : w ≤ 1) (hj : 1 ≤ j)
    {l r t : ℕ} (hc : Contact a w j l r t) (h : Repeats false a w)
    (no : ¬ OftenExact a w) (N : ℕ) :
    ∃ u i, a < u ∧ N ≤ i ∧ Match false i a (a+w) u (u+w) ∧
      phs (i+1) a ≠ phs (i+1) u := by
  obtain ⟨u,au,q⟩ := h N
  have ex : ∃ m, phs m a ≠ phs m u := by
    by_contra! all
    exact no (exact_nest (s := false) (fun m => ⟨q.word,(all m).symm⟩) au hc ha hw hj)
  let m := Nat.find ex
  have diff : phs m a ≠ phs m u := Nat.find_spec ex
  have low : N < m := by
    by_contra! bad
    exact diff (show phs m u = phs m a from (truncate q bad).hist).symm
  have same : phs (m-1) a = phs (m-1) u :=
    not_not.mp (Nat.find_min ex (show m-1 < m by omega))
  exact ⟨u,m-1,au,by omega,⟨q.word,same.symm⟩,by rwa [Nat.sub_add_cancel (by omega)]⟩

theorem opposite_strips (hz : price = 0) (h : AnySeed (Repeats false)) (N : ℕ) :
    ∃ x d, N ≤ x ∧ 0 < d ∧ seg x (P x) = seg (x+d) (P x+d) ∧ x.bodd ≠ (x+d).bodd := by
  have no : ¬ AnySeed OftenExact := by
    rw [← exact_test,limit_fraction.limsup_eq,hz]
    simp
  have choose : ∃ a w j, 3 ≤ a ∧ ContactAt a w j ∧ ∀ B, ∃ u i, a < u ∧ B ≤ i ∧
      Match false i a (a+w) u (u+w) ∧ phs (i+1) a ≠ phs (i+1) u := by
    unfold AnySeed at no
    push Not at no
    rcases h with h|h|h
    · exact ⟨9,0,12,by decide,contact_at contacts.2.1,disagreement (by decide)
        (by decide) (by decide) contacts.2.1 h no.1⟩
    · exact ⟨10,1,3,by decide,contact_at contacts.2.2.1,disagreement (by decide)
        (by decide) (by decide) contacts.2.2.1 h no.2.1⟩
    · exact ⟨11,1,4,by decide,contact_at contacts.2.2.2,disagreement (by decide)
        (by decide) (by decide) contacts.2.2.2 h no.2.2⟩
  obtain ⟨a,w,j,ha,hc,e⟩ := choose
  obtain ⟨u,i,au,big,q,diff⟩ := e (N+j+1)
  have ne := opposite_pad ha au q diff
  have len := surplus ha hc (show j ≤ i by omega)
  rw [Function.iterate_succ_apply'] at len
  change P (left^[i] a)-1+2*(i-j) ≤ _ at len
  have g := grows ha i
  have lt : left^[i] a < left^[i] u := by
    exact lt_of_le_of_ne (lm.iterate i au.le) (fun z => ne (congrArg Nat.bodd z))
  have eq : seg (left^[i] a) (right^[i] (a+w)) = seg (left^[i] u) (right^[i] (u+w)) :=
    (many q ha (by omega) (by omega) (by omega)).symm
  have z := congrArg List.length eq
  rw [length_seg,length_seg] at z
  have pa := le_P (left^[i] a)
  let d := left^[i] u-left^[i] a
  have shift : Shift 0 (left^[i] a) (right^[i] (a+w)) d := by
    constructor
    · unfold d; omega
    · have uv := iter_order (show u ≤ u+w by omega) i
      rw [show left^[i] a+d = left^[i] u by unfold d; omega,
        show right^[i] (a+w)+d = right^[i] (u+w) by unfold d; omega,eq]
    · simp [phs]
  refine ⟨_,d,by omega,shift.pos,(shift.inner le_rfl pa (by omega)).eq,?_⟩
  rwa [show left^[i] a+d = left^[i] u by unfold d; omega]

#print axioms wide_copies
#print axioms all_late_widths
#print axioms opposite_strips
end Kol.Seeds
