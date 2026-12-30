import CutThree
import LastSplit
import DefectThree

/-! first-differences: the first test, the exact counts of the two types of last start, and the
equivalence for supply at cut 3 (results/returns/first-differences). -/
namespace Kol.One
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.Pairs Filter
variable {a b c d p q r x y z s t n m B N : ℕ}

/-! ### Good sites -/

/-- The site s+1 is good: it has later copies at every precision. -/
def Good1 (s : ℕ) := Supply s (s+1)

section
variable (A : ¬ Supply 3 3) (no : ∀ x z, ¬ Short x z)
include A no

/-- Without short defects no failure of length at least two is minimal. -/
lemma no_minimal : ∀ x z, 4 ≤ x → x+2 ≤ z → ¬ Supply x z → Supply (x+1) z → Supply x (z-1) →
    False := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
  intro z x4 xz bad l r
  by_cases w : z ≤ x+3
  · exact no x z ⟨x4,by omega,bad,l,r⟩
  obtain ⟨c,d,c1,d1,m⟩ := cover A sup_supply x4 (by omega) r
  obtain ⟨e,f,e1,f1,g⟩ := cover A sup_supply (by omega) (by omega) l
  have d2 : d = z-1 := by
    by_contra ne
    exact bad (supply_sub m.2.2.1 c1 (by omega) (by omega))
  have e2 : e = x+1 := by
    by_contra ne
    exact bad (supply_sub g.2.2.1 (by omega) (by omega) f1)
  subst d2 e2
  obtain ⟨u,v,m',hu,hv⟩ := m.parent A sup_supply (by omega)
  obtain ⟨u',v',g',hu',hv'⟩ := g.parent A sup_supply (by omega)
  have u4 := m'.1
  have u4' := g'.1
  have gr := left_grows (show 3 ≤ u' by omega)
  rw [hu'] at gr
  change P u-1 = c at hu
  change P u'-1 = x+1 at hu'
  change P v+1 = z-1 at hv
  change P v'+1 = f at hv'
  have uu : u < u' := RO.P_lt_iff.mp (by omega)
  have vv : v < v' := RO.P_lt_iff.mp (by omega)
  have uv : u' ≤ v := by
    by_contra! q
    have := RO.P_lt_iff.mpr q
    omega
  refine ih (u'-1) (by omega) (v+1) (by omega) (by omega) (fun s => ?_) ?_ ?_
  · obtain ⟨i,j,h1,h2,k⟩ := cover A sup_supply (by omega) (by omega) s
    have k' := k.pad A sup_supply
    have e1 := RO.P_lt_iff.mpr (show i < u' by omega)
    have e2 := RO.P_lt_iff.mpr (show v < j by omega)
    refine bad (supply_sub k'.2.2.1 ?_ (by omega) ?_)
    · change P i-1 ≤ x; omega
    · change z ≤ P j+1; omega
  · rw [Nat.sub_add_cancel (by omega)]
    exact supply_sub g'.2.2.1 le_rfl (by omega) (by omega)
  · exact supply_sub m'.2.2.1 (by omega) (by omega) (by omega)

/-- Joint supply of good sites. -/
theorem bad_site (n : ℕ) : ∀ x z, z = x+n+1 → 4 ≤ x → ¬ Supply x z →
    ∃ s, x ≤ s ∧ s < z ∧ ¬ Good1 s := by
  induction n with
  | zero => intro x z e _ bad; subst e; exact ⟨x,le_rfl,by omega,bad⟩
  | succ n ih =>
    intro x z e x4 bad
    by_cases l : Supply (x+1) z
    · by_cases r : Supply x (z-1)
      · exact (no_minimal A no x z x4 (by omega) bad l r).elim
      · obtain ⟨s,h1,h2,h3⟩ := ih x (z-1) (by omega) x4 r
        exact ⟨s,h1,by omega,h3⟩
    · obtain ⟨s,h1,h2,h3⟩ := ih (x+1) z (by omega) (by omega) l
      exact ⟨s,by omega,h2,h3⟩

lemma joint (x4 : 4 ≤ x) (xz : x < z) (h : ∀ s, x ≤ s → s < z → Good1 s) : Supply x z := by
  by_contra bad
  obtain ⟨s,h1,h2,h3⟩ := bad_site A no (z-x-1) x z (by omega) x4 bad
  exact h3 (h s h1 h2)

end

/-! ### Supply at cut 3 -/

/-- Every row (u i, u (i+1)] has at most B bad sites. -/
def BadSites (B : ℕ) := ∀ i, ∀ T : Finset ℕ,
  (∀ s ∈ T, Kol.u i ≤ s ∧ s < Kol.u (i+1) ∧ ¬ Good1 s) → T.card ≤ B

lemma bad_rows (A : ¬ Supply 3 3) (no : ∀ x z, ¬ Short x z) (h : BadSites B) :
    Rows Supply (B+2) := by
  classical
  intro i F f
  rcases Nat.lt_or_ge i 2 with hi | hi
  · have inj : Set.InjOn (fun p : ℕ × ℕ => p.1) F := by
      intro p hp q hq e
      by_contra ne
      have := f.lt p hp
      have := f.lt q hq
      change p.1 = q.1 at e
      rcases f.apart p hp q hq ne with g | g <;> omega
    rw [← Finset.card_image_of_injOn inj]
    have sub : F.image (fun p => p.1) ⊆ Finset.Ico (Kol.u i) (Kol.u (i+1)) := by
      intro s hs
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hs
      have := f.lt p hp
      have := f.lo p hp
      have := f.hi p hp
      exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
    refine (Finset.card_le_card sub).trans ?_
    rw [Nat.card_Ico]
    have : ∀ i < 2, Kol.u (i+1)-Kol.u i ≤ 2 := by decide +kernel
    exact (this i hi).trans (by omega)
  · have u4 : 4 ≤ Kol.u i := by have := u_ge i; omega
    have ex : ∀ p ∈ F, ∃ s, p.1 ≤ s ∧ s < p.2 ∧ ¬ Good1 s := fun p hp => by
      have := f.lt p hp
      have := f.lo p hp
      exact bad_site A no (p.2-p.1-1) p.1 p.2 (by omega) (by omega) (f.bad p hp)
    choose! g hg using ex
    have inj : Set.InjOn g F := by
      intro p hp q hq e
      by_contra ne
      have := hg p hp
      have := hg q hq
      rcases f.apart p hp q hq ne with g | g <;> omega
    rw [← Finset.card_image_of_injOn inj]
    refine (h i _ fun s hs => ?_).trans (Nat.le_add_right _ _)
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hs
    have w := hg p hp
    have := f.lo p hp
    have := f.hi p hp
    exact ⟨by omega,by omega,w.2.2⟩

/-- Without supply at cut 3 and without short defects the failures per row are not bounded. -/
theorem rows_defect (A : ¬ Supply 3 3) (R : Rows Supply B) : ∃ x z, Short x z := by
  by_contra! no
  have U : OneContact := fun a b a' b' _ _ _ _ h _ => (no _ _ (h.short A)).elim
  by_cases s : Supply 5 5
  · rcases five A s with g | g | g <;> exact no _ _ ((g.2.defect _ _).mpr ⟨rfl,rfl⟩)
  · obtain ⟨r,_,g⟩ := eight A R U s
    exact no _ _ ((g.defect _ _).mpr ⟨rfl,rfl⟩)

/-- Cut 3 has supply exactly when there is no short defect and the numbers of bad sites per row
are bounded. -/
theorem cut_three_sites : Supply 3 3 ↔ (∀ x z, ¬ Defect x z) ∧ ∃ B, BadSites B := by
  constructor
  · intro h
    refine ⟨(cut_three.mp h).1,5,fun i T hT => ?_⟩
    have sub : T ⊆ Finset.range 5 := fun s hs => by
      rw [Finset.mem_range]
      by_contra! w
      obtain ⟨j,p,q⟩ := in_window w
      exact (hT s hs).2.2 (supply_sub (windows h j) p (by omega) (by omega))
    simpa using Finset.card_le_card sub
  · rintro ⟨no,B,h⟩
    by_contra A
    have no' : ∀ x z, ¬ Short x z := fun x z g => no x z (short_defect A g)
    obtain ⟨x,z,g⟩ := rows_defect A (bad_rows A no' h)
    exact no' x z g

/-- The assumptions of the first test give the hypothesis of the second, already for single
sites. -/
theorem sites_unbounded (A : ¬ Supply 3 3) (no : ∀ x z, ¬ Defect x z) :
    (∀ B, ¬ BadSites B) ∧ Unbounded := by
  have key : ∀ B, ¬ BadSites B := fun B h => A (cut_three_sites.mpr ⟨no,B,h⟩)
  refine ⟨key,fun m => ?_⟩
  have := key m
  unfold BadSites at this
  push Not at this
  obtain ⟨i,T,hT,c⟩ := this
  refine ⟨i,T.map ⟨fun s => (s,s+1),fun s t e => (Prod.mk.inj e).1⟩,?_,by
    rw [Finset.card_map]; exact c.le⟩
  constructor
  · intro p hp
    obtain ⟨s,hs,rfl⟩ := Finset.mem_map.mp hp
    exact Nat.lt_succ_self s
  · intro p hp
    obtain ⟨s,hs,rfl⟩ := Finset.mem_map.mp hp
    exact (hT s hs).1
  · intro p hp
    obtain ⟨s,hs,rfl⟩ := Finset.mem_map.mp hp
    exact (hT s hs).2.1
  · intro p hp
    obtain ⟨s,hs,rfl⟩ := Finset.mem_map.mp hp
    exact (hT s hs).2.2
  · intro p hp q hq ne
    obtain ⟨s,hs,rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hq
    have : s ≠ t := fun e => ne (by rw [e])
    change s+1 ≤ t ∨ t+1 ≤ s
    omega

/-! ### The two types of last start -/

/-- Last starts of length n+1 whose prefix of length n has a later copy. -/
theorem prefix_count (n : ℕ) :
    {x | LastStart (n+1) x ∧ ¬ LastStart n x}.ncard+Pairs.F n = Pairs.F (n+1) := by
  rw [← last_card n,← last_card (n+1)]
  have := Set.ncard_sdiff_add_ncard_of_subset (s := {x | LastStart n x})
    (t := {x | LastStart (n+1) x}) (fun x h => LastStart.succ h) (last_finite (n+1))
  exact this

open Classical in
/-- Last starts of length n+1 whose suffix of length n has a later copy. -/
theorem suffix_count (n : ℕ) :
    {x | LastStart (n+1) x ∧ ¬ LastStart n (x+1)}.ncard+Pairs.F n =
      Pairs.F (n+1)+if LastStart n 0 then 1 else 0 := by
  have a := Set.ncard_sdiff_add_ncard_of_subset (s := {x | LastStart n (x+1)})
    (t := {x | LastStart (n+1) x}) (fun x h => LastStart.pred h) (last_finite (n+1))
  have e : {x | LastStart (n+1) x} \ {x | LastStart n (x+1)} =
    {x | LastStart (n+1) x ∧ ¬ LastStart n (x+1)} := rfl
  rw [e,last_card] at a
  have im : (fun x => x+1) '' {x | LastStart n (x+1)} = {x | LastStart n x} \ {0} := by
    ext y
    constructor
    · rintro ⟨x,h,rfl⟩; exact ⟨h,Nat.succ_ne_zero x⟩
    · rintro ⟨h,h0⟩
      have y0 : y ≠ 0 := h0
      exact ⟨y-1,by change LastStart n (y-1+1); rw [Nat.sub_add_cancel (by omega)]; exact h,
        Nat.sub_add_cancel (by omega)⟩
  have c : {x | LastStart n (x+1)}.ncard = ({x | LastStart n x} \ {0}).ncard := by
    rw [← im,Set.ncard_image_of_injective _ (fun x y e => Nat.succ.inj e)]
  by_cases h : LastStart n 0
  · have := Set.ncard_sdiff_singleton_add_one (s := {x | LastStart n x}) (a := 0) h (last_finite n)
    rw [last_card] at this
    rw [ite_eq_left h]
    omega
  · have : {x | LastStart n x} \ {0} = {x | LastStart n x} := Set.sdiff_singleton_eq_self h
    rw [this,last_card] at c
    rw [ite_eq_right h]
    omega

/-! ### The first test -/

lemma flanks_iter (hx : 3 ≤ x) (xz : x ≤ z) (t : ℕ) : ∀ r,
    (CopyL r (left^[t] x) (right^[t] z) ↔ CopyL (r+t) x z) ∧
    (CopyR r (left^[t] x) (right^[t] z) ↔ CopyR (r+t) x z) := by
  induction t with
  | zero => exact fun r => ⟨Iff.rfl,Iff.rfl⟩
  | succ t ih =>
    intro r
    have o := pads_le xz t
    have l := left_iter_ge hx t
    have g := decode_flanks (show 2 ≤ left^[t] x by omega) o r
    rw [Function.iterate_succ_apply' left t,Function.iterate_succ_apply' right t,
      show r+(t+1) = r+1+t by omega]
    exact ⟨g.2.1.trans (ih (r+1)).1,g.2.2.1.trans (ih (r+1)).2⟩

lemma steps (a k : ℕ) : P (a+k) ≤ P a+2*k := by
  induction k with
  | zero => simp
  | succ k ih => have := P_next (a+k); rw [← Nat.add_assoc]; omega

/-- The width of a pad is at most twice the width plus two. -/
lemma pad_width (xz : x ≤ z) : right z-left x ≤ 2*(z-x)+2 := by
  have := steps x (z-x)
  rw [Nat.add_sub_of_le xz] at this
  have := le_P x
  change P z+1-(P x-1) ≤ _
  omega

lemma width_grow (hx : 3 ≤ x) (xz : x ≤ z) (t : ℕ) :
    z-x+2*t ≤ right^[t] z-left^[t] x := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    have o := pads_le xz t
    have g := left_iter_ge hx t
    have := SQ.P_add_ge o
    have := le_P (left^[t] x)
    rw [Function.iterate_succ_apply' left t,Function.iterate_succ_apply' right t]
    change _ ≤ P (right^[t] z)+1-(P (left^[t] x)-1)
    omega

/-- A gap of six sites between two empty intervals survives padding. -/
lemma gap_six (xz : x+6 ≤ z) (t : ℕ) : right^[t] x+6 ≤ left^[t] z := by
  induction t with
  | zero => exact xz
  | succ t ih =>
    have := Pairs.spread (right^[t] x) (left^[t] z-right^[t] x)
    rw [Nat.add_sub_of_le (by omega)] at this
    rw [Function.iterate_succ_apply' left t,Function.iterate_succ_apply' right t]
    change P _+1+6 ≤ P _-1
    omega

/-- One supplied interval with bad neighbours charges, at every large length n, a last start of
length n+1 of one of the two types. -/
theorem charge (ha : 5 ≤ a) (w : a+6 ≤ b) (s : ∀ t, Supply (left^[t] a) (right^[t] b))
    (l : ¬ Good1 (a-1)) (r : ¬ Good1 b) : ∃ N, ∀ n ≥ N, ∃ t,
      (LastStart (n+1) (left^[t] a-1) ∧ ¬ LastStart n (left^[t] a-1+1)) ∨
      (n ≤ right^[t] b ∧ LastStart (n+1) (right^[t] b-n) ∧ ¬ LastStart n (right^[t] b-n)) := by
  classical
  have l' : ∃ q, ¬ Hit q (a-1) a := by
    by_contra! h
    refine l ?_
    have := (hit_supply (show a-1 ≤ a by omega)).mp h
    unfold Good1
    rwa [Nat.sub_add_cancel (by omega)]
  have r' : ∃ q, ¬ Hit q b (b+1) := by
    by_contra! h
    exact r ((hit_supply (Nat.le_succ b)).mp h)
  obtain ⟨q₁,h₁⟩ := l'
  obtain ⟨q₂,h₂⟩ := r'
  refine ⟨right^[q₁+q₂] b+1,fun n hn => ?_⟩
  have ex : ∃ t, n ≤ right^[t] b-left^[t] a :=
    ⟨n,by have := width_grow (show 3 ≤ a by omega) (show a ≤ b by omega) n; omega⟩
  have h1 := Nat.find_spec ex
  have h0 := fun t => Nat.find_min (H := ex) (m := t)
  have large : q₁+q₂ < Nat.find ex := by
    by_contra! c
    have : right^[Nat.find ex] b ≤ right^[q₁+q₂] b := by
      obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le c
      rw [he,Nat.add_comm,Function.iterate_add_apply]
      have := right_far' (right^[Nat.find ex] b) e
      omega
    omega
  have h2 := h0 (Nat.find ex-1) (by omega)
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_lt large
  rw [ht] at h1 h2 large
  rw [Nat.add_sub_cancel] at h2
  have qj : q₁ ≤ q₁+q₂+t+1 ∧ q₂ ≤ q₁+q₂+t+1 := by omega
  generalize q₁+q₂+t = j at h1 h2 ht qj
  clear h0 ht
  have o := pads_le (show a ≤ b by omega) j
  have g := left_iter_ge (show 3 ≤ a by omega) j
  have g' := left_iter_ge (show 3 ≤ a by omega) (j+1)
  have pw : right^[j+1] b-left^[j+1] a ≤ 2*(right^[j] b-left^[j] a)+2 := by
    rw [Function.iterate_succ_apply' left,Function.iterate_succ_apply' right]
    exact pad_width o
  have six := gap_six w (j+1)
  have oa := pads_le (le_refl a) (j+1)
  have ob := pads_le (le_refl b) (j+1)
  have ha' := (flanks_iter (show 3 ≤ a by omega) (le_refl a) (j+1) 0).1
  have hb' := (flanks_iter (show 3 ≤ b by omega) (le_refl b) (j+1) 0).2
  rw [copyL_iff (by omega) oa,copyL_iff (by omega) le_rfl] at ha'
  rw [copyR_iff ob,copyR_iff le_rfl] at hb'
  have na := mt ha'.mp (fun h => h₁ (h.weaken (by omega)))
  have nb := mt hb'.mp (fun h => h₂ (h.weaken (by omega)))
  have sup := (hit_supply (show left^[j+1] a ≤ right^[j+1] b by omega)).mpr (s (j+1)) 0
  refine ⟨j+1,?_⟩
  by_cases c : right^[j+1] a-left^[j+1] a ≤ n
  · refine Or.inl ⟨fun h => na (h.sub le_rfl (by omega) (by omega)),fun h => h ?_⟩
    rw [Nat.sub_add_cancel (by omega)]
    exact sup.sub le_rfl (by omega) (by omega)
  · refine Or.inr ⟨by omega,fun h => nb (h.sub (by omega) (by omega) (by omega)),fun h => h ?_⟩
    exact sup.sub (by omega) (by omega) (by omega)

/-- A maximal stretch (a,b] of good sites among the sites from 5 on. -/
structure Stretch (a b : ℕ) : Prop where
  lo : 4 ≤ a
  lt : a < b
  good : ∀ s, a ≤ s → s < b → Good1 s
  before : 5 ≤ a → ¬ Good1 (a-1)
  after : ¬ Good1 b

/-- A root: a maximal stretch of length one or two, given by its left cut. -/
def RootS (a : ℕ) := ∃ b, Stretch a b ∧ b ≤ a+2

section
variable (A : ¬ Supply 3 3) (no : ∀ x z, ¬ Short x z)
include A no

lemma Stretch.mx (h : Stretch a b) : Mx Supply a b := by
  have h4 := h.lo
  have hl := h.lt
  refine ⟨h4,hl.le,joint A no h4 hl h.good,fun u v u4 ua bv s => ?_⟩
  by_contra ne
  rcases Nat.eq_or_lt_of_le ua with e | e
  · have : b < v := by omega
    exact h.after (supply_sub s (by omega) (Nat.le_succ b) (by omega))
  · refine h.before (by omega) ?_
    unfold Good1
    exact supply_sub s (by omega) (Nat.le_succ _) (by omega)

/-- Maximal supplied intervals with a site are maximal stretches. -/
lemma mx_stretch (h : Mx Supply a b) (ab : a < b) : Stretch a b := by
  have g : ∀ s, a ≤ s → s < b → Good1 s := fun s h1 h2 =>
    supply_sub h.2.2.1 h1 (Nat.le_succ s) h2
  refine ⟨h.1,ab,g,fun a5 q => ?_,fun q => ?_⟩
  · have s := joint A no (show 4 ≤ a-1 by omega) (show a-1 < b by omega) fun s h1 h2 => by
      rcases Nat.eq_or_lt_of_le h1 with e | e
      · rwa [← e]
      · exact g s (by omega) h2
    have := (h.2.2.2 _ _ (by omega) (Nat.sub_le a 1) le_rfl s).1
    omega
  · have s := joint A no h.1 (show a < b+1 by omega) fun s h1 h2 => by
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h2) with e | e
      · rwa [e]
      · exact g s h1 e
    have := (h.2.2.2 _ _ h.1 le_rfl (Nat.le_succ b) s).2
    omega

lemma root_charge (h : Stretch a b) : ∃ N, ∀ n ≥ N, ∃ t,
    (LastStart (n+1) (left^[t] a-1) ∧ ¬ LastStart n (left^[t] a-1+1)) ∨
    (n ≤ right^[t] b ∧ LastStart (n+1) (right^[t] b-n) ∧ ¬ LastStart n (right^[t] b-n)) := by
  have m := h.mx A no
  have a4 := h.lo
  have ab := h.lt
  have g := left_iter_ge (show 3 ≤ a by omega) 3
  have w := width_grow (show 3 ≤ a by omega) ab.le 3
  have o := pads_le ab.le 3
  have st := mx_stretch A no (m.iter A sup_supply 3) (by omega)
  obtain ⟨N,hN⟩ := charge (by omega) (by omega)
    (fun t => ((m.iter A sup_supply 3).iter A sup_supply t).2.2.1) (st.before (by omega)) st.after
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨t,ht⟩ := hN n hn
  exact ⟨t+3,by rw [Function.iterate_add_apply,Function.iterate_add_apply]; exact ht⟩

lemma root_apart (ha : RootS a) (hc : RootS c) {i j : ℕ} (e : left^[i] a = left^[j] c) : a = c := by
  wlog ij : i ≤ j generalizing a c i j
  · exact (this hc ha e.symm (by omega)).symm
  obtain ⟨b,h,b2⟩ := ha
  obtain ⟨d,g,_⟩ := hc
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le ij
  have a4 := h.lo
  have c4 := g.lo
  have cd := g.lt
  rw [Function.iterate_add_apply] at e
  have gc := left_iter_ge (show 3 ≤ c by omega) u
  have e' := left_iter_inj (by omega) (by omega) e
  rcases Nat.eq_zero_or_pos u with rfl | u0
  · exact e'
  · have mc := (g.mx A no).iter A sup_supply u
    rw [← e'] at mc
    have := mc.first (h.mx A no)
    have := width_grow (show 3 ≤ c by omega) cd.le u
    omega

/-- The first test: m distinct roots give m ≤ 2d(n)+1 for all large n. -/
theorem first_test (T : Finset ℕ) (hT : ∀ a ∈ T, RootS a) :
    ∃ N, ∀ n ≥ N, T.card ≤ 2*(Pairs.F (n+1)-Pairs.F n)+1 := by
  classical
  have ex : ∀ a ∈ T, ∃ b, Stretch a b := fun a ha => ⟨_,(hT a ha).choose_spec.1⟩
  choose! e he using ex
  have ch : ∀ a ∈ T, _ := fun a ha => root_charge A no (he a ha)
  choose! N hN using ch
  refine ⟨T.sup N,fun n hn => ?_⟩
  have key : ∀ a ∈ T, _ := fun a ha => hN a ha n ((Finset.le_sup ha).trans hn)
  choose! t ht using key
  let p := fun a => LastStart (n+1) (left^[t a] a-1) ∧ ¬ LastStart n (left^[t a] a-1+1)
  have c1 : (T.filter p).card ≤ Pairs.F (n+1)-Pairs.F n+1 := by
    have s := suffix_count n
    have fin : {x | LastStart (n+1) x ∧ ¬ LastStart n (x+1)}.Finite :=
      (last_finite (n+1)).subset fun x h => h.1
    have le : (T.filter p).card ≤ {x | LastStart (n+1) x ∧ ¬ LastStart n (x+1)}.ncard := by
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard_of_injOn (fun a => left^[t a] a-1) (fun a ha => ?_)
        (fun a ha c hc q => ?_) fin
      · exact (Finset.mem_filter.mp ha).2
      · have ha' := (Finset.mem_filter.mp ha).1
        have hc' := (Finset.mem_filter.mp hc).1
        have a4 := (he a ha').lo
        have c4 := (he c hc').lo
        have := left_iter_ge (show 3 ≤ a by omega) (t a)
        have := left_iter_ge (show 3 ≤ c by omega) (t c)
        change left^[t a] a-1 = left^[t c] c-1 at q
        exact root_apart A no (hT a ha') (hT c hc') (i := t a) (j := t c) (by omega)
    have := F_mono n
    split_ifs at s <;> omega
  have c2 : (T.filter fun a => ¬ p a).card ≤ Pairs.F (n+1)-Pairs.F n := by
    have s := prefix_count n
    have fin : {x | LastStart (n+1) x ∧ ¬ LastStart n x}.Finite :=
      (last_finite (n+1)).subset fun x h => h.1
    have le : (T.filter fun a => ¬ p a).card ≤
        {x | LastStart (n+1) x ∧ ¬ LastStart n x}.ncard := by
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard_of_injOn (fun a => right^[t a] (e a)-n) (fun a ha => ?_)
        (fun a ha c hc q => ?_) fin
      · obtain ⟨ha',np⟩ := Finset.mem_filter.mp ha
        exact ((ht a ha').resolve_left np).2
      · obtain ⟨ha',na⟩ := Finset.mem_filter.mp ha
        obtain ⟨hc',nc⟩ := Finset.mem_filter.mp hc
        have := ((ht a ha').resolve_left na).1
        have := ((ht c hc').resolve_left nc).1
        change right^[t a] (e a)-n = right^[t c] (e c)-n at q
        have q' : right^[t a] (e a) = right^[t c] (e c) := by omega
        have ma := ((he a ha').mx A no).iter A sup_supply (t a)
        have mc := ((he c hc').mx A no).iter A sup_supply (t c)
        rw [q'] at ma
        exact root_apart A no (hT a ha') (hT c hc') (ma.last mc)
    omega
  have := Finset.card_filter_add_card_filter_not (s := T) p
  omega

/-- A bounded subsequence of the first differences leaves finitely many roots. -/
theorem finite_roots (D : ℕ) (h : ∀ N, ∃ n ≥ N, Pairs.F (n+1) ≤ Pairs.F n+D) :
    {a | RootS a}.Finite ∧ {a | RootS a}.ncard ≤ 2*D+1 := by
  have key (T : Finset ℕ) (hT : ∀ a ∈ T, RootS a) : T.card ≤ 2*D+1 := by
    obtain ⟨N,hN⟩ := first_test A no T hT
    obtain ⟨n,hn,g⟩ := h N
    have := hN n hn
    omega
  have fin : {a | RootS a}.Finite := by
    by_contra inf
    obtain ⟨T,sub,c⟩ := Set.Infinite.exists_subset_card_eq inf (2*D+2)
    have := key T fun a ha => sub ha
    omega
  refine ⟨fin,?_⟩
  rw [Set.ncard_eq_toFinset_card _ fin]
  exact key _ fun a ha => fin.mem_toFinset.mp ha

end

/-! ### Differences and quotients -/

/-- A finite lower limit of F(n)/n bounds the first differences along a subsequence. -/
theorem often_small {G : ℕ → ℕ} {L : NNReal}
    (h : liminf (fun n : ℕ => (G n : ENNReal)/n) atTop = L) :
    ∃ D, ∀ N, ∃ n ≥ N, G (n+1) ≤ G n+D := by
  obtain ⟨C,hC⟩ := linear_often h
  refine ⟨2*C,fun N => ?_⟩
  by_contra! no
  have up (i : ℕ) : (2*C+1)*i ≤ G (N+i) := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => have := no (N+i) (by omega); rw [← Nat.add_assoc]; rw [Nat.mul_succ]; omega
  obtain ⟨n,hn,n1,le⟩ := hC (2*N*(C+1)+N)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ n by omega)
  have u := up i
  have : 2*N*(C+1) ≤ i := by omega
  nlinarith

/-- The reverse implication fails for ⌊n/2⌋². -/
theorem half_square : (∀ N, ∃ n ≥ N, ((n+1)/2)^2 ≤ (n/2)^2) ∧
    ∀ C N : ℕ, ∃ M ≥ N, ∀ n ≥ M, C*n ≤ (n/2)^2 := by
  refine ⟨fun N => ⟨2*N,by omega,by rw [show (2*N+1)/2 = 2*N/2 by omega]⟩,
    fun C N => ⟨N+4*C+4,by omega,fun n hn => ?_⟩⟩
  have h1 : 2*C+1 ≤ n/2 := by omega
  have h2 : n ≤ 2*(n/2)+1 := by omega
  generalize n/2 = y at h1 h2
  nlinarith

#print axioms prefix_count
#print axioms suffix_count
#print axioms first_test
#print axioms finite_roots
#print axioms often_small
#print axioms half_square
#print axioms cut_three_sites
#print axioms sites_unbounded
end Kol.One
