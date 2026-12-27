import GapFlanks
import SupInst

/-! row-counts, last section: how far a later copy extends along touching maximal intervals. -/
namespace Kol.Pairs
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR
variable {a b c d x y z r q n m N t i j s u v a' b' : ℕ} {S : ℕ → ℕ → Prop}

/-- Touching neighbours stay neighbours, at any height. -/
lemma Nx.pad_touch (A : ¬ Supply 3 3) (H : Sup S) (h : Nx S a b a' b') (l : a' ≤ b) :
    Nx S (left a) (right b) (left a') (right b') ∧ left a' ≤ right b := by
  have a4 := h.1.1
  have o : P a' ≤ P b := P_mono l
  refine ⟨⟨h.1.pad A H,h.2.1.pad A H,left_iter_mono (by omega) h.2.2.1 1,fun c d m => ?_⟩,by
    unfold left right; omega⟩
  by_contra! w
  have e := (h.1.pad A H).lt m w.1
  obtain ⟨u,v,mu,e,_⟩ := m.parent A H (by unfold left right at *; omega)
  rcases h.2.2.2 u v mu with g | g
  · have := P_mono g; have := le_P u; have := mu.1; unfold left at *; omega
  · have := P_mono g; have := le_P u; have := mu.1; unfold left at *; omega

/-- No later copy of [u,v] together with the site on either side. -/
def Closed (r u v : ℕ) := ∀ y, u-1 < y → ¬ At r (u-1) (v+1) y

lemma Closed.mono (h : Closed r u v) (l : r ≤ q) : Closed q u v :=
  fun y hy p => h y hy (p.weaken l)

lemma next_double (v : ℕ) : k v = true ↔ k (P v+1) = k (P v) := by
  rw [after_letter,k_P]
  cases k v <;> cases v.bodd <;> decide

lemma Closed.pad (hu : 3 ≤ u) (uv : u ≤ v) (h : Closed (r+1) u v) :
    Closed r (left u) (right v) := by
  intro y hy p
  have lu := left_grows hu
  have pv := P_mono uv
  have r1 : right v = P v+1 := rfl
  have l1 : left u = P u-1 := rfl
  have mid := p.sub (show left u-1 ≤ left u by omega) (show left u ≤ right v by omega)
    (Nat.le_succ _)
  obtain ⟨c,c1,e,g⟩ := unpad_at (by omega) uv mid
  have uc : u < c := by
    by_contra! w
    have := P_mono w
    have : left c = P c-1 := rfl
    omega
  have ec : P c = y+2 := by
    have : left c = P c-1 := rfl
    omega
  have e1 : k (c-1) = k (u-1) := by
    have s := p.letter le_rfl (show left u-1 < right v+1 by omega)
    have t := p.letter (show left u-1 ≤ left u by omega) (show left u < right v+1 by omega)
    rw [Nat.sub_self,Nat.add_zero] at s
    rw [show y+(left u-(left u-1)) = y+1 by omega] at t
    have a := prev_double u (by omega)
    have b := prev_double c (by omega)
    rw [show P u-2 = left u-1 by omega,show P u-1 = left u by omega] at a
    rw [show P c-2 = y by omega,show P c-1 = y+1 by omega,s,t] at b
    exact Bool.eq_iff_iff.mpr (b.trans a.symm)
  have len : P (c+(v-u)) = P c+(P v-P u) := by
    have p : Match false 1 u v c (c+(v-u)) := ⟨g.word,(g.weaken (by omega)).bits⟩
    have w := congrArg List.length (p.pad (by omega) uv (by omega) (by omega)).word
    simp only [orient,Bool.false_eq_true,ite_false,length_seg] at w
    have m := P_mono (Nat.le_add_right c (v-u))
    have l2 : left c = P c-1 := rfl
    have r2 : right (c+(v-u)) = P (c+(v-u))+1 := rfl
    omega
  have e2 : k (c+(v-u)) = k v := by
    have s := p.letter (show left u-1 ≤ P v by omega) (show P v < right v+1 by omega)
    have t := p.letter (show left u-1 ≤ right v by omega) (show right v < right v+1 by omega)
    rw [show y+(P v-(left u-1)) = P (c+(v-u)) by omega] at s
    rw [show y+(right v-(left u-1)) = P (c+(v-u))+1 by omega,r1] at t
    have a := next_double v
    have b := next_double (c+(v-u))
    rw [s,t] at b
    exact Bool.eq_iff_iff.mpr (b.trans a.symm)
  exact h (c-1) (by omega) ((g.right uv e2).left (by omega) (by omega) (by omega) e1)

theorem reach (A : ¬ Supply 3 3) (h : Nx Supply a b a' b') (l : a' ≤ b) : ∃ T, ∀ t ≥ T,
    Nx Supply (left^[t] a) (right^[t] b) (left^[t] a') (right^[t] b') ∧
    ∀ c, left^[t] a ≤ c → c < left^[t] a' → ∀ e ≥ c, Hit 0 c e ↔ e ≤ right^[t] b := by
  have H := sup_supply
  have a4 := h.1.1
  have aa := h.2.2.1
  have it (t : ℕ) : Nx Supply (left^[t] a) (right^[t] b) (left^[t] a') (right^[t] b') ∧
      left^[t] a' ≤ right^[t] b := by
    induction t with
    | zero => exact ⟨h,l⟩
    | succ t ih =>
      simp only [Function.iterate_succ_apply']
      exact ih.1.pad_touch A H ih.2
  have base : ∃ r, Closed r a' b := by
    have no := h.cut H A (show a'-1 ≤ b+1 by omega) (by omega) (by omega) (by omega)
    by_contra! all
    apply no
    refine (hit_supply (by omega)).mp fun r => ?_
    have := all r
    unfold Closed at this
    push Not at this
    exact this
  obtain ⟨r,hr⟩ := base
  have go (t : ℕ) : ∀ q, Closed (q+t) a' b → Closed q (left^[t] a') (right^[t] b) := by
    induction t with
    | zero => exact fun q h => h
    | succ t ih =>
      intro q p
      simp only [Function.iterate_succ_apply']
      have := left_iter_ge (show 3 ≤ a' by omega) t
      exact (ih (q+1) (by rwa [show q+1+t = q+(t+1) by omega])).pad (by omega) (it t).2
  refine ⟨r,fun t ht => ⟨(it t).1,fun c lo hi e ce => ?_⟩⟩
  have cl := go t 0 (hr.mono (by omega))
  constructor
  · rintro ⟨y,cy,p⟩
    by_contra! w
    exact cl (y+(left^[t] a'-1-c)) (by omega)
      (p.sub (by omega) (by have := (it t).2; omega) (by omega))
  · intro w
    exact (hit_supply ce).mpr (H.sub _ _ _ _ (it t).1.1.2.2.1 lo ce w) 0

#print axioms Nx.pad_touch
#print axioms reach
end Kol.Pairs
