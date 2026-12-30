import RpFirst
import StatDecode

/-! split-recovery-path: when every fixed radius is eventually low, a two-sided tower of low rows. -/
namespace Kol.Rp
open Kol.OM Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.EndsTest
open Kol.RO Kol.FC Kol.MR Kol.Place Function
open Kol.TT (zsh Xs wd)
open Kol.FG (lf)
open Kol.Band (XR)
open Kol.Stat (Agr KR)
variable {b s t n N : ℕ} {z : ℕ → ℕ}

open Classical in
/-- Limit of a bit sequence along the fixed ultrafilter. -/
noncomputable def lim (f : ℕ → Bool) : Bool :=
  decide (∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), f n = true)

lemma lim_spec (f : ℕ → Bool) : ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), lim f = f n := by
  by_cases h : ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), f n = true
  · have e : lim f = true := by unfold lim; simpa using h
    filter_upwards [h] with n g
    rw [e,g]
  · have e : lim f = false := by unfold lim; simpa using h
    filter_upwards [Ultrafilter.eventually_not.2 h] with n g
    rw [e]
    exact (Bool.eq_false_iff.2 g).symm

lemma lim_late (N : ℕ) : ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), N ≤ n := by
  refine Filter.hyperfilter_le_cofinite (Filter.mem_cofinite.2 ((Set.finite_Iio N).subset ?_))
  intro n h
  exact not_le.1 (show ¬ N ≤ n from h)

lemma lim_agr (Y : ℕ → ℤ → Bool) (r : ℕ) : ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ),
    Agr (-(r:ℤ)) r (fun i => lim fun n => Y n i) (Y n) := by
  have := (Filter.eventually_all_finite (Set.finite_Ico (-(r:ℤ)) r)).2 fun i _ => lim_spec fun n => Y n i
  filter_upwards [this] with n h i h1 h2
  exact h i ⟨h1,h2⟩

/-- Offset of the chosen child in its run. -/
def off (z : ℕ → ℕ) (b : ℕ) : Bool := decide (P (z b-1)+1 < z (b+1))

lemma child (hz : Path z) (b : ℕ) : z (b+1)-1 = P (z b-1)+(if off z b then 1 else 0) ∧
    (off z b = true → Kol.k (z b-1) = true) := by
  have h1 := hz.lo b
  have h2 := hz.hi b
  have h3 := hz.ge b
  have e := P_succ (z b-1)
  rw [Nat.sub_add_cancel (by omega)] at e
  unfold off
  rcases Bool.eq_false_or_eq_true (Kol.k (z b-1)) with g | g <;> rw [g] at e <;> unfold val at e <;>
    by_cases c : P (z b-1)+1 < z (b+1) <;> simp [c,g] at e ⊢ <;> omega

lemma child_row (hz : Path z) (b : ℕ) :
    KR (z (b+1)-1) = zsh (if off z b then 1 else 0) (lf (z b-1).bodd (KR (z b-1))) := by
  rw [Stat.lf_KR,(child hz b).1]
  unfold KR
  rw [Kol.TT.zsh_zsh]
  congr 1
  split_ifs <;> push_cast <;> ring

/-- **The low tower.** If every fixed radius is eventually low, there are rows y_t for all integers
t, each recurring in K, with y_(t+1) the whole expansion of y_t with first colour c_t, recentred at
the child of offset e_t, and no finite factor of any of them has the greatest rank. -/
theorem tower (hz : Path z) (R : Rare s z) : ∃ (y : ℤ → ℤ → Bool) (e c : ℤ → Bool),
    (∀ t, y t ∈ XR) ∧ (∀ t, y (t+1) = zsh (if e t then 1 else 0) (lf (c t) (y t))) ∧
    (∀ t, e t = true → y t 0 = true) ∧ ∀ t a (n : ℕ), ¬ InB s (wd (y t) a n) := by
  let β := fun (t : ℤ) (n : ℕ) => ((n:ℤ)+t).toNat
  let Y := fun (t : ℤ) (n : ℕ) => KR (z (β t n)-1)
  let y := fun (t i : ℤ) => lim fun n => Y t n i
  let e := fun t : ℤ => lim fun n => off z (β t n)
  let c := fun t : ℤ => lim fun n => (z (β t n)-1).bodd
  have big (t : ℤ) (M : ℕ) : ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), M ≤ β t n := by
    filter_upwards [lim_late (M+t.natAbs)] with n h
    change M ≤ ((n:ℤ)+t).toNat
    omega
  have ag (t : ℤ) (r : ℕ) := lim_agr (Y t) r
  have mem (t : ℤ) : y t ∈ XR := by
    rw [Stat.XR_iff]
    intro r N
    obtain ⟨n,h1,h2⟩ := ((ag t r).and (big t N)).exists
    have := hz.ge (β t n)
    exact ⟨_,by omega,h1⟩
  refine ⟨y,e,c,mem,fun t => ?_,fun t h => ?_,fun t a n g => ?_⟩
  · funext i
    have x1 := Stat.sub_Xs (mem t)
    obtain ⟨n,h1,h2,h3,h4,h5⟩ := ((ag t (i.natAbs+2)).and ((ag (t+1) (i.natAbs+1)).and
      ((lim_spec fun n => off z (β t n)).and ((lim_spec fun n => (z (β t n)-1).bodd).and
        (big t 1))))).exists
    have next : β (t+1) n = β t n+1 := by
      change 1 ≤ ((n:ℤ)+t).toNat at h5
      change ((n:ℤ)+(t+1)).toNat = ((n:ℤ)+t).toNat+1
      omega
    have l1 : y (t+1) i = Y (t+1) n i := h2 i (by omega) (by omega)
    have near := Stat.lf_near x1 (Stat.KR_mem _) h1 (c t)
    have l2 : Y (t+1) n = zsh (if off z (β t n) then 1 else 0) (lf (z (β t n)-1).bodd (Y t n)) := by
      change KR _ = _
      rw [next]; exact child_row hz _
    have h3 : e t = off z (β t n) := h3
    have h4 : c t = (z (β t n)-1).bodd := h4
    rw [l1,l2,← h3,← h4,Kol.TT.zsh_apply,Kol.TT.zsh_apply]
    refine (near _ ?_ ?_).symm <;> split_ifs <;> omega
  · obtain ⟨n,h1,h2⟩ := ((ag t 1).and (lim_spec fun n => off z (β t n))).exists
    have h2 : e t = off z (β t n) := h2
    have l : y t 0 = Y t n 0 := h1 0 (by omega) (by omega)
    rw [l]
    change KR (z (β t n)-1) 0 = true
    rw [Stat.KR_at (t := z (β t n)-1) (by omega)]
    exact (child hz _).2 (h2.symm.trans h)
  · let d := a.natAbs+n+1
    obtain ⟨b1,hb⟩ := R d
    obtain ⟨m,h1,h2⟩ := ((ag t d).and (big t (max b1 (d+1)))).exists
    have := hz.ge (β t m)
    have w : wd (y t) a n = wd (Y t m) a n := Stat.agr_iff.1 (h1.sub (by omega) (by omega))
    have pos : (((a+(z (β t m)-1 : ℕ)).toNat : ℕ):ℤ) = a+(z (β t m)-1 : ℕ) := by omega
    rw [w] at g
    change InB s (wd (KR _) a n) at g
    rw [Stat.KR_wd pos] at g
    exact hb (β t m) (by omega) (High.mono (x := (a+(z (β t m)-1 : ℕ)).toNat)
      (z := (a+(z (β t m)-1 : ℕ)).toNat+n) g (by unfold Jl; omega) (Nat.le_add_right _ _)
      (by unfold Jh; omega))

end Kol.Rp
