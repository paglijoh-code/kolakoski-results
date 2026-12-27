import KolakoskiCore.DZSeven
import KolakoskiCore.FGRow

/-!
# dekking-zero-one §10.0–10.2: rays at transitions

Letters are `Bool` (`false = 1`, `true = 2`), rays are functions `ℕ → Bool`.
-/

namespace Kol
namespace DZ
namespace Ray

open List TT TZ OM Set FG MeasureTheory Filter Topology

variable {B : Base}

/-- A ray. -/
abbrev R : Type := ℕ → Bool

/-- `σ`: delete the first letter. -/
def tl (r : R) : R := fun n => r (n + 1)

/-- `i u`. -/
def cons (i : Bool) (u : R) : R
  | 0 => i
  | n + 1 => u n

@[simp] lemma cons_zero (i : Bool) (u : R) : cons i u 0 = i := rfl
@[simp] lemma cons_succ (i : Bool) (u : R) (n : ℕ) : cons i u (n + 1) = u n := rfl
@[simp] lemma tl_cons (i : Bool) (u : R) : tl (cons i u) = u := rfl
@[simp] lemma cons_tl (r : R) : cons (r 0) (tl r) = r := by funext n; cases n <;> rfl

/-- Agreement of the first `n` letters. -/
def Agr (n : ℕ) (r s : R) : Prop := ∀ k < n, r k = s k

lemma Agr.mono {m n : ℕ} {r s : R} (h : Agr n r s) (hm : m ≤ n) : Agr m r s :=
  fun k hk => h k (hk.trans_le hm)

lemma Agr.tl {n : ℕ} {r s : R} (h : Agr (n + 1) r s) : Agr n (tl r) (tl s) :=
  fun k hk => h (k + 1) (by omega)

lemma agr_succ {n : ℕ} {r s : R} : Agr (n + 1) r s ↔ r 0 = s 0 ∧ Agr n (tl r) (tl s) := by
  refine ⟨fun h => ⟨h 0 (by omega), h.tl⟩, fun ⟨h0, h⟩ k hk => ?_⟩
  cases k with
  | zero => exact h0
  | succ k => exact h k (by omega)

/-- Truncations of `g_c`. -/
def gt : ℕ → Bool → R → R
  | 0, _, r => r
  | n + 1, c, r => cons (!r 0) (if c then gt n (r 0) (gt n (r 0) (tl r)) else gt n (r 0) (tl r))

/-- `g_c(iu) = (3 − i) g_i^c(u)`. -/
def g (c : Bool) (r : R) : R := fun n => gt (n + 1) c r n

/-- Truncations of `g_c⁻¹`. -/
def ht : ℕ → Bool → R → R
  | 0, _, r => r
  | n + 1, c, r => cons (!r 0)
      (if c then ht n (!r 0) (ht n (!r 0) (tl r)) else ht n (!r 0) (tl r))

/-- `g_c⁻¹`. -/
def gi (c : Bool) (r : R) : R := fun n => ht (n + 1) c r n

lemma gt_congr {n : ℕ} : ∀ {m c r s}, m ≤ n → Agr m r s → Agr m (gt n c r) (gt n c s) := by
  induction n with
  | zero => intro m c r s _ h; exact h
  | succ n ih =>
    intro m c r s hm h
    cases m with
    | zero => exact fun k hk => absurd hk (by omega)
    | succ m =>
      obtain ⟨h0, h1⟩ := agr_succ.1 h
      refine agr_succ.2 ⟨by simp [gt, h0], ?_⟩
      simp only [gt, tl_cons, h0]
      split_ifs
      · exact ih (by omega) (ih (by omega) h1)
      · exact ih (by omega) h1

lemma ht_congr {n : ℕ} : ∀ {m c r s}, m ≤ n → Agr m r s → Agr m (ht n c r) (ht n c s) := by
  induction n with
  | zero => intro m c r s _ h; exact h
  | succ n ih =>
    intro m c r s hm h
    cases m with
    | zero => exact fun k hk => absurd hk (by omega)
    | succ m =>
      obtain ⟨h0, h1⟩ := agr_succ.1 h
      refine agr_succ.2 ⟨by simp [ht, h0], ?_⟩
      simp only [ht, tl_cons, h0]
      split_ifs
      · exact ih (by omega) (ih (by omega) h1)
      · exact ih (by omega) h1

lemma gt_stable {n : ℕ} : ∀ {m c r}, m ≤ n → Agr m (gt n c r) (gt m c r) := by
  induction n with
  | zero => intro m c r h; obtain rfl : m = 0 := by omega
            exact fun k hk => rfl
  | succ n ih =>
    intro m c r hm
    cases m with
    | zero => exact fun k hk => absurd hk (by omega)
    | succ m =>
      have hm' : m ≤ n := by omega
      refine agr_succ.2 ⟨rfl, ?_⟩
      simp only [gt, tl_cons]
      split_ifs
      · exact fun k hk => (gt_congr hm' (ih hm') k hk).trans (ih hm' k hk)
      · exact ih hm'

lemma ht_stable {n : ℕ} : ∀ {m c r}, m ≤ n → Agr m (ht n c r) (ht m c r) := by
  induction n with
  | zero => intro m c r h; obtain rfl : m = 0 := by omega
            exact fun k hk => rfl
  | succ n ih =>
    intro m c r hm
    cases m with
    | zero => exact fun k hk => absurd hk (by omega)
    | succ m =>
      have hm' : m ≤ n := by omega
      refine agr_succ.2 ⟨rfl, ?_⟩
      simp only [ht, tl_cons]
      split_ifs
      · exact fun k hk => (ht_congr hm' (ih hm') k hk).trans (ih hm' k hk)
      · exact ih hm'

lemma agr_g (n : ℕ) (c : Bool) (r : R) : Agr n (g c r) (gt n c r) := fun k hk =>
  (gt_stable (show k + 1 ≤ n by omega) k (by omega)).symm

lemma agr_gi (n : ℕ) (c : Bool) (r : R) : Agr n (gi c r) (ht n c r) := fun k hk =>
  (ht_stable (show k + 1 ≤ n by omega) k (by omega)).symm

lemma g_congr {n : ℕ} {c : Bool} {r s : R} (h : Agr n r s) : Agr n (g c r) (g c s) :=
  fun k hk => (agr_g n c r k hk).trans
    ((gt_congr le_rfl h k hk).trans (agr_g n c s k hk).symm)

lemma gi_congr {n : ℕ} {c : Bool} {r s : R} (h : Agr n r s) : Agr n (gi c r) (gi c s) :=
  fun k hk => (agr_gi n c r k hk).trans
    ((ht_congr le_rfl h k hk).trans (agr_gi n c s k hk).symm)

@[simp] lemma g_zero (c : Bool) (r : R) : g c r 0 = !r 0 := rfl
@[simp] lemma gi_zero (c : Bool) (r : R) : gi c r 0 = !r 0 := rfl

/-- The defining recursion of `g`. -/
lemma tl_g (c : Bool) (r : R) :
    tl (g c r) = if c then g (r 0) (g (r 0) (tl r)) else g (r 0) (tl r) := by
  funext n
  change gt (n + 2) c r (n + 1) = _
  rw [gt, cons_succ]
  have h1 := agr_g (n + 1) (r 0) (tl r)
  split_ifs
  · rw [agr_g (n + 1) _ _ n (by omega), gt_congr le_rfl h1 n (by omega)]
  · rw [h1 n (by omega)]

lemma tl_gi (c : Bool) (r : R) :
    tl (gi c r) = if c then gi (!r 0) (gi (!r 0) (tl r)) else gi (!r 0) (tl r) := by
  funext n
  change ht (n + 2) c r (n + 1) = _
  rw [ht, cons_succ]
  have h1 := agr_gi (n + 1) (!r 0) (tl r)
  split_ifs
  · rw [agr_gi (n + 1) _ _ n (by omega), ht_congr le_rfl h1 n (by omega)]
  · rw [h1 n (by omega)]

lemma agr_gi_g (n : ℕ) : ∀ c r, Agr n (gi c (g c r)) r := by
  induction n with
  | zero => exact fun _ _ k hk => absurd hk (by omega)
  | succ n ih =>
    intro c r
    refine agr_succ.2 ⟨by simp, ?_⟩
    rw [tl_gi, tl_g, g_zero, Bool.not_not]
    split_ifs
    · exact fun k hk => (gi_congr (ih _ _) k hk).trans (ih _ _ k hk)
    · exact ih _ _

lemma agr_g_gi (n : ℕ) : ∀ c r, Agr n (g c (gi c r)) r := by
  induction n with
  | zero => exact fun _ _ k hk => absurd hk (by omega)
  | succ n ih =>
    intro c r
    refine agr_succ.2 ⟨by simp, ?_⟩
    rw [tl_g, tl_gi, gi_zero]
    split_ifs
    · exact fun k hk => (g_congr (ih _ _) k hk).trans (ih _ _ k hk)
    · exact ih _ _

@[simp] lemma gi_g (c : Bool) (r : R) : gi c (g c r) = r :=
  funext fun n => agr_gi_g (n + 1) c r n (by omega)
@[simp] lemma g_gi (c : Bool) (r : R) : g c (gi c r) = r :=
  funext fun n => agr_g_gi (n + 1) c r n (by omega)

/-- **(10.1)** `Υ`. -/
def Ups (r : R) : R := if r 0 then g (r 1) (tl (tl r)) else gi (!r 1) (tl (tl r))

lemma Ups_congr {n : ℕ} {r s : R} (h : Agr (n + 2) r s) : Agr n (Ups r) (Ups s) := by
  rw [Ups, Ups, h 0 (by omega), h 1 (by omega)]
  split_ifs
  · exact g_congr h.tl.tl
  · exact gi_congr h.tl.tl

/-- `Orb r t r'`: `r'` is an image of `r` under a composition of `σ` and `Υ` of cost `t`. -/
inductive Orb (r : R) : ℕ → R → Prop
  | refl : Orb r 0 r
  | sh {t r'} : Orb r t r' → Orb r (t + 1) (tl r')
  | up {t r'} : Orb r t r' → Orb r (t + 2) (Ups r')

lemma Orb.trans {r s u : R} {t t' : ℕ} (h : Orb r t s) (h' : Orb s t' u) : Orb r (t + t') u := by
  induction h' with
  | refl => exact h
  | sh _ ih => exact ih.sh
  | up _ ih => exact ih.up

lemma Orb.tl_head {r u : R} {t : ℕ} (h : Orb (tl r) t u) : Orb r (t + 1) u := by
  have := (Orb.refl (r := r)).sh.trans h; rwa [zero_add, add_comm] at this

/-- The first `d` letters of a member of `𝒪_t(r)` depend on `d + t` letters of `r`. -/
lemma Orb.agr {r s u : R} {t : ℕ} (h : Orb r t u) : ∀ {d}, Agr (d + t) r s →
    ∃ v, Orb s t v ∧ Agr d u v := by
  induction h with
  | refl => exact fun h => ⟨s, .refl, h⟩
  | sh _ ih =>
    intro d hd
    obtain ⟨v, h1, h2⟩ := ih (d := d + 1) (by convert hd using 1; omega)
    exact ⟨_, h1.sh, h2.tl⟩
  | up _ ih =>
    intro d hd
    obtain ⟨v, h1, h2⟩ := ih (d := d + 2) (by convert hd using 1; omega)
    exact ⟨_, h1.up, Ups_congr h2⟩

/-- `r` begins with `1^d 2`. -/
def Beg (d : ℕ) (r : R) : Prop := (∀ i < d, r i = false) ∧ r d = true

lemma Beg.congr {d : ℕ} {r s : R} (h : Beg d r) (hs : Agr (d + 1) r s) : Beg d s :=
  ⟨fun i hi => (hs i (by omega)).symm.trans (h.1 i hi), (hs d (by omega)).symm.trans h.2⟩

/-- `t` hits `d` for `r`. -/
def Hit (d t : ℕ) (r : R) : Prop := ∃ u, Orb r t u ∧ Beg d u

lemma Hit.congr {d t : ℕ} {r s : R} (h : Hit d t r) (hs : Agr (d + 1 + t) r s) : Hit d t s := by
  obtain ⟨u, h1, h2⟩ := h
  obtain ⟨v, h3, h4⟩ := h1.agr hs
  exact ⟨v, h3, h2.congr h4⟩

lemma Hit.succ {d t : ℕ} (h : ∀ r, Hit d t r) (r : R) : Hit d (t + 1) r := by
  obtain ⟨u, h1, h2⟩ := h (tl r)
  exact ⟨u, h1.tl_head, h2⟩

lemma Hit.of_le {d t t' : ℕ} (h : ∀ r, Hit d t r) (ht : t ≤ t') : ∀ r, Hit d t' r := by
  induction t', ht using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact fun r => Hit.succ ih r

/-! ### Chains of lifts and their cuts -/

/-- A chain of lifts with the row `0` cut at `0`; `s` is the string of first-child colours
(it excludes the letter `z 0 0`). -/
structure Cut (z : ℕ → ℤ → Bool) (s : R) : Prop where
  zero : z 0 ∈ Xs
  lift : ∀ j, z (j + 1) ∈ Q (s j)
  der : ∀ j, Dz (z (j + 1)) = z j

/-- The cut at `0` is a transition of row `0`, with ray `r`. -/
structure Tr (z : ℕ → ℤ → Bool) (r : R) : Prop where
  mem : ∀ j, z j ∈ Q (r j)
  der : ∀ j, Dz (z (j + 1)) = z j

lemma Tr.cut {z : ℕ → ℤ → Bool} {r : R} (h : Tr z r) : Cut z (tl r) :=
  ⟨(h.mem 0).1, fun j => h.mem (j + 1), h.der⟩

lemma Cut.tail {z : ℕ → ℤ → Bool} {s : R} (h : Cut z s) : Tr (fun j => z (j + 1)) s :=
  ⟨h.lift, fun j => h.der (j + 1)⟩

/-- **Lemma 10.1(a).** -/
lemma Tr.sh {z : ℕ → ℤ → Bool} {r : R} (h : Tr z r) : Tr (fun j => z (j + 1)) (tl r) := h.cut.tail

/-- The position in row `j` of the cut `a` of row `0`. -/
def mv (z : ℕ → ℤ → Bool) (a : ℤ) : ℕ → ℤ
  | 0 => a
  | j + 1 => rs (z (j + 1)) (mv z a j)

/-- The chain recentred at the cut `a` of row `0`. -/
def Mv (z : ℕ → ℤ → Bool) (a : ℤ) : ℕ → ℤ → Bool := fun j => zsh (mv z a j) (z j)

lemma Mv_zero (z : ℕ → ℤ → Bool) (a : ℤ) : Mv z a 0 = zsh a (z 0) := rfl

section
variable {z : ℕ → ℤ → Bool} {s : R}

lemma Cut.mv (h : Cut z s) (a : ℤ) : Cut (Mv z a) fun j => z (j + 1) (mv z a (j + 1)) := by
  refine ⟨zsh_mem_Xs h.zero _, fun j => ?_, fun j => ?_⟩
  · have hN := noTri_of_mem_Xs (h.lift j).1
    exact ⟨zsh_mem_Xs (h.lift j).1 _, isRS_zsh.2 (by rw [zero_add]; exact isRS_rs hN (h.lift j).2.1 _),
      by rw [Mv, zsh_apply, zero_add]⟩
  · have hN := noTri_of_mem_Xs (h.lift j).1
    change Dz (zsh (rs (z (j + 1)) (Ray.mv z a j)) (z (j + 1))) = _
    rw [Dz_shift hN (h.lift j).2.1, h.der]; rfl

lemma Cut.unique {s' : R} (h : Cut z s) (h' : Cut z s') : s = s' :=
  funext fun j => (h.lift j).2.2.symm.trans (h'.lift j).2.2

lemma Cut.mv_add (h : Cut z s) (a b : ℤ) (j : ℕ) :
    Ray.mv z (a + b) j = Ray.mv z a j + Ray.mv (Mv z a) b j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hN := noTri_of_mem_Xs (h.lift j).1
    change rs _ _ = rs _ _ + rs (zsh (rs (z (j + 1)) (Ray.mv z a j)) (z (j + 1))) _
    rw [rs_shift hN (h.lift j).2.1, ih]; ring

lemma Cut.Mv_Mv (h : Cut z s) (a b : ℤ) : Mv (Mv z a) b = Mv z (a + b) := by
  funext j
  rw [Mv, Mv, Mv, zsh_zsh, h.mv_add, add_comm]

lemma mv_zero (z : ℕ → ℤ → Bool) (j : ℕ) : Ray.mv z 0 j = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Ray.mv, ih, rs_zero]

lemma Mv_zero' (z : ℕ → ℤ → Bool) : Mv z 0 = z := by
  funext j; rw [Mv, mv_zero, zsh_zero]

lemma mv_succ (z : ℕ → ℤ → Bool) (a : ℤ) (j : ℕ) :
    Ray.mv z a (j + 1) = Ray.mv (fun j => z (j + 1)) (rs (z 1) a) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Ray.mv, ih]; rfl

lemma Mv_tail (z : ℕ → ℤ → Bool) (a : ℤ) :
    (fun j => Mv z a (j + 1)) = Mv (fun j => z (j + 1)) (rs (z 1) a) := by
  funext j; rw [Mv, Mv, mv_succ]

/-- Crossing a letter `c` applies `g_c`, one coordinate at a time. -/
lemma Cut.cross_aux (j : ℕ) : ∀ {z s}, Cut z s →
    Agr (j + 1) (fun j => z (j + 1) (Ray.mv z 1 (j + 1))) (g (z 0 0) s) := by
  induction j with
  | zero =>
    intro z s h
    have hN := noTri_of_mem_Xs (h.lift 0).1
    intro k hk
    obtain rfl : k = 0 := by omega
    change z 1 (rs (z 1) 1) = !s 0
    have := letter_rs_succ hN (h.lift 0).2.1 0
    rw [zero_add, rs_zero, (h.lift 0).2.2] at this
    exact this
  | succ j ih =>
    intro z s h
    have hN := noTri_of_mem_Xs (h.lift 0).1
    refine agr_succ.2 ⟨?_, ?_⟩
    · change z 1 (rs (z 1) 1) = !s 0
      have := letter_rs_succ hN (h.lift 0).2.1 0
      rw [zero_add, rs_zero, (h.lift 0).2.2] at this
      exact this
    · have hT : Cut (fun j => z (j + 1)) (tl s) := h.tail.cut
      have e1 : rs (z 1) 1 = val (z 0 0) := by
        have := rs_succ_eq hN (h.lift 0).2.1 0
        rw [zero_add, rs_zero, h.der] at this; simpa using this
      have e : (tl fun j => z (j + 1) (Ray.mv z 1 (j + 1))) = fun j =>
          (fun j => z (j + 1)) (j + 1) (Ray.mv (fun j => z (j + 1)) (val (z 0 0)) (j + 1)) := by
        funext k
        change z (k + 2) (Ray.mv z 1 (k + 2)) = _
        rw [mv_succ, e1]
      rw [e, tl_g]
      have I1 := ih hT
      have h0 : z 1 0 = s 0 := (h.lift 0).2.2
      cases hc : z 0 0
      · simp only [zero_add, h0] at I1
        simpa [val] using I1
      · have hT' := hT.mv 1
        have I2 := ih hT'
        have h1 : Mv (fun j => z (j + 1)) 1 0 0 = s 0 := by
          change z 1 (0 + 1) = s 0
          have : Dz (z 1) 0 = true := by rw [h.der]; exact hc
          rw [Dz, rs_zero] at this
          rw [← h0]; exact (of_decide_eq_true this).symm
        have e2 : (fun j => Mv (fun j => z (j + 1)) 1 (j + 1)
            (Ray.mv (Mv (fun j => z (j + 1)) 1) 1 (j + 1))) = fun j => (fun j => z (j + 1)) (j + 1)
              (Ray.mv (fun j => z (j + 1)) (val true) (j + 1)) := by
          funext k
          rw [show ((val true : ℕ) : ℤ) = 1 + 1 by simp [val], hT.mv_add, Mv, zsh_apply]
          exact congrArg _ (add_comm _ _)
        rw [e2, h1] at I2
        simp only [zero_add, h0] at I1
        rw [ite_eq_left rfl]
        exact fun k hk => (I2 k hk).trans (g_congr I1 k hk)

/-- **Crossing.** Crossing a letter `c` maps the string of first-child colours by `g_c`. -/
theorem Cut.cross (h : Cut z s) : Cut (Mv z 1) (g (z 0 0) s) := by
  have : (fun j => z (j + 1) (Ray.mv z 1 (j + 1))) = g (z 0 0) s :=
    funext fun j => Cut.cross_aux j h j (by omega)
  exact this ▸ h.mv 1

/-- Crossing backwards. -/
theorem Cut.cross_back (h : Cut z s) : Cut (Mv z (-1)) (gi (z 0 (-1)) s) := by
  have h1 := (h.mv (-1)).cross
  rw [h.Mv_Mv, neg_add_cancel, Mv_zero'] at h1
  have e : Mv z (-1) 0 0 = z 0 (-1) := by rw [Mv_zero, zsh_apply, zero_add]
  rw [e] at h1
  have h2 := congrArg (gi (z 0 (-1))) (h1.unique h)
  rw [gi_g] at h2
  exact h2 ▸ h.mv (-1)

/-- **Lemma 10.1(b).** The cut between the two children of the double: it is not a transition one
row later, and it is a transition two rows later, with ray `Υ r`. -/
theorem Tr.ups {z : ℕ → ℤ → Bool} {r : R} (h : Tr z r) :
    ∃ a : ℤ, a = (if r 0 then 1 else -1) ∧ ¬ IsRS (z 1) a ∧
      Tr (fun j => Mv (fun j => z (j + 1)) a (j + 1)) (Ups r) := by
  have hT : Cut (fun j => z (j + 1)) (tl (tl r)) := h.sh.cut
  have hN := noTri_of_mem_Xs (h.mem 1).1
  have h0 := (h.mem 0).2.2
  have h1 := (h.mem 1).2.2
  have hr := (h.mem 0).2.1
  refine ⟨_, rfl, ?_, ?_⟩
  · cases hc : r 0
    · have hm : Dz (z 1) (-1) = true := by
        rw [h.der]
        have : z 0 (0 - 1) ≠ z 0 0 := hr
        rw [h0, hc] at this; simpa using this
      have hs := rs_succ_eq hN (h.mem 1).2.1 (-1)
      rw [hm, neg_add_cancel, rs_zero] at hs
      have hs : rs (z 1) (-1) = -2 := by simp [val] at hs; omega
      rw [Dz, hs] at hm
      simpa [IsRS] using of_decide_eq_true hm
    · have hm : Dz (z 1) 0 = true := by rw [h.der, h0, hc]
      rw [Dz, rs_zero] at hm
      simpa [IsRS] using of_decide_eq_true hm
  · cases hc : r 0
    · have := hT.cross_back.tail
      rw [Ups, hc]
      have e : z 1 (-1) = !r 1 := by
        have := (h.mem 1).2.1
        rw [IsRS, h1] at this
        revert this; rw [zero_sub]; cases z 1 (-1) <;> cases r 1 <;> simp
      simpa [e] using this
    · have := hT.cross.tail
      rw [Ups, hc]
      simpa [h1] using this

/-- **Lemma 10.1.** Every member of `𝒪_t(r)` is the ray of a transition of row `t`. -/
theorem Tr.orb {z : ℕ → ℤ → Bool} {r u : R} {t : ℕ} (h : Tr z r) (hu : Orb r t u) :
    ∃ m : ℕ → ℤ, Tr (fun j => zsh (m j) (z (j + t))) u := by
  induction hu with
  | refl => exact ⟨fun _ => 0, by simpa using h⟩
  | @sh t u _ ih =>
    obtain ⟨m, hm⟩ := ih
    exact ⟨fun j => m (j + 1), by simpa only [add_right_comm, add_assoc] using hm.sh⟩
  | @up t u _ ih =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨a, -, -, h2⟩ := hm.ups
    refine ⟨fun j => mv (fun j => zsh (m (j + 1)) (z (j + 1 + t))) a (j + 1) + m (j + 2), ?_⟩
    have e : (fun j => Mv (fun j => zsh (m (j + 1)) (z (j + 1 + t))) a (j + 1)) = fun j =>
        zsh (mv (fun j => zsh (m (j + 1)) (z (j + 1 + t))) a (j + 1) + m (j + 2))
          (z (j + (t + 2))) := by
      funext j
      rw [Mv, zsh_zsh]
      congr 2; omega
    rwa [e] at h2

/-- **Lemma 10.1(c).** Every ray occurs. -/
theorem exists_tr (r : R) : ∃ z, Tr z r := by
  obtain ⟨y, hy⟩ := nonempty_Xs
  let z : ℕ → ℤ → Bool := fun j => Nat.rec (lf (r 0) y) (fun j x => lf (r (j + 1)) x) j
  have hz : ∀ j, z j ∈ Q (r j) := by
    intro j
    induction j with
    | zero => exact lf_mem hy _
    | succ j ih => exact lf_mem ih.1 _
  exact ⟨z, hz, fun j => Dz_lf (hz j).1 _⟩

/-- Transitions of row `0` extend to chains inside a history. -/
theorem exists_tr_hist (h : Hi B) {x : ℤ → Bool} (hx : x ∈ (h.1 0).1) (h0 : IsRS x 0) :
    ∃ z r, Tr z r ∧ z 0 = x ∧ ∀ j, z j ∈ (h.1 j).1 := by
  have step : ∀ j (y : (h.1 j).1), ∃ y' : (h.1 (j + 1)).1, ∃ c, y'.1 = lf c y.1 := by
    intro j y
    obtain ⟨c, hc⟩ := lift_or (h.1 (j + 1)) (z := y.1) (by rw [h.2]; exact y.2)
    exact ⟨⟨_, hc⟩, c, rfl⟩
  choose f hf using step
  let z : ∀ j, (h.1 j).1 := fun j => Nat.rec ⟨x, hx⟩ (fun j y => f j y) j
  have hX : ∀ j, (z j).1 ∈ Xs := fun j => B.sub ((h.1 j).2.sub (z j).2)
  refine ⟨fun j => (z j).1, fun j => (z j).1 0, ⟨fun j => ?_, fun j => ?_⟩, rfl, fun j => (z j).2⟩
  · cases j with
    | zero => exact ⟨hX 0, h0, rfl⟩
    | succ j =>
      obtain ⟨c, hc⟩ := hf j (z j)
      change (f j (z j)).1 ∈ Q ((f j (z j)).1 0)
      rw [hc]
      have := lf_mem (hX j) c
      exact ⟨this.1, this.2.1, rfl⟩
  · obtain ⟨c, hc⟩ := hf j (z j)
    change Dz (f j (z j)).1 = _
    rw [hc]; exact Dz_lf (hX j) c

/-- Every point of `X` has a transition. -/
lemma exists_isRS {x : ℤ → Bool} (hx : x ∈ Xs) : ∃ a : ℤ, IsRS x a := by
  by_contra hcon
  push Not at hcon
  have h1 := hcon 1; have h2 := hcon 2
  simp only [IsRS, not_not] at h1 h2
  exact noTri_of_mem_Xs hx 0 ⟨by simpa using h1, by simpa using h2⟩

end

end Ray
end DZ
end Kol
