/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.OMMarker
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Dynamics.Ergodic.Ergodic

/-!
# Omission markers: the derivative on the hull (omission-markers NOTE.md §3)

The hull `X_K` is `FC.Yh`, the shift is `zsh 1`, the run starts are `Bs`, the derivative is `Dz`,
and `Palm ξ` is the derivative `Dξ` of a law.

* `Dz_mem_Yh`, `continuous_Dz`, `Dz_ret`: **Lemma 3.1(a)**. `ret` is the return map to `Bs`.
* `MinSub`: minimal subsystems. `MinSub.ret_minimal`, `MinSub.deriv`: **Lemma 3.1(b)**.
* `ErgLaw`: ergodic invariant laws on `X_K`. `ErgLaw.palm`, `support_palm`: **Lemma 3.1(c)**.
* `exists_minSub`, `lemma32`, `lemma32_unique`: **Lemma 3.2**.
-/

namespace Kol
namespace OM

open List TT Set
open FC (Yh)

/-! ### The hull -/

lemma zsh_mem_Yh {x : ℤ → Bool} (hx : x ∈ Yh) (m : ℤ) : zsh m x ∈ Yh := fun a n => by
  rw [wd_zsh]; exact hx _ _

lemma Yh_sub_Xs : Yh ⊆ Xs := fun x hx a n => by
  obtain ⟨p, hp⟩ := hx a n
  rw [hp, ← TT.ofFn_k]; exact TT.smooth_window p n

lemma noTri_of_mem_Yh {x : ℤ → Bool} (hx : x ∈ Yh) : NoTri x := noTri_of_mem_Xs (Yh_sub_Xs hx)

/-- `L(X_K) ⊆ L(K)`. -/
lemma Lg_Yh {w : List Bool} (hw : w ∈ Lg Yh) : ∃ p, seg p (p + w.length) = w := by
  obtain ⟨x, hx, a, h⟩ := hw
  obtain ⟨p, hp⟩ := hx a w.length
  exact ⟨p, by rw [← hp, h]⟩

lemma Lg_mono {A B : Set (ℤ → Bool)} (h : A ⊆ B) : Lg A ⊆ Lg B :=
  fun _ ⟨x, hx, r⟩ => ⟨x, h hx, r⟩

/-- A framed run expansion occurring in K is the expansion of a factor of K. -/
lemma seg_of_Fr {c : Bool} {v : List Bool} {p : ℕ}
    (h : seg p (p + (Fr c v).length) = Fr c v) : ∃ q, seg q (q + v.length) = v := by
  have hFl : 1 ≤ (Fx c v).length := by simp [Fx]
  have hl : (Fr c v).length = (Fx c v).length + 1 := by simp [Fr]
  rw [hl, seg_cons (by omega), Fr, List.cons.injEq] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨t, ht⟩ := Fx_head c v
  have h3 : k (p + 1) = c := by
    rw [seg_cons (by omega), ht] at h2; exact (List.cons.inj h2).1
  obtain ⟨q, hq⟩ := (RO.bd_iff (t := p + 1) (by omega)).2 (by
    rw [Nat.add_sub_cancel, h1, h3]; cases c <;> decide)
  have hqc : q.bodd = c := by rw [← h3, ← hq, k_P]
  refine ⟨q, ?_⟩
  -- the expansion of `seg q (q + |v|)`, with the next letter
  have e : Fx c (seg q (q + v.length)) = seg (P q) (P (q + v.length) + 1) := by
    rw [seg_snoc (P_mono (by omega)), Fx, ← hqc, E_seg (by omega), k_P, length_seg,
      Nat.add_sub_cancel_left, Nat.bodd_add]
  set N := max (P (q + v.length) + 1) (p + ((Fx c v).length + 1))
  refine Fx_unique (c := c) (L := seg (P q) N) (by simp [length_seg]) ?_ ?_
  · rw [e, ← seg_append (b := P (q + v.length) + 1)
      ((P_mono (by omega : q ≤ q + v.length)).trans (Nat.le_succ _)) (le_max_left _ _)]
    exact prefix_append _ _
  · rw [hq, ← seg_append (b := p + ((Fx c v).length + 1)) (by omega) (le_max_right _ _), h2]
    exact prefix_append _ _

/-- **Lemma 3.1(a)**, first half: `D` maps `B ∩ X_K` into `X_K`. -/
theorem Dz_mem_Yh {x : ℤ → Bool} (hx : x ∈ Yh) (h0 : IsRS x 0) : Dz x ∈ Yh := by
  intro a n
  have hT := noTri_of_mem_Yh hx
  set y := zsh (rs x a) x
  have hyY : y ∈ Yh := zsh_mem_Yh hx _
  have hy : NoTri y := hT.zsh _
  have hy0 : IsRS y 0 := isRS_zsh.mpr (by simpa using isRS_rs hT h0 a)
  have e : wd (Dz x) a n = wd (Dz y) 0 n := by rw [Dz_shift hT h0, wd_zsh, zero_add]
  rw [e]
  set v := wd (Dz y) 0 n
  have hv : v.length = n := length_wd _ _ _
  have hF : wd y (-1) (Fr (y 0) v).length = Fr (y 0) v := by
    rw [wd_Fr_iff hy]; rw [show (-1 : ℤ) + 1 = 0 by norm_num, zsh_zero, hv]; exact ⟨hy0, rfl, rfl⟩
  obtain ⟨p, hp⟩ := hyY (-1) (Fr (y 0) v).length
  obtain ⟨q, hq⟩ := seg_of_Fr (hp ▸ hF)
  exact ⟨q, by rw [← hv, hq]⟩

lemma continuous_eval_at {g : (ℤ → Bool) → ℤ} (hg : Continuous g) :
    Continuous fun x : ℤ → Bool => x (g x) := by
  have : Continuous fun q : (ℤ → Bool) × ℤ => q.1 q.2 :=
    continuous_prod_of_discrete_right.2 fun p => continuous_apply p
  exact this.comp (continuous_id.prodMk hg)

lemma continuous_rs (k : ℤ) : Continuous fun x => rs x k := by
  have c2 : ∀ φ : Bool × Bool → ℤ, Continuous φ := fun _ => continuous_of_discreteTopology
  have hn : ∀ n : ℕ, Continuous fun x => (nxt x)^[n] 0 := fun n => by
    induction n with
    | zero => exact continuous_const
    | succ n ih =>
        simp_rw [Function.iterate_succ_apply']
        exact ih.add ((c2 fun q => if q.1 = q.2 then 2 else 1).comp
          ((continuous_eval_at ih).prodMk (continuous_eval_at (ih.add continuous_const))))
  have hp : ∀ n : ℕ, Continuous fun x => (prv x)^[n] 0 := fun n => by
    induction n with
    | zero => exact continuous_const
    | succ n ih =>
        simp_rw [Function.iterate_succ_apply']
        exact ih.sub ((c2 fun q => if q.1 = q.2 then 2 else 1).comp
          ((continuous_eval_at (ih.sub continuous_const)).prodMk
            (continuous_eval_at (ih.sub continuous_const))))
  unfold rs; split_ifs
  · exact hn _
  · exact hp _

/-- **Lemma 3.1(a)**, second half: `D` is continuous. -/
theorem continuous_Dz : Continuous Dz :=
  continuous_pi fun k =>
    (continuous_of_discreteTopology (f := fun q : Bool × Bool => decide (q.1 = q.2))).comp
      ((continuous_eval_at (continuous_rs k)).prodMk
        (continuous_eval_at ((continuous_rs k).add continuous_const)))

lemma continuous_zsh (k : ℤ) : Continuous (zsh k) := continuous_pi fun _ => continuous_apply _

/-- The return map to `B`: move to the next run start. -/
def ret (x : ℤ → Bool) : ℤ → Bool := zsh (rs x 1) x

lemma continuous_ret : Continuous ret :=
  continuous_pi fun _ => continuous_eval_at (continuous_const.add (continuous_rs 1))

/-- **Lemma 3.1(a)**: `D` intertwines the return map to `B` with the shift. -/
theorem Dz_ret {x : ℤ → Bool} (hx : NoTri x) (h0 : IsRS x 0) : Dz (ret x) = zsh 1 (Dz x) :=
  Dz_shift hx h0 1

lemma ret_mem_Bs {x : ℤ → Bool} (hx : NoTri x) (h0 : IsRS x 0) : ret x ∈ Bs :=
  mem_Bs_iff.2 (isRS_zsh.2 (by simpa using isRS_rs hx h0 1))

lemma ret_zero {x : ℤ → Bool} (hx : NoTri x) (h0 : IsRS x 0) : ret x 0 = !x 0 := by
  have := letter_rs_succ hx h0 0
  simpa [ret] using this

lemma rs_one_cases (x : ℤ → Bool) : (rs x 1 = 1 ∧ x 0 ≠ x 1) ∨ (rs x 1 = 2 ∧ x 0 = x 1) := by
  by_cases h : x 0 = x 1 <;> simp [rs, nxt, h]

lemma isClosed_wd (a : ℤ) (n : ℕ) (P : List Bool → Prop) :
    IsClopen {x : ℤ → Bool | P (wd x a n)} := by
  have hc : Continuous fun x : ℤ → Bool => fun i : Fin n => x (a + i) :=
    continuous_pi fun _ => continuous_apply _
  exact (isClopen_discrete {g : Fin n → Bool | P (List.ofFn g)}).preimage hc

lemma isClosed_Yh : IsClosed Yh := by
  have : Yh = ⋂ a : ℤ, ⋂ n : ℕ, {x | ∃ p : ℕ, wd x a n = seg p (p + n)} := by
    ext; simp [FC.Yh]
  rw [this]
  exact isClosed_iInter fun a => isClosed_iInter fun n =>
    (isClosed_wd a n fun w => ∃ p : ℕ, w = seg p (p + n)).1

lemma isClopen_Bs : IsClopen Bs := by
  have : Bs = {x : ℤ → Bool | (fun q : Bool × Bool => q.1 ≠ q.2) (x (-1), x 0)} := rfl
  rw [this]
  exact (isClopen_discrete {q : Bool × Bool | q.1 ≠ q.2}).preimage
    ((continuous_apply (-1 : ℤ)).prodMk (continuous_apply (0 : ℤ)))

/-- Every point without `aaa` has a run start at `0` or `1`. -/
lemma exists_run_start {x : ℤ → Bool} (hx : NoTri x) : x ∈ Bs ∨ zsh 1 x ∈ Bs := by
  by_contra h
  simp only [Bs, Set.mem_ofPred_eq, not_or, not_not, zsh_apply] at h
  exact hx (-1) ⟨by simpa using h.1, by simpa using h.2⟩

/-- A neighbourhood of a point contains a cylinder. -/
lemma exists_cylinder {x : ℤ → Bool} {U : Set (ℤ → Bool)} (hU : U ∈ nhds x) :
    ∃ n : ℕ, {y | wd y (-n) (2 * n) = wd x (-n) (2 * n)} ⊆ U := by
  rw [nhds_pi, Filter.mem_pi] at hU
  obtain ⟨I, hI, t, ht, hs⟩ := hU
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ i ∈ I, -(n : ℤ) ≤ i ∧ i < n := by
    obtain ⟨M, hM⟩ := (hI.image Int.natAbs).bddAbove
    exact ⟨M + 1, fun i hi => by have := hM (Set.mem_image_of_mem _ hi); omega⟩
  refine ⟨n, fun y hy => hs fun i hi => ?_⟩
  have h1 := hn i hi
  have e : y i = x i := by
    have := List.ofFn_inj.1 (show List.ofFn _ = List.ofFn _ from hy)
    have := congrFun this ⟨(i + n).toNat, by omega⟩
    simp only at this
    rwa [show -(n : ℤ) + ((i + n).toNat : ℤ) = i by omega] at this
  rw [e]; exact mem_of_mem_nhds (ht i)

/-- Two words read in one point lie in a common window. -/
lemma directed_aux {Z : Set (ℤ → Bool)} {x : ℤ → Bool} (hx : x ∈ Z) {u v : List Bool} {a b : ℤ}
    (ha : wd x a u.length = u) (hb : wd x b v.length = v) :
    ∃ V ∈ Lg Z, u <:+: V ∧ v <:+: V := by
  have key : ∀ (w : List Bool) (c : ℤ) (n : ℕ), wd x c w.length = w → -(n : ℤ) ≤ c →
      c + w.length ≤ n → w <:+: wd x (-n) (2 * n) := by
    intro w c n hw h1 h2
    refine ⟨wd x (-n) (c + n).toNat, wd x (c + w.length) (n - c - w.length).toNat, ?_⟩
    have e : 2 * n = (c + n).toNat + w.length + (n - c - w.length).toNat := by omega
    rw [e, wd_add, wd_add, show -(n : ℤ) + ((c + n).toNat : ℕ) = c by omega, hw]
    congr 2; push_cast; omega
  set n := a.natAbs + b.natAbs + u.length + v.length
  exact ⟨_, wd_mem_Lg hx (-n) (2 * n), key u a n ha (by omega) (by omega),
    key v b n hb (by omega) (by omega)⟩

/-- Every run start is one of the `rs x n`. -/
lemma exists_rs_eq {x : ℤ → Bool} (hx : NoTri x) (h0 : IsRS x 0) {m : ℤ} (hm : IsRS x m) :
    ∃ n : ℤ, m = rs x n := by
  have grow : ∀ j : ℕ, rs x (-(j : ℤ)) ≤ -j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have := rs_lt_succ hx h0 (-((j + 1 : ℕ) : ℤ))
      rw [show -((j + 1 : ℕ) : ℤ) + 1 = -(j : ℤ) by push_cast; ring] at this
      push_cast at *; omega
  -- start from a run start to the left of `m`
  set l := rs x (-(m.natAbs : ℤ))
  have hl : l ≤ m := by have := grow m.natAbs; omega
  set y := zsh l x
  have hy : NoTri y := hx.zsh _
  have hy0 : IsRS y 0 := isRS_zsh.2 (by simpa using isRS_rs hx h0 _)
  have hk : IsRS y (m - l) := isRS_zsh.2 (by simpa using hm)
  have up : ∀ j : ℕ, (j : ℤ) ≤ rs y j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => have := rs_lt_succ hy hy0 j; push_cast; omega
  obtain ⟨n, -, hn⟩ := exists_rs_of_isRS hy hy0 hk (by omega) ((m - l).toNat + 1) (by
    have := up ((m - l).toNat + 1); push_cast at this ⊢; omega)
  refine ⟨-(m.natAbs : ℤ) + n, ?_⟩
  rw [rs_shift hx h0] at hn
  omega

/-! ### Minimal subsystems -/

/-- `A` is a minimal subsystem: nonempty, closed, shift-invariant, with no smaller one inside. -/
structure MinSub (A : Set (ℤ → Bool)) : Prop where
  ne : A.Nonempty
  closed : IsClosed A
  inv : ∀ x, zsh 1 x ∈ A ↔ x ∈ A
  min : ∀ C ⊆ A, C.Nonempty → IsClosed C → (∀ x, zsh 1 x ∈ C ↔ x ∈ C) → C = A

lemma inv_all {A : Set (ℤ → Bool)} (h : ∀ x, zsh 1 x ∈ A ↔ x ∈ A) (m : ℤ) (x : ℤ → Bool) :
    zsh m x ∈ A ↔ x ∈ A := by
  induction m using Int.induction_on with
  | zero => simp
  | succ n ih => rw [add_comm, ← zsh_zsh, h, ih]
  | pred n ih => rw [← h, zsh_zsh, show 1 + (-(n : ℤ) - 1) = -n by ring, ih]

/-- Every point of a minimal subsystem contains every word of its language. -/
lemma MinSub.occurs {A : Set (ℤ → Bool)} (hA : MinSub A) {w : List Bool} (hw : w ∈ Lg A)
    {x : ℤ → Bool} (hx : x ∈ A) : ∃ a : ℤ, wd x a w.length = w := by
  by_contra hno
  push Not at hno
  obtain ⟨y, hy, a, ha⟩ := hw
  have := hA.min (A ∩ ⋂ a : ℤ, {z | wd z a w.length ≠ w}) inter_subset_left
    ⟨x, hx, by simpa using hno⟩
    (hA.closed.inter (isClosed_iInter fun a => (isClosed_wd a w.length (· ≠ w)).1)) fun z => by
      simp only [Set.mem_inter_iff, hA.inv, Set.mem_iInter, Set.mem_ofPred_eq, wd_zsh]
      exact and_congr_right fun _ => ⟨fun h a => by simpa using h (a - 1), fun h a => h _⟩
  rw [← this] at hy
  exact (Set.mem_iInter.1 hy.2 a) ha

lemma MinSub.directed {A : Set (ℤ → Bool)} (hA : MinSub A) : Directed A := by
  intro u hu v hv
  obtain ⟨x, hx⟩ := hA.ne
  obtain ⟨a, ha⟩ := hA.occurs hu hx
  obtain ⟨b, hb⟩ := hA.occurs hv hx
  exact directed_aux hx ha hb

/-- **Lemma 3.1(b)**, first half: the return system on `A ∩ B` is minimal. -/
theorem MinSub.ret_minimal {A : Set (ℤ → Bool)} (hA : MinSub A) (hN : ∀ x ∈ A, NoTri x)
    {C : Set (ℤ → Bool)} (hC : C ⊆ A ∩ Bs) (hne : C.Nonempty) (hcl : IsClosed C)
    (hinv : ∀ x ∈ A ∩ Bs, ret x ∈ C ↔ x ∈ C) : C = A ∩ Bs := by
  -- the points whose run start at `0` or `1` lies in `C`
  set C' : Set (ℤ → Bool) := A ∩ ((C ∩ Bs) ∪ (Bsᶜ ∩ zsh 1 ⁻¹' C))
  have h1 : C' = A := by
    refine hA.min C' inter_subset_left ?_ ?_ fun x => ?_
    · obtain ⟨x, hx⟩ := hne
      exact ⟨x, (hC hx).1, Or.inl ⟨hx, (hC hx).2⟩⟩
    · exact hA.closed.inter ((hcl.inter isClopen_Bs.1).union
        (isClopen_Bs.compl.1.inter (hcl.preimage (continuous_zsh 1))))
    · simp only [C', Set.mem_inter_iff, hA.inv, Set.mem_union, Set.mem_preimage, Set.mem_compl_iff]
      refine and_congr_right fun hx => ?_
      have hT := hN x hx
      have hB1 : zsh 1 x ∈ C → zsh 1 x ∈ Bs := fun h => (hC h).2
      by_cases hB : x ∈ Bs
      · have h0 := mem_Bs_iff.1 hB
        have hr := hinv x ⟨hx, hB⟩
        rcases rs_one_cases x with ⟨e, h⟩ | ⟨e, h⟩
        · have e1 : ret x = zsh 1 x := by rw [ret, e]
          have hB' : zsh 1 x ∈ Bs := by simpa [Bs] using h
          rw [e1] at hr
          simp [hB, hB', hr]
        · have e1 : ret x = zsh 1 (zsh 1 x) := by rw [ret, e, zsh_zsh]; norm_num
          have hB' : zsh 1 x ∉ Bs := by simpa [Bs] using h
          rw [e1] at hr
          simp [hB, hB', hr]
      · have hB' : zsh 1 x ∈ Bs := (exists_run_start hT).resolve_left hB
        simp [hB, hB']
  refine subset_antisymm hC fun x hx => ?_
  have : x ∈ C' := h1 ▸ hx.1
  rcases this.2 with h | h
  · exact h.1
  · exact absurd hx.2 h.1

/-- The derivative `DA = D(A ∩ B)`. -/
def DA (A : Set (ℤ → Bool)) : Set (ℤ → Bool) := Dz '' (A ∩ Bs)

lemma DA_inv {A : Set (ℤ → Bool)} (hN : ∀ x ∈ A, NoTri x)
    (hS : ∀ x ∈ A, ∀ m, zsh m x ∈ A) {y : ℤ → Bool} (hy : y ∈ DA A) (m : ℤ) : zsh m y ∈ DA A := by
  obtain ⟨x, ⟨hx, hB⟩, rfl⟩ := hy
  have h0 := mem_Bs_iff.1 hB
  exact ⟨zsh (rs x m) x, ⟨hS x hx _, mem_Bs_iff.2 (isRS_zsh.2 (by
    simpa using isRS_rs (hN x hx) h0 m))⟩, Dz_shift (hN x hx) h0 m⟩

lemma DA_iff {A : Set (ℤ → Bool)} (hN : ∀ x ∈ A, NoTri x)
    (hS : ∀ x ∈ A, ∀ m, zsh m x ∈ A) (y : ℤ → Bool) : zsh 1 y ∈ DA A ↔ y ∈ DA A :=
  ⟨fun h => by simpa [zsh_zsh] using DA_inv hN hS h (-1), fun h => DA_inv hN hS h 1⟩

lemma DA_sub_Yh {A : Set (ℤ → Bool)} (hA : A ⊆ Yh) : DA A ⊆ Yh := by
  rintro _ ⟨x, ⟨hx, hB⟩, rfl⟩; exact Dz_mem_Yh (hA hx) (mem_Bs_iff.1 hB)

/-- **Lemma 3.1(b)**: `DA` is a minimal subsystem (of `X_K`, by `DA_sub_Yh`). -/
theorem MinSub.deriv {A : Set (ℤ → Bool)} (hA : MinSub A) (hN : ∀ x ∈ A, NoTri x) :
    MinSub (DA A) := by
  have hS : ∀ x ∈ A, ∀ m, zsh m x ∈ A := fun x hx m => (inv_all hA.inv m x).2 hx
  have hcl : IsClosed (A ∩ Bs) := hA.closed.inter isClopen_Bs.1
  refine ⟨?_, (hcl.isCompact.image continuous_Dz).isClosed, DA_iff hN hS, fun C hC hne hcC hi => ?_⟩
  · obtain ⟨x, hx⟩ := hA.ne
    rcases exists_run_start (hN x hx) with h | h
    · exact ⟨_, x, ⟨hx, h⟩, rfl⟩
    · exact ⟨_, zsh 1 x, ⟨hS x hx 1, h⟩, rfl⟩
  · have := hA.ret_minimal hN (C := A ∩ Bs ∩ Dz ⁻¹' C) inter_subset_left ?_
      (hcl.inter (hcC.preimage continuous_Dz)) fun x hx => ?_
    · refine subset_antisymm hC ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [← this] at hx; exact hx.2
    · obtain ⟨y, hy⟩ := hne
      obtain ⟨x, hx, rfl⟩ := hC hy
      exact ⟨x, hx, hy⟩
    · have h0 := mem_Bs_iff.1 hx.2
      have hT := hN x hx.1
      simp only [Set.mem_inter_iff, Set.mem_preimage, Dz_ret hT h0, hi, hx.1, hx.2,
        ret_mem_Bs hT h0, show ret x ∈ A from hS x hx.1 _, true_and]

/-- Every nonempty closed shift-invariant set contains a minimal subsystem. -/
theorem exists_minSub {Y : Set (ℤ → Bool)} (hne : Y.Nonempty) (hc : IsClosed Y)
    (hi : ∀ x, zsh 1 x ∈ Y ↔ x ∈ Y) : ∃ A ⊆ Y, MinSub A := by
  let S : Set (Set (ℤ → Bool)) := {C | C.Nonempty ∧ IsClosed C ∧ ∀ x, zsh 1 x ∈ C ↔ x ∈ C}
  obtain ⟨A, hAY, hA⟩ := zorn_superset_nonempty S (fun c hcS hch hcne => by
    refine ⟨⋂₀ c, ⟨?_, isClosed_sInter fun s hs => (hcS hs).2.1, fun x => ?_⟩,
      fun s hs => sInter_subset_of_mem hs⟩
    · have : Nonempty c := hcne.to_subtype
      rw [sInter_eq_iInter]
      refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _ ?_
        (fun s => (hcS s.2).1) (fun s => (hcS s.2).2.1.isCompact) fun s => (hcS s.2).2.1
      intro s t
      rcases hch.total s.2 t.2 with h | h
      · exact ⟨s, Subset.rfl, h⟩
      · exact ⟨t, h, Subset.rfl⟩
    · simp only [Set.mem_sInter]
      exact forall₂_congr fun s hs => (hcS hs).2.2 x) Y ⟨hne, hc, hi⟩
  exact ⟨A, hAY, hA.prop.1, hA.prop.2.1, hA.prop.2.2, fun C hCA h1 h2 h3 =>
    subset_antisymm hCA (hA.le_of_le ⟨h1, h2, h3⟩ hCA)⟩

/-! ### Lemma 3.2 -/

/-- The letter complement `C`. -/
def cpl (x : ℤ → Bool) : ℤ → Bool := fun z => !x z

lemma cpl_cpl (x : ℤ → Bool) : cpl (cpl x) = x := by funext z; simp [cpl]

lemma continuous_cpl : Continuous cpl :=
  continuous_pi fun z => (continuous_of_discreteTopology (f := Bool.not)).comp (continuous_apply z)

lemma cpl_zsh (m : ℤ) (x : ℤ → Bool) : cpl (zsh m x) = zsh m (cpl x) := rfl

lemma wd_cpl (x : ℤ → Bool) (a : ℤ) (n : ℕ) : wd (cpl x) a n = (wd x a n).map (!·) := by
  simp [wd, cpl, List.map_ofFn, Function.comp_def]

lemma MinSub.cpl {A : Set (ℤ → Bool)} (hA : MinSub A) : MinSub (OM.cpl ⁻¹' A) := by
  refine ⟨?_, hA.closed.preimage continuous_cpl, fun x => ?_, fun C hC hne hc hi => ?_⟩
  · obtain ⟨x, hx⟩ := hA.ne; exact ⟨OM.cpl x, by simpa [cpl_cpl] using hx⟩
  · simp only [Set.mem_preimage, cpl_zsh, hA.inv]
  · have := hA.min (OM.cpl ⁻¹' C) (fun x hx => by simpa [cpl_cpl] using hC hx)
      (by obtain ⟨x, hx⟩ := hne; exact ⟨OM.cpl x, by simpa [cpl_cpl] using hx⟩)
      (hc.preimage continuous_cpl) (fun x => by simp only [Set.mem_preimage, cpl_zsh, hi])
    rw [← this]; ext x; simp [cpl_cpl]

/-- Condition (II) of the note: K has a parity lock of some length. Condition (I) is its
negation. -/
def CondII : Prop := ∃ n, PL.Lock n

/-- Condition (I): for every `n`, some length-`n` factor of K occurs at positions of both
parities. -/
def CondI : Prop := ∀ n, ∃ i j : ℕ, seg i (i + n) = seg j (j + n) ∧ i.bodd ≠ j.bodd

lemma condI_iff : CondI ↔ ¬ CondII := by
  simp only [CondI, CondII, PL.Lock]; push Not; rfl

/-- Under (I), some point of the hull has its complement in the hull. -/
lemma exists_cpl_pair (h : CondI) : ∃ x ∈ Yh, cpl x ∈ Yh := by
  let F : ℕ → Set (ℤ → Bool) := fun n =>
    {x | (∃ p, wd x (-n) (2 * n) = seg p (p + 2 * n)) ∧
      ∃ p, (wd x (-n) (2 * n)).map (!·) = seg p (p + 2 * n)}
  have hsub : ∀ (x : ℤ → Bool) (n : ℕ) (a : ℤ) (l : ℕ), -(n : ℤ) ≤ a → a + l ≤ n →
      (∃ p, wd x (-n) (2 * n) = seg p (p + 2 * n)) → ∃ p, wd x a l = seg p (p + l) := by
    rintro x n a l h1 h2 ⟨p, hp⟩
    set i := (a + n).toNat with hi
    refine ⟨p + i, ?_⟩
    have e1 : wd x a l = ((wd x (-n) (2 * n)).drop i).take l := by
      rw [show 2 * n = i + (2 * n - i) by omega, wd_drop, wd_take _ _ (by omega)]
      congr 1; omega
    rw [e1, hp, PL.seg_drop, PL.seg_take (by omega)]
  have hF : ∀ n x, x ∈ F n ↔ (∃ p, wd x (-n) (2 * n) = seg p (p + 2 * n)) ∧
      ∃ p, wd (cpl x) (-n) (2 * n) = seg p (p + 2 * n) := by
    intro n x; simp only [F, Set.mem_ofPred_eq, wd_cpl]
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed F
    (directed_of_isDirected_le fun m n hmn x hx => by
      rw [hF] at hx ⊢
      have hc : (m : ℤ) ≤ n := by exact_mod_cast hmn
      exact ⟨hsub x n _ _ (by omega) (by push_cast; omega) hx.1,
        hsub _ n _ _ (by omega) (by push_cast; omega) hx.2⟩)
    (fun n => by
      obtain ⟨i, j, e, hij⟩ := h (2 * n)
      have ei := E_seg (Nat.le_add_right i (2 * n))
      have ej := E_seg (Nat.le_add_right j (2 * n))
      have hb : j.bodd = !i.bodd := by
        revert hij; cases i.bodd <;> cases j.bodd <;> simp
      rw [← e, hb, E_not_map] at ej
      have li := PL.P_add_le i (2 * n)
      have lj := PL.P_add_le j (2 * n)
      refine ⟨fun z => (seg (P i) (P i + 2 * n)).getD (z + n).toNat false, ?_⟩
      have hw : wd (fun z => (seg (P i) (P i + 2 * n)).getD (z + n).toNat false) (-n) (2 * n) =
          seg (P i) (P i + 2 * n) := by
        apply List.ext_getElem (by simp [length_seg])
        intro m h1 h2
        simp only [wd, List.getElem_ofFn]
        rw [show (-(n : ℤ) + m + n).toNat = m by omega, List.getD_eq_getElem _ _ h2]
      refine ⟨⟨P i, hw⟩, P j, ?_⟩
      rw [hw, ← PL.seg_take li, ← ei, List.map_take, ej, PL.seg_take lj])
    (fun n => ((isClosed_wd (-n) (2 * n) fun w => (∃ p, w = seg p (p + 2 * n)) ∧
      ∃ p, w.map (!·) = seg p (p + 2 * n)).1).isCompact)
    (fun n => (isClosed_wd (-n) (2 * n) fun w => (∃ p, w = seg p (p + 2 * n)) ∧
      ∃ p, w.map (!·) = seg p (p + 2 * n)).1)
  simp only [Set.mem_iInter, hF] at hx
  exact ⟨x, fun a l => hsub x (a.natAbs + l) a l (by omega) (by omega) (hx _).1,
    fun a l => hsub _ (a.natAbs + l) a l (by omega) (by omega) (hx _).2⟩

lemma Yh_inv (x : ℤ → Bool) : zsh 1 x ∈ Yh ↔ x ∈ Yh :=
  ⟨fun h => by simpa [zsh_zsh] using zsh_mem_Yh h (-1), fun h => zsh_mem_Yh h 1⟩

/-- **Lemma 3.2.** Under (I) there is a minimal subsystem `A ⊆ X_K` with `CA ⊆ X_K`. -/
theorem lemma32 (h : CondI) : ∃ A ⊆ Yh, MinSub A ∧ cpl ⁻¹' A ⊆ Yh := by
  obtain ⟨x, hx, hc⟩ := exists_cpl_pair h
  obtain ⟨A, hAY, hA⟩ := exists_minSub (Y := Yh ∩ cpl ⁻¹' Yh) ⟨x, hx, hc⟩
    (isClosed_Yh.inter (isClosed_Yh.preimage continuous_cpl)) (fun x => by
      simp only [Set.mem_inter_iff, Set.mem_preimage, cpl_zsh, Yh_inv])
  exact ⟨A, fun x hx => (hAY hx).1, hA, fun x hx => by simpa [cpl_cpl] using (hAY hx).2⟩

/-- **Lemma 3.2**, second half: a unique minimal subsystem is closed under complement. -/
theorem lemma32_unique (h : CondI) {A : Set (ℤ → Bool)}
    (hU : ∀ A' ⊆ Yh, MinSub A' → A' = A) : cpl ⁻¹' A = A := by
  obtain ⟨A', h1, h2, h3⟩ := lemma32 h
  rw [← hU A' h1 h2] at *
  exact (hU _ h3 h2.cpl).trans (hU A' h1 h2).symm

/-! ### Laws -/

open MeasureTheory
open scoped ENNReal

/-- An ergodic invariant law on the hull `X_K`. -/
structure ErgLaw (ξ : Measure (ℤ → Bool)) : Prop where
  prob : IsProbabilityMeasure ξ
  erg : Ergodic (zsh 1) ξ
  carried : ξ Yhᶜ = 0

lemma measurableSet_Yh : MeasurableSet Yh := isClosed_Yh.measurableSet

lemma ErgLaw.mem_MX {ξ : Measure (ℤ → Bool)} (h : ErgLaw ξ) : ξ ∈ MX :=
  ⟨h.prob, h.erg.toMeasurePreserving, measure_mono_null (compl_subset_compl.2 Yh_sub_Xs) h.carried⟩

lemma ErgLaw.support_sub {ξ : Measure (ℤ → Bool)} (h : ErgLaw ξ) : ξ.support ⊆ Yh :=
  Measure.support_subset_of_isClosed isClosed_Yh (mem_ae_iff.2 h.carried)

lemma ErgLaw.support_inv {ξ : Measure (ℤ → Bool)} (h : ErgLaw ξ) {x : ℤ → Bool}
    (hx : x ∈ ξ.support) (m : ℤ) : zsh m x ∈ ξ.support := by
  rw [Measure.mem_support_iff_forall] at hx ⊢
  have key : ∀ (n : ℕ) (S : Set (ℤ → Bool)), MeasurableSet S → ξ (zsh n ⁻¹' S) = ξ S :=
    fun n S hS => MX.preimage h.mem_MX hS
  intro U hU
  obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.1 hU
  have h1 : 0 < ξ (zsh m ⁻¹' V) := hx _ ((hV.preimage (continuous_zsh m)).mem_nhds hxV)
  refine lt_of_lt_of_le (lt_of_lt_of_le h1 (le_of_eq ?_)) (measure_mono hVU)
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · exact key n V hV.measurableSet
  · rw [← key n _ (hV.preimage (continuous_zsh _)).measurableSet, ← Set.preimage_comp]
    have : (zsh (-(n : ℤ))) ∘ (zsh n) = id := by funext x; simp [zsh_zsh]
    rw [this, Set.preimage_id]

/-- Almost every point of an ergodic law contains a word of the language of the support. -/
lemma ErgLaw.ae_occurs {ξ : Measure (ℤ → Bool)} (h : ErgLaw ξ) {w : List Bool}
    (hw : w ∈ Lg ξ.support) : ∀ᵐ x ∂ξ, ∃ a : ℤ, wd x a w.length = w := by
  set U : Set (ℤ → Bool) := {x | ∃ a : ℤ, wd x a w.length = w}
  have hU : MeasurableSet U := by
    have : U = ⋃ a : ℤ, {x | wd x a w.length = w} := by ext; simp [U]
    rw [this]; exact .iUnion fun a => measurableSet_wd a _ (· = w)
  have hinv : zsh 1 ⁻¹' U = U := by
    ext x; simp only [U, Set.mem_preimage, Set.mem_ofPred_eq, wd_zsh]
    exact ⟨fun ⟨a, ha⟩ => ⟨_, ha⟩, fun ⟨a, ha⟩ => ⟨a - 1, by simpa using ha⟩⟩
  rcases h.erg.toPreErgodic.measure_self_or_compl_eq_zero hU.nullMeasurableSet
    (by rw [hinv]) with h0 | h0
  · obtain ⟨x, hx, a, ha⟩ := hw
    have := (Measure.mem_support_iff_forall x).1 hx {y | wd y a w.length = w}
      ((isClosed_wd a _ (· = w)).2.mem_nhds ha)
    exact absurd (measure_mono_null (show {y | wd y a w.length = w} ⊆ U from fun y hy => ⟨a, hy⟩) h0) this.ne'
  · exact h0

lemma ErgLaw.directed {ξ : Measure (ℤ → Bool)} (h : ErgLaw ξ) : Directed ξ.support := by
  intro u hu v hv
  have := h.prob
  obtain ⟨x, hx, ⟨a, ha⟩, b, hb⟩ :=
    ((show ∀ᵐ x ∂ξ, x ∈ ξ.support from Measure.support_mem_ae).and
      ((h.ae_occurs hu).and (h.ae_occurs hv))).exists
  exact directed_aux hx ha hb

/-- **Lemma 3.1(c)**, the support: `supp Dξ = D(supp ξ ∩ B)`. -/
theorem support_palm {ξ : Measure (ℤ → Bool)} (h : ErgLaw ξ) :
    (Palm ξ).support = DA ξ.support := by
  have := h.prob
  have hcl : IsClosed (DA ξ.support) :=
    ((Measure.isClosed_support.inter isClopen_Bs.1).isCompact.image continuous_Dz).isClosed
  apply subset_antisymm
  · refine Measure.support_subset_of_isClosed hcl (mem_ae_iff.2 ?_)
    have h0 : ξ (Bs ∩ Dz ⁻¹' (DA ξ.support)ᶜ) = 0 :=
      measure_mono_null (t := ξ.supportᶜ) (fun x hx hs => hx.2 ⟨x, ⟨hs, hx.1⟩, rfl⟩)
        Measure.measure_compl_support
    rw [Palm_apply ξ hcl.measurableSet.compl, h0, mul_zero]
  · rintro _ ⟨x, ⟨hx, hB⟩, rfl⟩
    rw [Measure.mem_support_iff_forall] at hx ⊢
    intro U hU
    obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.1 hU
    refine lt_of_lt_of_le ?_ (measure_mono hVU)
    rw [Palm_apply ξ hV.measurableSet]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))
      (hx _ ((isClopen_Bs.2.inter (hV.preimage continuous_Dz)).mem_nhds ⟨hB, hxV⟩)).ne'

/-- **Lemma 3.1(c)**: `Dξ` is an ergodic invariant law on `X_K`. -/
theorem ErgLaw.palm {ξ : Measure (ℤ → Bool)} (h : ErgLaw ξ) : ErgLaw (Palm ξ) := by
  have hM := MX.palm_mem h.mem_MX
  have := h.prob
  refine ⟨hM.1, Ergodic.of_preimage_eq hM.2.1 fun S hS hinv => ?_, ?_⟩
  · have hi : ∀ x, zsh 1 x ∈ S ↔ x ∈ S := fun x => by
      conv_rhs => rw [← hinv]
      rfl
    set U : Set (ℤ → Bool) := {x | ∃ m : ℤ, zsh m x ∈ Bs ∩ Dz ⁻¹' S}
    have hBS : MeasurableSet (Bs ∩ Dz ⁻¹' S) := measurableSet_Bs.inter (measurable_Dz hS)
    have hU : MeasurableSet U := by
      have : U = ⋃ m : ℤ, zsh m ⁻¹' (Bs ∩ Dz ⁻¹' S) := by ext; simp [U]
      rw [this]; exact .iUnion fun m => measurable_zsh m hBS
    have hUinv : zsh 1 ⁻¹' U = U := by
      ext x; simp only [U, Set.mem_preimage, Set.mem_ofPred_eq, zsh_zsh]
      exact ⟨fun ⟨m, hm⟩ => ⟨_, hm⟩, fun ⟨m, hm⟩ => ⟨m - 1, by simpa using hm⟩⟩
    rw [Filter.eventuallyEmptyOrUniv_iff']
    rcases h.erg.toPreErgodic.measure_self_or_compl_eq_zero hU.nullMeasurableSet
      (by rw [hUinv]) with h0 | h0
    · left
      have h1 : ξ (Bs ∩ Dz ⁻¹' S) = 0 :=
        measure_mono_null (show Bs ∩ Dz ⁻¹' S ⊆ U from fun x hx => ⟨0, by simpa using hx⟩) h0
      rw [ae_eq_empty, Palm_apply ξ hS, h1, mul_zero]
    · right
      rw [ae_eq_univ, Palm_apply ξ hS.compl]
      have hsub : Bs ∩ Dz ⁻¹' Sᶜ ⊆ Uᶜ ∪ Yhᶜ := by
        rintro x ⟨hB, hx⟩
        by_cases hY : x ∈ Yh
        · left
          rintro ⟨m, hmB, hmS⟩
          have hT := noTri_of_mem_Yh hY
          have hx0 := mem_Bs_iff.1 hB
          have hm : IsRS x m := by simpa using isRS_zsh.1 (mem_Bs_iff.1 hmB)
          obtain ⟨n, hn⟩ := exists_rs_eq hT hx0 hm
          rw [Set.mem_preimage, hn, Dz_shift hT hx0] at hmS
          exact hx ((inv_all hi n _).1 hmS)
        · exact Or.inr hY
      rw [show ξ (Bs ∩ Dz ⁻¹' Sᶜ) = 0 from measure_mono_null hsub (measure_union_null h0 h.carried),
        mul_zero]
  · have h0 : ξ (Bs ∩ Dz ⁻¹' Yhᶜ) = 0 := measure_mono_null (t := Yhᶜ)
      (fun x hx hY => hx.2 (Dz_mem_Yh hY (mem_Bs_iff.1 hx.1))) h.carried
    rw [Palm_apply ξ measurableSet_Yh.compl, h0, mul_zero]

end OM
end Kol
