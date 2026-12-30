import CcSum
import KolakoskiCore.TileEmbed

/-!
# The letters with a controlled error

If one beginning of columns is rare in a word, linear maps of the bare tables give the tables with letters with a small
error.
-/

namespace Kol.Cc

open List

/-- The data: counts of the columns before the sites, behind the sites, and before the sites of the image. -/
abbrev Data (R : Type*) := (List Bool → R) × (List Bool → R) × (List Bool → R)

/-- The typed tables: letters `a` of the word at the column `e z`, and letters `e` of the image at the column `z`. -/
abbrev Tabs (R : Type*) := (Bool → Bool → List Bool → R) × (Bool → List Bool → R)

section Maps

variable {R : Type*} [CommRing R]

/-- Reading one entry of the first table. -/
def evN (x : List Bool) : Data R →ₗ[R] R := (LinearMap.proj x).comp (LinearMap.fst R _ _)
/-- Reading one entry of the second table. -/
def evB (x : List Bool) : Data R →ₗ[R] R :=
  (LinearMap.proj x).comp ((LinearMap.fst R _ _).comp (LinearMap.snd R _ _))
/-- Reading one entry of the third table. -/
def evM (x : List Bool) : Data R →ₗ[R] R :=
  (LinearMap.proj x).comp ((LinearMap.snd R _ _).comp (LinearMap.snd R _ _))

/-- The sum `S = u₀ + u₁`, from (2.3). -/
def eS (z : List Bool) : Data R →ₗ[R] R := evM z - evB (true :: g false z) - evB (false :: g true z)

/-- The difference of `u₁` along a crossing. -/
def eD : Bool → List Bool → Data R →ₗ[R] R
  | true, z => evN (true :: z) - evB (false :: g true z)
  | false, z => eS z - eS (ginv false z) - (evN (false :: z) - evB (true :: g false z))

/-- The estimate of `u₁` at `z`, computed along a path. -/
def est (e : Bool) : List (Bool × Bool) → List Bool → Data R →ₗ[R] R
  | [], z => if e then 0 else eS z
  | (a, true) :: s, z => est e s (g a z) - eD a (g a z)
  | (a, false) :: s, z => est e s (ginv a z) + eD a z

/-- The estimates of `u₀` and `u₁`. -/
def eU (e : Bool) (s : List (Bool × Bool)) (z : List Bool) : Bool → Data R →ₗ[R] R
  | true => est e s z
  | false => eS z - est e s z

/-- The linear map to the typed tables; `s` gives a path for the first `r` digits. -/
def phi (e : Bool) (r : ℕ) (s : List Bool → List (Bool × Bool)) : Data R →ₗ[R] Tabs R :=
  LinearMap.prod
    (LinearMap.pi fun a => LinearMap.pi fun f => LinearMap.pi fun z =>
      if a then eU e (s (z.take r)) z f else evN (f :: z) - eU e (s (z.take r)) z f)
    (LinearMap.pi fun f => LinearMap.pi fun z => evB ((!f) :: g f z) + eU e (s (z.take r)) z f)

/-- Data and tables that belong together, for columns `e z` with `z` of `h` digits. -/
def Fit (h : ℕ) (D : Data R) (T : Tabs R) : Prop :=
  Sol h (fun e z => D.1 (e :: z)) (fun e z => D.2.1 (e :: z)) D.2.2 (T.1 true) T.2 ∧
    ∀ e z, z.length = h → T.1 false e z = D.1 (e :: z) - T.1 true e z

lemma eS_eq {h : ℕ} {D : Data R} {T : Tabs R} (H : Fit h D T) {z : List Bool} (hz : z.length = h) :
    eS z D = T.1 true false z + T.1 true true z := (H.1.known hz).symm

lemma eD_eq {h : ℕ} {D : Data R} {T : Tabs R} (H : Fit h D T) (a : Bool) {z : List Bool} (hz : z.length = h) :
    eD a z D = T.1 true true z - T.1 true true (ginv a z) := by
  cases a
  · have h1 := H.1.one false z hz
    have e : eD false z D = eS z D - eS (ginv false z) D - (D.1 (false :: z) - D.2.1 (true :: g false z)) := rfl
    rw [e, eS_eq H hz, eS_eq H (by rw [length_ginv, hz])]
    simp only [Bool.not_false] at h1
    linear_combination h1
  · exact (H.1.one true z hz).symm

/-- The estimate is wrong by the count of the letter 2 at the end of the path. -/
lemma est_eq {h : ℕ} {D : Data R} {T : Tabs R} (H : Fit h D T) (e : Bool) (s : List (Bool × Bool)) : ∀ {z : List Bool},
    z.length = h → est e s z D = T.1 true true z + if e then -T.1 true e (act s z) else T.1 true e (act s z) := by
  induction s with
  | nil =>
    intro z hz
    cases e
    · change eS z D = _
      rw [eS_eq H hz]
      simp only [Bool.false_eq_true, ite_false, act]; ring
    · change (0 : R) = _
      simp only [ite_true, act]; ring
  | cons d s ih =>
    intro z hz
    obtain ⟨a, b⟩ := d
    cases b
    · have h1 := ih (z := ginv a z) (by rw [length_ginv, hz])
      have h2 := eD_eq H a hz
      change est e s (ginv a z) D + eD a z D = _
      rw [h1, h2]
      change _ = _ + if e then -T.1 true e (act s (ginv a z)) else T.1 true e (act s (ginv a z))
      ring
    · have h1 := ih (z := g a z) (by rw [length_g, hz])
      have h2 := eD_eq H a (z := g a z) (by rw [length_g, hz])
      rw [ginv_g] at h2
      change est e s (g a z) D - eD a (g a z) D = _
      rw [h1, h2]
      change _ = _ + if e then -T.1 true e (act s (g a z)) else T.1 true e (act s (g a z))
      ring

end Maps

section Sizes

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The sum of the absolute values of all entries of the six tables. -/
def sizeT (h : ℕ) (T : Tabs R) : R := su h fun z =>
  |T.1 true false z| + |T.1 true true z| + |T.1 false false z| + |T.1 false true z| + |T.2 false z| + |T.2 true z|

/-- The sum of the absolute values of all entries of the data. -/
def sizeD (h : ℕ) (D : Data R) : R :=
  su (h + 1) (fun x => |D.1 x|) + su (h + 1) (fun x => |D.2.1 x|) + su h fun z => |D.2.2 z|

/-- **Theorem 3 (a)** for tables: the error is at most `6 * 2^r` times the count of the columns that begin with
`e v`. -/
theorem phi_error {r q : ℕ} {D : Data R} {T : Tabs R} (H : Fit (r + q) D T) (h0 : ∀ e z, 0 ≤ T.1 true e z)
    (h1 : ∀ e z, T.1 true e z ≤ D.1 (e :: z)) (e : Bool) {v : List Bool} {s : List Bool → List (Bool × Bool)}
    (hs : ∀ p, p.length = r → act (s p) p = v) :
    sizeT (r + q) (phi e r s D - T) ≤ 6 * 2 ^ r * su q fun w => D.1 (e :: (v ++ w)) := by
  have pt : ∀ z, z.length = r + q → |(phi e r s D - T).1 true false z| + |(phi e r s D - T).1 true true z| +
      |(phi e r s D - T).1 false false z| + |(phi e r s D - T).1 false true z| + |(phi e r s D - T).2 false z| +
      |(phi e r s D - T).2 true z| = 6 * T.1 true e (act (s (z.take r)) z) := by
    intro z hz
    set c := T.1 true e (act (s (z.take r)) z) with hc
    have c0 : |c| = c := abs_of_nonneg (h0 _ _)
    have E := est_eq H e (s (z.take r)) hz
    rw [← hc] at E
    have S := eS_eq H hz
    have t0 := H.2 false z hz
    have t1 := H.2 true z hz
    have r0 := H.1.two false z hz
    have r1 := H.1.two true z hz
    have a1 : |(phi e r s D - T).1 true true z| = c := by
      change |est e (s (z.take r)) z D - T.1 true true z| = c
      rw [E, add_sub_cancel_left]
      split_ifs
      · rw [abs_neg, c0]
      · exact c0
    have b1 : est e (s (z.take r)) z D - T.1 true true z = (phi e r s D - T).1 true true z := rfl
    have a0 : |(phi e r s D - T).1 true false z| = c := by
      rw [← a1, ← abs_neg]; congr 1
      change -(eS z D - est e (s (z.take r)) z D - T.1 true false z) = _
      rw [← b1, S]; ring
    have a2 : |(phi e r s D - T).1 false false z| = c := by
      rw [← a0, ← abs_neg]; congr 1
      change -(D.1 (false :: z) - (eS z D - est e (s (z.take r)) z D) - T.1 false false z) =
        eS z D - est e (s (z.take r)) z D - T.1 true false z
      rw [t0]; ring
    have a3 : |(phi e r s D - T).1 false true z| = c := by
      rw [← a1, ← abs_neg]; congr 1
      change -(D.1 (true :: z) - est e (s (z.take r)) z D - T.1 false true z) =
        est e (s (z.take r)) z D - T.1 true true z
      rw [t1]; ring
    have a4 : |(phi e r s D - T).2 false z| = c := by
      rw [← a0]; congr 1
      change D.2.1 (true :: g false z) + (eS z D - est e (s (z.take r)) z D) - T.2 false z =
        eS z D - est e (s (z.take r)) z D - T.1 true false z
      rw [r0]; simp only [Bool.not_false]; ring
    have a5 : |(phi e r s D - T).2 true z| = c := by
      rw [← a1]; congr 1
      change D.2.1 (false :: g true z) + est e (s (z.take r)) z D - T.2 true z =
        est e (s (z.take r)) z D - T.1 true true z
      rw [r1]; simp only [Bool.not_true]; ring
    rw [a0, a1, a2, a3, a4, a5]; ring
  rw [sizeT, su_congr pt, su_mul, su_app]
  have in1 : ∀ p, p.length = r → (su q fun w => T.1 true e (act (s ((p ++ w).take r)) (p ++ w))) =
      su q fun w => T.1 true e (v ++ w) := by
    intro p hp
    have : ∀ w, (p ++ w).take r = p := fun w => take_left' hp
    simp only [this]
    rw [su_act q (T.1 true e), hs p hp]
  rw [su_congr in1, su_const, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (su_mono fun w _ => h1 _ _) (by positivity)) (by norm_num)

/-- The parts of a sum. -/
lemma su_part {F : List Bool → R} (H : ∀ x, 0 ≤ F x) (v : List Bool) (q : ℕ) :
    (su q fun w => F (v ++ w)) ≤ su (v.length + q) F := by
  rw [su_app]
  exact su_single v (F := fun p => su q fun w => F (p ++ w)) fun p => su_nonneg fun w => H _

/-- The size of an estimate along a path, over all endings. -/
lemma est_size (e : Bool) (q : ℕ) (D : Data R) (s : List (Bool × Bool)) : ∀ p : List Bool,
    (su q fun w => |est e s (p ++ w) D|) ≤ (su q fun w => |eS (act s p ++ w) D|) +
      ((edges s p).map fun x => su q fun w => |eD x.1 (x.2 ++ w) D|).sum := by
  induction s with
  | nil =>
    intro p
    simp only [edges, map_nil, sum_nil, add_zero]
    refine su_mono fun w _ => ?_
    cases e
    · exact le_rfl
    · change |(0 : R)| ≤ _
      rw [abs_zero]; exact abs_nonneg _
  | cons d s ih =>
    intro p
    obtain ⟨a, b⟩ := d
    cases b
    · have h := ih (ginv a p)
      have t : (su q fun w => |est e ((a, false) :: s) (p ++ w) D|) ≤
          su q fun w => |est e s (ginv a (p ++ w)) D| + |eD a (p ++ w) D| := su_mono fun w _ => abs_add_le _ _
      rw [su_add, su_ginv q a p fun z => |est e s z D|] at t
      rw [edges, map_cons, sum_cons]
      change _ ≤ (su q fun w => |eS (act s (ginv a p) ++ w) D|) + ((su q fun w => |eD a (p ++ w) D|) +
        ((edges s (ginv a p)).map _).sum)
      linarith
    · have h := ih (g a p)
      have t : (su q fun w => |est e ((a, true) :: s) (p ++ w) D|) ≤
          su q fun w => |est e s (g a (p ++ w)) D| + |eD a (g a (p ++ w)) D| := su_mono fun w _ => abs_sub _ _
      rw [su_add, su_g q a p fun z => |est e s z D|, su_g q a p fun z => |eD a z D|] at t
      rw [edges, map_cons, sum_cons]
      change _ ≤ (su q fun w => |eS (act s (g a p) ++ w) D|) + ((su q fun w => |eD a (g a p ++ w) D|) +
        ((edges s (g a p)).map _).sum)
      linarith

/-- **Theorem 3 (c)**: the map enlarges errors at most by the factor `32 * 2^r`. -/
theorem phi_size {r q : ℕ} (D : Data R) (e : Bool) {v : List Bool} (hv : v.length = r)
    {s : List Bool → List (Bool × Bool)} (hs : ∀ p, p.length = r → act (s p) p = v ∧ (edges (s p) p).Nodup) :
    sizeT (r + q) (phi e r s D) ≤ 32 * 2 ^ r * sizeD (r + q) D := by
  set h := r + q with hh
  set N0 := su h fun z => |D.1 (false :: z)| with hN0
  set N1 := su h fun z => |D.1 (true :: z)| with hN1
  set B0 := su h fun z => |D.2.1 (false :: z)| with hB0
  set B1 := su h fun z => |D.2.1 (true :: z)| with hB1
  set M := su h fun z => |D.2.2 z| with hM
  have n0 : 0 ≤ N0 := su_nonneg fun _ => abs_nonneg _
  have n1 : 0 ≤ N1 := su_nonneg fun _ => abs_nonneg _
  have n2 : 0 ≤ B0 := su_nonneg fun _ => abs_nonneg _
  have n3 : 0 ≤ B1 := su_nonneg fun _ => abs_nonneg _
  have n4 : 0 ≤ M := su_nonneg fun _ => abs_nonneg _
  have sD : sizeD h D = N0 + N1 + (B0 + B1) + M := rfl
  have b1 : (su h fun z => |D.2.1 (true :: g false z)|) = B1 := su_g' h false fun z => |D.2.1 (true :: z)|
  have b0 : (su h fun z => |D.2.1 (false :: g true z)|) = B0 := su_g' h true fun z => |D.2.1 (false :: z)|
  have cS : (su h fun z => |eS z D|) ≤ M + B1 + B0 := by
    have t : (su h fun z => |eS z D|) ≤ su h fun z => |D.2.2 z| + |D.2.1 (true :: g false z)| +
        |D.2.1 (false :: g true z)| := su_mono fun z _ => (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)
    rwa [su_add, su_add, b0, b1] at t
  have cD1 : (su h fun z => |eD true z D|) ≤ N1 + B0 := by
    have t : (su h fun z => |eD true z D|) ≤ su h fun z => |D.1 (true :: z)| + |D.2.1 (false :: g true z)| :=
      su_mono fun z _ => abs_sub _ _
    rwa [su_add, b0] at t
  have cD0 : (su h fun z => |eD false z D|) ≤ 2 * (M + B1 + B0) + (N0 + B1) := by
    have t : (su h fun z => |eD false z D|) ≤ su h fun z => |eS z D| + |eS (ginv false z) D| +
        (|D.1 (false :: z)| + |D.2.1 (true :: g false z)|) := su_mono fun z _ =>
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) (abs_sub _ _))
    rw [su_add, su_add, su_add, b1, su_ginv' h false fun z => |eS z D|] at t
    linarith
  set A := (M + B1 + B0) + (2 * (M + B1 + B0) + (N0 + B1) + (N1 + B0)) with hA
  have cE : (su h fun z => |est e (s (z.take r)) z D|) ≤ 2 ^ r * A := by
    rw [hh, su_app, ← su_const]
    refine su_mono fun p hp => ?_
    have tk : ∀ w, (p ++ w).take r = p := fun w => take_left' hp
    simp only [tk]
    refine (est_size e q D (s p) p).trans ?_
    rw [(hs p hp).1]
    refine add_le_add ?_ ?_
    · have := su_part (F := fun z => |eS z D|) (fun _ => abs_nonneg _) v q
      rw [hv] at this
      exact this.trans cS
    · have := su_nodup (r := r) (F := fun a x => su q fun w => |eD a (x ++ w) D|)
        (fun a x => su_nonneg fun _ => abs_nonneg _) (hs p hp).2 fun x hx => by rw [length_edges _ _ x hx, hp]
      refine this.trans (add_le_add ?_ ?_)
      · rw [← su_app r q fun z => |eD false z D|]; exact cD0
      · rw [← su_app r q fun z => |eD true z D|]; exact cD1
  have pt : ∀ z, |(phi e r s D).1 true false z| + |(phi e r s D).1 true true z| +
      |(phi e r s D).1 false false z| + |(phi e r s D).1 false true z| + |(phi e r s D).2 false z| +
      |(phi e r s D).2 true z| ≤ 6 * |est e (s (z.take r)) z D| + 3 * |eS z D| + |D.1 (false :: z)| +
        |D.1 (true :: z)| + |D.2.1 (true :: g false z)| + |D.2.1 (false :: g true z)| := by
    intro z
    have a0 : |(phi e r s D).1 true false z| ≤ |eS z D| + |est e (s (z.take r)) z D| := abs_sub _ _
    have a1 : |(phi e r s D).1 true true z| = |est e (s (z.take r)) z D| := rfl
    have a2 : |(phi e r s D).1 false false z| ≤ |D.1 (false :: z)| + |(phi e r s D).1 true false z| := abs_sub _ _
    have a3 : |(phi e r s D).1 false true z| ≤ |D.1 (true :: z)| + |est e (s (z.take r)) z D| := abs_sub _ _
    have a4 : |(phi e r s D).2 false z| ≤ |D.2.1 (true :: g false z)| + |(phi e r s D).1 true false z| :=
      abs_add_le _ _
    have a5 : |(phi e r s D).2 true z| ≤ |D.2.1 (false :: g true z)| + |est e (s (z.take r)) z D| := abs_add_le _ _
    linarith
  have tot : sizeT h (phi e r s D) ≤ 6 * (su h fun z => |est e (s (z.take r)) z D|) + 3 * (su h fun z => |eS z D|) +
      N0 + N1 + B1 + B0 := by
    refine (su_mono fun z _ => pt z).trans (le_of_eq ?_)
    rw [su_add, su_add, su_add, su_add, su_add, su_mul, su_mul, b0, b1]
  have two : (1 : R) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
  have sum0 : 0 ≤ N0 + N1 + (B0 + B1) + M := by linarith
  have k1 : 2 ^ r * A ≤ 2 ^ r * (4 * (N0 + N1 + (B0 + B1) + M)) :=
    mul_le_mul_of_nonneg_left (by rw [hA]; linarith) (by positivity)
  have k2 := mul_le_mul_of_nonneg_right two sum0
  rw [sD]
  linarith

lemma sizeT_nonneg (h : ℕ) (T : Tabs R) : 0 ≤ sizeT h T := su_nonneg fun _ => by positivity

lemma sizeT_add (h : ℕ) (T T' : Tabs R) : sizeT h (T + T') ≤ sizeT h T + sizeT h T' := by
  unfold sizeT
  rw [← su_add]
  refine su_mono fun z _ => ?_
  have a1 := abs_add_le (T.1 true false z) (T'.1 true false z)
  have a2 := abs_add_le (T.1 true true z) (T'.1 true true z)
  have a3 := abs_add_le (T.1 false false z) (T'.1 false false z)
  have a4 := abs_add_le (T.1 false true z) (T'.1 false true z)
  have a5 := abs_add_le (T.2 false z) (T'.2 false z)
  have a6 := abs_add_le (T.2 true z) (T'.2 true z)
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
  linarith

lemma sizeT_smul (h : ℕ) {c : R} (hc : 0 ≤ c) (T : Tabs R) : sizeT h (c • T) = c * sizeT h T := by
  unfold sizeT
  rw [← su_mul]
  refine su_congr fun z _ => ?_
  simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc]
  ring

lemma sizeT_zero (h : ℕ) : sizeT h (0 : Tabs R) = 0 := by
  have := sizeT_smul h (le_refl (0 : R)) 0
  rwa [zero_smul, zero_mul] at this

/-- The size of a sum. -/
lemma sizeT_su (h n : ℕ) : ∀ f : List Bool → Tabs R, sizeT h (su n f) ≤ su n fun x => sizeT h (f x) := by
  induction n with
  | zero => intro f; exact le_rfl
  | succ n ih => intro f; exact (sizeT_add h _ _).trans (add_le_add (ih _) (ih _))

/-- Size 0 means that all entries vanish. -/
lemma sizeT_eq_zero {h : ℕ} {T : Tabs R} (H : sizeT h T ≤ 0) {z : List Bool} (hz : z.length = h) :
    (∀ a e, T.1 a e z = 0) ∧ ∀ e, T.2 e z = 0 := by
  have h1 := su_single z (F := fun z => |T.1 true false z| + |T.1 true true z| + |T.1 false false z| +
    |T.1 false true z| + |T.2 false z| + |T.2 true z|) fun _ => by positivity
  rw [hz] at h1
  have h2 := h1.trans H
  have a1 := abs_nonneg (T.1 true false z)
  have a2 := abs_nonneg (T.1 true true z)
  have a3 := abs_nonneg (T.1 false false z)
  have a4 := abs_nonneg (T.1 false true z)
  have a5 := abs_nonneg (T.2 false z)
  have a6 := abs_nonneg (T.2 true z)
  refine ⟨fun a e => abs_eq_zero.1 ?_, fun e => abs_eq_zero.1 ?_⟩
  · cases a <;> cases e <;> linarith
  · cases e <;> linarith

end Sizes

end Kol.Cc

#print axioms Kol.Cc.phi_error
#print axioms Kol.Cc.phi_size
#print axioms Kol.Cc.sizeT_su
