import KolakoskiCore.DensitySmooth
import KolakoskiCore.DensitySearch
import SmoothNative

/-! Density §5. Soundness of the serial depth-26 verification. -/
namespace Kol.Serial
open Kol.DS Kol.DB.Finite List
open Kol.DB (Smooth)

/-- A successful subtree bounds cumulative charge for every live continuation.
The bound applies at each node, including the empty continuation. -/
lemma visit_ok {r : ℕ} {a : ℤ} {T : ByteArray} (hT : TabOk r a 26 T) :
    ∀ (n : ℕ) (s v st : UInt64) (ts p : List Bool), ts.length = 26 → s.toNat = DS.enc ts →
      v.toNat + n * 2 ^ 36 < 2 ^ 62 → Desc 16 st.toNat p → visit T n s v st ≠ 0 →
      ∀ x, Smooth (p ++ x) → (∀ y z, x = y ++ z → y ≠ [] → 0 < (v.toNat : ℤ) + cc r a ts y) →
        (v.toNat : ℤ) + cc r a ts x ≤ 16007841 ∧ x.length < n
  | 0, _, _, _, _, _, _, _, _, _, h => absurd rfl h
  | n + 1, s, v, st, ts, p, hts, hs, hv, hst, h => by
    have hvmax : v.toNat ≤ 16007841 := by
      have : ¬v > 16007841 := by intro bad; rw [visit, ite_eq_left bad] at h; exact h rfl
      exact Nat.le_of_not_gt (show ¬16007841 < v.toNat from this)
    have hcc0 : ∀ ts : List Bool, cc r a ts [] = 0 := by
      intro ts; induction ts with
      | nil => rfl
      | cons t ts ih => simp [cc, E, ih, d]
    rintro (_ | ⟨b, x⟩) hsm hlive
    · rw [hcc0, length_nil]; omega
    have hsb : Smooth (p ++ [b]) :=
      DB.smooth_prefix ⟨x, by simp⟩ hsm
    obtain ⟨g, hrep, hg⟩ := hT
    have hsmall : s.toNat < 2 ^ 26 := by rw [hs, ← hts]; exact enc_lt ts
    have hsl : s.toNat < 2 ^ 28 := by omega
    obtain ⟨q1, q2⟩ := push_ok 16 le_rfl st p b hst hsb
    have hc := hlive [b] x rfl (by simp)
    -- the relevant child did not fail
    have key : child (fun s v st => visit T n s v st) v st
        (get64 T (s <<< 1 ||| (if b then 1 else 0))) (if b then 1 else 0) ≠ 0 := by
      unfold visit at h
      simp only [] at h
      split_ifs at h with _ h1 h2
      · exact absurd rfl h
      · exact absurd rfl h
      · exact absurd rfl h
      · cases b
        · simpa using h1
        · simpa using h2
    have hbx : (if b then (1 : UInt64) else 0).toNat = b.toNat := by cases b <;> rfl
    have hb2 : b.toNat < 2 := Bool.toNat_lt b
    have hidx : (s <<< 1 ||| (if b then 1 else 0)).toNat = 2 * DS.enc ts + b.toNat := by
      rw [shl1_or hsl (by omega), hs, hbx]
    have hent := hg ts hts b
    rw [get64_rep hrep (by norm_num) (by rw [hidx]; rw [hs] at hsmall; omega), hidx] at key
    obtain ⟨s', v', e1, e2, e3, e4, e5⟩ := child_ok hent (by omega) hc q1 key
    have ih := visit_ok ⟨g, hrep, hg⟩ n s' v' _ (Bf [b] ts) (p ++ [b]) ((DB.length_Bf _ _).trans hts) e1
      (by have : (n + 1) * 2 ^ 36 = n * 2 ^ 36 + 2 ^ 36 := by ring
          omega) q2 e5 x (by simpa using hsm) (by
        intro y z hyz hy
        have := hlive (b :: y) z (by rw [hyz]; rfl) (by simp)
        rw [← singleton_append, cc_append] at this
        linarith)
    rw [← singleton_append, cc_append]
    rw [length_append, length_singleton]
    omega

lemma batch_ok (T : ByteArray) : ∀ (n : ℕ) (s acc : UInt64), batch T n s acc ≠ 0 →
    ∀ k < n, visit T 1400 (s + UInt64.ofNat k) 0 0 ≠ 0
  | 0, _, _, _, _, hk => absurd hk (by omega)
  | n + 1, s, acc, h, k, hk => by
    unfold batch at h
    simp only [] at h
    split_ifs at h with h1
    · exact absurd rfl h
    · rcases k with _ | k
      · simpa using h1
      · have := batch_ok T n _ _ h k (by omega)
        rwa [show s + UInt64.ofNat (k + 1) = s + 1 + UInt64.ofNat k by
          rw [Nat.add_comm, UInt64.ofNat_add, ← UInt64.add_assoc]; rfl]

lemma units (ts x : List Bool) (hne : ts ≠ []) :
    charge ts x = 100 * cc 1 10000 ts x := by
  induction ts generalizing x with
  | nil => contradiction
  | cons t ts ih =>
    rw [cc]
    cases ts with
    | nil =>
      simp only [length_nil, Nat.zero_lt_one, ↓reduceIte, cc, charge, Wf_cons, Wf_nil]
      ring
    | cons u us =>
      rw [ite_eq_right (by simp), zero_add, ← ih _ (by simp)]
      rfl

def Complete : Prop := ∀ k < 256, chunk26 k ≠ 0

theorem coverage (h : Complete) (s : List Bool) (hs : s.length = 26)
    (x : List Bool) (hx : Smooth x)
    (hp : ∀ p q, x = p ++ q → p ≠ [] → 0 < charge s p) :
    charge s x ≤ 1600784100 ∧ x.length ≤ 1399 := by
  have hne : s ≠ [] := by intro e; simp [e] at hs
  have hn : DS.enc s < 2^26 := hs ▸ enc_lt s
  let T := DS.table 1 (DS.dn 10000) (DS.up 10000) 26
  have htab : TabOk 1 10000 26 T := by
    refine table_ok 1 10000 (c1 := DS.dn 10000) (c2 := DS.up 10000) ?_ ?_ 26 ?_
    · exact ⟨by decide, Or.inr (by decide)⟩
    · exact ⟨by decide, Or.inr (by decide)⟩
    · decide
  have hb : batch T (2^18) (UInt64.ofNat (DS.enc s / 2^18 * 2^18)) 1 ≠ 0 :=
    h (DS.enc s / 2^18) (by omega)
  have hv := batch_ok T (2^18) (UInt64.ofNat (DS.enc s / 2^18 * 2^18)) 1 hb (DS.enc s % 2^18) (by omega)
  rw [← UInt64.ofNat_add, show DS.enc s / 2^18 * 2^18 + DS.enc s % 2^18 = DS.enc s by omega] at hv
  have hd : ∀ n, Desc n 0 [] := by
    intro n
    induction n with
    | zero => trivial
    | succ n ih => exact ⟨rfl, ih⟩
  have hvisit := visit_ok htab 1400 (UInt64.ofNat (DS.enc s)) 0 0 s [] hs
    (by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)) (by decide)
    (hd 16) hv x (by simpa using hx) (by
      intro p q e hnep
      have pos := hp p q e hnep
      rw [units _ _ hne] at pos
      omega)
  rw [units _ _ hne]
  omega

theorem live_of_chunks (h : Complete) : LiveCheck :=
  fun s hs x hx hp => (coverage h s hs x hx hp).1

#print axioms coverage
#print axioms live_of_chunks
end Kol.Serial
