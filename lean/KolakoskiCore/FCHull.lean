import KolakoskiCore.FCCorC
import KolakoskiCore.TileThmPalm

/-!
# Finite changes: Theorem B and Corollary C for bi-asymptotic pairs in the hull `Y` of `K`

NOTE.md, Corollary C: "Let Y be the two-sided hull of K. Suppose K has a parity lock. Then the
only pairs of Theorem A that can occur in Y are those with central strings 11212/21211,
12112/21121, 122/221 [ordered both ways], and the only other bi-asymptotic pairs that can occur
in Y have lag 2."

`Yh` is the two-sided hull of `K`: the sequences `x : ℤ → Bool` all of whose windows are factors
of `K` (the orbit closure of `K` in `{1,2}^ℤ`). A bi-asymptotic pair `x, x'` with central strings
`u, v` at `a` is given by: `x` and `x'` agree left of `a`, `x[a, a+|u|) = u`,
`x'[a, a+|v|) = v`, and `x(a+|u|+t) = x'(a+|v|+t)` for every `t ≥ 0`. As in Theorem A, the
central strings are normalised: they differ in their first letters and in their last letters.

Every finite window of such a pair is a pair of factors of `K` with arbitrarily long flanks, so
Theorem B (`thmB`) and its locked form (`corC_factors`) apply directly:

* `thmB_hull`: every such pair is a record with signed lengths `(|u|, |v|)`;
* `corC_hull`: under a parity lock, `(u, v)` is a core state;
* `corC_hull_lag0`: under a parity lock, a lag-0 pair has one of the six listed ordered pairs
  of central strings;
* `corC_hull_lag2`: under a parity lock, any other pair has lag 2 and central strings
  212 / 11221 or 212 / 12211 (either order).
-/

namespace Kol
namespace FC

open List

/-- The two-sided hull of `K`: every window is a factor of `K`. -/
def Yh : Set (ℤ → Bool) := {x | ∀ (a : ℤ) (n : ℕ), ∃ p : ℕ, TT.wd x a n = seg p (p + n)}

lemma le_bseq (j : ℕ) : j + 9 ≤ bseq j := by
  induction j with
  | zero => simp [bseq]
  | succ j ih => simp only [bseq]; omega

lemma wd_congr {x y : ℤ → Bool} {a b : ℤ} (n : ℕ) (h : ∀ i : ℕ, i < n → x (a + i) = y (b + i)) :
    TT.wd x a n = TT.wd y b n := by
  simp only [TT.wd]
  exact List.ofFn_inj.mpr (funext fun i => h i i.2)

/-- A bi-asymptotic pair in `Y`, cut out with flanks of length `L`, gives two factors of `K`
as in Theorem B. -/
lemma hull_factors {x x' : ℤ → Bool} (hx : x ∈ Yh) (hx' : x' ∈ Yh) {a : ℤ}
    {u v : List Bool} (hcu : TT.wd x a u.length = u) (hcv : TT.wd x' a v.length = v)
    (hleft : ∀ z < a, x z = x' z)
    (hright : ∀ t : ℕ, x (a + u.length + t) = x' (a + v.length + t)) (L : ℕ) :
    ∃ p q : ℕ, ∃ A B : List Bool, A.length = L ∧ B.length = L ∧
      seg p (p + (A ++ u ++ B).length) = A ++ u ++ B ∧
      seg q (q + (A ++ v ++ B).length) = A ++ v ++ B := by
  set A := TT.wd x (a - L) L
  set B := TT.wd x (a + u.length) L
  have hA' : TT.wd x' (a - L) L = A :=
    (wd_congr L fun i hi => (hleft _ (by omega))).symm
  have hB' : TT.wd x' (a + v.length) L = B :=
    (wd_congr L fun i hi => (hright i).symm)
  have e1 : a - (L : ℤ) + L = a := sub_add_cancel _ _
  have e2 : ∀ n : ℕ, a - (L : ℤ) + ((L + n : ℕ) : ℤ) = a + n := fun n => by push_cast; ring
  have ex : TT.wd x (a - L) (L + u.length + L) = A ++ u ++ B := by
    rw [TT.wd_add, TT.wd_add, e1, e2, hcu]
  have ex' : TT.wd x' (a - L) (L + v.length + L) = A ++ v ++ B := by
    rw [TT.wd_add, TT.wd_add, e1, e2, hcv, hA', hB']
  obtain ⟨p, hp⟩ := hx (a - L) (L + u.length + L)
  obtain ⟨q, hq⟩ := hx' (a - L) (L + v.length + L)
  refine ⟨p, q, A, B, by simp [A], by simp [B], ?_, ?_⟩
  · have hl : (A ++ u ++ B).length = L + u.length + L := by simp [A, B]; omega
    rw [hl, ← ex, hp]
  · have hl : (A ++ v ++ B).length = L + v.length + L := by simp [A, B]; omega
    rw [hl, ← ex', hq]

/-- **Theorem B for `Y`.** A bi-asymptotic pair in the hull of `K` with normalised central
strings `u, v` is a record with signed lengths `(|u|, |v|)`. -/
theorem thmB_hull {x x' : ℤ → Bool} (hx : x ∈ Yh) (hx' : x' ∈ Yh) {a : ℤ}
    {u v : List Bool} (hu : u ≠ []) (hv : v ≠ [])
    (hcu : TT.wd x a u.length = u) (hcv : TT.wd x' a v.length = v)
    (hleft : ∀ z < a, x z = x' z)
    (hright : ∀ t : ℕ, x (a + u.length + t) = x' (a + v.length + t))
    (hfirst : u.head? ≠ v.head?) (hlast : u.getLast? ≠ v.getLast?) :
    ∃ r ∈ records, r.z = (u, v) ∧ r.a = u.length ∧ r.b = v.length := by
  set h := max u.length v.length + 1
  obtain ⟨p, q, A, B, hAl, hBl, h1, h2⟩ :=
    hull_factors hx hx' hcu hcv hleft hright (fseq (h + 5))
  exact thmB p q h A B u v hu hv h1 h2 hfirst hlast (by omega)
    (by have := le_bseq h; omega) hAl.ge hBl.ge

/-- **Corollary C for `Y`.** Under a parity lock, a bi-asymptotic pair in the hull of `K` with
normalised central strings `u, v` is a core state. -/
theorem corC_hull {H : ℕ} (hL : PL.Lock H) {x x' : ℤ → Bool} (hx : x ∈ Yh) (hx' : x' ∈ Yh)
    {a : ℤ} {u v : List Bool} (hu : u ≠ []) (hv : v ≠ [])
    (hcu : TT.wd x a u.length = u) (hcv : TT.wd x' a v.length = v)
    (hleft : ∀ z < a, x z = x' z)
    (hright : ∀ t : ℕ, x (a + u.length + t) = x' (a + v.length + t))
    (hfirst : u.head? ≠ v.head?) (hlast : u.getLast? ≠ v.getLast?) :
    inCore (u, v) = true := by
  set h := max u.length v.length + 1
  obtain ⟨p, q, A, B, hAl, hBl, h1, h2⟩ :=
    hull_factors hx hx' hcu hcv hleft hright (max H (fseq (h + 5)))
  exact corC_factors hL p q h A B u v hu hv h1 h2 hfirst hlast (by omega)
    (by have := le_bseq h; omega) hAl.ge hBl.ge

/-- **Corollary C for `Y`, lag 0.** Under a parity lock, the central strings of a lag-0
bi-asymptotic pair in the hull of `K` are one of 11212/21211, 12112/21121, 122/221, in either
order. -/
theorem corC_hull_lag0 {H : ℕ} (hL : PL.Lock H) {x x' : ℤ → Bool} (hx : x ∈ Yh)
    (hx' : x' ∈ Yh) {a : ℤ} {u v : List Bool} (hu : u ≠ []) (hv : v ≠ [])
    (hcu : TT.wd x a u.length = u) (hcv : TT.wd x' a v.length = v)
    (hleft : ∀ z < a, x z = x' z)
    (hright : ∀ t : ℕ, x (a + u.length + t) = x' (a + v.length + t))
    (hfirst : u.head? ≠ v.head?) (hlast : u.getLast? ≠ v.getLast?)
    (hlag : u.length = v.length) :
    (u, v) ∈ [(w "11212", w "21211"), (w "12112", w "21121"), (w "122", w "221"),
       (w "21121", w "12112"), (w "21211", w "11212"), (w "221", w "122")] := by
  have hc := corC_hull hL hx hx' hu hv hcu hcv hleft hright hfirst hlast
  simp only [inCore, List.any_eq_true, beq_iff_eq] at hc
  obtain ⟨e, he, hez⟩ := hc
  rw [← corC.1]
  refine List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, ?_⟩, hez⟩
  rw [hez]; simpa using hlag

/-- The four ordered core states of lag 2 (kernel-checked by `decide`). -/
lemma core_lag2 : (coreTable.filter fun e => e.1.1.length != e.1.2.length).map (·.1) =
    [(w "11221", w "212"), (w "12211", w "212"), (w "212", w "11221"), (w "212", w "12211")] := by
  decide

/-- **Corollary C for `Y`, other lags.** Under a parity lock, a bi-asymptotic pair in the hull of
`K` with central strings of different lengths has lag 2 and central strings 212 / 11221 or
212 / 12211, in either order. -/
theorem corC_hull_lag2 {H : ℕ} (hL : PL.Lock H) {x x' : ℤ → Bool} (hx : x ∈ Yh)
    (hx' : x' ∈ Yh) {a : ℤ} {u v : List Bool} (hu : u ≠ []) (hv : v ≠ [])
    (hcu : TT.wd x a u.length = u) (hcv : TT.wd x' a v.length = v)
    (hleft : ∀ z < a, x z = x' z)
    (hright : ∀ t : ℕ, x (a + u.length + t) = x' (a + v.length + t))
    (hfirst : u.head? ≠ v.head?) (hlast : u.getLast? ≠ v.getLast?)
    (hlag : u.length ≠ v.length) :
    (u, v) ∈ [(w "11221", w "212"), (w "12211", w "212"), (w "212", w "11221"),
      (w "212", w "12211")] := by
  have hc := corC_hull hL hx hx' hu hv hcu hcv hleft hright hfirst hlast
  simp only [inCore, List.any_eq_true, beq_iff_eq] at hc
  obtain ⟨e, he, hez⟩ := hc
  rw [← core_lag2]
  refine List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, ?_⟩, hez⟩
  rw [hez]; simpa using hlag

end FC
end Kol
