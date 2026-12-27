import Mathlib

/-!
# Sign-line dimension law, finite part: the tower and the certificate lemma

Public note `results/structure/group-structure`, Theorem 5.2, for small levels. The names `lift` and
`relations` are those of an independent Python program for the same matrices.

* `tower n = (s, x, t)` is `lift` applied `n` times to `(-1, 1, 1)`, as integer
  arrays of size `2^n`.
* `consArr n d` is the constraint matrix after `d` relations:
  `[I − x t; (I + s)(I − xᵀ); c_0; …; c_{d−1}]`, where `c_i` is the translation part of the
  `i`-th commutator from `relations(s, x, I, ·)`.
* `K_{n,d}` is the rational kernel of `consArr n d`, and the claim is `dim K_{n,d} = 2^{n−2−d}`.

The generic lemma `nullity_cert` turns three finite checks into an exact rational nullity:
an integer kernel basis `V` (`C V = 0`), a square minor of `C` invertible mod `p`, and a square
minor of `V` invertible mod `p`.
-/

namespace SignDim

abbrev Mat := Array (Array Int)

def mzero (r c : ℕ) : Mat := Array.replicate r (Array.replicate c 0)
def mid (n : ℕ) : Mat := Array.ofFn fun (i : Fin n) => Array.ofFn fun (j : Fin n) =>
  if i = j then (1 : Int) else 0
def ncols (A : Mat) : ℕ := (A[0]?.map Array.size).getD 0
def mT (A : Mat) : Mat := Array.ofFn fun (j : Fin (ncols A)) => A.map fun row => row[j]!
def mmul (A B : Mat) : Mat :=
  let Bt := mT B
  A.map fun row => Bt.map fun col =>
    (List.range row.size).foldl (fun acc k => acc + row[k]! * col[k]!) 0
def mzip (f : Int → Int → Int) (A B : Mat) : Mat :=
  Array.zipWith (fun r s => Array.zipWith f r s) A B
def madd (A B : Mat) : Mat := mzip (· + ·) A B
def msub (A B : Mat) : Mat := mzip (· - ·) A B
def mneg (A : Mat) : Mat := A.map (·.map (- ·))

/-- `np.block([[A, B], [C, D]])` for square blocks of size `n`. -/
def blk (A B C D : Mat) : Mat :=
  Array.zipWith (· ++ ·) A B ++ Array.zipWith (· ++ ·) C D

/-- The map `lift` on `(s, x, t)` (the translation vector is not needed for the rank). -/
def lift (stx : Mat × Mat × Mat) : Mat × Mat × Mat :=
  let (s, x, t) := stx
  let n := s.size
  let a := mmul s x
  let b := mmul a x
  let q := mid n
  let z := mzero n n
  let j := mmul s t
  (blk z q q z, blk a z z b, blk j z z j)

def tower : ℕ → Mat × Mat × Mat
  | 0 => (#[#[-1]], #[#[1]], #[#[1]])
  | n + 1 => lift (tower n)

/-- Affine elements `(a, b)` with `mul (a,b) (c,d) = (ac, b + ad)`. -/
def gmul (g h : Mat × Mat) : Mat × Mat := (mmul g.1 h.1, madd g.2 (mmul g.1 h.2))
def ginv (g : Mat × Mat) : Mat × Mat := (mT g.1, mneg (mmul (mT g.1) g.2))
def gcomm (g h : Mat × Mat) : Mat × Mat := gmul (gmul g h) (gmul (ginv g) (ginv h))

/-- `relations(s, x, I, number)`: the translation parts of the commutators. -/
def relations (s x : Mat) : ℕ → Mat × Mat → Mat × Mat → List Mat
  | 0, _, _ => []
  | k + 1, a, b =>
    let r := gmul (gmul a (ginv b)) a
    let t := gmul (gmul b (ginv a)) b
    let c := gcomm (gmul r r) (gmul t t)
    c.2 :: relations s x k (gmul (ginv a) b) (gmul b (ginv a))

/-- The constraint matrix after `d` relations at level `n`. -/
def consArr (n d : ℕ) : Mat :=
  let (s, x, t) := tower n
  let e := mid s.size
  let c0 := msub e (mmul x t) ++ mmul (madd e s) (msub e (mT x))
  let rels := relations s x d (x, e) (mmul (mmul s x) s, s)
  rels.foldl (· ++ ·) c0

/-- An array of rows as an `r × c` integer matrix (missing entries read as `0`). -/
def ofMat (r c : ℕ) (a : Mat) : Matrix (Fin r) (Fin c) ℤ :=
  Matrix.of fun i j => (a[i.1]!)[j.1]!

/-- `consArr n d` as an integer matrix. The certificates pass `ofMat _ _ CA` with a
top-level constant `CA := consArr n d`, so compiled checks build the tower once. -/
def Cm (n d : ℕ) : Matrix (Fin ((2 + d) * 2 ^ n)) (Fin (2 ^ n)) ℤ :=
  ofMat _ _ (consArr n d)

/-! ### Certificate data helpers -/

def parseInts (s : String) : Array Int := ((s.splitOn " ").filterMap String.toInt?).toArray

/-- Flat row-major array as a matrix. -/
def flat (r c : ℕ) (a : Array Int) : Matrix (Fin r) (Fin c) ℤ :=
  Matrix.of fun i j => a[i.1 * c + j.1]!

def idx (N : ℕ) (hN : 0 < N) (a : Array Int) (i : ℕ) : Fin N := ⟨a[i]!.toNat % N, Nat.mod_lt _ hN⟩

/-! ### From certificates to the exact rational nullity -/

open Module

lemma det_ne_zero_of_cert {m p : ℕ} (hp : 1 < p) (A : Matrix (Fin m) (Fin m) ℤ)
    (M : Matrix (Fin m) (Fin m) (ZMod p)) (h : A.map (Int.cast : ℤ → ZMod p) * M = 1) :
    A.det ≠ 0 := by
  have : Fact (1 < p) := ⟨hp⟩
  intro h0
  have e := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_one] at e
  have hmap : (A.map (Int.cast : ℤ → ZMod p)).det = ((A.det : ℤ) : ZMod p) := by
    have := (Int.castRingHom (ZMod p)).map_det A
    simpa [RingHom.mapMatrix_apply] using this.symm
  rw [hmap, h0, Int.cast_zero, zero_mul] at e
  exact zero_ne_one e

lemma rank_of_cert {m p : ℕ} (hp : 1 < p) (A : Matrix (Fin m) (Fin m) ℤ)
    (M : Matrix (Fin m) (Fin m) (ZMod p)) (h : A.map (Int.cast : ℤ → ZMod p) * M = 1) :
    (A.map (Int.cast : ℤ → ℚ)).rank = m := by
  have hd := det_ne_zero_of_cert hp A M h
  have hq : (A.map (Int.cast : ℤ → ℚ)).det ≠ 0 := by
    have := (Int.castRingHom ℚ).map_det A
    simp only [RingHom.mapMatrix_apply, eq_intCast] at this
    rw [show (A.map (Int.cast : ℤ → ℚ)) = A.map (Int.castRingHom ℚ) from rfl, ← this]
    exact_mod_cast hd
  have hu : IsUnit (A.map (Int.cast : ℤ → ℚ)) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hq)
  rw [Matrix.rank_of_isUnit _ hu, Fintype.card_fin]

/-- **Certificate lemma.** Three finite checks give `dim_ℚ ker C = k` exactly. -/
theorem nullity_cert {R N m k p : ℕ} (hp : 1 < p) (C : Matrix (Fin R) (Fin N) ℤ)
    (V : Matrix (Fin N) (Fin k) ℤ) (r1 : Fin m → Fin R) (c1 : Fin m → Fin N) (r2 : Fin k → Fin N)
    (M1 : Matrix (Fin m) (Fin m) (ZMod p)) (M2 : Matrix (Fin k) (Fin k) (ZMod p))
    (hmk : m + k = N)
    (h : C * V = 0 ∧ (C.submatrix r1 c1).map (Int.cast : ℤ → ZMod p) * M1 = 1 ∧
      (V.submatrix r2 id).map (Int.cast : ℤ → ZMod p) * M2 = 1) :
    finrank ℚ (LinearMap.ker (C.map (Int.cast : ℤ → ℚ)).mulVecLin) = k := by
  obtain ⟨h0, h1, h2⟩ := h
  set CQ := C.map (Int.cast : ℤ → ℚ)
  set VQ := V.map (Int.cast : ℤ → ℚ)
  have hrn := LinearMap.finrank_range_add_finrank_ker CQ.mulVecLin
  rw [Module.finrank_fin_fun] at hrn
  have hC : m ≤ CQ.rank := by
    have := Matrix.rank_submatrix_le CQ r1 c1
    rwa [show CQ.submatrix r1 c1 = (C.submatrix r1 c1).map (Int.cast : ℤ → ℚ) from rfl,
      rank_of_cert hp _ M1 h1] at this
  have hV : k ≤ VQ.rank := by
    have := Matrix.rank_submatrix_le VQ r2 id
    rwa [show VQ.submatrix r2 id = (V.submatrix r2 id).map (Int.cast : ℤ → ℚ) from rfl,
      rank_of_cert hp _ M2 h2] at this
  have hCV : CQ * VQ = 0 := by
    have := (Matrix.map_mul (L := C) (M := V) (f := Int.castRingHom ℚ)).symm
    rw [h0, Matrix.map_zero _ (map_zero _)] at this
    exact this
  have hle : LinearMap.range VQ.mulVecLin ≤ LinearMap.ker CQ.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    simp [LinearMap.mem_ker, Matrix.mulVec_mulVec, hCV]
  have hker := Submodule.finrank_mono hle
  have hrk : CQ.rank = finrank ℚ (LinearMap.range CQ.mulVecLin) := rfl
  have hrkV : VQ.rank = finrank ℚ (LinearMap.range VQ.mulVecLin) := rfl
  omega

end SignDim
