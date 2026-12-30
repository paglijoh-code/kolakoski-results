import RmTile

/-! structure/one-mean, Section 3.1: the bias of the tile of height k around each site, and the energy
of a split.

* `bl k w y`: for a row w of height k with the column y at its start, the list which has at each site
  of height 0 the bias of the tile of height k that contains it.
* `ms k i v y = bl k (Ex i v y) (sh i y)`: the list of the values M_k at the sites below the row v of
  height k+i. For v = [2] this is M_k on the sites of a 2-tile of height k+i, in order.
* `vs l = Σ(x−mean)²`, written as Σx² − (Σx)²/length.
* `vt k n c y`: |T|·E|M_n−M_k|² for the tile T of height n of the letter c, and 0 for n < k. -/
namespace Kol.Om
open List Kol.Lc Kol.Lc.Schr Kol.Lc.Cut Kol.Rm
open Kol.FS (Ex)
variable {k n i j : ℕ} {u v w : List Bool} {y z : Ray} {c : Bool} {l l' : List ℝ}

/-- M_k at the sites below the row w of height k. -/
noncomputable def bl (k : ℕ) : List Bool → Ray → List ℝ
  | [],_ => []
  | c::w,y => replicate (Ex k [c] y).length (be (Ex k [c] y))++bl k w (Lc.g c y)

lemma bl_append (k : ℕ) (u v : List Bool) (y : Ray) : bl k (u++v) y = bl k u y++bl k v (cr u y) := by
  induction u generalizing y with
  | nil => rfl
  | cons c u ih => rw [cons_append,bl,bl,ih,append_assoc]; rfl

lemma Ex_cons (k : ℕ) (c : Bool) (w : List Bool) (y : Ray) : Ex k (c::w) y = Ex k [c] y++Ex k w (Lc.g c y) :=
  Ex_append k [c] w y

lemma bl_length (k : ℕ) (w : List Bool) (y : Ray) : (bl k w y).length = (Ex k w y).length := by
  induction w generalizing y with
  | nil => rw [Ex_nil]; rfl
  | cons c w ih => rw [bl,length_append,length_replicate,ih,Ex_cons k c w,length_append]

lemma bl_sum (k : ℕ) (w : List Bool) (y : Ray) : (bl k w y).sum = d (Ex k w y) := by
  induction w generalizing y with
  | nil => rw [Ex_nil]; simp [bl,d]
  | cons c w ih =>
    rw [bl,sum_append,sum_replicate,nsmul_eq_mul,mul_comm,be_mul,ih,Ex_cons k c w,d_append]
    push_cast; rfl

/-- Read backwards. -/
lemma bl_rev (k : ℕ) (w : List Bool) (y : Ray) : bl k w.reverse (C (cr w y)) = (bl k w y).reverse := by
  induction w generalizing y with
  | nil => rfl
  | cons c w ih =>
    have e : cr w.reverse (C (cr w (Lc.g c y))) = C (Lc.g c y) := by
      clear ih
      generalize Lc.g c y = z
      induction w generalizing z with
      | nil => rfl
      | cons b w ih => rw [reverse_cons,cr_append,show cr (b::w) z = cr w (Lc.g b z) from rfl,ih]; exact g_C_g b z
    have r : Ex k [c] (C (Lc.g c y)) = (Ex k [c] y).reverse := Ex_rev k [c] y
    rw [reverse_cons,bl_append,cr,ih,e,bl,bl,bl,append_nil,reverse_append,r,length_reverse,be_reverse,
      reverse_replicate]

/-- M_k at the sites below the row v of height k+i. -/
noncomputable def ms (k i : ℕ) (v : List Bool) (y : Ray) : List ℝ := bl k (Ex i v y) (sh i y)

lemma sh_cr (i : ℕ) (u : List Bool) (y : Ray) : sh i (cr u y) = cr (Ex i u y) (sh i y) := by
  induction i generalizing u y with
  | zero =>
    have h (z : Ray) : sh 0 z = z := by funext i; exact congrArg z (Nat.zero_add i)
    rw [h,h]; rfl
  | succ i ih =>
    rw [sh_succ,sh_succ]
    conv_lhs => rw [← co_tl y,cr_co]
    exact ih _ _

lemma ms_append (k i : ℕ) (u v : List Bool) (y : Ray) : ms k i (u++v) y = ms k i u y++ms k i v (cr u y) := by
  rw [ms,Ex_append,bl_append,ms,ms,sh_cr]

lemma ms_co (k i : ℕ) (v : List Bool) (b : Bool) (z : Ray) : ms k (i+1) v (co b z) = ms k i (E b v) z := by
  unfold ms; rw [sh_succ]; rfl

lemma ms_zero (k : ℕ) (c : Bool) (y : Ray) :
    ms k 0 [c] y = replicate (Ex k [c] y).length (be (Ex k [c] y)) := by
  have h : sh 0 y = y := by funext i; exact congrArg y (Nat.zero_add i)
  unfold ms; rw [h]; exact append_nil _

lemma ms_length (k i : ℕ) (v : List Bool) (y : Ray) : (ms k i v y).length = (Ex (k+i) v y).length := by
  rw [ms,bl_length,add_comm,Ex_add]
lemma ms_sum (k i : ℕ) (v : List Bool) (y : Ray) : (ms k i v y).sum = d (Ex (k+i) v y) := by
  rw [ms,bl_sum,add_comm,Ex_add]

lemma ms_rev (k i : ℕ) (v : List Bool) (y : Ray) : ms k i v.reverse (C (cr v y)) = (ms k i v y).reverse := by
  unfold ms
  rw [Ex_rev,show sh i (C (cr v y)) = C (sh i (cr v y)) from rfl,sh_cr,bl_rev]

/-! ### Sums of squares -/

/-- Σ(x−mean)². -/
noncomputable def vs (l : List ℝ) : ℝ := (l.map (·^2)).sum-l.sum^2/l.length

lemma sum_zero_len (h : l.length = 0) : l.sum = 0 := by rw [length_eq_zero_iff.1 h]; rfl

lemma sq_about (l : List ℝ) (c : ℝ) :
    (l.map fun x => (x-c)^2).sum = (l.map (·^2)).sum-2*c*l.sum+c^2*l.length := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [map_cons,sum_cons,length_cons,ih]; push_cast; ring

/-- The sum of squares about any c. -/
lemma vs_about (l : List ℝ) (c : ℝ) :
    (l.map fun x => (x-c)^2).sum = vs l+l.length*(l.sum/l.length-c)^2 := by
  rw [sq_about,vs]
  rcases Nat.eq_zero_or_pos l.length with h | h
  · rw [sum_zero_len h,h]; simp
  · have : (0:ℝ) < l.length := by exact_mod_cast h
    field_simp; ring

lemma vs_nonneg (l : List ℝ) : 0 ≤ vs l := by
  have := vs_about l (l.sum/l.length)
  rw [sub_self,zero_pow two_ne_zero,mul_zero,add_zero] at this
  rw [← this]
  exact sum_nonneg fun x hx => by obtain ⟨a,-,rfl⟩ := mem_map.1 hx; exact sq_nonneg _

lemma vs_replicate (n : ℕ) (x : ℝ) : vs (replicate n x) = 0 := by
  unfold vs
  rw [map_replicate,sum_replicate,sum_replicate,length_replicate,nsmul_eq_mul,nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos n with h | h
  · rw [h]; simp
  · have : (0:ℝ) < n := by exact_mod_cast h
    field_simp; ring

lemma vs_one (h : l.length = 1) : vs l = 0 := by
  obtain ⟨x,rfl⟩ := length_eq_one_iff.1 h; exact vs_replicate 1 x

lemma vs_reverse (l : List ℝ) : vs l.reverse = vs l := by
  unfold vs; rw [map_reverse,sum_reverse,sum_reverse,length_reverse]

/-- The energy of a split. -/
lemma vs_append (h : 0 < l.length) (h' : 0 < l'.length) : vs (l++l') = vs l+vs l'+
    (l.length:ℝ)*l'.length/(l.length+l'.length)*(l.sum/l.length-l'.sum/l'.length)^2 := by
  unfold vs
  rw [map_append,sum_append,sum_append,length_append]
  have : (0:ℝ) < l.length := by exact_mod_cast h
  have : (0:ℝ) < l'.length := by exact_mod_cast h'
  push_cast; field_simp; ring

/-! ### The energy of a tile -/

/-- |T|·E|M_n−M_k|². -/
noncomputable def vt (k n : ℕ) (c : Bool) (y : Ray) : ℝ := if k ≤ n then vs (ms k (n-k) [c] y) else 0

lemma vt_add (k i : ℕ) (c : Bool) (y : Ray) : vt k (k+i) c y = vs (ms k i [c] y) := by
  rw [vt,ite_eq_left (Nat.le_add_right k i),Nat.add_sub_cancel_left]
lemma vt_self (k : ℕ) (c : Bool) (y : Ray) : vt k k c y = 0 := by
  have := vt_add k 0 c y
  rw [Nat.add_zero] at this
  rw [this,ms_zero,vs_replicate]
lemma vt_lt (h : n < k) (c : Bool) (y : Ray) : vt k n c y = 0 := ite_eq_right (by omega)

lemma vt_nonneg (k n : ℕ) (c : Bool) (y : Ray) : 0 ≤ vt k n c y := by
  unfold vt; split_ifs
  · exact vs_nonneg _
  · exact le_rfl

/-- The one child of a letter 1. -/
lemma vt_wait (k n : ℕ) (b : Bool) (z : Ray) : vt k (n+1) false (co b z) = vt k n b z := by
  rcases lt_trichotomy (n+1) k with h | h | h
  · rw [vt_lt h,vt_lt (by omega)]
  · rw [vt_lt (show n < k by omega),h,vt_self]
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ n by omega)
    rw [add_assoc,vt_add,vt_add,ms_co]; rfl

/-- The energy of a split at the height n+1. -/
noncomputable def en (n : ℕ) (b : Bool) (z : Ray) : ℝ :=
  ((Ex n [b] z).length:ℝ)*(Ex n [b] (Lc.g b z)).length/((Ex n [b] z).length+(Ex n [b] (Lc.g b z)).length)*
    (be (Ex n [b] z)-be (Ex n [b] (Lc.g b z)))^2

lemma Ex_pos (n : ℕ) (b : Bool) (z : Ray) : 0 < (Ex n [b] z).length := by
  induction n generalizing b z with
  | zero => exact Nat.one_pos
  | succ n ih => rw [Ex_snoc,length_E]; exact (ih b z).trans_le (length_le_valsum _)

lemma en_nonneg (n : ℕ) (b : Bool) (z : Ray) : 0 ≤ en n b z := by unfold en; positivity

/-- **(3.1)**, one split. -/
lemma vt_split (h : k ≤ n) (b : Bool) (z : Ray) :
    vt k (n+1) true (co b z) = vt k n b z+vt k n b (Lc.g b z)+en n b z := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_assoc,vt_add,vt_add,vt_add,ms_co,show E b [true] = [b]++[b] from by cases b <;> rfl,ms_append,
    vs_append (by rw [ms_length]; exact Ex_pos _ _ _) (by rw [ms_length]; exact Ex_pos _ _ _),
    ms_length,ms_length,ms_sum,ms_sum]
  rfl

lemma vt_split_le (k n : ℕ) (b : Bool) (z : Ray) :
    vt k (n+1) true (co b z) ≤ vt k n b z+vt k n b (Lc.g b z)+en n b z := by
  by_cases h : k ≤ n
  · exact (vt_split h b z).le
  · have := en_nonneg n b z
    have := vt_nonneg k n b z
    have := vt_nonneg k n b (Lc.g b z)
    rcases (show n+1 ≤ k by omega).lt_or_eq with h | h
    · rw [vt_lt h]; linarith
    · rw [h,vt_self]; linarith

/-- A tile and the same tile read backwards. -/
lemma vt_op (k n : ℕ) (y : Ray) : vt k n true (op y) = vt k n true y := by
  unfold vt; split_ifs
  · rw [show ms k (n-k) [true] (op y) = (ms k (n-k) [true] y).reverse from ms_rev k (n-k) [true] y,vs_reverse]
  · rfl

/-- The sum over the sites of a 2-tile. -/
lemma vt_sites (h : k ≤ n) (y : Ray) :
    ((ms k (n-k) [true] y).map fun x => (x-psi n y)^2).sum = vt k n true y := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left,vs_about,ms_sum,ms_length,vt_add]
  change _+_*(psi (k+i) y-psi (k+i) y)^2 = _
  rw [sub_self]; ring

end Kol.Om
