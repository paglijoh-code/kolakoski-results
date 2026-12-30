import EsDef
import KolakoskiCore.TileEmbed

/-!
# Omitted keys force small support

For results/structure/dekking-chain, Theorem 1. A key of depth `n` is occupied if a cut `i ≥ 2` of K
carries it. The proof goes from the top of a tile to its bottom: the first `h+2` symbols of a key fix
a word, and the rest of the key only permutes the lower parts that the letters of this word carry.
-/

namespace Kol.Dc

open List Finset Kol.FG Kol.Es
open Classical in
/-- The length of a key if some cut `i ≥ 2` of K carries it, otherwise 0. -/
noncomputable def f (n : ℕ) (y : List Bool) : ℝ := if ∃ i, 2 ≤ i ∧ keyK n i = y then (Lty y : ℝ) else 0

/-- The key that the letter number `l` of the word `w` carries, when `w` starts in the state `s`. -/
def site (w s : List Bool) (l : ℕ) : List Bool := w.getD l false :: Bf (w.take l) s

lemma f_nonneg (n : ℕ) (y : List Bool) : 0 ≤ f n y := by
  unfold f; split_ifs <;> positivity

lemma f_le (n : ℕ) (y : List Bool) : f n y ≤ Lty y := by
  unfold f; split_ifs
  · exact le_rfl
  · positivity

lemma nilW (s : List Bool) : Wf [] s = [] := by
  induction s with
  | nil => rfl
  | cons t s ih => exact ih

lemma len_take (w s : List Bool) : ∀ m ≤ w.length,
    (Wf (w.take m) s).length = ∑ l ∈ range m, Lty (site w s l) := by
  intro m
  induction m with
  | zero => intro _; exact congrArg List.length (nilW s)
  | succ m ih =>
    intro h
    have q : w.take (m+1) = w.take m ++ [w.getD m false] := by
      rw [List.take_succ_eq_append_getElem (by omega), List.getD_eq_getElem _ _ (by omega)]
    rw [q, Wf_append, length_append, ih (by omega), Finset.sum_range_succ]
    rfl

lemma len_site (w s : List Bool) : (Wf w s).length = ∑ l ∈ range w.length, Lty (site w s l) := by
  have h := len_take w s w.length le_rfl
  rwa [List.take_length] at h

lemma site_seg (n a b l : ℕ) (h : l < b-a) : site (seg a b) (phs n a) l = keyK n (a+l) := by
  have e : (seg a b).take l = seg a (a+l) := by
    rw [PL.seg_take (by omega)]
  have g : (seg a b).getD l false = k (a+l) := by
    exact FC.seg_getD (by omega)
  unfold site keyK
  rw [e, g, Bf_seg n (by omega)]

open Classical in
/-- The upper part `t` of an occupied key is occupied, and so are the keys of the letters of its word. -/
lemma f_split (n H : ℕ) (t s : List Bool) (ht : t.length = H+1) :
    f (H+n) (t++s) ≤ if ∃ i, 2 ≤ i ∧ keyK H i = t then ∑ l ∈ range (Wty t).length, f n (site (Wty t) s l) else 0 := by
  by_cases h : ∃ i, 2 ≤ i ∧ keyK (H+n) i = t++s
  · obtain ⟨i, hi, e⟩ := h
    have e' : k i :: (phs H i ++ phs n (P^[H] i)) = t++s := by
      rw [← e]; unfold keyK; rw [Dek.phs_add]; rfl
    have l1 : (k i :: phs H i).length = t.length := by rw [List.length_cons, length_phs, ht]
    obtain ⟨e1, e2⟩ := List.append_inj (by simpa using e') l1
    have o : ∃ i, 2 ≤ i ∧ keyK H i = t := ⟨i, hi, e1⟩
    have w : Wty t = seg (P^[H] i) (P^[H] (i+1)) := by rw [← e1]; exact Wty_keyK H i
    have c : Lty (t++s) = (Wf (Wty t) s).length := by
      rw [← e1]; unfold Lty
      change (Wf [k i] (phs H i ++ s)).length = _
      rw [DZ.Ray.Wf_app]; rfl
    unfold f
    rw [ite_eq_left ⟨i, hi, e⟩, ite_eq_left o, c, len_site]
    push_cast
    refine Finset.sum_le_sum fun l hl => ?_
    have hl' : l < P^[H] (i+1) - P^[H] i := by
      have := Finset.mem_range.1 hl; rwa [w, length_seg] at this
    have oc : ∃ j, 2 ≤ j ∧ keyK n j = site (Wty t) s l := by
      refine ⟨P^[H] i+l, ?_, ?_⟩
      · have := le_P_iter H i; omega
      · rw [w, ← e2]; exact (site_seg n _ _ l hl').symm
    rw [ite_eq_left oc]
  · have z : f (H+n) (t++s) = 0 := by unfold f; exact ite_eq_right h
    rw [z]
    split_ifs
    · exact Finset.sum_nonneg fun l _ => f_nonneg _ _
    · exact le_rfl

lemma sum_perm (n : ℕ) (v : List Bool) (F : List Bool → ℝ) :
    ∑ s ∈ LS n, F (Bf v s) = ∑ s ∈ LS n, F s := by
  have i : ((LS n).image (Bf v)) = LS n := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hy
      rw [mem_LS] at hs ⊢; rw [Bf_length, hs]
    · rw [Finset.card_image_of_injective _ (OM.Bf_injective v)]
  conv_rhs => rw [← i]
  rw [Finset.sum_image fun a _ b _ h => OM.Bf_injective v h]

lemma sum_letters (w : List Bool) (F : Bool → ℝ) :
    ∑ l ∈ range w.length, F (w.getD l false) = w.count false*F false+w.count true*F true := by
  induction w with
  | nil => simp
  | cons c w ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [ih]
    cases c <;> simp <;> ring

/-- The total length of the occupied keys of depth `n`. -/
noncomputable def M (n : ℕ) : ℝ := ∑ y ∈ KS n, f n y

lemma M_split (n : ℕ) : M n = ∑ s ∈ LS n, f n (false::s)+∑ s ∈ LS n, f n (true::s) := by
  have h := sum_KS_add 0 n (f n)
  rw [Nat.add_zero] at h
  have k0 : KS 0 = {[false],[true]} := by
    ext y; rw [mem_KS]
    constructor
    · intro h
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 h
      cases a <;> simp
    · intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl <;> rfl
  unfold M
  rw [h, k0, Finset.sum_pair (by decide)]
  rfl

lemma M_nonneg (n : ℕ) : 0 ≤ M n := Finset.sum_nonneg fun _ _ => f_nonneg _ _

lemma M_le (n : ℕ) : M n ≤ 2*3^n := by
  refine (Finset.sum_le_sum fun y _ => f_le n y).trans_eq ?_
  have h := sum_Lty n
  have e : keysF n = KS n := by ext y; rw [mem_keysF, mem_KS]
  rw [e] at h; exact_mod_cast h

/-- One word: the sum over all lower parts depends only on the numbers of letters. -/
lemma word_sum (n : ℕ) (w : List Bool) :
    ∑ s ∈ LS n, ∑ l ∈ range w.length, f n (site w s l) =
      w.count false*∑ s ∈ LS n, f n (false::s)+w.count true*∑ s ∈ LS n, f n (true::s) := by
  rw [Finset.sum_comm, ← sum_letters w fun c => ∑ s ∈ LS n, f n (c::s)]
  refine Finset.sum_congr rfl fun l _ => ?_
  exact sum_perm n (w.take l) fun s => f n (w.getD l false::s)

lemma count_E (w : List Bool) (c : Bool) : (E false w).count c+(E true w).count c = valsum w := by
  have e : E true w = (E false w).map (!·) := E_not_map w false
  have q := List.count_not_add_count (E false w) c
  have r : ((E false w).map (!·)).count c = (E false w).count (!c) := by
    have := List.count_map_of_injective (E false w) (!·) (fun a b h => by simpa using h) (!c)
    simpa using this
  rw [e, r]; rw [length_E] at q; omega

/-- The set `Z` of keys of depth `h` that no cut `i ≥ 2` carries. -/
def Miss (h : ℕ) (Z : Finset (List Bool)) : Prop := Z ⊆ KS h ∧ ∀ i, 2 ≤ i → keyK h i ∉ Z

/-- `q = 3^{-(h+1)} Σ_{z ∈ Z} Σ_{c ∈ W_h(z)} c`. -/
noncomputable def q (h : ℕ) (Z : Finset (List Bool)) : ℝ := (∑ z ∈ Z, (valsum (Wty z):ℝ))/3^(h+1)

lemma sum_val (h : ℕ) : ∑ z ∈ KS h, (valsum (Wty z):ℝ) = 3^(h+1) := by
  have a := sum_Lty (h+1)
  have e : keysF (h+1) = KS (h+1) := by ext y; rw [mem_keysF, mem_KS]
  rw [e] at a
  have b : ∑ y ∈ KS (h+1), (Lty y:ℝ) = 2*3^(h+1) := by exact_mod_cast a
  rw [sum_KS_succ] at b
  have c : ∀ z ∈ KS h, (Lty (z++[false]):ℝ)+Lty (z++[true]) = 2*valsum (Wty z) := by
    intro z hz
    have n : z ≠ [] := by rintro rfl; rw [mem_KS] at hz; simp at hz
    rw [Lty_snoc n, Lty_snoc n]; ring
  rw [Finset.sum_congr rfl c, ← Finset.mul_sum] at b
  linarith

/-- One block of `h+1` levels costs a factor `1-q`. -/
theorem M_step {h : ℕ} {Z : Finset (List Bool)} (hZ : Miss h Z) (n : ℕ) :
    M (h+1+n) ≤ 3^(h+1)*(1-q h Z)*M n := by
  set A := ∑ s ∈ LS n, f n (false::s)
  set B := ∑ s ∈ LS n, f n (true::s)
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => f_nonneg _ _
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => f_nonneg _ _
  have s1 : ∀ z ∈ KS h, ∀ b : Bool, ∑ s ∈ LS n, f (h+1+n) (z++[b]++s) ≤
      if z ∈ Z then 0 else (E b (Wty z)).count false*A+(E b (Wty z)).count true*B := by
    intro z hz b
    have lz := mem_KS.1 hz
    have nz : z ≠ [] := by rintro rfl; simp at lz
    have lt : (z++[b]).length = h+1+1 := by simp [lz]
    by_cases m : z ∈ Z
    · rw [ite_eq_left m]
      refine (Finset.sum_nonpos fun s _ => ?_)
      refine (f_split n (h+1) (z++[b]) s lt).trans_eq (ite_eq_right ?_)
      rintro ⟨i, hi, e⟩
      apply hZ.2 i hi
      have t := congrArg (List.take (h+1)) e
      rw [List.take_left' lz] at t
      unfold keyK at t ⊢
      rw [List.take_succ_cons, take_phs (by omega)] at t
      rw [t]; exact m
    · rw [ite_eq_right m, ← Wty_snoc nz, ← word_sum]
      refine Finset.sum_le_sum fun s _ => (f_split n (h+1) (z++[b]) s lt).trans ?_
      split_ifs
      · exact le_rfl
      · exact Finset.sum_nonneg fun l _ => f_nonneg _ _
  have s2 : M (h+1+n) ≤ ∑ z ∈ KS h, if z ∈ Z then 0 else (valsum (Wty z):ℝ)*M n := by
    unfold M
    rw [Nat.add_comm (h+1) n, sum_KS_add (h+1) n, sum_KS_succ]
    refine Finset.sum_le_sum fun z hz => ?_
    rw [Nat.add_comm n (h+1)]
    refine (add_le_add (s1 z hz false) (s1 z hz true)).trans_eq ?_
    split_ifs
    · ring
    · have c0 : ((E false (Wty z)).count false:ℝ)+(E true (Wty z)).count false = valsum (Wty z) := by
        exact_mod_cast count_E (Wty z) false
      have c1 : ((E false (Wty z)).count true:ℝ)+(E true (Wty z)).count true = valsum (Wty z) := by
        exact_mod_cast count_E (Wty z) true
      have m := M_split n
      unfold M at m
      rw [m]
      change _ = (valsum (Wty z):ℝ)*(A+B)
      rw [mul_add]; nth_rw 1 [← c0]; rw [← c1]; ring
  refine s2.trans_eq ?_
  have p : ∀ z ∈ KS h, (if z ∈ Z then 0 else (valsum (Wty z):ℝ)*M n) =
      (valsum (Wty z):ℝ)*M n-if z ∈ Z then (valsum (Wty z):ℝ)*M n else 0 := by
    intro z _; split_ifs <;> ring
  rw [Finset.sum_congr rfl p, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.2 hZ.1, ← Finset.sum_mul, ← Finset.sum_mul, sum_val]
  unfold q; field_simp

lemma q_pos {h : ℕ} {Z : Finset (List Bool)} (hZ : Z ⊆ KS h) (ne : Z.Nonempty) : 0 < q h Z := by
  refine div_pos (Finset.sum_pos (fun z hz => ?_) ne) (by positivity)
  have l := mem_KS.1 (hZ hz)
  have := FG.Lty_pos z (by rintro rfl; simp at l)
  have := valsum_eq (Wty z)
  unfold Lty at *
  exact_mod_cast (by omega : 0 < valsum (Wty z))

lemma q_le {h : ℕ} {Z : Finset (List Bool)} (hZ : Z ⊆ KS h) : q h Z ≤ 1 := by
  unfold q
  rw [div_le_one (by positivity), ← sum_val h]
  exact Finset.sum_le_sum_of_subset_of_nonneg hZ fun _ _ _ => by positivity

/-- `Z` is not the set of all keys, so `q < 1`. -/
lemma q_lt {h : ℕ} {Z : Finset (List Bool)} (hZ : Miss h Z) : q h Z < 1 := by
  unfold q
  rw [div_lt_one (by positivity), ← sum_val h]
  have m : keyK h 2 ∈ KS h := mem_KS.2 (length_keyK h 2)
  refine Finset.sum_lt_sum_of_subset hZ.1 m (hZ.2 2 le_rfl) ?_ fun _ _ _ => by positivity
  have := FG.Lty_pos (keyK h 2) (by unfold keyK; simp)
  have := valsum_eq (Wty (keyK h 2))
  unfold Lty at *
  exact_mod_cast (by omega : 0 < valsum (Wty (keyK h 2)))

/-- `q` is the share of the records of depth `h+1` whose key begins in `Z`. -/
lemma q_share {h : ℕ} {Z : Finset (List Bool)} (hZ : Z ⊆ KS h) :
    ∑ z ∈ Z, ((Lty (z++[false]):ℝ)+Lty (z++[true])) = q h Z*(2*3^(h+1)) := by
  have c : ∀ z ∈ Z, (Lty (z++[false]):ℝ)+Lty (z++[true]) = 2*valsum (Wty z) := by
    intro z hz
    have n : z ≠ [] := by rintro rfl; have := mem_KS.1 (hZ hz); simp at this
    rw [Lty_snoc n, Lty_snoc n]; ring
  rw [Finset.sum_congr rfl c, ← Finset.mul_sum]; unfold q; field_simp

/-- The occupied keys of depth `n` have total length at most `2·3ⁿ(1-q)^⌊n/(h+1)⌋`. -/
theorem mass_le {h : ℕ} {Z : Finset (List Bool)} (hZ : Miss h Z) (n : ℕ) :
    M n ≤ 2*3^n*(1-q h Z)^(n/(h+1)) := by
  have q1 : 0 ≤ 1-q h Z := by linarith [q_le hZ.1]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  by_cases c : n < h+1
  · rw [Nat.div_eq_of_lt c, pow_zero, mul_one]; exact M_le n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 c)
    refine (M_step hZ m).trans ((mul_le_mul_of_nonneg_left (ih m (by omega)) (by positivity)).trans_eq ?_)
    rw [Nat.add_div_left m (by omega), pow_succ, pow_add]; ring

end Kol.Dc
#print axioms Kol.Dc.mass_le
