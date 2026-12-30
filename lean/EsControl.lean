import EsFin
import SrExact

/-! even-stretches, Section 5: the diagonal, the letters 1 and 3, and the model with one permutation. -/
namespace Kol.Es
open Kol.Sr Finset Kol.FG

section general
variable (st : Bool → List Bool → List Bool)

/-- The pairs of different places. -/
noncomputable def off (w : List Bool) (f : List Bool → ℝ) : ℝ :=
  ∑ i ∈ range w.length, ∑ j ∈ range w.length,
    if i ≠ j ∧ w.getD i false = w.getD j false then f (str w i j) else 0

lemma prs_diag (w : List Bool) (f : List Bool → ℝ) : prs w f = w.length*f []+off w f := by
  have : (w.length:ℝ)*f [] = ∑ i ∈ range w.length, ∑ j ∈ range w.length, if i = j then f [] else 0 := by
    rw [← nsmul_eq_mul,← card_range w.length,← sum_const,card_range]
    exact sum_congr rfl fun i hi => by rw [sum_ite_eq,ite_eq_left hi]
  unfold prs off
  rw [this,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst h
    have : str w i i = [] := by
      unfold str; rw [max_self,min_self]
      exact List.drop_eq_nil_of_le (by rw [List.length_take]; omega)
    simp [this]
  · simp [h]

lemma ev_nil (h : ∀ c, st c [] = []) (n : ℕ) : ev st n [] = 1 := by
  have r (s : List Bool) : run st [] s = [] := by
    induction s with
    | nil => rfl
    | cons c s ih => rw [run_cons,h,ih]
  unfold ev
  rw [pr_congr n (F := fun _ => True) fun s _ => by simp [r]]
  classical
  unfold pr; simp

lemma ev_nonneg (n : ℕ) (w : List Bool) : 0 ≤ ev st n w := pr_nonneg _ _

/-- One step of the recursion for Even_n. -/
lemma ev_succ (n : ℕ) (w : List Bool) :
    ev st (n+1) w = if 2 ∣ w.length then (ev st n (st false w)+ev st n (st true w))/2 else 0 := by
  have e (c : Bool) (s : List Bool) : (∀ m < n+1, 2 ∣ (run st w ((c::s).take m)).length) ↔
      2 ∣ w.length ∧ ∀ m < n, 2 ∣ (run st (st c w) (s.take m)).length := by
    constructor
    · exact fun h => ⟨h 0 (by omega),fun m hm => h (m+1) (by omega)⟩
    · rintro ⟨a,b⟩ (_|m) hm
      · exact a
      · exact b m (by omega)
  unfold ev
  rw [pr_succ]
  simp only [e]
  split_ifs with h
  · simp only [h,true_and]
  · simp only [h,false_and]
    rw [pr_false n (by simp)]; simp

lemma tile_snoc {w : List Bool} (h : w ≠ []) (b : Bool) : tile st (w++[b]) = st b (tile st w) := by
  cases w with
  | nil => exact absurd rfl h
  | cons r a =>
    change run st [r] (a++[b]) = st b (run st [r] a)
    rw [run_append]; rfl

lemma tot_zero : tot st 0 = 2 := by
  unfold tot
  rw [sum_const_nat (m := 1),card_KS']
  · rfl
  intro t ht
  obtain ⟨r,rfl⟩ := List.length_eq_one_iff.1 (mem_KS.1 ht)
  rfl

lemma tot_succ (d : ℕ) : tot st (d+1) =
    ∑ t ∈ KS d, ((st false (tile st t)).length+(st true (tile st t)).length) := by
  have := sum_KS_succ d fun t => ((tile st t).length:ℝ)
  have k : (tot st (d+1):ℝ) = ((∑ t ∈ KS d, ((st false (tile st t)).length+(st true (tile st t)).length) : ℕ):ℝ) := by
    unfold tot; push_cast; rw [this]
    refine sum_congr rfl fun t ht => ?_
    have ne : t ≠ [] := by rintro rfl; have := mem_KS.1 ht; simp at this
    rw [tile_snoc st ne,tile_snoc st ne]
  exact_mod_cast k

/-- The diagonal contributes 2^{d+1}/(total length) to F. -/
theorem F_diag (h : ∀ c, st c [] = []) (n d : ℕ) (p : ∀ t ∈ KS d, 0 < (tile st t).length) :
    F st n d = 2^(d+1)/tot st d+1/tot st d*∑ t ∈ KS d, 1/((tile st t).length:ℝ)*off (tile st t) (ev st n) := by
  unfold F
  have : ∑ t ∈ KS d, 1/((tile st t).length:ℝ)*prs (tile st t) (ev st n) =
      2^(d+1)+∑ t ∈ KS d, 1/((tile st t).length:ℝ)*off (tile st t) (ev st n) := by
    have c : (2:ℝ)^(d+1) = ∑ t ∈ KS d, 1 := by rw [sum_const,card_KS']; simp
    rw [c,← sum_add_distrib]
    refine sum_congr rfl fun t ht => ?_
    have := Nat.cast_pos (α := ℝ).2 (p t ht)
    rw [prs_diag,ev_nil st h]; field_simp
  rw [this]; ring

/-- The diagonal contributes 2ⁿ·2^{d+1}/(total length) to Z. -/
theorem Z_diag (h : ∀ c, st c [] = []) (n d : ℕ) (p : ∀ t ∈ KS d, 0 < (tile st t).length) :
    Z st n d = 2^n*(2^(d+1)/tot st d)+2^n/tot st d*∑ t ∈ KS d, 1/((tile st t).length:ℝ)*
      off (tile st t) fun w => 2*ev st n w-ev st (n-1) w := by
  unfold Z
  have : ∑ t ∈ KS d, 1/((tile st t).length:ℝ)*prs (tile st t) (fun w => 2*ev st n w-ev st (n-1) w) =
      2^(d+1)+∑ t ∈ KS d, 1/((tile st t).length:ℝ)*off (tile st t) (fun w => 2*ev st n w-ev st (n-1) w) := by
    have c : (2:ℝ)^(d+1) = ∑ t ∈ KS d, 1 := by rw [sum_const,card_KS']; simp
    rw [c,← sum_add_distrib]
    refine sum_congr rfl fun t ht => ?_
    have := Nat.cast_pos (α := ℝ).2 (p t ht)
    rw [prs_diag,ev_nil st h,ev_nil st h]; field_simp; ring
  rw [this]; ring
end general

lemma two_thirds (d : ℕ) : (2:ℝ)^(d+1)/((2*3^d:ℕ):ℝ) = (2/3)^d := by
  push_cast; rw [div_pow,pow_succ]; field_simp

/-- **The diagonal** for the note's tiles: exactly (2/3)^d in F(n,d). -/
theorem diag_F (n d : ℕ) : FF n d = (2/3)^d+1/(2*3^d)*∑ t ∈ KS d, 1/((Wty t).length:ℝ)*
    off (Wty t) (ev (Od.X val) n) := by
  have := F_diag (Od.X val) (fun _ => rfl) n d fun t ht => tile_pos ht
  rw [tot_eq,two_thirds] at this
  simp only [tile_eq] at this
  rw [FF,this]; push_cast; rfl

/-- **The diagonal** for the note's tiles: exactly 2ⁿ(2/3)^d in Z(n,d). -/
theorem diag_Z (n d : ℕ) : ZZ n d = 2^n*(2/3)^d+2^n/(2*3^d)*∑ t ∈ KS d, 1/((Wty t).length:ℝ)*
    off (Wty t) fun w => 2*ev (Od.X val) n w-ev (Od.X val) (n-1) w := by
  have := Z_diag (Od.X val) (fun _ => rfl) n d fun t ht => tile_pos ht
  rw [tot_eq,two_thirds] at this
  simp only [tile_eq] at this
  rw [ZZ,this]; push_cast; rfl

lemma log_ratio_bounds : 0.5849*Real.log 2 < Real.log 3-Real.log 2 ∧
    Real.log 3-Real.log 2 < 0.585*Real.log 2 := by
  have := Real.log_two_gt_d9
  have := Real.log_two_lt_d9
  have := Real.log_three_gt_d9
  have := Real.log_three_lt_d9
  constructor <;> linarith

lemma pow_two_thirds (d : ℕ) : ((2:ℝ)/3)^d = Real.exp (-(Real.log 3-Real.log 2)*d) := by
  rw [mul_comm,Real.exp_nat_mul,neg_sub,Real.exp_sub,Real.exp_log two_pos,Real.exp_log three_pos]

/-- The diagonal alone passes the threshold 2^{−0.402n} once d ≥ 0.688n; for d = n both diagonals are
inside the thresholds. -/
theorem diag_inside {n d : ℕ} (h : 0.688*(n:ℝ) ≤ d) :
    ((2:ℝ)/3)^d ≤ 2^(-(0.402*(n:ℝ))) ∧ ((4:ℝ)/3)^n ≤ 2^(0.598*(n:ℝ)) := by
  have b := log_ratio_bounds
  have l := Real.log_two_gt_d9
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  constructor
  · rw [pow_two_thirds,Real.rpow_def_of_pos two_pos]
    refine Real.exp_le_exp.2 ?_
    have : 0.5849*Real.log 2*(0.688*n) ≤ (Real.log 3-Real.log 2)*d :=
      mul_le_mul b.1.le h (by positivity) (by linarith)
    have : 0 ≤ Real.log 2*n := by positivity
    linarith
  · have : ((4:ℝ)/3)^n = 2^n*(2/3)^n := by rw [← mul_pow]; norm_num
    rw [this,pow_two_thirds,Real.rpow_def_of_pos two_pos]
    have : (2:ℝ)^n = Real.exp (n*Real.log 2) := by rw [Real.exp_nat_mul,Real.exp_log two_pos]
    rw [this,← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right b.1.le n0
    have : 0 ≤ Real.log 2*n := by positivity
    linarith

/-! ### The letters 1 and 3 -/
/-- The lengths of the runs of the letters 1 and 3. -/
def v3 (c : Bool) : ℕ := if c then 3 else 1

lemma v3_odd (c : Bool) : Odd (v3 c) := by cases c <;> decide

lemma count_pair (c : Bool) (u : List Bool) :
    (Od.X v3 c u).count true+(Od.X v3 (!c) u).count true = Od.S v3 u := by
  induction u generalizing c with
  | nil => rfl
  | cons x u ih =>
    have := ih (!c)
    cases c <;> simp_all [Od.X,List.count_append,List.count_replicate] <;> omega

lemma S_three (w : List Bool) : Od.S v3 w = w.length+2*w.count true := by
  induction w with
  | nil => rfl
  | cons x w ih => cases x <;> simp_all [v3] <;> omega

/-- The total length of the tiles is 2·4^d. -/
theorem tot_three (d : ℕ) : tot (Od.X v3) d = 2*4^d ∧
    2*∑ t ∈ KS d, (tile (Od.X v3) t).count true = 2*4^d := by
  induction d with
  | zero =>
    refine ⟨tot_zero _,?_⟩
    have := sum_KS_cons
    decide
  | succ d ih =>
    have a : tot (Od.X v3) (d+1) = 2*∑ t ∈ KS d, Od.S v3 (tile (Od.X v3) t) := by
      rw [tot_succ,mul_sum]; exact sum_congr rfl fun t _ => by rw [Od.length_X,Od.length_X]; ring
    have b : ∑ t ∈ KS d, Od.S v3 (tile (Od.X v3) t) = 4*4^d := by
      simp only [S_three,sum_add_distrib]
      rw [← mul_sum,ih.2]; have := ih.1; unfold tot at this; rw [this]; ring
    refine ⟨by rw [a,b]; ring,?_⟩
    have c := sum_KS_succ d fun t => ((tile (Od.X v3) t).count true:ℝ)
    have e : ∑ t ∈ KS (d+1), (tile (Od.X v3) t).count true = ∑ t ∈ KS d, Od.S v3 (tile (Od.X v3) t) := by
      have : ((∑ t ∈ KS (d+1), (tile (Od.X v3) t).count true:ℕ):ℝ) =
          ((∑ t ∈ KS d, Od.S v3 (tile (Od.X v3) t):ℕ):ℝ) := by
        push_cast; rw [c]
        refine sum_congr rfl fun t ht => ?_
        have ne : t ≠ [] := by rintro rfl; have := mem_KS.1 ht; simp at this
        rw [tile_snoc _ ne,tile_snoc _ ne]
        exact_mod_cast count_pair false _
      exact_mod_cast this
    rw [e,b]; ring

/-- Over {1,3} a stretch that is even stays even for ever: Even_n(w) is 1 or 0. -/
theorem ev_three (n : ℕ) (w : List Bool) :
    ev (Od.X v3) (n+1) w = if 2 ∣ w.length then 1 else 0 := by
  split_ifs with h
  · rw [ev_eq]; exact odd_letters v3_odd h _
  · rw [ev_succ,ite_eq_right h]

/-- Four classes: the letter and the parity of the place. -/
lemma four_classes {L : ℕ} (κ' : ℕ → Bool × Bool) :
    (L:ℝ)^2/4 ≤ ∑ i ∈ range L, ∑ j ∈ range L, if κ' i = κ' j then (1:ℝ) else 0 := by
  have e : ∑ i ∈ range L, ∑ j ∈ range L, (if κ' i = κ' j then (1:ℝ) else 0) =
      ∑ c : Bool × Bool, (∑ i ∈ range L, if κ' i = c then (1:ℝ) else 0)^2 := by
    simp only [sq,sum_mul_sum]
    rw [sum_comm (s := (univ : Finset (Bool × Bool)))]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm (s := (univ : Finset (Bool × Bool)))]
    refine sum_congr rfl fun j _ => ?_
    simp [eq_comm]
  have s : ∑ c : Bool × Bool, (∑ i ∈ range L, if κ' i = c then (1:ℝ) else 0) = L := by
    rw [sum_comm (s := (univ : Finset (Bool × Bool)))]; simp
  have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Bool × Bool)))
    (f := fun c => ∑ i ∈ range L, if κ' i = c then (1:ℝ) else 0)
  rw [s] at this
  rw [e]
  have k : ((univ : Finset (Bool × Bool)).card:ℝ) = 4 := by norm_num
  rw [k] at this; linarith

lemma str_length {w : List Bool} {i j : ℕ} (hi : i < w.length) (hj : j < w.length) :
    (str w i j).length = max i j-min i j := by
  unfold str; rw [List.length_drop,List.length_take]; omega

/-- **The control {1,3}**: F(n,d) ≥ 1/4 for all n and d. The count does not decay. -/
theorem three_ge (n d : ℕ) : 1/4 ≤ F (Od.X v3) n d := by
  have T := (tot_three d).1
  have T0 : (0:ℝ) < tot (Od.X v3) d := by rw [T]; positivity
  have b : ∀ t ∈ KS d, ((tile (Od.X v3) t).length:ℝ)/4 ≤
      1/((tile (Od.X v3) t).length:ℝ)*prs (tile (Od.X v3) t) (ev (Od.X v3) n) := by
    intro t _
    set w := tile (Od.X v3) t
    rcases Nat.eq_zero_or_pos w.length with z | z
    · simp [z]
    have z' : (0:ℝ) < w.length := Nat.cast_pos.2 z
    have q : (w.length:ℝ)^2/4 ≤ prs w (ev (Od.X v3) n) := by
      refine (four_classes fun i => (w.getD i false,i.bodd)).trans ?_
      unfold prs
      refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
      simp only [Prod.mk_inj]
      by_cases a : w.getD i false = w.getD j false
      · by_cases c : i.bodd = j.bodd
        · have k : 2 ∣ (str w i j).length := by
            rw [str_length (mem_range.1 hi) (mem_range.1 hj)]
            have m1 := Nat.mod_two_of_bodd i
            have m2 := Nat.mod_two_of_bodd j
            rw [c] at m1
            omega
          rw [ev_eq,odd_letters v3_odd k,ite_eq_left ⟨a,c⟩,ite_eq_left a]
        · simp only [a,c,and_false,ite_false,ite_true]; exact ev_nonneg _ _ _
      · rw [ite_eq_right fun q => a q.1,ite_eq_right a]
    calc (w.length:ℝ)/4 = 1/w.length*((w.length:ℝ)^2/4) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left q (by positivity)
  have s := sum_le_sum b
  rw [← sum_div] at s
  have e : ∑ t ∈ KS d, ((tile (Od.X v3) t).length:ℝ) = tot (Od.X v3) d := by unfold tot; push_cast; rfl
  rw [e] at s
  unfold F
  calc (1:ℝ)/4 = 1/tot (Od.X v3) d*(tot (Od.X v3) d/4) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left s (by positivity)

/-! ### A model with one permutation -/
/-- Each letter of w, whatever it is, becomes one run; runs alternate, a run of 1s has length 1 and a run
of 2s has length 2. -/
def Mo : Bool → List Bool → List Bool
  | _, [] => []
  | c, _ :: w => List.replicate (val c) c ++ Mo (!c) w

lemma Mo_length (c : Bool) (w : List Bool) : (Mo c w).length = 3*(w.length/2)+if 2 ∣ w.length then 0 else val c := by
  induction h : w.length using Nat.strong_induction_on generalizing c w with
  | _ L ih =>
    match w with
    | [] => simp at h; subst h; rfl
    | [a] => simp at h; subst h; simp [Mo]
    | a::b::w =>
      simp only [List.length_cons] at h
      have := ih w.length (by omega) c w rfl
      simp only [Mo,List.length_append,List.length_replicate,Bool.not_not,this]
      have e : (2 ∣ L) ↔ (2 ∣ w.length) := by omega
      have k : val c+val (!c) = 3 := by cases c <;> rfl
      simp only [e]; omega

lemma Mo_even {w : List Bool} (h : 2 ∣ w.length) (c : Bool) : 2*(Mo c w).length = 3*w.length := by
  rw [Mo_length,ite_eq_left h]; omega

/-- The total length of the tiles is again 2·3^d. -/
theorem tot_Mo (d : ℕ) : tot Mo d = 2*3^d := by
  induction d with
  | zero => exact tot_zero _
  | succ d ih =>
    rw [tot_succ]
    have : ∀ t ∈ KS d, (Mo false (tile Mo t)).length+(Mo true (tile Mo t)).length = 3*(tile Mo t).length := by
      intro t _
      rw [Mo_length,Mo_length]
      have : val false = 1 := rfl
      have : val true = 2 := rfl
      split_ifs <;> omega
    rw [sum_congr rfl this,← mul_sum]; unfold tot at ih; rw [ih]; ring

/-- Even_n(w) is 1 if 2ⁿ divides |w|, and 0 otherwise. -/
theorem ev_Mo (n : ℕ) (w : List Bool) : ev Mo n w = if 2^n ∣ w.length then 1 else 0 := by
  induction n generalizing w with
  | zero => rw [ev_zero]; simp
  | succ n ih =>
    rw [ev_succ]
    by_cases h : 2 ∣ w.length
    · have e (c : Bool) : 2^n ∣ (Mo c w).length ↔ 2^(n+1) ∣ w.length := by
        have k := Mo_even h c
        have cp : Nat.Coprime (2^(n+1)) 3 := Nat.Coprime.pow_left _ (by norm_num)
        rw [← cp.dvd_mul_left (m := 3),← k,pow_succ',Nat.mul_dvd_mul_iff_left two_pos]
      rw [ite_eq_left h,ih,ih]
      simp only [e]; split_ifs <;> norm_num
    · rw [ite_eq_right h,ite_eq_right fun k => h ((dvd_pow_self 2 (Nat.succ_ne_zero n)).trans k)]

/-- A tile of height d has at most 2(3/2)^d − 1 letters. -/
theorem Mo_tile {d : ℕ} {t : List Bool} (h : t ∈ KS d) :
    1 ≤ (tile Mo t).length ∧ ((tile Mo t).length:ℝ) ≤ 2*(3/2)^d-1 := by
  induction d generalizing t with
  | zero =>
    obtain ⟨r,rfl⟩ := List.length_eq_one_iff.1 (mem_KS.1 h)
    change 1 ≤ 1 ∧ ((1:ℕ):ℝ) ≤ _
    norm_num
  | succ d ih =>
    have l := mem_KS.1 h
    have ne : t ≠ [] := by rintro rfl; simp at l
    have k : t.dropLast ∈ KS d := mem_KS.2 (by rw [List.length_dropLast]; omega)
    have ne' : t.dropLast ≠ [] := by intro q; have := mem_KS.1 k; rw [q] at this; simp at this
    obtain ⟨a,b⟩ := ih k
    rw [← List.dropLast_append_getLast ne,tile_snoc _ ne']
    set c := t.getLast ne
    set u := tile Mo t.dropLast
    have m := Mo_length c u
    have v1 := val_pos c
    have v2 := val_le_two c
    have u1 : 2*(Mo c u).length ≤ 3*u.length+1 := by split_ifs at m <;> omega
    refine ⟨by split_ifs at m <;> omega,?_⟩
    have : 2*((Mo c u).length:ℝ) ≤ 3*u.length+1 := by exact_mod_cast u1
    rw [pow_succ]; linarith

/-- **The second control**: F(n,n) = (2/3)ⁿ exactly, since no two different places contribute. -/
theorem Mo_count (n : ℕ) : F Mo n n = (2/3)^n := by
  rw [F_diag Mo (fun _ => rfl) n n fun t ht => (Mo_tile ht).1,tot_Mo,two_thirds]
  have z : ∀ t ∈ KS n, off (tile Mo t) (ev Mo n) = 0 := by
    intro t ht
    have b := (Mo_tile ht).2
    have g : ∀ n : ℕ, 2*((3:ℝ)/2)^n ≤ 2^n+1 := by
      intro n
      induction n with
      | zero => norm_num
      | succ n ih => rw [pow_succ,pow_succ]; linarith [one_le_pow₀ (n := n) (show (1:ℝ) ≤ 2 by norm_num)]
    have c : (tile Mo t).length ≤ 2^n := by
      have : ((tile Mo t).length:ℝ) ≤ 2^n := by linarith [g n]
      exact_mod_cast this
    refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
    split_ifs with q
    · have hi := mem_range.1 hi
      have hj := mem_range.1 hj
      rw [ev_Mo,str_length hi hj,ite_eq_right]
      intro k
      have q := q.1
      have := Nat.le_of_dvd (by omega) k
      omega
    · rfl
  rw [sum_eq_zero fun t ht => by rw [z t ht,mul_zero],mul_zero,add_zero]

/-- The column after crossing w: entry m changes if and only if the word of height m has odd length. -/
def act : List Bool → List Bool → List Bool
  | _, [] => []
  | w, c :: y => (c ^^ w.length.bodd) :: act (Mo c w) y

lemma act_length (w y : List Bool) : (act w y).length = y.length := by
  induction y generalizing w with
  | nil => rfl
  | cons c y ih => simp [act,ih]

lemma Mo_append (c : Bool) (u w : List Bool) : Mo c (u++w) = Mo c u++Mo (c ^^ u.length.bodd) w := by
  induction u generalizing c with
  | nil => simp [Mo]
  | cons a u ih =>
    simp only [List.cons_append,Mo,ih,List.append_assoc,List.length_cons,Nat.bodd_succ]
    congr 3; cases c <;> cases u.length.bodd <;> rfl

lemma act_append (u w y : List Bool) : act (u++w) y = act w (act u y) := by
  induction y generalizing u w with
  | nil => rfl
  | cons c y ih =>
    simp only [act,Mo_append,ih,List.length_append,Nat.bodd_add]
    congr 1; cases c <;> cases u.length.bodd <;> cases w.length.bodd <;> rfl

/-- The rule does not look at the letters. -/
lemma Mo_congr (c : Bool) {u w : List Bool} (h : u.length = w.length) : Mo c u = Mo c w := by
  induction u generalizing c w with
  | nil => rw [List.length_eq_zero_iff.1 h.symm]
  | cons a u ih =>
    cases w with
    | nil => simp at h
    | cons b w => simp only [Mo]; rw [ih (!c) (by simpa using h)]

lemma act_congr {u w : List Bool} (h : u.length = w.length) (y : List Bool) : act u y = act w y := by
  cases y with
  | nil => rfl
  | cons c y => rw [act,act,h,Mo_congr c h]

/-- **All letters act by one and the same map** g, and crossing w acts by g^{|w|}. -/
theorem act_iterate (w y : List Bool) : act w y = (act [true])^[w.length] y := by
  induction w generalizing y with
  | nil =>
    change act [] y = y
    induction y with
    | nil => rfl
    | cons c y ih => simp [act,Mo,ih]
  | cons a w ih =>
    rw [show a::w = [a]++w from rfl,act_append,ih,act_congr (u := [a]) (w := [true]) rfl]
    rfl

lemma act_fix (w y : List Bool) : act w y = y ↔ 2^y.length ∣ w.length := by
  induction y generalizing w with
  | nil => simp [act]
  | cons c y ih =>
    simp only [act,List.cons.injEq,ih,List.length_cons]
    by_cases h : 2 ∣ w.length
    · have b : w.length.bodd = false := by have := Nat.mod_two_of_bodd w.length; cases q : w.length.bodd <;> simp_all; omega
      have k := Mo_even h c
      have cp : Nat.Coprime (2^(y.length+1)) 3 := Nat.Coprime.pow_left _ (by norm_num)
      rw [← cp.dvd_mul_left (m := 3),← k,pow_succ',Nat.mul_dvd_mul_iff_left two_pos,b]; simp
    · have b : w.length.bodd = true := by have := Nat.mod_two_of_bodd w.length; cases q : w.length.bodd <;> simp_all
      refine ⟨fun q => ?_,fun q => absurd ((dvd_pow_self 2 (Nat.succ_ne_zero _)).trans q) h⟩
      rw [b] at q; cases c <;> simp at q

/-- g^m fixes a column of height n only if 2ⁿ divides m. -/
theorem iterate_fix (m : ℕ) (y : List Bool) : (act [true])^[m] y = y ↔ 2^y.length ∣ m := by
  have := act_iterate (List.replicate m true) y
  rw [List.length_replicate] at this
  rw [← this,act_fix,List.length_replicate]

/-- **g is a single cycle of length 2ⁿ** on the columns of height n. -/
theorem one_cycle (n : ℕ) {y z : List Bool} (hy : y.length = n) (hz : z.length = n) :
    ∃! m, m < 2^n ∧ (act [true])^[m] y = z := by
  have len (m : ℕ) (y : List Bool) : ((act [true])^[m] y).length = y.length := by
    induction m generalizing y with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply,ih,act_length]
  have inj : ∀ a b, a ≤ b → b < 2^n → (act [true])^[a] y = (act [true])^[b] y → a = b := by
    intro a b h hb e
    obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [add_comm a c,Function.iterate_add_apply] at e
    have := (iterate_fix c _).1 e.symm
    rw [len,hy] at this
    have := Nat.eq_zero_of_dvd_of_lt this (by omega)
    omega
  have inj' : Set.InjOn (fun m => (act [true])^[m] y) (range (2^n) : Set ℕ) := by
    intro a ha b hb e
    have ha := mem_range.1 (mem_coe.1 ha)
    have hb := mem_range.1 (mem_coe.1 hb)
    rcases le_total a b with h | h
    · exact inj a b h hb e
    · exact (inj b a h ha e.symm).symm
  have sur := surjOn_of_injOn_of_card_le (s := range (2^n)) (t := LS n) (fun m => (act [true])^[m] y)
    (fun m _ => mem_LS.2 ((len m y).trans hy)) inj' (by rw [card_LS,card_range])
  obtain ⟨m,hm,e⟩ := sur (mem_coe.2 (mem_LS.2 hz))
  refine ⟨m,⟨mem_range.1 hm,e⟩,fun b hb => inj' (mem_coe.2 (mem_range.2 hb.1)) hm (hb.2.trans e.symm)⟩

end Kol.Es
#print axioms Kol.Es.three_ge
#print axioms Kol.Es.Mo_count
#print axioms Kol.Es.one_cycle
#print axioms Kol.Es.diag_Z
