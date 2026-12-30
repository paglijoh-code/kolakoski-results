import WeCode
import CcCube
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! entropy/window-entropy, Theorem 1 and section 1.4: the lower bound for the entropy of a window, and what
would be enough for more. -/
namespace Kol.We
open Finset
variable {β : Type*} {n N p s x y a : ℕ}

/-- If equal values of f have distance at least s, a value is taken at most (N−1)/s + 1 times. -/
lemma few [DecidableEq β] (f : ℕ → β) (hN : 0 < N) (s0 : 0 < s)
    (h : ∀ x y, x < y → f x = f y → s ≤ y-x) (w : β) :
    ((range N).filter fun x => f x = w).card ≤ (N-1)/s+1 := by
  rw [← card_range ((N-1)/s+1)]
  refine card_le_card_of_injOn (fun x => x/s) (fun x hx => ?_) fun x hx y hy e => ?_
  · have := mem_range.1 (mem_filter.1 hx).1
    have := Nat.div_le_div_right (c := s) (show x ≤ N-1 by omega)
    exact mem_coe.2 (mem_range.2 (by dsimp only; omega))
  · have ex := (mem_filter.1 hx).2
    have ey := (mem_filter.1 hy).2
    dsimp only at e
    have a1 := Nat.div_add_mod x s
    have a2 := Nat.div_add_mod y s
    have b1 := Nat.mod_lt x s0
    have b2 := Nat.mod_lt y s0
    rw [e] at a1
    by_contra ne
    rcases lt_or_gt_of_ne ne with l | l
    · have := h x y l (ex.trans ey.symm); omega
    · have := h y x l (ey.trans ex.symm); omega

/-- The entropy, when equal values have distance at least n/r. -/
lemma low (f : ℕ → β) {r : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) (hN : n ≤ N)
    (h : ∀ x y, x < y → f x = f y → n ≤ r*(y-x)) :
    ∀ x < N, pr N f (f x) ≤ (r+1)/n := by
  classical
  intro x _
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have N0 : (0:ℝ) < N := by exact_mod_cast hn.trans hN
  have r0 : (0:ℝ) < r := by exact_mod_cast hr
  let s := (n+r-1)/r
  have s1 : n ≤ r*s := by
    have := Nat.div_add_mod (n+r-1) r
    have := Nat.mod_lt (n+r-1) hr
    change n ≤ r*((n+r-1)/r); omega
  have s0 : 0 < s := Nat.pos_of_ne_zero fun e => by rw [e] at s1; omega
  have c := few (s := s) f (hn.trans hN) s0 (fun x y l e => by
    have := h x y l e
    refine Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hr).2 ?_)
    rw [Nat.succ_mul,Nat.mul_comm]; omega) (f x)
  have d : (((N-1)/s:ℕ):ℝ) ≤ r*N/n := by
    refine Nat.cast_div_le.trans ?_
    rw [div_le_div_iff₀ (by exact_mod_cast s0) n0]
    have a1 : ((N-1:ℕ):ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
    have a2 : (n:ℝ) ≤ r*s := by exact_mod_cast s1
    calc ((N-1:ℕ):ℝ)*n ≤ N*(r*s) := mul_le_mul a1 a2 n0.le N0.le
      _ = _ := by ring
  have c' : (((range N).filter fun y => f y = f x).card:ℝ) ≤ r*N/n+1 := by
    have : (((range N).filter fun y => f y = f x).card:ℝ) ≤ ((N-1)/s:ℕ)+1 := by exact_mod_cast c
    linarith
  have e : pr N f (f x) = (((range N).filter fun y => f y = f x).card:ℝ)/N := by
    unfold pr; congr!
  rw [e,div_le_iff₀ N0]
  refine c'.trans ?_
  have : (1:ℝ) ≤ N/n := by rw [one_le_div n0]; exact_mod_cast hN
  calc (r:ℝ)*N/n+1 ≤ r*N/n+N/n := by linarith
    _ = _ := by ring

/-- A window that occurs twice, at distance p. -/
lemma rep_of (e : wn k x n = wn k y n) (l : x < y) : SQ.Rep (y-x) x (y+n) := by
  intro z h1 h2
  have := congrArg (fun w => w[z-x]?) e
  simp only [wn,List.getElem?_map,List.getElem?_range (show z-x < n by omega),Option.map_some,
    Option.some_inj] at this
  rwa [show x+(z-x) = z by omega,show y+(z-x) = z+(y-x) by omega] at this

/-- Two occurrences of a word of n letters in K have distance more than n/2. -/
theorem half (e : wn k x n = wn k y n) (l : x < y) : n < 2*(y-x) := by
  by_contra! g
  exact Cc.no_rep (p := y-x) (a := x) (by omega) fun z h1 h2 => rep_of e l z h1 (by omega)

/-- **No long repeat.** Two occurrences in K of a word of n ≥ 29 letters have distance at least n. -/
theorem apart (hn : 29 ≤ n) (e : wn k x n = wn k y n) (l : x < y) : n ≤ y-x := by
  by_contra! g
  have R := rep_of e l
  have H := half e l
  obtain ⟨p,rfl⟩ : ∃ p, y = x+p := ⟨y-x,by omega⟩
  rw [Nat.add_sub_cancel_left] at R H g
  have sq {q b : ℕ} (hq : 0 < q) (hR : SQ.Rep q b (b+2*q)) : q ∈ [1,2,3,9,27] := by
    refine SQ.square_length (a := b) hq ?_
    rw [SQ.seg_eq_map,SQ.seg_eq_map]
    refine List.map_congr_left fun t ht => ?_
    have := List.mem_range.1 ht
    rw [hR (b+t) (by omega) (by omega)]
    congr 1; omega
  have m := sq (by omega) fun z h1 h2 => R z h1 (by omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  obtain rfl : p = 27 := by omega
  obtain ⟨r,a',b',h1,h2,h3,h4,h5,h6,h7,h8⟩ := SQ.down (b := x+56) (fun z h1 h2 => R z h1 (by omega))
    (by omega) (by omega)
  have e1 := h6 a' le_rfl h4
  have big : a'+2*r ≤ b' := by
    by_contra! g
    have e2 := h6 (b'-r) (by omega) (by omega)
    have := RO.P_strictMono (show b'-r < a'+r by omega)
    rw [show b'-r+r = b' by omega] at e2
    omega
  have m := sq h2 fun z h1 h2 => h5 z h1 (by omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  obtain rfl : r = 2 := by omega
  have := P_sub_le (show a' ≤ a'+2 by omega)
  omega

/-- For n ≥ 29 no word of n letters has probability more than 2/n. -/
theorem pr_le (hn : 29 ≤ n) (hN : n ≤ N) : ∀ x < N, pr N (fun x => wn k x n) (wn k x n) ≤ 2/n := by
  have := low (fun x => wn k x n) (r := 1) le_rfl (by omega) hN fun x y l e => by
    have := apart hn e l; omega
  norm_num at this ⊢
  exact this

/-- **window-entropy, Theorem 1.** For N ≥ n ≥ 29 the entropy of the window is at least log n − log 2. -/
theorem theorem_one (hn : 29 ≤ n) (hN : n ≤ N) : Real.log n-Real.log 2 ≤ Hw k n N := by
  have := ent_ge _ (by omega) (pr_le hn hN)
  rw [Real.log_div (by norm_num) (by positivity)] at this
  unfold Hw
  linarith

/-- **The remark after Theorem 1**, with the better constant 3 in place of 41: no computer is used. -/
theorem by_hand (hn : 1 ≤ n) (hN : n ≤ N) : Real.log n-Real.log 3 ≤ Hw k n N := by
  have := ent_ge _ (by omega) (low (fun x => wn k x n) (r := 2) (by omega) hn hN fun x y l e => (half e l).le)
  norm_num at this
  rw [Real.log_div (by norm_num) (by positivity)] at this
  unfold Hw
  linarith

theorem by_hand_41 (hn : 1 ≤ n) (hN : n ≤ N) : Real.log n-Real.log 41 ≤ Hw k n N := by
  have := Real.log_le_log (show (0:ℝ) < 3 by norm_num) (show (3:ℝ) ≤ 41 by norm_num)
  linarith [by_hand hn hN]

/-! ### Section 1.4 -/

/-- The entropy as a sum over the values. -/
lemma ent_sum [DecidableEq β] (f : ℕ → β) :
    ent N f = ∑ w ∈ (range N).image f, pr N f w*(-Real.log (pr N f w)) := by
  unfold ent
  rw [← sum_neg_distrib]
  exact sum_congr (by congr!) fun w _ => by ring

lemma pr_sum [DecidableEq β] (f : ℕ → β) (hN : 0 < N) : ∑ w ∈ (range N).image f, pr N f w = 1 := by
  have := group f (fun _ => 1) hN
  have p : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one] at this
  exact mul_left_cancel₀ p (by rw [mul_one]; exact this.symm)

lemma ofFn_wn (z : ℕ → β) (x n : ℕ) : List.ofFn (fun i : Fin n => z (x+i)) = wn z x n :=
  List.ext_getElem (by simp [wn]) fun i _ _ => by simp [wn]

/-- **Section 1.4, what would be enough.** Suppose that for some ε > 0 and every C there are n ≤ N for which
no Cn words together have mass ≥ 1 − ε. Then H(n, N) − log n is unbounded. -/
theorem enough {ε : ℝ} (e0 : 0 < ε) (h : ∀ C : ℕ, ∃ n N : ℕ, 1 ≤ n ∧ n ≤ N ∧
    ∀ A : Finset (List Bool), A.card ≤ C*n → ∑ w ∈ A, pr N (fun x => wn k x n) w < 1-ε) (B : ℝ) :
    ∃ n N : ℕ, 1 ≤ n ∧ n ≤ N ∧ B < Hw k n N-Real.log n := by
  obtain ⟨C,hC⟩ := exists_nat_gt (Real.exp ((|B|+Real.log 2)/ε)+2^29)
  obtain ⟨n,N,hn,hN,hA⟩ := h C
  have big : (2:ℝ)^29 < C := by have := Real.exp_pos ((|B|+Real.log 2)/ε); linarith
  have big' : 2^29 < C := by exact_mod_cast big
  have C0 : (0:ℝ) < C := by linarith [show (0:ℝ) < 2^29 by positivity]
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have hN0 : 0 < N := by omega
  let f := fun x => wn k x n
  let I := (range N).image f
  have tot : ∑ w ∈ I, pr N f w = 1 := pr_sum f hN0
  have nn (w : List Bool) : 0 ≤ pr N f w := by unfold pr; positivity
  have n29 : 29 ≤ n := by
    by_contra! l
    have c : I.card ≤ C*n := by
      have a : I.card ≤ 2^n := by
        have : I ⊆ (univ : Finset (Fin n → Bool)).image List.ofFn := fun w hw => by
          obtain ⟨x,_,rfl⟩ := mem_image.1 hw
          exact mem_image.2 ⟨fun i => k (x+i),mem_univ _,ofFn_wn k x n⟩
        refine (card_le_card this).trans (card_image_le.trans ?_)
        rw [card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
      have b : 2^n ≤ 2^29 := Nat.pow_le_pow_right (by omega) l.le
      have := Nat.le_mul_of_pos_right C hn
      omega
    have := hA I c
    change ∑ w ∈ I, pr N f w < _ at this
    linarith
  have two : ∀ w ∈ I, pr N f w ≤ 2/n ∧ 0 < pr N f w := fun w hw => by
    obtain ⟨x,hx,rfl⟩ := mem_image.1 hw
    exact ⟨pr_le n29 hN x (mem_range.1 hx),pr_pos f (mem_range.1 hx)⟩
  let A := I.filter fun w => 1/(C*n:ℝ) < pr N f w
  have cA : A.card ≤ C*n := by
    have a : ∑ w ∈ A, 1/(C*n:ℝ) ≤ ∑ w ∈ A, pr N f w := sum_le_sum fun w hw => (mem_filter.1 hw).2.le
    have b : ∑ w ∈ A, pr N f w ≤ 1 := tot ▸ sum_le_sum_of_subset_of_nonneg (filter_subset ..)
      fun w _ _ => nn w
    rw [sum_const,nsmul_eq_mul,mul_one_div] at a
    have := (div_le_one (by positivity)).1 (a.trans b)
    exact_mod_cast this
  have mA := hA A cA
  change ∑ w ∈ A, pr N f w < _ at mA
  have split := sum_filter_add_sum_filter_not I (fun w => 1/(C*n:ℝ) < pr N f w) (pr N f)
  rw [tot] at split
  let g : List Bool → ℝ := fun w => if 1/(C*n:ℝ) < pr N f w then 0 else Real.log (2*C)
  have l2C : 0 < Real.log (2*C) := Real.log_pos (by linarith [show (1:ℝ) < 2^29 by norm_num])
  have term : ∀ w ∈ I, pr N f w*((Real.log n-Real.log 2)+g w) ≤ pr N f w*(-Real.log (pr N f w)) := by
    intro w hw
    obtain ⟨a,b⟩ := two w hw
    refine mul_le_mul_of_nonneg_left ?_ b.le
    simp only [g]
    split_ifs with c
    · have := Real.log_le_log b a
      rw [Real.log_div (by norm_num) n0.ne'] at this
      linarith
    · have := Real.log_le_log b (not_lt.1 c)
      rw [one_div,Real.log_inv,Real.log_mul C0.ne' n0.ne'] at this
      rw [Real.log_mul (by norm_num) C0.ne']
      linarith
  have s := sum_le_sum term
  rw [← ent_sum f] at s
  have e : ∑ w ∈ I, pr N f w*((Real.log n-Real.log 2)+g w) = (Real.log n-Real.log 2)+
      (∑ w ∈ I with ¬ 1/(C*n:ℝ) < pr N f w, pr N f w)*Real.log (2*C) := by
    simp only [mul_add,sum_add_distrib]
    rw [← sum_mul,tot,one_mul,sum_mul,sum_filter]
    congr 1
    refine sum_congr rfl fun w _ => ?_
    simp only [g]
    split_ifs <;> simp_all
  rw [e] at s
  have m : ε ≤ ∑ w ∈ I with ¬ 1/(C*n:ℝ) < pr N f w, pr N f w := by
    change ∑ w ∈ A, pr N f w+_ = 1 at split
    linarith
  have m' := mul_le_mul_of_nonneg_right m l2C.le
  have lC : (|B|+Real.log 2)/ε < Real.log (2*C) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    linarith [show (0:ℝ) < 2^29 by positivity]
  rw [div_lt_iff₀ e0] at lC
  refine ⟨n,N,hn,hN,?_⟩
  have := le_abs_self B
  change B < ent N f-Real.log n
  linarith

/-- **Section 1.4, many words are not enough.** Let R be a set of at most p values, and s its probability.
Then the entropy is at most log 2 + s log p + (1−s)·H', where H' is the entropy of the value under the
condition that it is not in R. -/
theorem split_bound [DecidableEq β] (f : ℕ → β) (hN : 0 < N) (R : Finset β) {p : ℕ} (hp : R.card ≤ p)
    (p1 : 1 ≤ p) {s : ℝ} (hs : s = ∑ w ∈ (range N).image f with w ∈ R, pr N f w) :
    ent N f ≤ Real.log 2+s*Real.log p+(1-s)*
      ∑ w ∈ (range N).image f with w ∉ R, pr N f w/(1-s)*(-Real.log (pr N f w/(1-s))) := by
  let I := (range N).image f
  have tot : ∑ w ∈ I, pr N f w = 1 := pr_sum f hN
  have pos : ∀ w ∈ I, 0 < pr N f w := fun w hw => by
    obtain ⟨x,hx,rfl⟩ := mem_image.1 hw
    exact pr_pos f (mem_range.1 hx)
  have sp := sum_filter_add_sum_filter_not I (fun w => w ∈ R) (pr N f)
  rw [tot,← hs] at sp
  have s0 : 0 ≤ s := hs ▸ sum_nonneg fun w hw => (pos w (mem_filter.1 hw).1).le
  have s1 : 0 ≤ 1-s := by
    have : 0 ≤ ∑ w ∈ I with ¬ w ∈ R, pr N f w := sum_nonneg fun w hw => (pos w (mem_filter.1 hw).1).le
    linarith
  have p0 : (0:ℝ) < p := by exact_mod_cast p1
  rw [ent_sum f,← sum_filter_add_sum_filter_not I (fun w => w ∈ R)]
  have one : ∑ w ∈ I with w ∈ R, pr N f w*(-Real.log (pr N f w)) ≤ s*Real.log p-s*Real.log s := by
    rcases s0.eq_or_lt with z | z
    · rw [← z,zero_mul,zero_mul,sub_zero]
      refine (sum_eq_zero fun w hw => ?_).le
      have := (sum_eq_zero_iff_of_nonneg fun w hw => (pos w (mem_filter.1 hw).1).le).1
        (hs.symm.trans z.symm) w hw
      rw [this,zero_mul]
    · have t : ∀ w ∈ I.filter (fun w => w ∈ R), pr N f w*(-Real.log (pr N f w)) ≤
          pr N f w*(Real.log p-Real.log s-1)+s/p := fun w hw => by
        have q := pos w (mem_filter.1 hw).1
        have := Real.log_le_sub_one_of_pos (show 0 < s/p/pr N f w by positivity)
        rw [Real.log_div (by positivity) q.ne',Real.log_div z.ne' p0.ne'] at this
        have := mul_le_mul_of_nonneg_left this q.le
        have e : pr N f w*(s/p/pr N f w-1) = s/p-pr N f w := by field_simp
        rw [e] at this
        linarith
      refine (sum_le_sum t).trans ?_
      rw [sum_add_distrib,← sum_mul,← hs,sum_const,nsmul_eq_mul]
      have c : ((I.filter fun w => w ∈ R).card:ℝ) ≤ p := by
        exact_mod_cast (card_le_card fun w hw => (mem_filter.1 hw).2).trans hp
      have : ((I.filter fun w => w ∈ R).card:ℝ)*(s/p) ≤ s := by
        calc _ ≤ p*(s/p) := mul_le_mul_of_nonneg_right c (by positivity)
          _ = s := by field_simp
      linarith
  have two : ∑ w ∈ I with ¬ w ∈ R, pr N f w*(-Real.log (pr N f w)) = (1-s)*
      (∑ w ∈ I with w ∉ R, pr N f w/(1-s)*(-Real.log (pr N f w/(1-s))))-(1-s)*Real.log (1-s) := by
    rcases s1.eq_or_lt with z | z
    · rw [← z,zero_mul,zero_mul,sub_zero]
      refine sum_eq_zero fun w hw => ?_
      have := (sum_eq_zero_iff_of_nonneg fun w hw => (pos w (mem_filter.1 hw).1).le).1
        (show ∑ w ∈ I with ¬ w ∈ R, pr N f w = 0 by linarith) w hw
      rw [this,zero_mul]
    · have e : (1-s)*Real.log (1-s) = ∑ w ∈ I with ¬ w ∈ R, pr N f w*Real.log (1-s) := by
        rw [← sum_mul]; congr 1; linarith
      rw [e,mul_sum,← sum_sub_distrib]
      refine sum_congr rfl fun w hw => ?_
      rw [Real.log_div (pos w (mem_filter.1 hw).1).ne' z.ne']
      field_simp; ring
  have h2 : -(s*Real.log s)-(1-s)*Real.log (1-s) ≤ Real.log 2 := by
    have := Real.binEntropy_le_log_two (p := s)
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub] at this
    simp only [Real.negMulLog] at this
    linarith
  linarith

end Kol.We
