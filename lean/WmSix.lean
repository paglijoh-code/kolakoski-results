import WmTile
import RmTile

/-!
# structure/self-reading-model, Section 6: if the errors save a power of N

`ConfIn v n`: the word v contains one word of n letters at two places of different parity.
`early`: under the hypothesis (open) that each smooth word with at least C·n^q letters contains such a word, an
infinite word without triples that has O(N^(1−δ)) bad cuts below N, for infinitely many N, has early conflicts.
-/

namespace Kol.Wm
open Finset Filter Topology

variable {V : ℕ → Bool}

/-- The word v contains a conflict of length n. -/
def ConfIn (v : List Bool) (n : ℕ) : Prop :=
  ∃ i j, i.bodd ≠ j.bodd ∧ i+n ≤ v.length ∧ j+n ≤ v.length ∧ (v.drop i).take n = (v.drop j).take n

lemma start3 : ∀ a b c : Bool, 3 ≤ (Wf [true] [a,b,c]).length := by decide

lemma tile_len (a b c : Bool) (ts : List Bool) : (2:ℝ)+(4/3)^ts.length ≤ (Wf [true] (a::b::c::ts)).length := by
  induction ts using List.reverseRecOn with
  | nil =>
    have : (3:ℝ) ≤ (Wf [true] [a,b,c]).length := by exact_mod_cast start3 a b c
    rw [List.length_nil,pow_zero]; linarith
  | append_singleton ts t ih =>
    have e : a::b::c::(ts++[t]) = (a::b::c::ts)++[t] := rfl
    rw [e,Wf_snoc]
    have g := Rm.grow (DZ.smooth_W true (a::b::c::ts)) t
    change _ ≤ ((E t (W true (a::b::c::ts))).length : ℝ)
    change _ ≤ ((W true (a::b::c::ts)).length : ℝ) at ih
    rw [List.length_append,List.length_singleton,pow_succ]
    linarith

/-- A word without triples has at least ⌊M/3⌋ letters 2 among the first M. -/
lemma twos_ge (hV : ∀ i, ¬ (V i = V (i+1) ∧ V (i+1) = V (i+2))) (M : ℕ) : M/3 ≤ #{p ∈ range M | V p = true} := by
  have g := grow3 (W := V) (X := M+2) (fun i _ => hV i) 0 M (by omega)
  have e : PW V M = M+#{p ∈ range M | V p = true} := by
    unfold PW
    rw [card_filter]
    have : ∀ i ∈ range M, val (V i) = 1+if V i = true then 1 else 0 := fun i _ => by cases V i <;> rfl
    rw [sum_congr rfl this,sum_add_distrib]; simp
  rw [zero_add,PW_zero] at g
  omega

/-- A 2 whose first h images are exact, once the bad cuts are fewer than the letters 2. -/
lemma good_two (hV : ∀ i, ¬ (V i = V (i+1) ∧ V (i+1) = V (i+2))) {h M N : ℕ} (hN : 2^h*M ≤ N)
    (hb : h*cBad V N < M/3) : ∃ p < M, V p = true ∧ GoodTo V h p := by
  classical
  by_contra! f
  have a : #{p ∈ range M | V p = true} ≤ cBadTo V h M := by
    unfold cBadTo
    refine card_le_card fun p hp => ?_
    obtain ⟨p1,p2⟩ := mem_filter.1 hp
    simp only [mem_filter]
    exact ⟨p1,f p (mem_range.1 p1) p2⟩
  have b : cBadTo V h M ≤ h*cBad V N := by
    refine (badTo_le V h M).trans ?_
    have : ∀ i ∈ range h, cBad V (2^i*M) ≤ cBad V N := fun i hi => by
      unfold cBad
      refine card_le_card (filter_subset_filter _ (range_mono ?_))
      exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (mem_range.1 hi).le)).trans hN
    refine (sum_le_sum this).trans ?_
    simp
  have := twos_ge hV M
  omega

/-- The first N letters contain a smooth word with at least 2+(4/3)^(h−3) letters. -/
lemma find_tile (hV : ∀ i, ¬ (V i = V (i+1) ∧ V (i+1) = V (i+2))) {h M N : ℕ} (hN : 2^(h+3)*M ≤ N)
    (hb : (h+3)*cBad V N < M/3) : ∃ x l, x+l ≤ N ∧ DB.Smooth (ws V x l) ∧ (2:ℝ)+(4/3)^h ≤ l := by
  obtain ⟨p,p1,p2,p3⟩ := good_two hV hN hb
  have t := good_tile p3
  have m := it_strict (W := V) (h+3) (show p < p+1 by omega)
  refine ⟨it V (h+3) p,it V (h+3) (p+1)-it V (h+3) p,?_,?_,?_⟩
  · have := (it_le (W := V) (h+3) (p+1)).trans ((Nat.mul_le_mul_left _ p1).trans hN)
    omega
  · rw [t]; exact DZ.smooth_W _ _
  · have l := congrArg List.length t
    rw [ws_length] at l
    rw [l,p2]
    obtain ⟨a,b,c,ts,e⟩ : ∃ a b c ts, digs V (h+3) p = a::b::c::ts := by
      match q : digs V (h+3) p with
      | a::b::c::ts => exact ⟨a,b,c,ts,rfl⟩
      | [] | [_] | [_,_] => have := congrArg List.length q; simp [digs] at this
    have lt : ts.length = h := by have := congrArg List.length e; simp [digs] at this; omega
    rw [e]
    have := tile_len a b c ts
    rwa [lt] at this

/-- The word V has early conflicts: L(n) ≤ n^B for infinitely many n. -/
def EarlyConf (V : ℕ → Bool) : Prop := ∃ B : ℕ, ∃ᶠ n : ℕ in atTop, Conf V n (n^B)

/-- The hypothesis of Section 6 (open): each smooth word of at least C·n^q letters contains a conflict of length n. -/
def SmoothConf (C q : ℝ) : Prop := ∀ v : List Bool, DB.Smooth v → ∀ n : ℕ, 1 ≤ n → C*(n:ℝ)^q ≤ v.length → ConfIn v n

lemma SmoothConf.nat {C q : ℝ} (hs : SmoothConf C q) : ∃ c r : ℕ, 1 ≤ c ∧ ∀ v : List Bool, DB.Smooth v → ∀ n : ℕ, 1 ≤ n →
    c*n^r ≤ v.length → ConfIn v n := by
  refine ⟨⌈C⌉₊+1,⌈q⌉₊,by omega,fun v hv n hn hl => hs v hv n hn ?_⟩
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have a : (n:ℝ)^q ≤ (n:ℝ)^⌈q⌉₊ := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le n1 (Nat.le_ceil _)
  have b : C ≤ ((⌈C⌉₊+1 : ℕ):ℝ) := by push_cast; linarith [Nat.le_ceil C]
  have c : (((⌈C⌉₊+1)*n^⌈q⌉₊ : ℕ):ℝ) ≤ v.length := by exact_mod_cast hl
  push_cast at c b
  calc C*(n:ℝ)^q ≤ (⌈C⌉₊+1)*(n:ℝ)^q := by gcongr
    _ ≤ (⌈C⌉₊+1)*(n:ℝ)^⌈q⌉₊ := by gcongr
    _ ≤ _ := c

/-- The sizes: for large N with at most C1·N^(1−δ) bad cuts there is a tile of at least N^(δ/5)/4 letters. -/
lemma big_tile (hV : ∀ i, ¬ (V i = V (i+1) ∧ V (i+1) = V (i+2))) {δ C1 : ℝ} (d0 : 0 < δ) (d1 : δ < 1) :
    ∃ N0 : ℕ, ∀ N ≥ N0, (cBad V N : ℝ) ≤ C1*(N:ℝ)^(1-δ) →
      ∃ x l, x+l ≤ N ∧ DB.Smooth (ws V x l) ∧ (N:ℝ)^δ ≤ 256*(l:ℝ)^5 := by
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  have T1 : Tendsto (fun N : ℕ => (N:ℝ)^(δ/2)) atTop atTop := (tendsto_rpow_atTop (by positivity)).comp cast
  have T2 := ((isLittleO_log_rpow_atTop (show 0 < δ/2 by positivity)).comp_tendsto cast).bound
    (show 0 < 1/(6*(|C1|+1)) by positivity)
  obtain ⟨N0,h0⟩ := eventually_atTop.1 ((T1.eventually_ge_atTop 13).and (T2.and (eventually_ge_atTop 1)))
  refine ⟨N0,fun N hN hb => ?_⟩
  obtain ⟨a,b,c⟩ := h0 N hN
  have N1 : (1:ℝ) ≤ N := by exact_mod_cast c
  have N0' : (0:ℝ) < N := by linarith
  have lg : 0 ≤ Real.log N := Real.log_nonneg N1
  set y := (N:ℝ)^(δ/2) with hy
  set x := (N:ℝ)^(1-δ) with hx
  have x1 : 1 ≤ x := Real.one_le_rpow N1 (by linarith)
  have b : Real.log N*(6*(|C1|+1)) ≤ y := by
    simp only [Function.comp,Real.norm_eq_abs] at b
    rw [abs_of_nonneg lg,abs_of_nonneg (show 0 ≤ (N:ℝ)^(δ/2) by positivity),one_div,inv_mul_eq_div,
      le_div_iff₀ (by positivity)] at b
    exact b
  have xy : x*y*y = N := by
    rw [hx,hy,mul_assoc,← Real.rpow_add N0',← Real.rpow_add N0']
    rw [show 1-δ+(δ/2+δ/2) = 1 by ring,Real.rpow_one]
  have yy : y*y = (N:ℝ)^δ := by rw [hy,← Real.rpow_add N0']; congr 1; ring
  -- the greatest h with 2^h ≤ y
  obtain ⟨h,h1,h2⟩ : ∃ h : ℕ, (2:ℝ)^h ≤ y ∧ y < 2^(h+1) := by
    classical
    have ex : ∃ n : ℕ, y < 2^n := pow_unbounded_of_one_lt y (by norm_num)
    have p : 0 < Nat.find ex := Nat.pos_of_ne_zero fun e => by
      have := Nat.find_spec ex; rw [e,pow_zero] at this; linarith
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le' p
    refine ⟨r,not_lt.1 (Nat.find_min ex (by omega)),?_⟩
    rw [← hr]; exact Nat.find_spec ex
  have h3 : 3 ≤ h := by
    by_contra f
    have : (2:ℝ)^(h+1) ≤ 2^3 := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  obtain ⟨g,rfl⟩ := Nat.exists_eq_add_of_le' h3
  have hl : ((g+3 : ℕ):ℝ) ≤ Real.log N := by
    have := Real.log_le_log (by positivity) h1
    rw [Real.log_pow,hy,Real.log_rpow N0'] at this
    have := Real.log_two_gt_d9
    nlinarith [Nat.cast_nonneg (α := ℝ) (g+3)]
  set M := N/2^(g+3) with hM
  have M1 : 2^(g+3)*M ≤ N := Nat.mul_div_le _ _
  have M2 : N < 2^(g+3)*(M+1) := by
    have := Nat.lt_mul_div_succ N (show 0 < 2^(g+3) by positivity); exact this
  have M3 : x*y < M+1 := by
    have m : (N:ℝ) < 2^(g+3)*(M+1) := by exact_mod_cast M2
    have : (2:ℝ)^(g+3)*(M+1) ≤ y*(M+1) := by gcongr
    have : x*y*y < (M+1)*y := by rw [xy]; linarith
    exact lt_of_mul_lt_mul_right this (by linarith)
  have small : (g+3)*cBad V N < M/3 := by
    have q0 : (0:ℝ) ≤ cBad V N := Nat.cast_nonneg _
    have q1 : (cBad V N:ℝ) ≤ (|C1|)*x := hb.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
    have q2 : ((g+3 : ℕ):ℝ)*cBad V N ≤ Real.log N*((|C1|)*x) := mul_le_mul hl q1 q0 lg
    have q3 := mul_le_mul_of_nonneg_right b (show 0 ≤ x by linarith)
    have q4 := mul_le_mul_of_nonneg_right a (show 0 ≤ x by linarith)
    have q5 : 0 ≤ Real.log N*x := mul_nonneg lg (by linarith)
    have : (((g+3)*cBad V N*3+3 : ℕ):ℝ) ≤ M := by
      push_cast at q2 ⊢
      nlinarith
    have : (g+3)*cBad V N*3+3 ≤ M := by exact_mod_cast this
    omega
  obtain ⟨u,l,l1,l2,l3⟩ := find_tile hV M1 small
  refine ⟨u,l,l1,l2,?_⟩
  have p : (4:ℝ)^g ≤ (l:ℝ)^5 := by
    calc (4:ℝ)^g ≤ ((4/3)^5)^g := by gcongr; norm_num
      _ = ((4/3)^g)^5 := by rw [← pow_mul,← pow_mul,mul_comm]
      _ ≤ _ := by gcongr; linarith
  have r : y*y ≤ 256*4^g := by
    calc y*y ≤ 2^(g+3+1)*2^(g+3+1) := by gcongr
      _ = 256*(2*2)^g := by rw [mul_pow]; ring
      _ = _ := by norm_num
  rw [← yy]; linarith

/-- Section 6: errors that save a power of N, with the hypothesis on smooth words, give early conflicts. -/
theorem early (hV : ∀ i, ¬ (V i = V (i+1) ∧ V (i+1) = V (i+2))) {δ C1 : ℝ} (d0 : 0 < δ) (d1 : δ < 1)
    (hb : ∃ᶠ N : ℕ in atTop, (cBad V N : ℝ) ≤ C1*(N:ℝ)^(1-δ)) {C q : ℝ} (hs : SmoothConf C q) : EarlyConf V := by
  obtain ⟨c,r,c1,hs⟩ := hs.nat
  obtain ⟨N0,h0⟩ := big_tile hV (C1 := C1) d0 d1
  obtain ⟨B,hB⟩ := exists_nat_ge (((5*r+1 : ℕ):ℝ)/δ)
  refine ⟨B,frequently_atTop.2 fun n0 => ?_⟩
  -- a size of n that beats the constants
  set K := 256*c^5*2^(5*r) with hK
  set n1 := n0+K+1 with hn1
  have T : Tendsto (fun N : ℕ => (N:ℝ)^δ) atTop atTop := (tendsto_rpow_atTop d0).comp tendsto_natCast_atTop_atTop
  obtain ⟨N1,h1⟩ := eventually_atTop.1 (T.eventually_gt_atTop ((256*(c*n1^r)^5 : ℕ):ℝ))
  obtain ⟨N,hN,hb⟩ := frequently_atTop.1 hb (N0+N1+1)
  obtain ⟨x,l,l1,l2,l3⟩ := h0 N (by omega) hb
  have big := h1 N (by omega)
  have l4 : c*n1^r < l := by
    have : 256*(c*n1^r)^5 < 256*l^5 := by exact_mod_cast big.trans_le l3
    exact lt_of_pow_lt_pow_left₀ 5 (by omega) (by omega)
  -- the greatest n with c n^r ≤ l
  have up : ∃ n ≥ n1, c*n^r ≤ l ∧ (N:ℝ) ≤ (n:ℝ)^B := by
    by_cases r0 : r = 0
    · -- every length works
      subst r0
      refine ⟨N+n1,by omega,by simpa using l4.le,?_⟩
      have B1 : 1 ≤ B := by
        by_contra f
        obtain rfl : B = 0 := by omega
        have : 0 < ((5*0+1 : ℕ):ℝ)/δ := by positivity
        rw [Nat.cast_zero] at hB; linarith
      have : N ≤ (N+n1)^B := le_trans (by omega) (Nat.le_self_pow (by omega) (N+n1))
      exact_mod_cast this
    · have g0 : ∀ n, c*n^r ≤ l → n ≤ l := fun n hn => by
        have := Nat.le_self_pow r0 n
        have := Nat.le_mul_of_pos_left (n^r) (show 0 < c by omega)
        omega
      set n := Nat.findGreatest (fun n => c*n^r ≤ l) l with hn
      have a := Nat.findGreatest_spec (P := fun n => c*n^r ≤ l) (g0 _ l4.le) l4.le
      have b := Nat.le_findGreatest (P := fun n => c*n^r ≤ l) (g0 _ l4.le) l4.le
      rw [← hn] at a b
      have u : l < c*(n+1)^r := by
        by_contra f
        have := Nat.le_findGreatest (P := fun n => c*n^r ≤ l) (g0 _ (not_lt.1 f)) (not_lt.1 f)
        omega
      refine ⟨n,b,a,?_⟩
      have s : 256*l^5 ≤ n^(5*r+1) := by
        calc 256*l^5 ≤ 256*(c*(n+1)^r)^5 := by gcongr
          _ ≤ 256*(c*(2*n)^r)^5 := by gcongr; omega
          _ = K*n^(5*r) := by rw [hK]; ring
          _ ≤ n*n^(5*r) := Nat.mul_le_mul_right _ (by omega)
          _ = _ := by ring
      have s' : (N:ℝ)^δ ≤ (n:ℝ)^(5*r+1) := l3.trans (by exact_mod_cast s)
      have n1' : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      calc (N:ℝ) = ((N:ℝ)^δ)^(1/δ) := by
            rw [← Real.rpow_mul (Nat.cast_nonneg _),mul_one_div_cancel d0.ne',Real.rpow_one]
        _ ≤ ((n:ℝ)^(5*r+1))^(1/δ) := Real.rpow_le_rpow (by positivity) s' (by positivity)
        _ = (n:ℝ)^(((5*r+1 : ℕ):ℝ)/δ) := by
            rw [← Real.rpow_natCast,← Real.rpow_mul (by linarith),mul_one_div]
        _ ≤ (n:ℝ)^(B:ℝ) := Real.rpow_le_rpow_of_exponent_le n1' hB
        _ = _ := Real.rpow_natCast _ _
  obtain ⟨n,n2,n3,n4⟩ := up
  refine ⟨n,by omega,?_⟩
  obtain ⟨i,j,p,hi,hj,e⟩ := hs _ l2 n (by omega) (by rw [ws_length]; exact n3)
  rw [ws_length] at hi hj
  rw [ws_take_drop hi,ws_take_drop hj] at e
  have n4 : N ≤ n^B := by exact_mod_cast n4
  refine ⟨x+i,x+j,?_,by omega,by omega,e⟩
  rw [Nat.bodd_add,Nat.bodd_add]
  intro f; exact p (Bool.xor_right_inj.1 f)

lemma k_noTr (i : ℕ) : ¬ (k i = k (i+1) ∧ k (i+1) = k (i+2)) := by
  rintro ⟨a,b⟩
  have h1 := no_111 i
  have h2 := FC.no_222 i
  rw [a,b] at h1 h2
  revert h1 h2
  cases k (i+2) <;> simp

lemma PW_k (p : ℕ) : PW k p = P p := by
  induction p with
  | zero => rw [PW_zero,P_zero]
  | succ p ih => rw [PW_succ,P_succ,ih]

/-- K has no bad cuts. -/
lemma good_k (p : ℕ) : Good k p := by
  intro s hs
  rw [PW_k]
  rcases Nat.eq_zero_or_pos s with rfl | h
  · exact k_P p
  · cases e : k p
    · rw [e] at hs; change s < 1 at hs; omega
    · rw [e] at hs; change s < 2 at hs
      obtain rfl : s = 1 := by omega
      exact k_P_succ e

/-- Section 6, last sentence: the same hypothesis gives early conflicts in K. -/
theorem early_k {C q : ℝ} (hs : SmoothConf C q) : EarlyConf k := by
  refine early (δ := 1/2) (C1 := 0) k_noTr (by norm_num) (by norm_num) (Eventually.of_forall fun N => ?_).frequently hs
  classical
  have : cBad k N = 0 := by unfold cBad; rw [card_eq_zero,filter_eq_empty_iff]; exact fun p _ f => f (good_k p)
  rw [this]; simp

end Kol.Wm
