import EsControl

/-! equal-types-phases, Proposition 6: over the letters 1 and 3 the share does not tend to 0. The
mean over the law ν′ is written as a finite sum over the tiles, their n-cells and the sites of these
cells; under ν′ all 2·4^(n+d) pairs (tile of height n+d, site of it) have the same probability. The
letter 3 is `true`, the letter 1 is `false`. -/
namespace Kol.Eb
open Kol.Sr Kol.Es Finset Kol.FG
open Kol.Od (X)

/-- The number of runs of the tile before its l-th n-cell. W is the word n rows above the tile, s the
string of the first letters of the n rows under W. -/
def pl (W s : List Bool) (l : ℕ) : ℕ := (DB.rl (run (X v3) (W.take l) s)).length

/-- The places of the n-cells with the same type as the l-th one: the same letter above and the same
first letters. -/
def Sm (W s : List Bool) (l : ℕ) : Finset ℕ := (range W.length).filter fun j =>
  W.getD j false = W.getD l false ∧ Od.g v3 (W.take j) s = Od.g v3 (W.take l) s

/-- The length of the l-th n-cell. -/
def le3 (W s : List Bool) (l : ℕ) : ℕ := (run (X v3) [W.getD l false] (Od.g v3 (W.take l) s)).length

/-- A copy of the l-th n-cell is chosen uniformly: the probability that the number of runs between the
starts is not divisible by 4. -/
noncomputable def sh3 (W s : List Bool) (l : ℕ) : ℝ :=
  (((Sm W s l).filter fun j => ¬ (4:ℤ) ∣ (pl W s j:ℤ)-pl W s l).card:ℝ)/(Sm W s l).card

/-- **φ_{n,n+d}(ν′)** for the modulus 4 over the letters 1 and 3. -/
noncomputable def ph3 (n d : ℕ) : ℝ := ∑ t ∈ KS d, ∑ s ∈ LS n, ∑ l ∈ range (tile (X v3) t).length,
  (le3 (tile (X v3) t) s l:ℝ)/(2*4^(n+d))*sh3 (tile (X v3) t) s l

/-- The strings with all letters exchanged. -/
def ba (s : List Bool) : List Bool := s.map (!·)

lemma ba_ba (s : List Bool) : ba (ba s) = s := by
  unfold ba; rw [List.map_map]; exact (List.map_congr_left fun a _ => Bool.not_not a).trans (List.map_id s)
lemma ba_len (s : List Bool) : (ba s).length = s.length := by simp [ba]

/-- ℓ_m(c;t). -/
def el3 (c : Bool) (t : List Bool) : ℕ := (run (X v3) [c] t).length

lemma run_snoc (u s : List Bool) (c : Bool) : run (X v3) u (s++[c]) = X v3 c (run (X v3) u s) := by
  rw [run_append]; rfl

lemma par3 (w : List Bool) : (Od.S v3 w).bodd = w.length.bodd := by
  rw [S_three,Nat.bodd_add,Nat.bodd_mul]; simp

lemma bodd_run (w s : List Bool) : (run (X v3) w s).length.bodd = w.length.bodd := by
  induction s generalizing w with
  | nil => rfl
  | cons c s ih => rw [run_cons,ih,Od.length_X,par3]

lemma g_flip (w s : List Bool) : Od.g v3 w s = if w.length.bodd then ba s else s := by
  induction s generalizing w with
  | nil => simp [Od.g,ba]
  | cons c s ih =>
    rw [Od.g,ih,Od.length_X,par3]
    cases w.length.bodd <;> simp [ba]

/-- (5.1). -/
lemma five3 (b : Bool) (t : List Bool) : el3 false (b::t) = el3 b t ∧ el3 true (b::t) = 2*el3 b t+el3 b (ba t) := by
  constructor
  · rfl
  · have : run (X v3) [true] (b::t) = run (X v3) ([b]++([b]++[b])) t := rfl
    rw [el3,this,run_two,run_two,g_flip,g_flip,List.length_append,List.length_append]
    simp only [List.length_singleton,Nat.bodd_one,ite_true,ba_ba]
    unfold el3; ring

/-- The claim: not all four numbers are divisible by 4. -/
lemma not_all (t : List Bool) : ¬ (4 ∣ el3 false t+el3 false (ba t) ∧ 4 ∣ el3 true t+el3 true (ba t) ∧
    4 ∣ el3 true t+el3 false (ba t) ∧ 4 ∣ el3 false t+el3 true (ba t)) := by
  induction t with
  | nil => decide
  | cons b t ih =>
    have a := five3 b t
    have c := five3 (!b) (ba t)
    rw [ba_ba] at c
    change ¬ (4 ∣ el3 false (b::t)+el3 false ((!b)::ba t) ∧ 4 ∣ el3 true (b::t)+el3 true ((!b)::ba t) ∧
      4 ∣ el3 true (b::t)+el3 false ((!b)::ba t) ∧ 4 ∣ el3 false (b::t)+el3 true ((!b)::ba t))
    rw [a.1,a.2,c.1,c.2]
    cases b <;> simp only [Bool.not_false,Bool.not_true] <;> omega

lemma el3_odd (c : Bool) (t : List Bool) : el3 c t%2 = 1 := by
  have := bodd_run [c] t
  rw [Nat.mod_two_of_bodd]; unfold el3; rw [this,List.length_singleton]; rfl

/-- 1 1 1, or 3 3 3, or both kinds of 3 1 3. -/
lemma cases3 (t : List Bool) : ¬ 4 ∣ el3 false t+el3 false (ba t) ∨ ¬ 4 ∣ el3 true t+el3 true (ba t) ∨
    (¬ 4 ∣ el3 true t+el3 false (ba t) ∧ ¬ 4 ∣ el3 false t+el3 true (ba t)) := by
  have := not_all t
  have a := el3_odd false t
  have b := el3_odd true t
  have c := el3_odd false (ba t)
  have d := el3_odd true (ba t)
  omega

lemma rl_X (c : Bool) (w : List Bool) : (DB.rl (X v3 c w)).length = w.length := by
  have : DB.rl (X v3 c w) = w.map v3 := by
    induction w generalizing c with
    | nil => rfl
    | cons x w ih =>
      have h : (X v3 (!c) w).head? ≠ some c := by
        cases w with
        | nil => simp [X]
        | cons y w => cases y <;> cases c <;> simp [X,v3,List.replicate]
      rw [X,DB.rl_rep_append c _ h _ (by cases x <;> simp [v3]),ih]; rfl
  rw [this,List.length_map]

lemma pl_snoc (W p : List Bool) (c : Bool) (l : ℕ) :
    pl W (p++[c]) l = (run (X v3) (W.take l) p).length := by
  rw [pl,run_snoc,rl_X]

/-- Two copies at different phases: all copies of the type count with at least one other. -/
lemma two_phases (W s : List Bool) {i j : ℕ} (hi : i < W.length) (hj : j ∈ Sm W s i)
    (h : ¬ (4:ℤ) ∣ (pl W s j:ℤ)-pl W s i) :
    (le3 W s i:ℝ) ≤ ∑ l ∈ range W.length, (le3 W s l:ℝ)*sh3 W s l := by
  have hi' : i ∈ Sm W s i := mem_filter.2 ⟨mem_range.2 hi,rfl,rfl⟩
  have K : (0:ℝ) < (Sm W s i).card := by exact_mod_cast card_pos.2 ⟨i,hi'⟩
  have nn (l : ℕ) : 0 ≤ (le3 W s l:ℝ)*sh3 W s l := by unfold sh3; positivity
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset _ _ : Sm W s i ⊆ _) fun l _ _ => nn l)
  have b : ∀ l ∈ Sm W s i, (le3 W s i:ℝ)/(Sm W s i).card ≤ (le3 W s l:ℝ)*sh3 W s l := by
    intro l hl
    obtain ⟨-,a,b⟩ := mem_filter.1 hl
    have e : Sm W s l = Sm W s i := by unfold Sm; rw [a,b]
    have f : le3 W s l = le3 W s i := by unfold le3; rw [a,b]
    have c : 1 ≤ ((Sm W s i).filter fun j => ¬ (4:ℤ) ∣ (pl W s j:ℤ)-pl W s l).card := by
      refine card_pos.2 ?_
      by_cases k : (4:ℤ) ∣ (pl W s i:ℤ)-pl W s l
      · exact ⟨j,mem_filter.2 ⟨hj,by omega⟩⟩
      · exact ⟨i,mem_filter.2 ⟨hi',k⟩⟩
    have c : (1:ℝ) ≤ ((Sm W s i).filter fun j => ¬ (4:ℤ) ∣ (pl W s j:ℤ)-pl W s l).card := by exact_mod_cast c
    unfold sh3
    rw [e,f,div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right c K.le) (Nat.cast_nonneg _)
  have := card_nsmul_le_sum _ _ _ b
  rwa [nsmul_eq_mul,mul_div_cancel₀ _ K.ne'] at this

/-- The word three rows below 3 with the first letters 3, 3, 1. -/
def W3 : List Bool := tile (X v3) [true,true,true,false]

/-- W = 111333111313111333111. -/
lemma W3_eq : W3 = [false,false,false,true,true,true,false,false,false,true,false,true,false,false,false,
    true,true,true,false,false,false] := by decide

/-- The contribution of the tile t_s. -/
noncomputable def co (s : List Bool) : ℝ := ∑ l ∈ range W3.length, (le3 W3 s l:ℝ)*sh3 W3 s l

/-- The runs between a cell and the next but one. -/
lemma pl_diff (W p : List Bool) (c a b : Bool) (i : ℕ) (h : W.take (i+2) = W.take i++([a]++[b])) :
    (pl W (p++[c]) (i+2):ℤ)-pl W (p++[c]) i =
      el3 a (Od.g v3 (W.take i) p)+el3 b (ba (Od.g v3 (W.take i) p)) := by
  rw [pl_snoc,pl_snoc,h,run_two,run_two,g_flip [a],List.length_append,List.length_append]
  simp only [List.length_singleton,Nat.bodd_one,ite_true]
  unfold el3; push_cast; ring

lemma co_ge (p : List Bool) (c : Bool) {i : ℕ} (a b : Bool) (hi : i+2 < 21)
    (h : W3.take (i+2) = W3.take i++([a]++[b])) (k : W3.getD (i+2) false = W3.getD i false)
    (n : ¬ 4 ∣ el3 a (Od.g v3 (W3.take i) p)+el3 b (ba (Od.g v3 (W3.take i) p))) :
    (el3 (W3.getD i false) (Od.g v3 (W3.take i) (p++[c])):ℝ) ≤ co (p++[c]) := by
  have L : W3.length = 21 := by decide
  refine two_phases W3 (p++[c]) (j := i+2) (by omega) (mem_filter.2 ⟨mem_range.2 (by omega),k,?_⟩) ?_
  · rw [g_flip,g_flip,List.length_take,List.length_take,min_eq_left (by omega),min_eq_left (by omega),
      Nat.bodd_add]; simp
  · rw [pl_diff _ _ _ _ _ _ h]; omega

lemma el3_le (s : List Bool) : el3 false s ≤ el3 true s := by
  cases s with
  | nil => decide
  | cons b t => have := five3 b t; omega

/-- The tiles t_s and t_{s̄} together. -/
lemma co_pair (p : List Bool) (c : Bool) :
    (el3 false (p++[c]):ℝ)+el3 false (ba (p++[c])) ≤ co (p++[c])+co (ba (p++[c])) := by
  have q : ba (p++[c]) = ba p++[!c] := by simp [ba]
  have t0 : W3.take 0 = [] := rfl
  have t3 : (W3.take 3).length.bodd = true := by decide
  have t9 : (W3.take 9).length.bodd = true := by decide
  have r0 (p : List Bool) (c : Bool) := co_ge p c (i := 0) false false (by omega) (by decide) (by decide)
  have r3 (p : List Bool) (c : Bool) := co_ge p c (i := 3) true true (by omega) (by decide) (by decide)
  have r9 (p : List Bool) (c : Bool) := co_ge p c (i := 9) true false (by omega) (by decide) (by decide)
  have w0 : W3.getD 0 false = false := by decide
  have w3 : W3.getD 3 false = true := by decide
  have w9 : W3.getD 9 false = true := by decide
  simp only [g_flip,t0,t3,t9,w0,w3,w9,List.length_nil,Nat.bodd_zero,ite_true,Bool.false_eq_true,ite_false] at r0 r3 r9
  have m (s : List Bool) : (el3 false s:ℝ) ≤ el3 true s := by exact_mod_cast el3_le s
  have m1 := m (p++[c])
  have m2 := m (ba (p++[c]))
  have b1 : ba (ba p++[!c]) = p++[c] := by rw [← q,ba_ba]
  rcases cases3 p with h | h | ⟨h,h'⟩
  · have a := r0 p c h
    have b := r0 (ba p) (!c) (by rw [ba_ba,add_comm]; exact h)
    rw [q]; linarith
  · have a := r3 p c (by rw [ba_ba,add_comm]; exact h)
    have b := r3 (ba p) (!c) (by rw [ba_ba]; exact h)
    rw [b1] at b
    rw [q] at *; linarith
  · have a := r9 p c (by rw [ba_ba,add_comm]; exact h')
    have b := r9 (ba p) (!c) (by rw [ba_ba]; exact h)
    rw [b1] at b
    rw [q] at *; linarith

lemma S_pair (c : Bool) (w : List Bool) : Od.S v3 (X v3 c w)+Od.S v3 (X v3 (!c) w) = 4*Od.S v3 w := by
  have a := Od.S_X (v := v3) c w
  have b := Od.S_X (v := v3) (!c) w
  have o := Od.oe_sum (v := v3) w
  have : (Od.S v3 (X v3 c w):ℤ)+Od.S v3 (X v3 (!c) w) = 4*Od.S v3 w := by
    rw [a,b,o]; cases c <;> simp [v3] <;> ring
  exact_mod_cast this

/-- Σ_s ℓ_n(1;s) = 2·4^(n−1). -/
lemma sum_el3 (m : ℕ) : ∑ s ∈ LS (m+1), (el3 false s:ℝ) = 2*4^m := by
  have a : ∀ m, ∑ s ∈ LS m, (Od.S v3 (run (X v3) [false] s):ℝ) = 4^m := by
    intro m
    induction m with
    | zero => rw [show LS 0 = {[]} by decide,sum_singleton]; norm_num [Od.S,v3]
    | succ m ih =>
      rw [LS_succ,pow_succ,← ih,sum_mul]
      refine sum_congr rfl fun s _ => ?_
      rw [run_snoc,run_snoc]
      have := S_pair false (run (X v3) [false] s)
      rw [mul_comm]; exact_mod_cast this
  rw [LS_succ,← a m,mul_sum]
  refine sum_congr rfl fun s _ => ?_
  unfold el3
  rw [run_snoc,run_snoc,Od.length_X,Od.length_X]; ring

/-- The total mass of the sum is 1. -/
theorem mass3 (n d : ℕ) : ∑ t ∈ KS d, ∑ s ∈ LS n, ∑ l ∈ range (tile (X v3) t).length,
    (le3 (tile (X v3) t) s l:ℝ)/(2*4^(n+d)) = 1 := by
  have cut (W s : List Bool) (m : ℕ) (hm : m ≤ W.length) :
      ∑ l ∈ range m, le3 W s l = (run (X v3) (W.take m) s).length := by
    induction m with
    | zero =>
      have : ∀ s, run (X v3) [] s = [] := fun s => by
        induction s with
        | nil => rfl
        | cons c s ih => rw [run_cons]; exact ih
      rw [List.take_zero,this]; rfl
    | succ m ih =>
      rw [sum_range_succ,ih (by omega),List.take_succ_eq_append_getElem (by omega),run_two,List.length_append,
        le3,List.getD_eq_getElem _ _ (by omega)]
  have e (t : List Bool) (ht : t ∈ KS d) (s : List Bool) : ∑ l ∈ range (tile (X v3) t).length,
      (le3 (tile (X v3) t) s l:ℝ)/(2*4^(n+d)) = ((tile (X v3) (t++s)).length:ℝ)/(2*4^(n+d)) := by
    rw [← sum_div]
    congr 1
    have := cut (tile (X v3) t) s _ le_rfl
    rw [List.take_length] at this
    have q : tile (X v3) (t++s) = run (X v3) (tile (X v3) t) s := by
      cases t with
      | nil => have := mem_KS.1 ht; simp at this
      | cons r a => exact run_append (X v3) [r] a s
    rw [q,← this]; push_cast; rfl
  rw [sum_congr rfl fun t ht => sum_congr rfl fun s _ => e t ht s,← sum_KS_add d n fun T => ((tile (X v3) T).length:ℝ)/(2*4^(n+d)),
    ← sum_div]
  have := (tot_three (n+d)).1
  unfold tot at this
  rw [div_eq_one_iff_eq (by positivity)]
  exact_mod_cast this

/-- **Proposition 6**: φ_{n,n+3}(ν′) ≥ 1/256 for every n ≥ 1. -/
theorem prop_six {n : ℕ} (hn : 1 ≤ n) : 1/256 ≤ ph3 n 3 := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  have t0 : [true,true,true,false] ∈ KS 3 := mem_KS.2 rfl
  have nn (t s : List Bool) (l : ℕ) : 0 ≤ (le3 t s l:ℝ)/(2*4^(m+1+3))*sh3 t s l := by unfold sh3; positivity
  unfold ph3
  refine le_trans ?_ (single_le_sum (f := fun t => ∑ s ∈ LS (m+1), ∑ l ∈ range (tile (X v3) t).length,
    (le3 (tile (X v3) t) s l:ℝ)/(2*4^(m+1+3))*sh3 (tile (X v3) t) s l)
    (fun t _ => sum_nonneg fun s _ => sum_nonneg fun l _ => nn _ s l) t0)
  change _ ≤ ∑ s ∈ LS (m+1), ∑ l ∈ range W3.length, (le3 W3 s l:ℝ)/(2*4^(m+1+3))*sh3 W3 s l
  have e : ∑ s ∈ LS (m+1), ∑ l ∈ range W3.length, (le3 W3 s l:ℝ)/(2*4^(m+1+3))*sh3 W3 s l =
      (∑ s ∈ LS (m+1), co s)/(2*4^(m+1+3)) := by
    rw [sum_div]
    refine sum_congr rfl fun s _ => ?_
    rw [co,sum_div]; exact sum_congr rfl fun l _ => by ring
  have inv (f : List Bool → ℝ) : ∑ s ∈ LS (m+1), f (ba s) = ∑ s ∈ LS (m+1), f s := by
    have i := av_inv (n := m+1) ba_len (fun a b h => by rw [← ba_ba a,h,ba_ba]) f
    unfold av at i
    exact (div_left_inj₀ (by positivity)).1 i
  have g : ∑ s ∈ LS (m+1), ((el3 false s:ℝ)+el3 false (ba s)) ≤ ∑ s ∈ LS (m+1), (co s+co (ba s)) := by
    refine sum_le_sum fun s hs => ?_
    have l := mem_LS.1 hs
    obtain ⟨p,c,rfl⟩ : ∃ p c, s = p++[c] := by
      rcases List.eq_nil_or_concat s with rfl | ⟨p,c,h⟩
      · simp at l
      · exact ⟨p,c,h.trans List.concat_eq_append⟩
    exact co_pair p c
  rw [sum_add_distrib,sum_add_distrib,inv co,inv fun s => (el3 false s:ℝ),sum_el3] at g
  rw [e,le_div_iff₀ (by positivity),show m+1+3 = m+4 by omega,pow_add]
  linarith

end Kol.Eb
#print axioms Kol.Eb.prop_six
#print axioms Kol.Eb.mass3
