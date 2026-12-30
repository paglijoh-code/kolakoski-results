import FrBase
import MorIff

/-! first-repeats, Theorem 4: the first conflict is bounded by the first repeat and b(n). -/
namespace Kol.Fr
open List Function Filter Kol.Hist
variable {n m x y a b N : ℕ}

/-- Equal words at cuts of one parity have equal expansions, with the next letter. -/
lemma expand (w : seg a (a+n) = seg b (b+n)) (p : a.bodd = b.bodd) :
    P (a+n)-P a = P (b+n)-P b ∧ ∀ i ≤ P (a+n)-P a, k (P a+i) = k (P b+i) := by
  have hE : seg (P a) (P (a+n)) = seg (P b) (P (b+n)) := by
    rw [← E_seg (by omega),← E_seg (by omega),p,w]
  have ma := P_mono (show a ≤ a+n by omega)
  have mb := P_mono (show b ≤ b+n by omega)
  have len := congrArg List.length hE
  rw [length_seg,length_seg] at len
  refine ⟨len,fun i hi => ?_⟩
  rcases hi.lt_or_eq with h | h
  · have e : seg (P a) (P a+(P (a+n)-P a)) = seg (P b) (P b+(P (a+n)-P a)) := by
      rw [show P a+(P (a+n)-P a) = P (a+n) by omega,
        show P b+(P (a+n)-P a) = P (b+n) by omega,hE]
    exact win_iff.1 e i h
  · rw [show P a+i = P (a+n) by omega,show P b+i = P (b+n) by omega,k_P,k_P,Nat.bodd_add,
      Nat.bodd_add,p]

/-- The words at the places r of the two runs, and one letter more, are equal. -/
lemma expand_win (hn : 1 ≤ n) (w : seg a (a+n) = seg b (b+n)) (p : a.bodd = b.bodd) {r : ℕ}
    (hr : r < val (k a)) : seg (P a+r) (P a+r+(n+1)) = seg (P b+r) (P b+r+(n+1)) := by
  obtain ⟨-,h⟩ := expand w p
  rw [win_iff]
  intro i hi
  have g := RO.sub_le_P_sub (a+1) (n-1)
  rw [show a+1+(n-1) = a+n by omega] at g
  have s := P_succ a
  have := P_mono (show a+1 ≤ a+n by omega)
  rw [Nat.add_assoc,Nat.add_assoc]
  exact h _ (by omega)

/-- The word at x has not occurred before. -/
def New (n x : ℕ) : Prop := ∀ y < x, seg y (y+n) ≠ seg x (x+n)

/-- K₁…K_N contains no conflict of length n. -/
def Free (n N : ℕ) : Prop := ∀ a b, a+n ≤ N → b+n ≤ N → seg a (a+n) = seg b (b+n) → a.bodd = b.bodd

/-- The words of n letters with both next letters in K₁…K_N. -/
def Both (n N : ℕ) : Set (List Bool) := {u | ∃ x y, x+n+1 ≤ N ∧ y+n+1 ≤ N ∧
  seg x (x+n) = u ∧ seg y (y+n) = u ∧ k (x+n) ≠ k (y+n)}

lemma Both_finite (n N : ℕ) : (Both n N).Finite := (words_finite n).subset fun u hu => by
  obtain ⟨x,-,-,-,e,-⟩ := hu
  rw [← e]; exact len_win x n

/-- K contains a conflict of length n. -/
def Conf (n : ℕ) : Prop := ∃ a b, seg a (a+n) = seg b (b+n) ∧ a.bodd ≠ b.bodd

lemma conf_iff : Conf n ↔ L n ≠ ⊤ := by
  constructor
  · rintro ⟨a,b,w,ne⟩ e
    have : L n ≤ (max (a+n) (b+n) : ℕ) :=
      least_le ⟨a,b,le_max_left _ _,le_max_right _ _,w,ne⟩
    rw [e] at this
    exact absurd this (by simp)
  · intro h
    obtain ⟨N,⟨a,b,-,-,w,ne⟩,-⟩ := least_finite h
    exact ⟨a,b,w,ne⟩

/-- Step 1. -/
lemma step_one (hn : 1 ≤ n) (free : Free n N) (con : Conf n) (hm : 2 ≤ m) (hP : P m+n ≤ N) :
    ∃ c, m ≤ c ∧ c < P m ∧ New n c := by
  by_contra! no
  have old : ∀ x < P m, ∃ y < m, seg x (x+n) = seg y (y+n) ∧ x.bodd = y.bodd := by
    intro x
    induction x using Nat.strong_induction_on with
    | _ x ih =>
      intro hx
      by_cases c : x < m
      · exact ⟨x,c,rfl,rfl⟩
      · have := no x (by omega) hx
        unfold New at this
        push Not at this
        obtain ⟨y,hy,e⟩ := this
        obtain ⟨z,hz,e',p⟩ := ih y hy (by omega)
        exact ⟨z,hz,e.symm.trans e',(free x y (by omega) (by omega) e.symm).trans p⟩
  have step : ∀ M, (∀ x < M, ∃ y < m, seg x (x+n) = seg y (y+n) ∧ x.bodd = y.bodd) →
      ∀ x < P M, ∃ y < m, seg x (x+n) = seg y (y+n) ∧ x.bodd = y.bodd := by
    intro M hM
    have dec : ∀ z < P M, ∃ c, c < P m ∧ seg z (z+n) = seg c (c+n) ∧
        seg (z+1) (z+1+n) = seg (c+1) (c+1+n) := by
      intro z hz
      obtain ⟨x,h1,h2⟩ := exists_run z
      have xM : x < M := RO.P_lt_iff.1 (by omega)
      obtain ⟨y,hy,w,p⟩ := hM x xM
      have s := P_succ x
      obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h1
      have hr : r < val (k x) := by omega
      have e := expand_win hn w p hr
      have kk : k x = k y := by simpa using win_iff.1 w 0 (by omega)
      have s' := P_succ y
      rw [← kk] at s'
      have := P_mono (show y+1 ≤ m by omega)
      refine ⟨P y+r,by omega,win_le (Nat.le_succ n) e,?_⟩
      rw [win_iff] at e ⊢
      intro i hi
      have := e (i+1) (by omega)
      rwa [show P x+r+(i+1) = P x+r+1+i by ring,show P y+r+(i+1) = P y+r+1+i by ring] at this
    intro z
    induction z with
    | zero => intro _; exact ⟨0,by omega,rfl,rfl⟩
    | succ z ih =>
      intro hz
      obtain ⟨y,hy,e,p⟩ := ih (by omega)
      obtain ⟨c,hc,c1,c2⟩ := dec z (by omega)
      obtain ⟨c',hc',c1',-⟩ := dec (z+1) hz
      obtain ⟨y',hy',e',p'⟩ := old c' hc'
      have mP := P_mono (show 0 ≤ m by omega)
      have hmP : m ≤ P m := le_P m
      have q := free y c (by omega) (by omega) (e.symm.trans c1)
      have q' := free (c+1) c' (by omega) (by omega) (c2.symm.trans c1')
      refine ⟨y',hy',c1'.trans e',?_⟩
      rw [← p',← q',Nat.bodd_succ,Nat.bodd_succ,p,q]
  have all : ∀ i, ∀ x < P^[i+1] m, ∃ y < m, seg x (x+n) = seg y (y+n) ∧ x.bodd = y.bodd := by
    intro i
    induction i with
    | zero => exact old
    | succ i ih => rw [iterate_succ_apply']; exact step _ ih
  obtain ⟨a,b,w,ne⟩ := con
  have g := iter_big hm (a+b+1)
  obtain ⟨y,hy,e,p⟩ := all (a+b) a (by omega)
  obtain ⟨y',hy',e',p'⟩ := all (a+b) b (by omega)
  have hmP : m ≤ P m := le_P m
  exact ne (p.trans ((free y y' (by omega) (by omega) (e.symm.trans (w.trans e'))).trans p'.symm))

/-- Step 2. -/
lemma step_two (free : Free n N) (hP : P m+n ≤ N) (h : ¬ New n m) : ¬ New n (P m) := by
  unfold New at h ⊢
  push Not at h ⊢
  obtain ⟨a,ha,w⟩ := h
  have hmP : m ≤ P m := le_P m
  refine ⟨P a,RO.P_lt_iff.2 ha,?_⟩
  obtain ⟨-,e⟩ := expand w (free a m (by omega) (by omega) w)
  rw [win_iff]
  have := RO.sub_le_P_sub a n
  exact fun i hi => e i (by omega)

lemma win_succ {a b : ℕ} (w : seg a (a+n) = seg b (b+n)) (h : k (a+n) = k (b+n)) :
    seg (a+1) (a+1+n) = seg (b+1) (b+1+n) := by
  rw [win_iff] at w ⊢
  intro i hi
  rcases eq_or_ne (i+1) n with e | e
  · rw [show a+1+i = a+n by omega,show b+1+i = b+n by omega,h]
  · have := w (i+1) (by omega)
    rwa [show a+(i+1) = a+1+i by ring,show b+(i+1) = b+1+i by ring] at this

/-- The bound of the proof, for every prefix that contains a repeat, but no conflict. -/
theorem four_prefix (hn : 1 ≤ n) (hR : R n ≤ N) (free : Free n N) (con : Conf n) :
    N-n < P^[(Both n N).ncard+1] (R n-n) := by
  classical
  obtain ⟨a0,b0,l0,e0,w0⟩ := R_spec n
  have hb : R n-n = b0 := by omega
  rw [hb]
  have b2 : 2 ≤ b0 := by
    by_contra c
    obtain rfl : b0 = 1 := by omega
    obtain rfl : a0 = 0 := by omega
    have := win_iff.1 w0 0 (by omega)
    revert this; decide +kernel
  by_contra! big
  set s := (Both n N).ncard with hs
  have bd : ∀ i ≤ s+1, P^[i] b0+n ≤ N := by
    intro i hi
    have : P^[i] b0 ≤ P^[s+1] b0 := by
      rw [show s+1 = (s+1-i)+i by omega,iterate_add_apply]
      exact le_P_iter _ _
    omega
  have old : ∀ i ≤ s+1, ¬ New n (P^[i] b0) := by
    intro i
    induction i with
    | zero =>
      intro _ h
      exact h a0 l0 w0
    | succ i ih =>
      intro hi
      have := bd (i+1) hi
      rw [iterate_succ_apply'] at this ⊢
      exact step_two free this (ih (by omega))
  have pick : ∀ i ≤ s, ∃ c q, P^[i] b0 ≤ c ∧ c+1 < P^[i+1] b0 ∧ q < c ∧ New n (c+1) ∧
      seg c (c+n) = seg q (q+n) ∧ k (c+n) ≠ k (q+n) := by
    intro i hi
    have h2 : 2 ≤ P^[i] b0 := b2.trans (le_P_iter _ _)
    have h3 := bd (i+1) (by omega)
    rw [iterate_succ_apply'] at h3
    have ex := step_one hn free con h2 h3
    obtain ⟨g1,g2,g3⟩ := Nat.find_spec ex
    have gm := fun j (hj : j < Nat.find ex) => Nat.find_min ex hj
    generalize Nat.find ex = c at g1 g2 g3 gm
    have ne : c ≠ P^[i] b0 := fun e => old i (by omega) (e ▸ g3)
    obtain ⟨c,rfl⟩ : ∃ c', c = c'+1 := ⟨c-1,by omega⟩
    have o : ¬ New n c := fun h => gm c (by omega) ⟨by omega,by omega,h⟩
    unfold New at o
    push Not at o
    obtain ⟨q,hq,w⟩ := o
    refine ⟨c,q,by omega,by rwa [iterate_succ_apply'],hq,g3,w.symm,fun e => ?_⟩
    exact g3 (q+1) (by omega) (win_succ w e.symm)
  choose! c q h1 h2 h3 h4 h5 h6 using pick
  have lt : ∀ i ≤ s, ∀ j ≤ s, i < j → c i < c j := by
    intro i hi j hj l
    have m1 : P^[i+1] b0 ≤ P^[j] b0 := by
      have := le_P_iter (j-(i+1)) (P^[i+1] b0)
      rwa [← iterate_add_apply,show j-(i+1)+(i+1) = j by omega] at this
    have := h1 j hj; have := h2 i hi
    omega
  have dist : ∀ i ≤ s, ∀ j ≤ s, i < j → seg (c i) (c i+n) ≠ seg (c j) (c j+n) := by
    intro i hi j hj l e
    have lc := lt i hi j hj l
    have n' := h6 i hi
    have q' := h3 i hi
    by_cases z : k (c i+n) = k (c j+n)
    · exact h4 j hj (c i+1) (by omega) (win_succ e z)
    · refine h4 j hj (q i+1) (by omega) (win_succ ((h5 i hi).symm.trans e) ?_)
      revert n' z
      cases k (c i+n) <;> cases k (c j+n) <;> cases k (q i+n) <;> simp
  have card : (Finset.range (s+1)).card ≤ (Both_finite n N).toFinset.card := by
    refine Finset.card_le_card_of_injOn (fun i => seg (c i) (c i+n)) ?_ ?_
    · intro i hi
      have hi : i ≤ s := by simpa [Nat.lt_succ_iff] using hi
      have := h2 i hi; have := bd (i+1) (by omega); have := h3 i hi
      simp only [Set.Finite.coe_toFinset]
      exact ⟨c i,q i,by omega,by omega,rfl,(h5 i hi).symm,h6 i hi⟩
    · intro i hi j hj e
      have hi : i ≤ s := by simpa [Nat.lt_succ_iff] using hi
      have hj : j ≤ s := by simpa [Nat.lt_succ_iff] using hj
      rcases lt_trichotomy i j with l | l | l
      · exact absurd e (dist i hi j hj l)
      · exact l
      · exact absurd e.symm (dist j hj i hi l)
  rw [Finset.card_range,← Set.ncard_eq_toFinset_card _ (Both_finite n N)] at card
  omega

lemma free_of_lt (h : (N : ℕ∞) < L n) : Free n N := fun _ _ ha hb w =>
  parity (lt_of_le_of_lt (Nat.cast_le.2 ha) h) (lt_of_le_of_lt (Nat.cast_le.2 hb) h) w

lemma Bw_eq (h : L n = (N+1 : ℕ)) : Bw n = Both n N := by
  ext u
  unfold Bw Both
  simp only [h,Nat.cast_lt,Nat.lt_succ_iff]

/-- first-repeats, Theorem 4, first inequality. -/
theorem theorem_four (hn : 1 ≤ n) {l : ℕ} (hl : L n = l) : l ≤ n+P^[bn n+1] (R n-n) := by
  have hR := R_le_L n
  rw [hl,Nat.cast_le] at hR
  obtain ⟨a0,b0,l0,e0,w0⟩ := R_spec n
  rcases hR.eq_or_lt with e | lt
  · have := le_P_iter (bn n+1) (R n-n)
    omega
  obtain ⟨N,rfl⟩ : ∃ N, l = N+1 := ⟨l-1,by omega⟩
  have f := free_of_lt (n := n) (N := N) (by rw [hl]; exact Nat.cast_lt.2 (Nat.lt_succ_self N))
  have := four_prefix hn (by omega) f (conf_iff.2 (by rw [hl]; exact ENat.natCast_ne_top _))
  rw [bn,Bw_eq hl]
  omega

lemma P_two (x : ℕ) : P x ≤ 2*x := by
  have := P_sub_le (Nat.zero_le x)
  rw [P_zero] at this; omega

lemma P_five (x : ℕ) : 3*P x ≤ 5*x+2 := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rcases x with _ | _ | _ | x
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · have := ih x (by omega)
      have a := P_succ x; have b : P (x+2) = _ := P_succ (x+1)
      have c : P (x+3) = _ := P_succ (x+2)
      have z := FC.no_222 x
      have : val (k x)+val (k (x+1))+val (k (x+2)) ≤ 5 := by
        revert z
        cases k x <;> cases k (x+1) <;> cases k (x+2) <;> simp
      change 3*P (x+3) ≤ 5*(x+3)+2
      omega

lemma iter_two (j x : ℕ) : P^[j] x ≤ 2^j*x := by
  induction j with
  | zero => simp
  | succ j ih => rw [iterate_succ_apply',pow_succ]; have := P_two (P^[j] x); lia

lemma iter_five (j x : ℕ) : (P^[j] x : ℝ)+1 ≤ (5/3)^j*(x+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iterate_succ_apply',pow_succ]
    have : (3*P (P^[j] x) : ℝ) ≤ 5*(P^[j] x)+2 := by exact_mod_cast P_five _
    linarith

/-- first-repeats, Theorem 4, second inequality. -/
theorem theorem_four_right (hn : 1 ≤ n) :
    ((n+P^[bn n+1] (R n-n) : ℕ) : ℝ) ≤ (5/3)^(bn n+1)*R n := by
  obtain ⟨a0,b0,l0,e0,w0⟩ := R_spec n
  have i := iter_five (bn n+1) b0
  rw [show R n-n = b0 by omega,← e0]
  have o : (1:ℝ) ≤ (5/3)^(bn n+1) := one_le_pow₀ (by norm_num)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.2 o) (sub_nonneg.2 hn')]

/-- first-repeats, Theorem 4, the logarithmic form. -/
theorem theorem_four_log (hn : 1 ≤ n) {l : ℕ} (hl : L n = l) :
    Real.logb 2 (((l:ℝ)-n)/((R n:ℝ)-n))-1 ≤ bn n := by
  obtain ⟨a0,b0,l0,e0,w0⟩ := R_spec n
  have h := theorem_four hn hl
  have j := iter_two (bn n+1) (R n-n)
  have hR := R_le_L n
  rw [hl,Nat.cast_le] at hR
  have c : (R n:ℝ)-n = b0 := by rw [← e0]; push_cast; ring
  have bp : (0:ℝ) < b0 := by exact_mod_cast (show 0 < b0 by omega)
  have lp : (0:ℝ) < (l:ℝ)-n := by
    have : ((b0+n : ℕ) : ℝ) ≤ l := by exact_mod_cast e0 ▸ hR
    push_cast at this; linarith
  have : (l:ℝ)-n ≤ 2^(bn n+1)*b0 := by
    have : l ≤ n+2^(bn n+1)*b0 := by rw [show R n-n = b0 by omega] at j h; omega
    have : (l:ℝ) ≤ n+2^(bn n+1)*b0 := by exact_mod_cast this
    linarith
  have q : ((l:ℝ)-n)/((R n:ℝ)-n) ≤ 2^(bn n+1) := by rw [c]; exact (div_le_iff₀ bp).2 this
  have := (Real.logb_le_iff_le_rpow (by norm_num) (div_pos lp (c ▸ bp))).2
    (q.trans_eq (Real.rpow_natCast 2 (bn n+1)).symm)
  push_cast at this
  linarith

/-- first-repeats, Theorem 4, last sentence: b(n) → ∞ along lengths with L(n)/R(n) → ∞. -/
theorem theorem_four_limit (B : ℕ) : ∃ C : ℝ, ∀ n ≥ 1, ∀ l : ℕ, L n = l → C*R n < l → B < bn n := by
  refine ⟨(5/3)^(B+1),fun n hn l hl h => ?_⟩
  by_contra! c
  have a : (l:ℝ) ≤ (n+P^[bn n+1] (R n-n) : ℕ) := by exact_mod_cast theorem_four hn hl
  have b := theorem_four_right hn
  have d : ((5/3:ℝ)^(bn n+1))*R n ≤ (5/3)^(B+1)*R n :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (Nat.cast_nonneg _)
  linarith

/-- The words of n letters at the cuts below R(n) - n are different. -/
theorem words_differ : Set.InjOn (fun x => seg x (x+n)) (Set.Iio (R n-n)) := by
  intro x hx y hy e
  rw [Set.mem_Iio] at hx hy
  have e : seg x (x+n) = seg y (y+n) := e
  rcases lt_trichotomy x y with l | l | l
  · have := R_le l le_rfl e; omega
  · exact l
  · have := R_le l le_rfl e.symm; omega

lemma R_eq {v a b : ℕ} (l : a < b) (hb : b+n = v) (w : seg a (a+n) = seg b (b+n))
    (h : ∀ y < b, ∀ x < y, seg x (x+n) ≠ seg y (y+n)) : R n = v := by
  refine le_antisymm (R_le l hb.le w) ?_
  obtain ⟨a',b',l',e',w'⟩ := R_spec n
  by_contra! c
  exact h b' (by omega) a' l' w'

lemma L_eq {v a b : ℕ} (l : a < b) (hb : b+n = v) (w : seg a (a+n) = seg b (b+n))
    (p : a.bodd ≠ b.bodd)
    (h : ∀ y < b, ∀ x < y, seg x (x+n) = seg y (y+n) → x.bodd = y.bodd) : L n = v := by
  refine le_antisymm (least_le ⟨a,b,by omega,hb.le,w,p⟩) (le_iInf₂ fun N hN => ?_)
  obtain ⟨x,y,hx,hy,w',p'⟩ := hN
  rw [Nat.cast_le]
  by_contra! c
  rcases lt_trichotomy x y with g | g | g
  · exact p' (h y (by omega) x g w')
  · exact p' (by rw [g])
  · exact p' (h x (by omega) y g w'.symm).symm

/-- The remark after Theorem 4: at n = 2 the summand 1 in the exponent is needed. -/
theorem at_two : R 2 = 6 ∧ L 2 = 7 ∧ bn 2 = 0 := by
  have hL : L 2 = (7:ℕ) := L_eq (a := 2) (b := 5) (by omega) rfl (by decide +kernel) (by decide)
    (by decide +kernel)
  refine ⟨R_eq (a := 0) (b := 4) (by omega) rfl (by decide +kernel) (by decide +kernel),hL,?_⟩
  rw [bn,Bw_eq (N := 6) hL,Set.ncard_eq_zero (Both_finite _ _)]
  refine Set.eq_empty_of_forall_notMem ?_
  rintro u ⟨x,y,hx,hy,rfl,e,ne⟩
  have : ∀ x < 4, ∀ y < 4, seg y (y+2) = seg x (x+2) → k (x+2) = k (y+2) := by decide +kernel
  exact ne (this x (by omega) y (by omega) e)

end Kol.Fr
