import EvStep

/-!
# structure/even-spreading, §8.1–8.2: the states and the decreasing function

`nx` gives the two children of a state, `le` its length and `dd` its difference. `Ph` is the function
whose mean over the two children is at most 99/100 of its value.
-/

namespace Kol.Ev

/-- The state of a grandchild of length z: even, or odd. -/
def nz (z : ℕ) : Nd := if 2 ∣ z then .E z else .O z

/-- The children of a state. -/
noncomputable def nx (c : Bool) : Nd → Nd
  | .E s => .M s c
  | .O s => nz (if c then (3*s+3)/2 else (3*s-3)/2)
  | .M s b => nz (zz s (c ^^ b))

/-- The length of a state. -/
def le : Nd → ℕ
  | .E s => s
  | .O s => s
  | .M s _ => 3*s/2

/-- The difference of a state. -/
noncomputable def dd : Nd → ℤ
  | .E _ => 0
  | .O _ => 3
  | .M s b => if b then -Tt s else Tt s

/-- The states that occur. -/
def Vd : Nd → Prop
  | .E s => 2 ∣ s ∧ 2 ≤ s
  | .O s => ¬2 ∣ s ∧ 5 ≤ s
  | .M s _ => 2 ∣ s ∧ 2 ≤ s

lemma le_nz (z : ℕ) : le (nz z) = z := by unfold nz; split_ifs <;> rfl

lemma dd_nz (z : ℕ) : dd (nz z) = if 2 ∣ z then 0 else 3 := by unfold nz; split_ifs <;> rfl

lemma Vd_nz {z : ℕ} (h : 4 ≤ z) : Vd (nz z) := by
  unfold nz
  split_ifs with a
  · exact ⟨a,by omega⟩
  · exact ⟨a,by omega⟩

/-- Each grandchild is at least 6/5 of its parent. -/
lemma zz_big {s : ℕ} (h : 2 ∣ s) (h0 : 2 ≤ s) (e : Bool) : 6*(3*s/2) ≤ 5*zz s e ∧ 4 ≤ zz s e := by
  obtain ⟨a,-,b,-⟩ := rules_ok h h0
  have a := a e
  have b1 := le_abs_self (Tt s)
  have b2 := neg_abs_le (Tt s)
  have : 6*((3*s/2:ℕ):ℤ) ≤ 5*zz s e := by cases e <;> simp only [Bool.false_eq_true,ite_false,ite_true] at a <;> linarith
  have : 6*(3*s/2) ≤ 5*zz s e := by exact_mod_cast this
  exact ⟨this,by omega⟩

/-- The rules keep to the states that occur, and obey (S1), (S2) and the bounds. -/
theorem nx_ok {q : Nd} (h : Vd q) : (∀ c, Vd (nx c q)) ∧
    le (nx false q)+le (nx true q) = 3*le q ∧ (le (nx true q):ℤ)-le (nx false q) = dd q ∧
    dd (nx false q)+dd (nx true q) = (if 2 ∣ le q then 0 else 3) ∧
    2 ≤ le q ∧ dd q^2 ≤ 9*le q ∧ 5*|dd q| ≤ 3*le q := by
  cases q with
  | E s =>
    obtain ⟨a,b⟩ := h
    refine ⟨fun c => ⟨a,b⟩,?_,?_,?_,b,?_,?_⟩ <;> simp only [nx,le,dd]
    · omega
    · simp
    · simp [a]
    · simp
    · simp
  | O s =>
    obtain ⟨a,b⟩ := h
    refine ⟨fun c => ?_,?_,?_,?_,by simp only [le]; omega,?_,?_⟩
    · simp only [nx]; refine Vd_nz ?_; split_ifs <;> omega
    · simp only [nx]; rw [le_nz,le_nz]; simp only [le,Bool.false_eq_true,ite_false,ite_true]; omega
    · simp only [nx,le_nz,dd]; simp; omega
    · simp only [nx,dd_nz,le]; simp only [Bool.false_eq_true,ite_false,ite_true]
      split_ifs <;> omega
    · simp only [dd,le]; omega
    · simp only [dd,le]; rw [abs_of_pos (by norm_num)]; omega
  | M s b =>
    obtain ⟨a,b0⟩ := h
    obtain ⟨r1,r2,r3,r4,r5⟩ := rules_ok a b0
    have t := r1 true
    have f := r1 false
    simp only [Bool.false_eq_true,ite_false,ite_true] at t f
    refine ⟨fun c => Vd_nz (zz_big a b0 _).2,?_,?_,?_,by simp only [le]; omega,?_,?_⟩
    · simp only [nx]; rw [le_nz,le_nz]; simp only [le]
      have : (zz s false:ℤ)+zz s true = 3*(3*s/2:ℕ) := by linarith
      cases b <;> simp <;> omega
    · simp only [nx,le_nz,dd]
      cases b <;> simp <;> linarith
    · simp only [nx,dd_nz,le]
      by_cases c : 2 ∣ 3*s/2
      · simp [c,r4 c]
      · have := r5 c false
        rw [Bool.not_false] at this
        cases b <;> simp only [Bool.xor_false,Bool.xor_true,Bool.not_false,Bool.not_true] <;>
          by_cases d : 2 ∣ zz s true <;> simp [c,d,this]
    · simp only [dd,le]; split_ifs
      · rw [neg_sq]; exact r2
      · exact r2
    · simp only [dd,le]; split_ifs
      · rw [abs_neg]; exact r3
      · exact r3

/-- r = √(1/2). -/
noncomputable def rr : ℝ := √(1/2)

lemma rr_pos : 0 < rr := Real.sqrt_pos.2 (by norm_num)

lemma rr_sq : rr^2 = 1/2 := Real.sq_sqrt (by norm_num)

lemma rr_bd : 0.7 < rr ∧ rr < 0.7072 := by
  have a := rr_pos
  have b := rr_sq
  constructor <;> nlinarith

/-- s^{−1/4}. -/
noncomputable def ww (s : ℕ) : ℝ := √√(1/s)

lemma ww_nonneg (s : ℕ) : 0 ≤ ww s := Real.sqrt_nonneg _

lemma ww_four (s : ℕ) : ww s^4 = 1/s := by
  rw [show ww s^4 = (ww s^2)^2 by ring,ww,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (by positivity)]

lemma ww_le {s z : ℕ} {κ : ℝ} (hs : 0 < s) (hz : 0 < z) (hκ : 0 ≤ κ) (h : (s:ℝ) ≤ κ^4*z) :
    ww z ≤ κ*ww s := by
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (mul_nonneg hκ (ww_nonneg s)) ?_
  have a : (0:ℝ) < s := by exact_mod_cast hs
  have b : (0:ℝ) < z := by exact_mod_cast hz
  rw [mul_pow,ww_four,ww_four,mul_one_div,div_le_div_iff₀ b a,one_mul]; exact h

lemma ww_one {s : ℕ} (hs : 0 < s) : ww s ≤ 1 := by
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by norm_num) ?_
  have a : (1:ℝ) ≤ s := by exact_mod_cast hs
  rw [ww_four,one_pow,div_le_one (by linarith)]; exact a

/-- The main part of Φ: r^{v₂(z)} for even z, and 1.2·r for odd z. -/
noncomputable def be (z : ℕ) : ℝ := if 2 ∣ z then rr^v2 z else 1.2*rr

lemma be_even {z : ℕ} (h : 2 ∣ z) (h0 : z ≠ 0) : be z ≤ rr := by
  rw [be,ite_eq_left h]
  exact (pow_le_pow_of_le_one rr_pos.le (by linarith [rr_bd.2]) (v2_pos h h0)).trans (pow_one _).le

lemma be_nonneg (z : ℕ) : 0 ≤ be z := by
  have := rr_pos
  unfold be; split_ifs <;> positivity

lemma be_le {z : ℕ} (h0 : z ≠ 0) : be z ≤ 1.2*rr := by
  have := rr_pos
  by_cases h : 2 ∣ z
  · linarith [be_even h h0]
  · rw [be,ite_eq_right h]

/-- The mean of the main part over the four grandchildren. -/
lemma be_step {s : ℕ} (h : 2 ∣ s) (h0 : 2 ≤ s) :
    be (zz s false)+be (zz s true) ≤ 1.96*rr^v2 s ∨
      (be (zz s false)+be (zz s true) ≤ 4*rr^v2 s ∧ rr^v2 s ≤ 3*ww s) := by
  have r0 := rr_pos
  have r2 := rr_sq
  have rb := rr_bd
  have z4 := fun e => (zz_big h h0 e).2
  obtain ⟨-,-,-,r4,r5⟩ := rules_ok h h0
  obtain ⟨m,t,ht,e,hv,c | c⟩ := forms h h0
  · left
    obtain ⟨-,⟨o,ho,z0⟩,⟨o',ho',z1⟩,-⟩ := c
    have b0 : be (zz s false) = rr^(m+3) := by
      rw [be,ite_eq_left (by rw [z0,pow_add]; exact ⟨2^m*4*o,by ring⟩),z0,v2_eq ho]
    rw [hv,b0]
    cases m with
    | zero =>
      have b1 := be_le (z := zz s true) (by have := z4 true; omega)
      have : rr^(0+3) = rr*(1/2) := by rw [← r2]; ring
      rw [this,zero_add,pow_one]; linarith
    | succ m =>
      have b1 : be (zz s true) = rr^(m+1) := by
        rw [be,ite_eq_left (by rw [z1,pow_succ]; exact ⟨2^m*o',by ring⟩),z1,v2_eq ho']
      have p := pow_pos r0 (m+1)
      rw [b1,show rr^(m+1+3) = rr^(m+1)*(rr*rr^2) by ring,show rr^(m+1+1) = rr^(m+1)*rr by ring,r2]
      nlinarith
  · right
    obtain ⟨c1,c2⟩ := c
    constructor
    · rw [hv]
      rcases Nat.lt_or_ge m 2 with hm | hm
      · obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
        · have b0 := be_le (z := zz s false) (by have := z4 false; omega)
          have b1 := be_le (z := zz s true) (by have := z4 true; omega)
          rw [zero_add,pow_one]; linarith
        · have y : 2 ∣ 3*s/2 := by rw [e]; omega
          have b0 := be_even (r4 y false) (by have := z4 false; omega)
          have b1 := be_even (r4 y true) (by have := z4 true; omega)
          rw [show 1+1 = 2 from rfl,r2]; linarith
      · have T : Tt s = 0 := by rw [c2]; simp [show m ≠ 0 by omega,show m ≠ 1 by omega]
        obtain ⟨n,rfl⟩ : ∃ n, m = n+2 := ⟨m-2,by omega⟩
        have es : s = 8*(2^n*t) := by rw [e]; ring
        have z : ∀ x, zz s x = 2^(n+1)*(9*t) := fun x => by
          have : 2^(n+1)*(9*t) = 18*(2^n*t) := by ring
          rw [this,zz,T]
          generalize 2^n*t = u at es
          have : ((3*s/2:ℤ)) = 12*(u:ℤ) := by rw [es]; push_cast; omega
          rw [this]; cases x <;> simp <;> omega
        have b : ∀ x, be (zz s x) = rr^(n+1) := fun x => by
          rw [z x,be,ite_eq_left (by exact ⟨2^n*(9*t),by ring⟩),v2_eq (by
            rw [Nat.odd_iff] at *; omega)]
        rw [b,b,show rr^(n+2+1) = rr^(n+1)*rr^2 by ring,r2]; linarith
    · refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (mul_nonneg (by norm_num) (ww_nonneg s)) ?_
      rw [mul_pow,ww_four,hv,← pow_mul,mul_comm (m+1) 4,pow_mul,show rr^4 = 1/4 by
        rw [show rr^4 = (rr^2)^2 by ring,r2]; norm_num]
      have s0 : (0:ℝ) < s := by exact_mod_cast (by omega : 0 < s)
      have f : (4:ℕ)^(m+1) = 2^(m+1)*2^(m+1) := by rw [← mul_pow]; norm_num
      have g : s ≤ 81*4^(m+1) := by rw [f]; nlinarith [Nat.div_add_mod (3*s) 2,Nat.mod_lt (3*s) two_pos]
      have g' : (s:ℝ) ≤ 81*4^(m+1) := by exact_mod_cast g
      rw [one_div,inv_pow,← one_div,mul_one_div,div_le_div_iff₀ (by positivity) s0]; linarith

/-- Φ at a grandchild. -/
noncomputable def ph (z : ℕ) : ℝ := be z+100*ww z

/-- The function Φ. -/
noncomputable def Ph : Nd → ℝ
  | .E s => ph s
  | .O s => ph s
  | .M s _ => (ph (zz s false)+ph (zz s true))/2/(99/100)

lemma Ph_nz (z : ℕ) : Ph (nz z) = ph z := by unfold nz; split_ifs <;> rfl

lemma ph_nonneg (z : ℕ) : 0 ≤ ph z := by
  have := be_nonneg z
  have := ww_nonneg z
  unfold ph; positivity

lemma ph_le {z : ℕ} (h : z ≠ 0) : ph z ≤ 101 := by
  have := be_le h
  have := ww_one (Nat.pos_of_ne_zero h)
  have := rr_bd
  unfold ph; linarith

/-- **The mean of Φ over the two children is at most 99/100 of Φ.** -/
theorem Ph_step {q : Nd} (h : Vd q) : (Ph (nx false q)+Ph (nx true q))/2 ≤ 99/100*Ph q := by
  cases q with
  | E s =>
    obtain ⟨a,b⟩ := h
    simp only [nx,Ph]
    have w : ∀ e, ww (zz s e) ≤ 0.92*ww s := fun e => by
      have z := zz_big a b e
      refine ww_le (by omega) (by omega) (by norm_num) ?_
      have : 9*s ≤ 5*zz s e := by omega
      have : (9*s:ℝ) ≤ 5*zz s e := by exact_mod_cast this
      have : (0:ℝ) ≤ zz s e := by positivity
      norm_num; linarith
    have w0 := w false
    have w1 := w true
    have n := ww_nonneg s
    have b' : be s = rr^v2 s := by rw [be,ite_eq_left a]
    have n' := be_nonneg s
    rw [ph,ph,ph]
    rcases be_step a b with c | ⟨c,d⟩
    · rw [← b'] at c; linarith
    · rw [← b'] at c d; linarith
  | O s =>
    obtain ⟨a,b⟩ := h
    simp only [nx]
    rw [Ph_nz,Ph_nz]
    simp only [Ph,Bool.false_eq_true,ite_false,ite_true]
    obtain ⟨z,hz⟩ : ∃ z, z = (3*s-3)/2 := ⟨_,rfl⟩
    obtain ⟨z',hz'⟩ : ∃ z, z = (3*s+3)/2 := ⟨_,rfl⟩
    rw [← hz,← hz']
    have w : ∀ z : ℕ, 6*s ≤ 5*z → ww z ≤ 0.96*ww s := fun z hz => by
      refine ww_le (by omega) (by omega) (by norm_num) ?_
      have : (6*s:ℝ) ≤ 5*z := by exact_mod_cast hz
      have : (0:ℝ) ≤ z := by positivity
      norm_num; linarith
    have w0 := w z (by omega)
    have w1 := w z' (by omega)
    have n := ww_nonneg s
    have b' : be s = 1.2*rr := by rw [be,ite_eq_right a]
    have r0 := rr_pos
    have c : be z+be z' ≤ rr+1.2*rr := by
      rcases Nat.even_or_odd z with d | d
      · exact add_le_add (be_even d.two_dvd (by omega)) (be_le (by omega))
      · rw [Nat.odd_iff] at d
        have := add_le_add (be_even (z := z') (by omega) (by omega)) (be_le (z := z) (by omega))
        linarith
    rw [ph,ph,ph,b']; linarith
  | M s b =>
    simp only [nx]
    rw [Ph_nz,Ph_nz]
    simp only [Ph]
    cases b <;> simp only [Bool.xor_false,Bool.xor_true,Bool.not_false,Bool.not_true] <;> linarith

/-- Φ is at least 2/5 at every odd length, and at most 103. -/
theorem Ph_bd {q : Nd} (h : Vd q) : 0 ≤ Ph q ∧ Ph q ≤ 103 ∧ (¬2 ∣ le q → 2/5 ≤ Ph q) := by
  have r0 := rr_bd
  cases q with
  | E s =>
    obtain ⟨a,b⟩ := h
    exact ⟨ph_nonneg s,(ph_le (by omega)).trans (by norm_num),fun c => absurd a c⟩
  | O s =>
    obtain ⟨a,b⟩ := h
    refine ⟨ph_nonneg s,(ph_le (by omega)).trans (by norm_num),fun _ => ?_⟩
    have := ww_nonneg s
    show 2/5 ≤ ph s
    rw [ph,be,ite_eq_right a]; linarith
  | M s b =>
    obtain ⟨a,b0⟩ := h
    have n0 := ph_nonneg (zz s false)
    have n1 := ph_nonneg (zz s true)
    have l0 := ph_le (z := zz s false) (by have := (zz_big a b0 false).2; omega)
    have l1 := ph_le (z := zz s true) (by have := (zz_big a b0 true).2; omega)
    simp only [Ph]
    refine ⟨by positivity,by linarith,fun c => ?_⟩
    obtain ⟨-,-,-,-,r5⟩ := rules_ok a b0
    have key : ∀ z, ¬2 ∣ z → 1.2*rr ≤ ph z := fun z hz => by
      have := ww_nonneg z
      rw [ph,be,ite_eq_right hz]; linarith
    by_cases d : 2 ∣ zz s false
    · have := key _ ((r5 c false).1 d)
      rw [Bool.not_false] at this; linarith
    · have := key _ d
      linarith

end Kol.Ev
#print axioms Kol.Ev.nx_ok
#print axioms Kol.Ev.Ph_step
#print axioms Kol.Ev.Ph_bd
