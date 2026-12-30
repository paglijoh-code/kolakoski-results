import SrTree
import EvRunA
import EvRunB
import EvRunC
import EvRunD
import EvRunE

/-!
# structure/even-spreading, Theorem 9: what the checks of the automaton prove

The function t with the rules (13) for all strings of length at least 2 and the top t(∅) = 1,
O₁ = {1, 2}, O₂ = {12, 21} is the output of an automaton with 979 states. The kernel checks that the
rules hold in all reachable tuples, that an absorbing state with output 0 can be reached from every
state in 10 steps, and the inequalities for the quotient.
-/

namespace Kol.Ev
open Nine

attribute [local irreducible] T G Y V0 V10 V20 V30 V40 V50 V60 V70 V80 V90 V100 V101

/-! ### Reading the checks -/

namespace Nine

lemma andB_iff {a b : Bool} : andB a b = true ↔ a = true ∧ b = true := by cases a <;> cases b <;> decide
lemma beqB_iff {a b : Bool} : beqB a b = true ↔ a = b := by cases a <;> cases b <;> decide
lemma xorB_eq (a b : Bool) : xorB a b = (a ^^ b) := by cases a <;> cases b <;> rfl
lemma andB_eq (a b : Bool) : andB a b = (a && b) := by cases a <;> cases b <;> rfl
lemma beq_iff {a b : ℕ} : Nat.beq a b = true ↔ a = b := ⟨Nat.eq_of_beq_eq_true,fun h => h ▸ Nat.beq_refl a⟩
lemma blt_iff {a b : ℕ} : Nat.blt a b = true ↔ a < b := by
  rw [Nat.blt,Nat.ble_eq]; rfl

lemma allB_iff {f : ℕ → Bool} {n : ℕ} : ∀ {a}, allB f a n = true ↔ ∀ i, a ≤ i → i < a+n → f i = true := by
  induction n with
  | zero => intro a; exact ⟨fun _ i h1 h2 => by omega,fun _ => rfl⟩
  | succ n ih =>
    intro a
    rw [allB]
    cases h : f a
    · simp only [Bool.cond_false,Bool.false_eq_true,false_iff]
      intro g; have := g a le_rfl (by omega); rw [h] at this; simp at this
    · simp only [Bool.cond_true]
      rw [ih]
      constructor
      · intro g i h1 h2
        rcases Nat.eq_or_lt_of_le h1 with e | e
        · rwa [← e]
        · exact g i e (by omega)
      · exact fun g i h1 h2 => g i (by omega) (by omega)

lemma isT_iff {e w u v : ℕ} {f : Bool} {l : ℕ} {d : Bool} : isT e w u v f l d = true ↔
    fd e 0 10 = w ∧ fd e 10 10 = u ∧ fd e 20 10 = v ∧ Nat.beq (fd e 30 1) 1 = f ∧ fd e 31 2 = l ∧
      Nat.beq (fd e 33 1) 1 = d := by
  simp only [isT,andB_iff,beqB_iff,beq_iff]

/-- The tuple number i. -/
def en (i : ℕ) : ℕ := lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)

lemma tup_all (i : ℕ) (hi : i < cnt) : okT T en cnt i = true := by
  have hc : cnt = 79582 := rfl
  rw [hc] at hi
  have g0 : 0 ≤ i := Nat.zero_le i
  rcases lt_or_ge i 1024 with h | g1
  · exact allB_iff.1 tup0 i g0 h
  rcases lt_or_ge i 2048 with h | g2
  · exact allB_iff.1 tup1 i g1 h
  rcases lt_or_ge i 3072 with h | g3
  · exact allB_iff.1 tup2 i g2 h
  rcases lt_or_ge i 4096 with h | g4
  · exact allB_iff.1 tup3 i g3 h
  rcases lt_or_ge i 5120 with h | g5
  · exact allB_iff.1 tup4 i g4 h
  rcases lt_or_ge i 6144 with h | g6
  · exact allB_iff.1 tup5 i g5 h
  rcases lt_or_ge i 7168 with h | g7
  · exact allB_iff.1 tup6 i g6 h
  rcases lt_or_ge i 8192 with h | g8
  · exact allB_iff.1 tup7 i g7 h
  rcases lt_or_ge i 9216 with h | g9
  · exact allB_iff.1 tup8 i g8 h
  rcases lt_or_ge i 10240 with h | g10
  · exact allB_iff.1 tup9 i g9 h
  rcases lt_or_ge i 11264 with h | g11
  · exact allB_iff.1 tup10 i g10 h
  rcases lt_or_ge i 12288 with h | g12
  · exact allB_iff.1 tup11 i g11 h
  rcases lt_or_ge i 13312 with h | g13
  · exact allB_iff.1 tup12 i g12 h
  rcases lt_or_ge i 14336 with h | g14
  · exact allB_iff.1 tup13 i g13 h
  rcases lt_or_ge i 15360 with h | g15
  · exact allB_iff.1 tup14 i g14 h
  rcases lt_or_ge i 16384 with h | g16
  · exact allB_iff.1 tup15 i g15 h
  rcases lt_or_ge i 17408 with h | g17
  · exact allB_iff.1 tup16 i g16 h
  rcases lt_or_ge i 18432 with h | g18
  · exact allB_iff.1 tup17 i g17 h
  rcases lt_or_ge i 19456 with h | g19
  · exact allB_iff.1 tup18 i g18 h
  rcases lt_or_ge i 20480 with h | g20
  · exact allB_iff.1 tup19 i g19 h
  rcases lt_or_ge i 21504 with h | g21
  · exact allB_iff.1 tup20 i g20 h
  rcases lt_or_ge i 22528 with h | g22
  · exact allB_iff.1 tup21 i g21 h
  rcases lt_or_ge i 23552 with h | g23
  · exact allB_iff.1 tup22 i g22 h
  rcases lt_or_ge i 24576 with h | g24
  · exact allB_iff.1 tup23 i g23 h
  rcases lt_or_ge i 25600 with h | g25
  · exact allB_iff.1 tup24 i g24 h
  rcases lt_or_ge i 26624 with h | g26
  · exact allB_iff.1 tup25 i g25 h
  rcases lt_or_ge i 27648 with h | g27
  · exact allB_iff.1 tup26 i g26 h
  rcases lt_or_ge i 28672 with h | g28
  · exact allB_iff.1 tup27 i g27 h
  rcases lt_or_ge i 29696 with h | g29
  · exact allB_iff.1 tup28 i g28 h
  rcases lt_or_ge i 30720 with h | g30
  · exact allB_iff.1 tup29 i g29 h
  rcases lt_or_ge i 31744 with h | g31
  · exact allB_iff.1 tup30 i g30 h
  rcases lt_or_ge i 32768 with h | g32
  · exact allB_iff.1 tup31 i g31 h
  rcases lt_or_ge i 33792 with h | g33
  · exact allB_iff.1 tup32 i g32 h
  rcases lt_or_ge i 34816 with h | g34
  · exact allB_iff.1 tup33 i g33 h
  rcases lt_or_ge i 35840 with h | g35
  · exact allB_iff.1 tup34 i g34 h
  rcases lt_or_ge i 36864 with h | g36
  · exact allB_iff.1 tup35 i g35 h
  rcases lt_or_ge i 37888 with h | g37
  · exact allB_iff.1 tup36 i g36 h
  rcases lt_or_ge i 38912 with h | g38
  · exact allB_iff.1 tup37 i g37 h
  rcases lt_or_ge i 39936 with h | g39
  · exact allB_iff.1 tup38 i g38 h
  rcases lt_or_ge i 40960 with h | g40
  · exact allB_iff.1 tup39 i g39 h
  rcases lt_or_ge i 41984 with h | g41
  · exact allB_iff.1 tup40 i g40 h
  rcases lt_or_ge i 43008 with h | g42
  · exact allB_iff.1 tup41 i g41 h
  rcases lt_or_ge i 44032 with h | g43
  · exact allB_iff.1 tup42 i g42 h
  rcases lt_or_ge i 45056 with h | g44
  · exact allB_iff.1 tup43 i g43 h
  rcases lt_or_ge i 46080 with h | g45
  · exact allB_iff.1 tup44 i g44 h
  rcases lt_or_ge i 47104 with h | g46
  · exact allB_iff.1 tup45 i g45 h
  rcases lt_or_ge i 48128 with h | g47
  · exact allB_iff.1 tup46 i g46 h
  rcases lt_or_ge i 49152 with h | g48
  · exact allB_iff.1 tup47 i g47 h
  rcases lt_or_ge i 50176 with h | g49
  · exact allB_iff.1 tup48 i g48 h
  rcases lt_or_ge i 51200 with h | g50
  · exact allB_iff.1 tup49 i g49 h
  rcases lt_or_ge i 52224 with h | g51
  · exact allB_iff.1 tup50 i g50 h
  rcases lt_or_ge i 53248 with h | g52
  · exact allB_iff.1 tup51 i g51 h
  rcases lt_or_ge i 54272 with h | g53
  · exact allB_iff.1 tup52 i g52 h
  rcases lt_or_ge i 55296 with h | g54
  · exact allB_iff.1 tup53 i g53 h
  rcases lt_or_ge i 56320 with h | g55
  · exact allB_iff.1 tup54 i g54 h
  rcases lt_or_ge i 57344 with h | g56
  · exact allB_iff.1 tup55 i g55 h
  rcases lt_or_ge i 58368 with h | g57
  · exact allB_iff.1 tup56 i g56 h
  rcases lt_or_ge i 59392 with h | g58
  · exact allB_iff.1 tup57 i g57 h
  rcases lt_or_ge i 60416 with h | g59
  · exact allB_iff.1 tup58 i g58 h
  rcases lt_or_ge i 61440 with h | g60
  · exact allB_iff.1 tup59 i g59 h
  rcases lt_or_ge i 62464 with h | g61
  · exact allB_iff.1 tup60 i g60 h
  rcases lt_or_ge i 63488 with h | g62
  · exact allB_iff.1 tup61 i g61 h
  rcases lt_or_ge i 64512 with h | g63
  · exact allB_iff.1 tup62 i g62 h
  rcases lt_or_ge i 65536 with h | g64
  · exact allB_iff.1 tup63 i g63 h
  rcases lt_or_ge i 66560 with h | g65
  · exact allB_iff.1 tup64 i g64 h
  rcases lt_or_ge i 67584 with h | g66
  · exact allB_iff.1 tup65 i g65 h
  rcases lt_or_ge i 68608 with h | g67
  · exact allB_iff.1 tup66 i g66 h
  rcases lt_or_ge i 69632 with h | g68
  · exact allB_iff.1 tup67 i g67 h
  rcases lt_or_ge i 70656 with h | g69
  · exact allB_iff.1 tup68 i g68 h
  rcases lt_or_ge i 71680 with h | g70
  · exact allB_iff.1 tup69 i g69 h
  rcases lt_or_ge i 72704 with h | g71
  · exact allB_iff.1 tup70 i g70 h
  rcases lt_or_ge i 73728 with h | g72
  · exact allB_iff.1 tup71 i g71 h
  rcases lt_or_ge i 74752 with h | g73
  · exact allB_iff.1 tup72 i g72 h
  rcases lt_or_ge i 75776 with h | g74
  · exact allB_iff.1 tup73 i g73 h
  rcases lt_or_ge i 76800 with h | g75
  · exact allB_iff.1 tup74 i g74 h
  rcases lt_or_ge i 77824 with h | g76
  · exact allB_iff.1 tup75 i g75 h
  rcases lt_or_ge i 78848 with h | g77
  · exact allB_iff.1 tup76 i g76 h
  exact allB_iff.1 tup77 i g77 hi

end Nine

/-! ### The automaton -/

/-- The state after a string. -/
def rn (z : List Bool) : ℕ := z.foldl (fun s c => nx T c s) 0
/-- The output t′. -/
def au (z : List Bool) : Bool := out T (rn z)

lemma rn_snoc (z : List Bool) (c : Bool) : rn (z++[c]) = nx T c (rn z) := by simp [rn]

/-- Whether A_t changes the colour after z. -/
def flp (z : List Bool) : Bool := decide (z ≠ []) && au z.dropLast

/-- Every string leads to a tuple of the list. -/
lemma tuple {F : List Bool → List Bool} (F0 : F [] = [])
    (F1 : ∀ z c, F (z++[c]) = F z++[c ^^ flp z]) (d : Bool) (z : List Bool) :
    ∃ i < Nine.cnt, isT (en i) (rn (d::z)) (rn z) (rn (F z))
    (flp z) (min z.length 2) d = true := by
  induction z using List.reverseRecOn with
  | nil =>
    rw [F0]
    cases d
    · exact ⟨0,by decide,by decide +kernel⟩
    · exact ⟨1,by decide,by decide +kernel⟩
  | append_singleton z c ih =>
    obtain ⟨i,hi,h⟩ := ih
    have o := tup_all i hi
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := isT_iff.1 h
    simp only [okT,h1,h2,h3,h4,h5,h6,andB_iff,blt_iff] at o
    have e1 : rn (d::(z++[c])) = nx T c (rn (d::z)) := rn_snoc (d::z) c
    have e2 : rn (F (z++[c])) = nx T (xorB c (flp z)) (rn (F z)) := by
      rw [F1,rn_snoc,xorB_eq]
    have e3 : flp (z++[c]) = out T (rn z) := by simp [flp,au]
    have e4 : min (z++[c]).length 2 = up2 (min z.length 2) := by
      rw [List.length_append,List.length_singleton]
      rcases z.length with _ | n
      · rfl
      · have : min (n+1) 2 = min n 1+1 := by omega
        rw [this,up2]; omega
    rw [e1,e2,e3,e4,rn_snoc]
    cases c
    · exact ⟨_,o.2.1⟩
    · exact ⟨_,o.2.2⟩

/-- t′ satisfies (13) for all strings of length at least 2. -/
theorem au_key {F : List Bool → List Bool} (F0 : F [] = [])
    (F1 : ∀ z c, F (z++[c]) = F z++[c ^^ flp z]) {z : List Bool} (hz : 2 ≤ z.length) (d : Bool) :
    au (d::z) = (au z ^^ (d && au (F z))) := by
    obtain ⟨i,hi,h⟩ := tuple F0 F1 d z
    have o := tup_all i hi
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := isT_iff.1 h
    simp only [okT,h1,h2,h3,h4,h5,h6,andB_iff] at o
    have a := o.1
    rw [show min z.length 2 = 2 by omega,show Nat.beq 2 2 = true from rfl,Bool.cond_true,beqB_iff,xorB_eq,
      andB_eq] at a
    exact a

/-- The top of Theorem 9: t(∅) = 1, O₁ = {1, 2}, O₂ = {12, 21}. -/
def deadTop : List Bool → Bool
  | [] => true
  | [_] => true
  | [a,b] => a ^^ b
  | _ => false

lemma au_top : ∀ v : List Bool, v.length ≤ 2 → au v = deadTop v := by
  intro v hv
  match v, hv with
  | [], _ => decide +kernel
  | [a], _ => cases a <;> decide +kernel
  | [a,b], _ => cases a <;> cases b <;> decide +kernel

/-! ### Counting -/

/-- The number of strings of length n that lead from the state s to the output 1. -/
def wn : ℕ → ℕ → ℕ
  | 0, s => cond (out T s) 1 0
  | n+1, s => wn n (nx T false s)+wn n (nx T true s)

lemma nx_lt {s : ℕ} (hs : s < 979) (c : Bool) : nx T c s < 979 := by
  have := andB_iff.1 (allB_iff.1 rng s (Nat.zero_le _) (by omega))
  cases c
  · exact blt_iff.1 this.1
  · exact blt_iff.1 this.2

/-- The share of odd values at the strings of length n, from the state s. -/
lemma share (n : ℕ) : ∀ s, Sr.pr n (fun z => out T (z.foldl (fun s c => nx T c s) s) = true) =
    (wn n s:ℝ)/2^n := by
  induction n with
  | zero => intro s; rw [Sr.pr_zero]; cases h : out T s <;> simp [wn,h]
  | succ n ih =>
    intro s
    rw [Sr.pr_succ]
    simp only [List.foldl_cons]
    rw [ih,ih,wn,pow_succ]; push_cast; field_simp

lemma wn_le (n : ℕ) : ∀ s, wn n s ≤ 2^n := by
  induction n with
  | zero => intro s; rw [wn]; cases out T s <;> simp
  | succ n ih => intro s; rw [wn,pow_succ]; have := ih (nx T false s); have := ih (nx T true s); omega

lemma sink_wn (n : ℕ) : wn n 50 = 0 := by
  have h : out T 50 = false ∧ nx T false 50 = 50 ∧ nx T true 50 = 50 := by decide +kernel
  induction n with
  | zero => rw [wn,h.1]; rfl
  | succ n ih => rw [wn,h.2.1,h.2.2,ih]

lemma path_wn (n : ℕ) : ∀ k s, path T G k s = 50 → wn (n+k) s+2^n ≤ 2^(n+k) := by
  intro k
  induction k with
  | zero =>
    intro s h
    have : s = 50 := h
    rw [this,Nat.add_zero,sink_wn]; omega
  | succ k ih =>
    intro s h
    have a := ih _ h
    show wn (n+k) _+wn (n+k) _+2^n ≤ 2^(n+k+1)
    rw [pow_succ]
    cases hb : Nat.beq (lk G 1 s) 1
    · rw [hb] at a; have := wn_le (n+k) (nx T true s); omega
    · rw [hb] at a; have := wn_le (n+k) (nx T false s); omega

/-- In ten steps a part 2^{−10} of the strings reaches the absorbing state. -/
lemma ten {n C : ℕ} (hC : ∀ s < 979, wn n s ≤ C) : ∀ s < 979, wn (n+10) s ≤ 1023*C := by
  have g : ∀ k s, s < 979 → path T G k s = 50 → wn (n+k) s+C ≤ 2^k*C := by
    intro k
    induction k with
    | zero =>
      intro s _ h
      have : s = 50 := h
      rw [this,Nat.add_zero,sink_wn]; omega
    | succ k ih =>
      intro s hs h
      have a := ih _ (nx_lt hs _) h
      have b : ∀ k s, s < 979 → wn (n+k) s ≤ 2^k*C := by
        intro k
        induction k with
        | zero => intro s hs; simpa using hC s hs
        | succ k ih =>
          intro s hs
          show wn (n+k) _+wn (n+k) _ ≤ _
          rw [pow_succ]
          have := ih _ (nx_lt hs false); have := ih _ (nx_lt hs true)
          nlinarith
      show wn (n+k) _+wn (n+k) _+C ≤ 2^(k+1)*C
      rw [pow_succ]
      cases hb : Nat.beq (lk G 1 s) 1
      · rw [hb] at a; have := b k (nx T true s) (nx_lt hs true); nlinarith
      · rw [hb] at a; have := b k (nx T false s) (nx_lt hs false); nlinarith
  intro s hs
  have := g 10 s hs (beq_iff.1 (allB_iff.1 dead s (Nat.zero_le _) (by omega)))
  omega

lemma decay (m r : ℕ) : ∀ s < 979, wn (r+10*m) s ≤ 1023^m*2^r := by
  induction m with
  | zero => intro s _; simpa using wn_le r s
  | succ m ih =>
    intro s hs
    have := ten ih s hs
    rw [show r+10*(m+1) = r+10*m+10 by omega,pow_succ]; linarith

/-! ### The vectors w_n -/

lemma bld_spec {b : ℕ} {f : ℕ → ℕ} : ∀ {n}, (∀ i < n, f i < 2^b) →
    bld b f n < 2^(b*n) ∧ ∀ i < n, lk (bld b f n) b i = f i := by
  intro n
  induction n with
  | zero => exact fun _ => ⟨by simp [bld],fun i hi => by omega⟩
  | succ n ih =>
    intro h
    obtain ⟨a,c⟩ := ih fun i hi => h i (by omega)
    have hn := h n (by omega)
    have e : bld b f (n+1) = bld b f n+f n*2^(b*n) := rfl
    have lk' : ∀ N i, lk N b i = N/2^(b*i)%2^b := fun N i => by
      show Nat.shiftRight N (b*i)%2^b = _
      rw [← Nat.shiftRight_eq_div_pow]; rfl
    refine ⟨?_,fun i hi => ?_⟩
    · rw [e,Nat.mul_succ,pow_add]
      have := Nat.two_pow_pos (b*n)
      nlinarith
    · rw [lk',e]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with q | rfl
      · rw [← c i q,lk']
        have s : 2^(b*n) = 2^(b*i)*(2^b*2^(b*(n-i-1))) := by
          rw [← pow_add,← pow_add]; congr 1
          have : n = i+1+(n-i-1) := by omega
          conv_lhs => rw [this]
          ring
        rw [s,show f n*(2^(b*i)*(2^b*2^(b*(n-i-1)))) = 2^(b*i)*(2^b*(2^(b*(n-i-1))*f n)) by ring,
          Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.add_mul_mod_self_left]
      · rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt a,zero_add,
          Nat.mod_eq_of_lt hn]

/-- V holds the numbers w_n. -/
def Hol (n V : ℕ) : Prop := ∀ s < 979, lk V 128 s = wn n s

lemma itr_succ (T m k V : ℕ) : itr T m (k+1) V = itr T m k (stp T m V) := rfl
lemma itr_zero (T m V : ℕ) : itr T m 0 V = V := rfl
lemma stp_eq (T m V : ℕ) : stp T m V =
    bld 128 (fun i => Nat.add (lk V 128 (nx T false i)) (lk V 128 (nx T true i))) m := rfl
lemma add_eq (a b : ℕ) : Nat.add a b = a+b := rfl
lemma wn_succ (n s : ℕ) : wn (n+1) s = wn n (nx T false s)+wn n (nx T true s) := rfl

lemma hol_itr : ∀ {k n V : ℕ}, n+k < 128 → Hol n V → Hol (n+k) (itr T 979 k V) := by
  intro k
  induction k with
  | zero => intro n V _ h; rw [itr_zero]; exact h
  | succ k ih =>
    intro n V hn h
    have : Hol (n+1) (stp T 979 V) := fun s hs => by
      have e : ∀ i < 979, Nat.add (lk V 128 (nx T false i)) (lk V 128 (nx T true i)) = wn (n+1) i :=
        fun i hi => by
          rw [h _ (nx_lt hi _),h _ (nx_lt hi _),add_eq,wn_succ]
      rw [stp_eq]
      refine ((bld_spec fun i hi => ?_).2 s hs).trans (e s hs)
      rw [e i hi]
      exact (wn_le _ _).trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
    have := ih (n := n+1) (by omega) this
    rw [show n+1+k = n+(k+1) by omega] at this
    rw [itr_succ]; exact this

lemma hol_step {k n V V' : ℕ} (hn : n+k < 128) (h : Hol n V)
    (e : Nat.beq (itr T 979 k V) V' = true) : Hol (n+k) V' := by
  rw [← beq_iff.1 e]; exact hol_itr hn h

lemma hol_last : Hol 100 V100 ∧ Hol 101 V101 := by
  have h0 : Hol 0 V0 := fun s hs => beq_iff.1 (allB_iff.1 ini s (Nat.zero_le _) (by omega))
  have h10 : Hol 10 V10 := hol_step (n := 0) (k := 10) (by norm_num) h0 st10
  have h20 : Hol 20 V20 := hol_step (n := 10) (k := 10) (by norm_num) h10 st20
  have h30 : Hol 30 V30 := hol_step (n := 20) (k := 10) (by norm_num) h20 st30
  have h40 : Hol 40 V40 := hol_step (n := 30) (k := 10) (by norm_num) h30 st40
  have h50 : Hol 50 V50 := hol_step (n := 40) (k := 10) (by norm_num) h40 st50
  have h60 : Hol 60 V60 := hol_step (n := 50) (k := 10) (by norm_num) h50 st60
  have h70 : Hol 70 V70 := hol_step (n := 60) (k := 10) (by norm_num) h60 st70
  have h80 : Hol 80 V80 := hol_step (n := 70) (k := 10) (by norm_num) h70 st80
  have h90 : Hol 90 V90 := hol_step (n := 80) (k := 10) (by norm_num) h80 st90
  have h100 : Hol 100 V100 := hol_step (n := 90) (k := 10) (by norm_num) h90 st100
  exact ⟨h100,hol_step (n := 100) (k := 1) (by norm_num) h100 st101⟩

/-- The two inequalities pass from n = 100 to all larger n. -/
lemma quot (n : ℕ) : ∀ s < 979, 1977662319362*wn (100+n) s ≤ 1000000000000*wn (100+n+1) s ∧
    1000000000000*wn (100+n+1) s ≤ 1977662319364*wn (100+n) s := by
  induction n with
  | zero =>
    intro s hs
    have := andB_iff.1 (allB_iff.1 quo s (Nat.zero_le _) (by omega))
    rw [hol_last.1 s hs,hol_last.2 s hs] at this
    exact ⟨Nat.le_of_ble_eq_true this.1,Nat.le_of_ble_eq_true this.2⟩
  | succ n ih =>
    intro s hs
    have a := ih _ (nx_lt hs false)
    have b := ih _ (nx_lt hs true)
    have e : ∀ m, wn (m+1) s = wn m (nx T false s)+wn m (nx T true s) := fun _ => rfl
    rw [show 100+(n+1) = 100+n+1 by omega,e,e (100+n+1)]
    omega

lemma wn_pos (n : ℕ) : 0 < wn (100+n) 0 := by
  induction n with
  | zero =>
    have : Nat.blt 0 (lk V100 128 0) = true := by decide +kernel
    rw [Nat.add_zero,← hol_last.1 0 (by norm_num)]; exact blt_iff.1 this
  | succ n ih =>
    have := (quot n 0 (by norm_num)).1
    show 0 < wn (100+n+1) 0
    omega

end Kol.Ev
