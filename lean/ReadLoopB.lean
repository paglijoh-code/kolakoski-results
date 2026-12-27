import ReadLoop

/-! relaxed-reading-loop: the infinite path. The loop is read again and again; every read from the
third on takes a token already written, with the right label, and no token is taken twice. -/
namespace Kol.Loop
open List Kol.DB

/-! Marks and windows. -/
/-- All words of length n. -/
def words : ℕ → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

lemma mem_words : ∀ w : List Bool, w ∈ words w.length
  | [] => by simp [words]
  | a :: w => by
    have := mem_words w
    cases a <;> simp [words,this]

/-- The finite smoothness test. -/
def ok (w : List Bool) : Prop := ∃ K ∈ range 5, Dw^[K] w = [] ∧
  ∀ k ∈ range K, ∀ n ∈ rl (Dw^[k] w), n ≤ 2
instance (w : List Bool) : Decidable (ok w) := by unfold ok; infer_instance

lemma ok.smooth {w : List Bool} (h : ok w) : Smooth w := by
  obtain ⟨K,-,e,q⟩ := h
  exact smooth_of_iter K e fun k hk => q k (mem_range.2 hk)

theorem omitted_smooth : Smooth W := ok.smooth (by decide +kernel)

lemma marks_aux : ∀ m ∈ range 7, ∀ w ∈ words m, w <:+: R.take 25 ∨
    ∃ k ∈ range 5, ∃ n ∈ rl (Dw^[k] w), 2 < n := by decide +kernel

/-- Every smooth word of length at most six occurs in the first 25 letters read. -/
theorem marks (w : List Bool) (l : w.length ≤ 6) (h : Smooth w) : w <:+: R.take 25 := by
  rcases marks_aux w.length (mem_range.2 (by omega)) w (mem_words w) with q | ⟨k,-,n,hn,q⟩
  · exact q
  · exact absurd (h k n hn) (by omega)

/-- After the second traversal the control is back and the inventory has grown by the stated
tokens; also the inventories at cuts 53 and 65. -/
theorem covering : inv 87 = inv 53+cred 99 117 ∧ inv 53 = cred 53 79 ∧ inv 65 = cred 65 98 ∧
    (R.take 53).drop 47 = R.drop 81 ∧ (Y.take 79).drop 73 = Y.drop 125 ∧
    (53 : ℕ).bodd = (87 : ℕ).bodd ∧ (79 : ℕ).bodd = (131 : ℕ).bodd := by decide +kernel

/-! The infinite streams, sites numbered from 1. -/
def Rs (i : ℕ) : Bool := R.getD (if i < 54 then i-1 else 53+(i-54)%34) false
def Ys (j : ℕ) : Bool := Y.getD (if j < 80 then j-1 else 79+(j-80)%52) false
/-- The label at site j. -/
def Lab (S : ℕ → Bool) (j : ℕ) : Bool × List (Option Bool) :=
  (j.bodd,(range 7).map fun i => if i < j then some (S (j-i)) else none)
/-- The number of letters written after n reads. -/
def len : ℕ → ℕ
  | 0 => 0
  | n+1 => len n+val (Rs (n+1))
/-- The site whose token read i takes. -/
def tok (i : ℕ) : ℕ := if i < 66 then i else if i < 88 then i+12 else i+30+18*((i-88)/34)
def win (S : ℕ → Bool) (j : ℕ) : List Bool := (range 7).map fun i => S (j-6+i)

lemma Rs_per {i : ℕ} (h : 54 ≤ i) : Rs (i+34) = Rs i := by
  unfold Rs
  rw [ite_eq_right (by omega),ite_eq_right (by omega),show (i+34-54)%34 = (i-54)%34 by omega]

lemma Ys_per {i : ℕ} (h : 80 ≤ i) : Ys (i+52) = Ys i := by
  unfold Ys
  rw [ite_eq_right (by omega),ite_eq_right (by omega),show (i+52-80)%52 = (i-80)%52 by omega]

lemma len_per {n : ℕ} (h : 53 ≤ n) : len (n+34) = len n+52 := by
  induction n, h using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    rw [show n+1+34 = (n+34)+1 by omega,len,ih,show n+34+1 = n+1+34 by omega,
      Rs_per (by omega),len]
    omega

lemma Lab_per {S : ℕ → Bool} {a p j : ℕ} (h : ∀ i, a ≤ i → S (i+p) = S i) (e : p.bodd = false)
    (hj : a+6 ≤ j) (a7 : 1 ≤ a) : Lab S (j+p) = Lab S j := by
  unfold Lab
  rw [Nat.bodd_add,e,Bool.xor_false]
  congr 1
  refine map_congr_left fun i hi => ?_
  have := mem_range.1 hi
  rw [ite_eq_left (by omega),ite_eq_left (by omega),show j+p-i = j-i+p by omega,h _ (by omega)]

lemma win_per {S : ℕ → Bool} {a p j : ℕ} (h : ∀ i, a ≤ i → S (i+p) = S i) (hj : a+6 ≤ j) :
    win S (j+p) = win S j := by
  unfold win
  refine map_congr_left fun i _ => ?_
  rw [show j+p-6+i = j-6+i+p by omega,h _ (by omega)]

lemma climb {Q : ℕ → Prop} {a p : ℕ} (p0 : 0 < p) (h : ∀ n ∈ range (a+p), Q n)
    (s : ∀ n, a ≤ n → Q n → Q (n+p)) (n : ℕ) : Q n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n (a+p) with l | l
    · exact h n (mem_range.2 l)
    · have := s (n-p) (by omega) (ih (n-p) (by omega))
      rwa [Nat.sub_add_cancel (by omega)] at this

/-- The written stream lists the runs of the read stream: the run for read n+1 has length Rs (n+1)
and is a 1 for odd n+1, a 2 for even n+1. -/
theorem expands (n : ℕ) : E false ((range n).map fun i => Rs (i+1)) =
    (range (len n)).map fun j => Ys (j+1) := by
  have run : ∀ n, Ys (len n+1) = n.bodd ∧ (Rs (n+1) = true → Ys (len n+2) = n.bodd) := by
    refine climb (a := 79) (p := 34) (by decide) (by decide +kernel) fun n hn q => ?_
    have l : 79 ≤ len n := by
      have mono : ∀ m, m ≤ len m := fun m => by
        induction m with
        | zero => exact le_rfl
        | succ m ih => rw [len]; have := Kol.val_pos (Rs (m+1)); omega
      exact hn.trans (mono n)
    rw [len_per (by omega),Nat.bodd_add,show n+34+1 = n+1+34 by omega,Rs_per (by omega),
      show len n+52+1 = len n+1+52 by omega,show len n+52+2 = len n+2+52 by omega,
      Ys_per (by omega),Ys_per (by omega)]
    simpa using q
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,b⟩ := run n
    rw [range_succ,map_append,E_append,ih,length_map,length_range,len]
    cases e : Rs (n+1)
    · simp [e,E,val,range_succ,a]
    · simp [e,E,val,range_succ,a,b e,replicate]

/-- No token is taken twice. -/
theorem tok_mono : StrictMono tok := strictMono_nat_of_lt_succ fun i => by
  unfold tok
  split_ifs <;> omega

/-- Read i takes a token with the label L(R,i) from a site already written and not part of the
prescribed beginning 12. -/
theorem tokens (i : ℕ) (hi : 3 ≤ i) : 3 ≤ tok i ∧ tok i ≤ len (i-1) ∧ Lab Rs i = Lab Ys (tok i) := by
  revert hi
  refine climb (Q := fun i => 3 ≤ i → 3 ≤ tok i ∧ tok i ≤ len (i-1) ∧ Lab Rs i = Lab Ys (tok i))
    (a := 88) (p := 34) (by decide) (by decide +kernel) (fun i hi q _ => ?_) i
  obtain ⟨a,b,c⟩ := q (by omega)
  have t : tok (i+34) = tok i+52 := by
    unfold tok
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega)]
    omega
  have big : 86 ≤ tok i := by
    unfold tok
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    omega
  rw [t,show i+34-1 = i-1+34 by omega,len_per (by omega),
    Lab_per (a := 54) (fun _ => Rs_per) rfl (by omega) (by decide),
    Lab_per (a := 80) (fun _ => Ys_per) rfl big (by decide)]
  exact ⟨by omega,by omega,c⟩

/-- Neither stream contains a nonsmooth seven-letter window or the word 2212212. -/
theorem windows (j : ℕ) (hj : 7 ≤ j) : (Smooth (win Rs j) ∧ win Rs j ≠ W) ∧
    Smooth (win Ys j) ∧ win Ys j ≠ W := by
  have r : ∀ j, 7 ≤ j → ok (win Rs j) ∧ win Rs j ≠ W := by
    refine climb (a := 60) (p := 34) (by decide) (by decide +kernel) fun i hi q _ => ?_
    rw [win_per (a := 54) (fun _ => Rs_per) hi]
    exact q (by omega)
  have y : ∀ j, 7 ≤ j → ok (win Ys j) ∧ win Ys j ≠ W := by
    refine climb (a := 86) (p := 52) (by decide) (by decide +kernel) fun i hi q _ => ?_
    rw [win_per (a := 80) (fun _ => Ys_per) hi]
    exact q (by omega)
  exact ⟨⟨(r j hj).1.smooth,(r j hj).2⟩,(y j hj).1.smooth,(y j hj).2⟩

/-- The streams of the table are the beginnings of the infinite ones. -/
theorem table : (range 87).map (fun i => Rs (i+1)) = R ∧ (range 131).map (fun i => Ys (i+1)) = Y := by
  decide +kernel

/-- K contains the omitted word at sites 231–237. -/
theorem in_K : seg 230 237 = W := by decide +kernel

end Kol.Loop
#print axioms Kol.Loop.written
#print axioms Kol.Loop.access
#print axioms Kol.Loop.marks
#print axioms Kol.Loop.covering
#print axioms Kol.Loop.expands
#print axioms Kol.Loop.tokens
#print axioms Kol.Loop.windows
#print axioms Kol.Loop.in_K
