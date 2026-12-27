import MixForce

/-! mixed-alphabets, Theorems 4(a) and 5: the way down from a cut, words B_D in every element
of X, and the uniform bound for their distance. -/
namespace Kol.MF
open Function Kol.MA Filter
variable {b D l : ℕ} {r : ℕ → ℤ → ℕ} {c : ℕ → ℤ → ℤ} {z : ℤ → ℕ} {p : ℤ}

/-- The place of the lowest row that comes from the place P of the row l. -/
def dn (c : ℕ → ℤ → ℤ) : ℕ → ℤ → ℤ
  | 0, P => P
  | l+1, P => dn c l (c l P)

def bt (b n : ℕ) : ℕ := if n = b then 1 else 0

/-- The phase of the cut that comes from the place P of the row l. -/
def ph (b : ℕ) (r : ℕ → ℤ → ℕ) (c : ℕ → ℤ → ℤ) : ℕ → ℤ → ℕ
  | 0, _ => 0
  | l+1, P => bt b (r l (c l P))+2*ph b r c l (c l P)

lemma bt_le (b n : ℕ) : bt b n ≤ 1 := by unfold bt; split <;> omega

lemma ph_lt (l : ℕ) (P : ℤ) : ph b r c l P < 2^l := by
  induction l generalizing P with
  | zero => exact Nat.one_pos
  | succ l ih =>
    have := ih (c l P); have := bt_le b (r l (c l P))
    unfold ph; rw [pow_succ]; omega

lemma vl_eq (h : MA.Let b p.toNat) : vl b (decide (p.toNat = b)) = p.toNat := by
  unfold vl
  rcases h with h | h
  · split
    · rename_i w; exact (of_decide_eq_true w).symm
    · exact h.symm
  · rw [decide_eq_true h]; exact h.symm

/-- The phase after the next letter. -/
theorem ph_succ (_b1 : 1 < b) (h : Rows b r c) (l : ℕ) (P : ℤ) :
    ph b r c l (P+1) = gm b l (decide (r l P = b)) (ph b r c l P) := by
  induction l generalizing P with
  | zero => rfl
  | succ l ih =>
    have d := h.der l
    have V : vl b (decide (r (l+1) P = b)) = r (l+1) P := by
      have := vl_eq (b := b) (p := (r (l+1) P : ℤ)) (by rw [Int.toNat_natCast]; exact h.two _ _)
      rwa [Int.toNat_natCast] at this
    have it (n : ℕ) (hn : n ≤ r (l+1) P) : ph b r c l (c l P+n) =
        (gm b l (decide (r l (c l P) = b)))^[n] (ph b r c l (c l P)) := by
      induction n with
      | zero => rw [Nat.cast_zero,add_zero]; rfl
      | succ n im =>
        rw [Nat.cast_succ,← add_assoc,ih,d.run P n (by omega),im (by omega),
          iterate_succ_apply']
    have e := it _ le_rfl
    rw [← d.suc] at e
    have ne := d.ne P
    unfold ph gm
    rw [V,e]
    have a := h.two l (c l P)
    have a' := h.two l (c l (P+1))
    unfold bt
    by_cases w : r l (c l P) = b
    · rw [w] at ne ⊢
      rw [ite_eq_left rfl,ite_eq_right ne,ite_eq_right (by omega),decide_eq_true rfl,
        show (1+2*ph b r c l (c l P))/2 = ph b r c l (c l P) by omega,Nat.zero_add]
    · have w1 := a.resolve_right w
      rw [w1] at ne
      rw [ite_eq_right w,ite_eq_left (a'.resolve_left ne),ite_eq_left (by omega),
        decide_eq_false w,show (0+2*ph b r c l (c l P))/2 = ph b r c l (c l P) by omega]

/-- From a good state a way leads down to the phase b…b. -/
theorem good_down (b1 : 1 < b) (h : Rows b r c) (l : ℕ) (hl : D ≤ l) (P : ℤ)
    (g : Good b D l (decide (r l P = b)) (ph b r c l P)) : ∃ Q, ph b r c D Q = 2^D-1 := by
  induction l generalizing P with
  | zero =>
    obtain rfl : D = 0 := Nat.le_zero.mp hl
    exact ⟨P,rfl⟩
  | succ l ih =>
    unfold Good at g
    split at g
    · obtain ⟨u,rfl⟩ := g; exact ⟨P,u⟩
    have hl : D ≤ l := by omega
    have d := h.der l
    have V : vl b (decide (r (l+1) P = b)) = r (l+1) P := by
      have := vl_eq (b := b) (p := (r (l+1) P : ℤ)) (by rw [Int.toNat_natCast]; exact h.two _ _)
      rwa [Int.toNat_natCast] at this
    have it (n : ℕ) (hn : n ≤ r (l+1) P) : ph b r c l (c l P+n) =
        (gm b l (decide (r l (c l P) = b)))^[n] (ph b r c l (c l P)) := by
      induction n with
      | zero => rw [Nat.cast_zero,add_zero]; rfl
      | succ n im =>
        rw [Nat.cast_succ,← add_assoc,ph_succ b1 h,d.run P n (by omega),im (by omega),
          iterate_succ_apply']
    have a := h.two l (c l P)
    have hx : decide (ph b r c (l+1) P%2 = 1) = decide (r l (c l P) = b) ∧
        ph b r c (l+1) P/2 = ph b r c l (c l P) := by
      rw [show ph b r c (l+1) P = bt b (r l (c l P))+2*ph b r c l (c l P) from rfl]
      unfold bt
      by_cases w : r l (c l P) = b
      · rw [ite_eq_left w,decide_eq_true w]; exact ⟨decide_eq_true (by omega),by omega⟩
      · rw [ite_eq_right w,decide_eq_false w]; exact ⟨decide_eq_false (by omega),by omega⟩
    rw [hx.1,hx.2,V] at g
    rcases g with ⟨j,hj,g⟩ | g
    · refine ih hl (c l P+j) ?_
      rw [it j hj.le,d.run P j hj]; exact g
    · refine ih hl (c l (P+1)) ?_
      have e := it _ le_rfl
      rw [← d.suc] at e
      have ne := d.ne P
      rw [e]
      have : decide (r l (c l (P+1)) = b) = !decide (r l (c l P) = b) := by
        by_cases w : r l (c l P) = b
        · rw [decide_eq_true w,decide_eq_false (by rw [← w]; exact ne)]; rfl
        · rw [a.resolve_right w] at ne
          rw [decide_eq_false w,decide_eq_true ((h.two l _).resolve_left ne)]; rfl
      rw [this]; exact g

lemma ph_tail (l : ℕ) (P : ℤ) :
    dn c (l+1) P = c 0 (dn (fun i => c (i+1)) l P) ∧ ph b r c (l+1) P =
      ph b (fun i => r (i+1)) (fun i => c (i+1)) l P+2^l*bt b (r 0 (dn c (l+1) P)) := by
  induction l generalizing P with
  | zero =>
    refine ⟨rfl,?_⟩
    show bt b (r 0 (c 0 P))+2*0 = 0+2^0*bt b (r 0 (c 0 P))
    omega
  | succ l ih =>
    obtain ⟨u,v⟩ := ih (c (l+1) P)
    refine ⟨u,?_⟩
    rw [show ph b r c (l+1+1) P = bt b (r (l+1) (c (l+1) P))+2*ph b r c (l+1) (c (l+1) P) from rfl,v,
      show ph b (fun i => r (i+1)) (fun i => c (i+1)) (l+1) P = bt b (r (l+1) (c (l+1) P))+
        2*ph b (fun i => r (i+1)) (fun i => c (i+1)) l (c (l+1) P) from rfl,
      show dn c (l+1+1) P = dn c (l+1) (c (l+1) P) from rfl,pow_succ]
    ring

lemma cut_of (D : ℕ) : ∀ {r : ℕ → ℤ → ℕ} {c : ℕ → ℤ → ℤ} {P : ℤ}, ph b r c D P = 2^D-1 →
    Cut r c (List.replicate D b) (dn c D P) := by
  induction D with
  | zero => exact fun _ => trivial
  | succ D ih =>
    intro r c P h
    obtain ⟨u,v⟩ := ph_tail (b := b) (r := r) (c := c) D P
    have a := ph_lt (b := b) (r := fun i => r (i+1)) (c := fun i => c (i+1)) D P
    have p := Nat.one_le_two_pow (n := D)
    rw [h] at v
    have w : r 0 (dn c (D+1) P) = b := by
      by_contra w
      unfold bt at v
      rw [ite_eq_right w,pow_succ] at v
      omega
    unfold bt at v
    rw [ite_eq_left w,pow_succ] at v
    exact ⟨w,_,u.symm,ih (by omega)⟩

/-- If all states of some height are good, then B_D stands in every element of X. -/
theorem all_occ (b1 : 1 < b) (hl : D ≤ l) (h : All b D l) (hz : z ∈ XX b) :
    ∃ p, Occ (BB b D) z p := by
  obtain ⟨r,c,R,rfl⟩ := hz
  obtain ⟨Q,hQ⟩ := good_down b1 R l hl 0 (h _ _ (ph_lt _ _))
  exact ⟨_,(lemma_two b1 R D _).1.mp (cut_of D hQ)⟩

lemma three_spec (t n : ℕ) (h : three t n = true) : ∀ i < n,
    least (2*(t+i)) 10 3 (if (2*(t+i))%4 = 2 ∧ 2*(t+i) ≠ 2 then 6 else 8) = true := by
  induction n with
  | zero => exact fun i hi => absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    unfold three at h
    rw [Bool.and_eq_true] at h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with w | rfl
    · exact ih h.2 i w
    · exact h.1

lemma four_spec (t n : ℕ) (h : four t n = true) : ∀ i < n, ¬ (2*(t+i))%8 = 0 →
    least (2*(t+i)) 13 4 (if (2*(t+i))%4 = 2 ∧ 2*(t+i) ≠ 2 then 8 else 11) = true := by
  induction n with
  | zero => exact fun i hi => absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    unfold four at h
    rw [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_iff] at h
    intro i hi ne
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with w | rfl
    · exact ih h.2 i w ne
    · exact h.1.resolve_left ne

/-- l is the least height at which all states are good. -/
def Least (b D l : ℕ) : Prop := ∀ m, D ≤ m → (All b D m ↔ l ≤ m)

lemma least_of (hb : 0 < b) (h1 : D ≤ l) (h : All b D (l+1)) (h' : ¬ All b D l) :
    Least b D (l+1) := by
  intro m hm
  constructor
  · intro a
    by_contra! w
    apply h'
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ l by omega)
    clear h1 h h' w
    induction k with
    | zero => exact a
    | succ k ih => exact ih.up (by omega) hb
  · intro w
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le w
    clear w hm
    induction k with
    | zero => exact h
    | succ k ih => exact ih.up (by omega) hb

lemma least_run {s : ℕ} (hb : b < 2^s) (b0 : 0 < b) (h1 : D+1 ≤ l) (h : least b s D l = true) :
    Least b D (l+1) := by
  unfold least at h
  rw [Bool.and_eq_true,force_spec hb (by omega)] at h
  refine least_of b0 (by omega) h.1 fun a => ?_
  have := (force_spec hb (show D ≤ l-1 by omega)).mpr (by rw [show l-1+1 = l by omega]; exact a)
  rw [this] at h
  exact absurd h.2 (by decide)

/-- Every letter b is at most 2^(L+1) or has the same least height as such a letter. -/
lemma small {L : ℕ} (hl : l+1 ≤ L+1) (hD : D ≤ l) (b0 : 0 < b) (big : 2^L ≤ b)
    (h : Least (2^L+b%2^L) D (l+1)) : Least b D (l+1) := by
  have e : b ≡ 2^L+b%2^L [MOD 2^L] := by
    unfold Nat.ModEq; rw [Nat.add_mod_left,Nat.mod_mod]
  have g (m : ℕ) (hm : m ≤ L+1) := all_mod (D := D) e big (Nat.le_add_right _ _) hm
  refine least_of b0 hD ((g _ hl).mpr ((h _ (by omega)).mpr le_rfl)) fun a => ?_
  have := (h l hD).mp ((g l (by omega)).mp a)
  omega

/-- The least heights for the depth 3. -/
theorem heights_three (run : three 1 255 = true) (even : b%2 = 0) (b0 : 0 < b) :
    Least b 3 (if b%4 = 2 ∧ b ≠ 2 then 7 else 9) := by
  have key (b : ℕ) (even : b%2 = 0) (b0 : 0 < b) (hb : b < 512) :
      Least b 3 (if b%4 = 2 ∧ b ≠ 2 then 7 else 9) := by
    have := three_spec _ _ run (b/2-1) (by omega)
    rw [show 2*(1+(b/2-1)) = b by omega] at this
    split at this
    · rename_i w; rw [ite_eq_left w]; exact least_run (s := 10) (by omega) b0 (by omega) this
    · rename_i w; rw [ite_eq_right w]; exact least_run (s := 10) (by omega) b0 (by omega) this
  rcases Nat.lt_or_ge b 512 with hb | hb
  · exact key b even b0 hb
  · have := key (2^8+b%2^8) (by omega) (by omega) (by omega)
    by_cases w : b%4 = 2
    · rw [ite_eq_left ⟨by omega,by omega⟩] at this ⊢
      exact small (L := 8) (by omega) (by omega) b0 (by omega) this
    · rw [ite_eq_right (by omega)] at this ⊢
      exact small (L := 8) (by omega) (by omega) b0 (by omega) this

/-- The least heights for the depth 4. -/
theorem heights_four (run : four 1 2047 = true) (even : b%2 = 0) (b0 : 0 < b) (h8 : ¬ 8 ∣ b) :
    Least b 4 (if b%4 = 2 ∧ b ≠ 2 then 9 else 12) := by
  have key (b : ℕ) (even : b%2 = 0) (b0 : 0 < b) (h8 : ¬ b%8 = 0) (hb : b < 4096) :
      Least b 4 (if b%4 = 2 ∧ b ≠ 2 then 9 else 12) := by
    have := four_spec _ _ run (b/2-1) (by omega)
    rw [show 2*(1+(b/2-1)) = b by omega] at this
    have := this h8
    split at this
    · rename_i w; rw [ite_eq_left w]; exact least_run (s := 13) (by omega) b0 (by omega) this
    · rename_i w; rw [ite_eq_right w]; exact least_run (s := 13) (by omega) b0 (by omega) this
  rcases Nat.lt_or_ge b 4096 with hb | hb
  · exact key b even b0 (by omega) hb
  · have := key (2^11+b%2^11) (by omega) (by omega) (by omega) (by omega)
    by_cases w : b%4 = 2
    · rw [ite_eq_left ⟨by omega,by omega⟩] at this ⊢
      exact small (L := 11) (by omega) (by omega) b0 (by omega) this
    · rw [ite_eq_right (by omega)] at this ⊢
      exact small (L := 11) (by omega) (by omega) b0 (by omega) this

/-- A word that stands in every element of X stands in every window of some fixed length. -/
theorem uniform (b1 : 1 < b) {w : List ℕ} (h : ∀ z ∈ XX b, ∃ p, Occ w z p) :
    ∃ N : ℕ, ∀ z ∈ XX b, ∀ a : ℤ, ∃ p, a ≤ p ∧ p+w.length ≤ a+N ∧ Occ w z p := by
  by_contra! H
  choose y hy a ha using fun N : ℕ => H (2*N)
  choose r c hr e using hy
  choose R C hR e' bd using fun n => (hr n).norm b1 (a n+n)
  obtain ⟨r',c',H',l⟩ := lim_rows b1 (hyperfilter ℕ) hR bd
  obtain ⟨p,hp⟩ := h _ ⟨_,_,H',rfl⟩
  have big : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), p.natAbs+w.length ≤ n :=
    Nat.hyperfilter_le_atTop (eventually_ge_atTop _)
  have all : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      ∀ j ∈ Finset.range w.length, R n 0 (p+(j:ℕ)) = r' 0 (p+(j:ℕ)) :=
    (Filter.eventually_all_finset _).mpr fun j _ => l 0 _
  obtain ⟨n,f,g⟩ := (big.and all).exists
  refine ha n (a n+n+p) (by omega) (by push_cast; omega) fun i hi => ?_
  rw [hp i hi,← g i (Finset.mem_range.mpr hi),e',e,← add_assoc]

/-! The lengths. -/

lemma rep_eq (a n : ℕ) (l : List ℕ) : rep a n l = List.replicate n a ++ l := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    unfold rep
    rw [ih,List.replicate_succ',List.append_assoc]; rfl

lemma go_eq (b : ℕ) (w : List ℕ) (acc : List ℕ) (a : ℕ) : go b acc a w = (ex b a w).reverse ++ acc := by
  induction w generalizing acc a with
  | nil => rfl
  | cons n w ih =>
    unfold go ex
    rw [ih,rep_eq,List.reverse_append,List.reverse_replicate,List.append_assoc]; rfl

lemma rv_eq (acc l : List ℕ) : rv acc l = l.reverse ++ acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons x l ih => unfold rv; rw [ih,List.reverse_cons,List.append_assoc]; rfl

lemma words_eq (b a D : ℕ) : words b a D = Wd b (List.replicate D a) := by
  induction D with
  | zero => rfl
  | succ D ih =>
    unfold words
    rw [ih,rv_eq,go_eq,List.append_nil,List.append_nil,List.reverse_reverse]; rfl

lemma total_eq (s : ℕ) (l : List ℕ) : total s l = s+l.sum := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih => unfold total; rw [ih,List.sum_cons,Nat.add_assoc]

lemma len_eq (b a D : ℕ) : len b a D = (Wd b (List.replicate (D+1) a)).length := by
  unfold len
  rw [total_eq,words_eq,Nat.zero_add,List.replicate_succ]
  exact (length_ex _ _).symm

/-- Around B_D stands a beginning of κ. -/
lemma occ_kap (b1 : 1 < b) (D0 : 0 < D) (h : Occ (BB b D) z p) :
    ∀ i ≤ (RR b D).length, z (p+(LL b D).length-1+(i:ℕ)) = kap b i := by
  obtain ⟨a,a',-,-⟩ := lemma_two_b b1 D
  unfold BB at h
  obtain ⟨u,v⟩ := occ_append.mp h
  rw [List.length_reverse] at v
  have L : 0 < (LL b D).length := D0.trans_le (long_L b1 D)
  intro i hi
  cases i with
  | zero =>
    have := u ((LL b D).length-1) (by rw [List.length_reverse]; omega)
    rw [List.getElem_reverse] at this
    rw [← a 0 L,show p+(LL b D).length-1+((0:ℕ):ℤ) = p+(((LL b D).length-1 : ℕ):ℤ) by omega,← this]
    congr 1; omega
  | succ i =>
    have e := a' i (by omega)
    dsimp only at e
    rw [← e,v i (by omega)]
    congr 1; push_cast; ring

#print axioms all_occ
#print axioms heights_three
#print axioms uniform
#print axioms occ_kap
end Kol.MF
