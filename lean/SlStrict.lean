import SlWin
import SlDens
import StripCount

/-! structure/split-lifts, "A strict upper bound for the density of splits". The limit is taken
along an ultrafilter and the last step is a count, in place of an invariant measure. -/
namespace Kol.Sl
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.Band
open Kol.FS (Ms)
open Kol.TT (Xs)
open Filter

open scoped Classical in
/-- A set without neighbouring members from `N` on, and with infinitely many neighbouring
missing places, has an initial piece of density below one half. -/
theorem deficit (J : ℕ → Prop) (N : ℕ) (no : ∀ i ≥ N, ¬ (J i ∧ J (i+1)))
    (inf : ∀ M, ∃ i ≥ M, ¬ J i ∧ ¬ J (i+1)) : ∃ n, 2*win J 0 n < n := by
  let f (n : ℕ) : ℤ := 2*win J 0 (n+1)-(n+1)-if J n then 1 else 0
  have st (n : ℕ) (hn : N ≤ n) : f (n+1) ≤ f n ∧ (¬ J n ∧ ¬ J (n+1) → f (n+1)+1 ≤ f n) := by
    have e := win_succ (p := J) (s := 0) (m := n+1)
    rw [Nat.zero_add] at e
    have := no n hn
    simp only [f,e]
    by_cases a : J n
    · have b : ¬ J (n+1) := fun b => this ⟨a,b⟩
      simp only [a,b,ite_true,ite_false]
      push_cast
      exact ⟨by omega,fun h => (h.1 trivial).elim⟩
    · by_cases b : J (n+1)
      · simp only [a,b,ite_true,ite_false]
        push_cast
        exact ⟨by omega,fun h => (h.2 trivial).elim⟩
      · simp only [a,b,ite_false]
        push_cast
        exact ⟨by omega,fun _ => by omega⟩
  have mono (n : ℕ) (hn : N ≤ n) (m : ℕ) : f (n+m) ≤ f n := by
    induction m with
    | zero => exact le_rfl
    | succ m ih => exact (st (n+m) (by omega)).1.trans ih
  have low (c : ℕ) : ∃ n ≥ N, f n ≤ f N-c := by
    induction c with
    | zero => exact ⟨N,le_rfl,by simp⟩
    | succ c ih =>
      obtain ⟨n,hn,h⟩ := ih
      obtain ⟨i,hi,z⟩ := inf n
      have a := (st i (by omega)).2 z
      have b := mono n hn (i-n)
      rw [show n+(i-n) = i by omega] at b
      exact ⟨i+1,by omega,by push_cast; omega⟩
  obtain ⟨n,-,h⟩ := low ((f N).toNat+2)
  refine ⟨n+1,?_⟩
  have : f n < -1 := by push_cast at h; omega
  simp only [f] at this
  split_ifs at this <;> omega

/-- **The strict bound.** Unique lifts along every tail: long blocks of heights at any cut have
split density at most `1/2-ε`, with witnesses at any cut `≥ 3`. -/
theorem strict_bound (o : FC.Yh ≠ Xs) (u : ∀ A : Ms FC.Yh, Uniq A) :
    ∃ e : ℝ, 0 < e ∧ ∃ H : ℕ, ∀ h ≥ H, ∀ x ≥ 3, ∀ s, (win (Sp x 0) s h : ℝ) ≤ (1/2-e)*h := by
  by_contra c
  push Not at c
  obtain ⟨x,t,ht,lim⟩ := limit_record (T := {x : ℕ // 3 ≤ x}) (fun x => Sp x.1 0) (1/2)
    (by norm_num) fun e e0 N => by
      obtain ⟨h,hN,x,hx,s,l⟩ := c e e0 N
      exact ⟨⟨x,hx⟩,h,hN,s,l.le⟩
  have lim := lim U0 Nat.hyperfilter_le_atTop
  obtain ⟨A,hA⟩ := exists_below (a := fun n => (x n).1) (d := fun _ => 0)
    (fun n => (x n).2) (u0_tend ht)
  obtain ⟨N,hN⟩ := (u A).no
  have self (i : ℕ) (hi : N ≤ i) (h : ∀ᶠ n in U0, Sp (x n).1 0 (t n-1-i)) : Self (D^[i] A) := by
    by_contra q
    exact hN i hi ⟨hA i h,q⟩
  obtain ⟨n,hn⟩ := deficit (fun i => ∀ᶠ n in U0, Sp (x n).1 0 (t n-1-i)) N
    (fun i hi h => FS.no_two o _ (self i hi h.1) (by
      have := self (i+1) (by omega) h.2
      rw [it] at this; exact this))
    fun M => by
      obtain ⟨i,hi,a,b⟩ := alternate o A (M+N)
      exact ⟨i,by omega,fun h => a (self i (by omega) h),fun h => b (self _ (by omega) h)⟩
  have := lim n
  have h2 : (2*win (fun i => ∀ᶠ n in U0, Sp (x n).1 0 (t n-1-i)) 0 n : ℝ) < n := by
    exact_mod_cast hn
  linarith

/-! ### Counting column prefixes -/

/-- `w` has a branch at `j` in `T`: another member agrees on the first `j` bits only. -/
def Br (T : Finset (List Bool)) (w : List Bool) (j : ℕ) :=
  ∃ v ∈ T, v.take j = w.take j ∧ v.take (j+1) ≠ w.take (j+1)

open scoped Classical in
lemma win_front (p : ℕ → Prop) (n : ℕ) :
    win p 0 (n+1) = (if p 0 then 1 else 0)+win (fun i => p (i+1)) 0 n := by
  induction n with
  | zero => rw [win_succ,win_zero,win_zero]; simp
  | succ n ih =>
    rw [win_succ,ih,win_succ]
    simp only [Nat.zero_add]
    omega

lemma win_mono {p q : ℕ → Prop} {s t n : ℕ} (h : ∀ i < n, p (s+i) → q (t+i)) :
    win p s n ≤ win q t n := by
  classical
  unfold win
  refine Finset.card_le_card fun i hi => ?_
  obtain ⟨a,b⟩ := Finset.mem_filter.1 hi
  exact Finset.mem_filter.2 ⟨a,h i (Finset.mem_range.1 a) b⟩

/-- A tree with at most `b` branches on each path has at most `2^b` leaves. -/
theorem leaves (h : ℕ) : ∀ (b : ℕ) (T : Finset (List Bool)), (∀ w ∈ T, w.length = h) →
    (∀ w ∈ T, win (Br T w) 0 h ≤ b) → T.card ≤ 2^b := by
  classical
  induction h with
  | zero =>
    intro b T len _
    have : T ⊆ {[]} := fun w hw => Finset.mem_singleton.2 (List.length_eq_zero_iff.1 (len w hw))
    exact (Finset.card_le_card this).trans (by simpa using Nat.one_le_two_pow)
  | succ h ih =>
    intro b T len br
    let S (c : Bool) : Finset (List Bool) := (T.filter fun w => w.head? = some c).image List.tail
    have mS (c : Bool) (v : List Bool) : v ∈ S c ↔ c::v ∈ T := by
      simp only [S,Finset.mem_image,Finset.mem_filter]
      constructor
      · rintro ⟨w,⟨hw,e⟩,rfl⟩
        cases w with
        | nil => simp at e
        | cons y w => simp only [List.head?_cons,Option.some.injEq] at e; subst e; exact hw
      · exact fun hv => ⟨c::v,⟨hv,rfl⟩,rfl⟩
    have lS (c : Bool) (v) (hv : v ∈ S c) : v.length = h := by
      have := len _ ((mS c v).1 hv); simpa using this
    have bS (c : Bool) (v) (hv : v ∈ S c) : win (Br (S c) v) 0 h ≤
        win (fun i => Br T (c::v) (i+1)) 0 h := win_mono fun i _ => by
      rintro ⟨w,hw,e,ne⟩
      refine ⟨c::w,(mS c w).1 hw,?_,?_⟩
      · rw [Nat.zero_add] at e ⊢
        rw [List.take_succ_cons,List.take_succ_cons,e]
      · rw [Nat.zero_add] at ne ⊢
        rw [List.take_succ_cons,List.take_succ_cons]
        exact fun q => ne (List.cons.inj q).2
    have sub : T ⊆ (S false).image (List.cons false) ∪ (S true).image (List.cons true) := by
      intro w hw
      cases w with
      | nil => have := len _ hw; simp at this
      | cons c w =>
        rw [Finset.mem_union,Finset.mem_image,Finset.mem_image]
        cases c
        · exact .inl ⟨w,(mS _ _).2 hw,rfl⟩
        · exact .inr ⟨w,(mS _ _).2 hw,rfl⟩
    have card : T.card ≤ (S false).card+(S true).card :=
      (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
    have one (c : Bool) (e : S (!c) = ∅) : T.card ≤ 2^b := by
      have : (S c).card ≤ 2^b := ih b _ (lS c) fun v hv => by
        have := br _ ((mS c v).1 hv)
        rw [win_front] at this
        have := bS c v hv
        omega
      cases c <;> simp only [Bool.not_false,Bool.not_true] at e <;>
        rw [e,Finset.card_empty] at card <;> omega
    rcases (S false).eq_empty_or_nonempty with e | ⟨v0,h0⟩
    · exact one true e
    rcases (S true).eq_empty_or_nonempty with e | ⟨v1,h1⟩
    · exact one false e
    have root (c : Bool) (v) (hv : c::v ∈ T) : Br T (c::v) 0 := by
      cases c
      · exact ⟨_,(mS _ _).1 h1,by simp,by simp⟩
      · exact ⟨_,(mS _ _).1 h0,by simp,by simp⟩
    have b1 (c : Bool) (v) (hv : v ∈ S c) : win (Br (S c) v) 0 h+1 ≤ b := by
      have a := br _ ((mS c v).1 hv)
      rw [win_front,ite_eq_left (root c v ((mS c v).1 hv))] at a
      have := bS c v hv
      omega
    obtain ⟨m,rfl⟩ : ∃ m, b = m+1 := ⟨b-1,by have := b1 _ _ h0; omega⟩
    have c0 := ih m _ (lS false) fun v hv => by have := b1 _ v hv; omega
    have c1 := ih m _ (lS true) fun v hv => by have := b1 _ v hv; omega
    rw [pow_succ]
    omega

open scoped Classical in
/-- The words `w` of `h` bits such that `u ++ w` is a column prefix occurring arbitrarily
late. -/
noncomputable def conts (u : List Bool) (h : ℕ) : Finset (List Bool) :=
  (Strips.menu h).filter fun w => u++w ∈ Strips.V (u.length+h)

lemma mem_conts {u w : List Bool} {h : ℕ} : w ∈ conts u h ↔
    w.length = h ∧ ∀ B, ∃ x ≥ B, phs (u.length+h) x = u++w := by
  classical
  rw [conts,Finset.mem_filter,Strips.recurring]
  refine and_congr_left fun _ => ?_
  simp only [Strips.menu,Finset.mem_image,Finset.mem_univ,true_and]
  exact ⟨by rintro ⟨v,rfl⟩; exact v.2,fun e => ⟨⟨w,e⟩,rfl⟩⟩

lemma phs_take {m n x : ℕ} (l : m ≤ n) : (phs n x).take m = phs m x := by
  rw [phs,← List.map_take,List.take_range,min_eq_left l,phs]

/-- A branch among the continuations is a split of the cut. -/
lemma branch_split {u w : List Bool} {h x j : ℕ} (hj : j < h)
    (e : phs (u.length+h) x = u++w) (b : Br (conts u h) w j) : Sp x 0 (u.length+j) := by
  obtain ⟨v,hv,e1,e2⟩ := b
  obtain ⟨y,hy,e'⟩ := (mem_conts.1 hv).2 3
  have t (i : ℕ) (hi : i ≤ h) (z : ℕ) (r : List Bool) (q : phs (u.length+h) z = u++r) :
      phs (u.length+i) z = u++r.take i := by
    rw [← phs_take (Nat.add_le_add_left hi _),q,List.take_length_add_append]
  have nil (z : ℕ) : seg z (z+0) = [] := List.length_eq_zero_iff.1 (by rw [length_seg]; omega)
  refine ⟨y,hy,by rw [nil,nil],?_,?_⟩
  · rw [t j hj.le x w e,t j hj.le y v e',e1]
  · rw [Nat.add_assoc,t (j+1) hj x w e,t (j+1) hj y v e']
    exact fun q => e2 (List.append_cancel_left q).symm

/-- **The count.** Every column prefix has at most `C·2^((1/2-ε)h)` recurrent continuations by
`h` bits, uniformly in the prefix. -/
theorem continuations (o : FC.Yh ≠ Xs) (u : ∀ A : Ms FC.Yh, Uniq A) :
    ∃ e : ℝ, 0 < e ∧ ∃ C : ℝ, 0 < C ∧ ∀ (p : List Bool) (h : ℕ),
      ((conts p h).card : ℝ) ≤ C*2^((1/2-e)*h) := by
  obtain ⟨e',e0,H,hH⟩ := strict_bound o u
  let e := min e' (1/4)
  have ee : e ≤ e' := min_le_left _ _
  have e4 : e ≤ 1/4 := min_le_right _ _
  refine ⟨e,lt_min e0 (by norm_num),2^H,by positivity,fun p h => ?_⟩
  have pos : 0 ≤ (1/2-e)*(h:ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg h)
  have big : (1:ℝ) ≤ 2^((1/2-e)*(h:ℝ)) := Real.one_le_rpow (by norm_num) pos
  have C1 : (1:ℝ) ≤ 2^H := one_le_pow₀ (by norm_num)
  by_cases l : H ≤ h
  · have : (conts p h).card ≤ 2^⌊(1/2-e)*(h:ℝ)⌋₊ := by
      refine leaves h _ _ (fun w hw => (mem_conts.1 hw).1) fun w hw => ?_
      obtain ⟨x,hx,q⟩ := (mem_conts.1 hw).2 3
      refine Nat.le_floor ?_
      have a : win (Br (conts p h) w) 0 h ≤ win (Sp x 0) p.length h := win_mono fun i hi b => by
        rw [Nat.zero_add] at b
        exact branch_split hi q b
      have b := hH h l x hx p.length
      have d : (win (Br (conts p h) w) 0 h:ℝ) ≤ win (Sp x 0) p.length h := by exact_mod_cast a
      nlinarith [(Nat.cast_nonneg h : (0:ℝ) ≤ h)]
    calc ((conts p h).card:ℝ) ≤ (2:ℝ)^⌊(1/2-e)*(h:ℝ)⌋₊ := by exact_mod_cast this
      _ = (2:ℝ)^((⌊(1/2-e)*(h:ℝ)⌋₊:ℕ):ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ 2^((1/2-e)*(h:ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le pos)
      _ ≤ 2^H*2^((1/2-e)*(h:ℝ)) := le_mul_of_one_le_left (by positivity) C1
  · have : (conts p h).card ≤ 2^h := leaves h _ _ (fun w hw => (mem_conts.1 hw).1)
      fun w _ => win_le
    calc ((conts p h).card:ℝ) ≤ (2:ℝ)^h := by exact_mod_cast this
      _ ≤ 2^H := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ 2^H*2^((1/2-e)*(h:ℝ)) := le_mul_of_one_le_right (by positivity) big

lemma conts_nil (h : ℕ) : conts [] h = Strips.V h := by
  classical
  ext w
  rw [mem_conts,Strips.recurring,List.length_nil,Nat.zero_add,List.nil_append]
  refine ⟨fun q => q.2,fun q => ⟨?_,q⟩⟩
  obtain ⟨x,-,rfl⟩ := q 0
  simp [phs]

/-- The bound for `v(h)`, the number of `h`-bit column prefixes occurring arbitrarily late. -/
theorem count_bound (o : FC.Yh ≠ Xs) (u : ∀ A : Ms FC.Yh, Uniq A) :
    ∃ e : ℝ, 0 < e ∧ ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, (Strips.count h : ℝ) ≤ C*2^((1/2-e)*h) := by
  obtain ⟨e,e0,C,C0,h⟩ := continuations o u
  refine ⟨e,e0,C,C0,fun n => ?_⟩
  have := h [] n
  rwa [conts_nil] at this

end Kol.Sl
