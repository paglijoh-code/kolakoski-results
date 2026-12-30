import OmOne

/-! structure/one-mean, Sections 5.2 and 6: means over windows, on finite words.

* `sg`: the sign ±1 of a letter; `av f N s`: the mean of f over s, …, s+N−1.
* `window`: replacing the signs by the biases of the tiles of height k.
* `tile_win`: inside a 2-tile of height H the window means are close to its bias, from Theorem 1.
* `word_win`: in every smooth word the window means of length N are as close to c as the
  window means of any other length N′, up to an error which does not depend on N′. -/
namespace Kol.Om
open List hiding range
open Kol.Lc Kol.Lc.Schr Kol.Lc.Cut Kol.Rm
open Kol.FS (Ex)
open Finset (range)
variable {k n i j N N' L H : ℕ} {u v w : List Bool} {y z : Ray} {c : Bool} {f : ℕ → ℝ}

/-- The sign of a letter: −1 for the letter 1 and 1 for the letter 2. -/
def sg (b : Bool) : ℝ := if b then 1 else -1

lemma sg_abs (b : Bool) : |sg b| = 1 := by cases b <;> simp [sg]
lemma sg_val (b : Bool) : sg b = 2*val b-3 := by cases b <;> norm_num [sg,val]

lemma d_cons (b : Bool) (w : List Bool) : (d (b::w):ℝ) = sg b+d w := by
  cases b <;> simp [d,sg] <;> ring

lemma d_sum (w : List Bool) : (d w:ℝ) = ∑ i ∈ range w.length, sg (w.getD i false) := by
  induction w with
  | nil => simp [d]
  | cons b w ih => rw [d_cons,ih,length_cons,Finset.sum_range_succ']; simp [add_comm]

lemma l_sum (l : List ℝ) (g : ℝ → ℝ) : (l.map g).sum = ∑ i ∈ range l.length, g (l.getD i 0) := by
  induction l with
  | nil => simp
  | cons b w ih => rw [map_cons,sum_cons,ih,length_cons,Finset.sum_range_succ']; simp [add_comm]

lemma d_take (w : List Bool) (h : j ≤ w.length) : (d (w.take j):ℝ) = ∑ i ∈ range j, sg (w.getD i false) := by
  rw [d_sum,length_take,min_eq_left h]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [getD_eq_getElem?_getD,getD_eq_getElem?_getD,getElem?_take_of_lt (Finset.mem_range.1 hi)]

lemma l_take (l : List ℝ) (h : j ≤ l.length) : (l.take j).sum = ∑ i ∈ range j, l.getD i 0 := by
  have := l_sum (l.take j) id
  rw [map_id,length_take,min_eq_left h] at this
  rw [this]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [id,getD_eq_getElem?_getD,getD_eq_getElem?_getD,getElem?_take_of_lt (Finset.mem_range.1 hi)]

lemma d_abs (w : List Bool) : |(d w:ℝ)| ≤ w.length := by
  rw [d_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp [sg_abs]

/-- Partial sums of the signs and of the biases of the tiles differ by at most 2·2^k. -/
lemma part (k : ℕ) (w : List Bool) (y : Ray) (j : ℕ) :
    |(d ((Ex k w y).take j):ℝ)-((bl k w y).take j).sum| ≤ 2*2^k := by
  induction w generalizing y j with
  | nil => rw [Ex_nil]; simp [bl,d]
  | cons c w ih =>
    have l2 : ((Ex k [c] y).length:ℝ) ≤ 2^k := by exact_mod_cast len_le k c y
    rw [Ex_cons,bl,take_append,take_append,d_append,sum_append,length_replicate]
    rcases le_total j (Ex k [c] y).length with h | h
    · rw [Nat.sub_eq_zero_of_le h,take_zero,take_zero,take_replicate,sum_replicate,min_eq_left h]
      have a := d_abs ((Ex k [c] y).take j)
      rw [length_take,min_eq_left h] at a
      have b : |(j:ℝ)*be (Ex k [c] y)| ≤ j := by
        rw [abs_mul,Nat.abs_cast]
        exact mul_le_of_le_one_right (Nat.cast_nonneg _) (be_abs _)
      have e : (d ([]:List Bool)) = 0 := rfl
      have h' : (j:ℝ) ≤ (Ex k [c] y).length := Nat.cast_le.2 h
      rw [e,nsmul_eq_mul]
      push_cast
      simp only [sum_nil,add_zero]
      refine (abs_sub _ _).trans ?_
      linarith
    · rw [take_of_length_le h,take_of_length_le (show (replicate (Ex k [c] y).length (be (Ex k [c] y))).length ≤ j by
        rw [length_replicate]; exact h),sum_replicate,
        nsmul_eq_mul,mul_comm (((Ex k [c] y).length:ℕ):ℝ),be_mul]
      push_cast
      rw [add_sub_add_left_eq_sub]
      exact ih _ _

/-- The mean of f over the N places from s on. -/
noncomputable def av (f : ℕ → ℝ) (N s : ℕ) : ℝ := (∑ t ∈ range N, f (s+t))/N

lemma av_abs (hf : ∀ i, |f i| ≤ 1) (N s : ℕ) : |av f N s| ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | h
  · simp [av]
  · have h' : (0:ℝ) < N := Nat.cast_pos.2 h
    rw [av,abs_div,Nat.abs_cast,div_le_one h']
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hf _).trans ?_)
    simp

lemma av_sq (f : ℕ → ℝ) (h : 0 < N) (s : ℕ) (c : ℝ) :
    (av f N s-c)^2 ≤ (∑ t ∈ range N, (f (s+t)-c)^2)/N := by
  have h' : (0:ℝ) < N := Nat.cast_pos.2 h
  have e : av f N s-c = (∑ t ∈ range N, (f (s+t)-c))/N := by
    rw [av,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]; field_simp
  rw [e,div_pow,div_le_div_iff₀ (by positivity) h']
  have := sq_sum_le_card_mul_sum_sq (s := range N) (f := fun t => f (s+t)-c)
  rw [Finset.card_range] at this
  nlinarith

/-- The mean of the window sums. -/
lemma double (g : ℕ → ℝ) (g0 : ∀ i, 0 ≤ g i) (h : 0 < N) (L : ℕ) :
    ∑ s ∈ range (L-N), (∑ t ∈ range N, g (s+t))/N ≤ ∑ i ∈ range L, g i := by
  have h' : (0:ℝ) < N := Nat.cast_pos.2 h
  rw [← Finset.sum_div,div_le_iff₀ h',Finset.sum_comm]
  have b (t : ℕ) (ht : t ∈ range N) : ∑ s ∈ range (L-N), g (s+t) ≤ ∑ i ∈ range L, g i := by
    have ht := Finset.mem_range.1 ht
    rw [← Finset.sum_image (f := g) (g := fun s => s+t) (fun a _ b _ e => Nat.add_right_cancel e)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => g0 i
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.1 hi
    have := Finset.mem_range.1 hs
    exact Finset.mem_range.2 (by omega)
  refine (Finset.sum_le_sum b).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm]

/-- **The step before (5.2)**: the signs f are replaced by values m with nearly the same partial sums. -/
theorem window {f m : ℕ → ℝ} {D : ℝ} (hD : ∀ j ≤ L, |∑ i ∈ range j, f i-∑ i ∈ range j, m i| ≤ D)
    (h : 0 < N) (c : ℝ) :
    ∑ s ∈ range (L-N), (av f N s-c)^2 ≤ 2*∑ i ∈ range L, (m i-c)^2+L*(8*D^2/N^2) := by
  have h' : (0:ℝ) < N := Nat.cast_pos.2 h
  have D0 : 0 ≤ D := (abs_nonneg _).trans (hD 0 (Nat.zero_le _))
  have a (s : ℕ) (hs : s ∈ range (L-N)) :
      (av f N s-c)^2 ≤ 2*((∑ t ∈ range N, (m (s+t)-c)^2)/N)+8*D^2/N^2 := by
    have hs := Finset.mem_range.1 hs
    have e : |av f N s-av m N s| ≤ 2*D/N := by
      rw [av,av,← sub_div,abs_div,Nat.abs_cast]
      refine div_le_div_of_nonneg_right ?_ h'.le
      have p (g : ℕ → ℝ) : ∑ t ∈ range N, g (s+t) = ∑ i ∈ range (s+N), g i-∑ i ∈ range s, g i := by
        rw [Finset.sum_range_add,add_sub_cancel_left]
      rw [p,p]
      have b1 := abs_le.1 (hD (s+N) (by omega))
      have b2 := abs_le.1 (hD s (by omega))
      exact abs_le.2 ⟨by linarith [b1.1,b2.2],by linarith [b1.2,b2.1]⟩
    have q : (av f N s-av m N s)^2 ≤ (2*D/N)^2 := sq_le_sq' (by linarith [(abs_le.1 e).1]) (abs_le.1 e).2
    have r := av_sq m h s c
    have t : (2*D/N)^2 = 4*D^2/N^2 := by ring
    have t' : 8*D^2/N^2 = 2*(4*D^2/N^2) := by ring
    rw [t] at q
    rw [t']
    nlinarith [sq_nonneg (av f N s-av m N s-(av m N s-c))]
  refine (Finset.sum_le_sum a).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have dd := double (N := N) (fun i => (m i-c)^2) (fun _ => sq_nonneg _) h L
  have l : ((L-N:ℕ):ℝ) ≤ L := Nat.cast_le.2 (Nat.sub_le _ _)
  have := mul_le_mul_of_nonneg_right l (show 0 ≤ 8*D^2/N^2 by positivity)
  linarith

/-- The bound for windows: 2Δ_k + 32·4^k/N². -/
noncomputable def Bw (k N : ℕ) : ℝ := 2*De k+32*4^k/N^2

lemma Bw_nonneg (k N : ℕ) : 0 ≤ Bw k N := by have := De_nonneg k; unfold Bw; positivity

/-- The signs f spell the word w. -/
def Sp (f : ℕ → ℝ) (w : List Bool) : Prop := ∀ i < w.length, f i = sg (w.getD i false)

lemma Sp.left (h : Sp f (u++v)) : Sp f u := fun i hi => by
  rw [h i (by rw [length_append]; omega),getD_append _ _ _ _ hi]
lemma Sp.right (h : Sp f (u++v)) : Sp (fun i => f (u.length+i)) v := fun i hi => by
  change f (u.length+i) = _
  rw [h _ (by rw [length_append]; omega),getD_append_right _ _ _ _ (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]

/-- **(5.2) inside a 2-tile**. -/
theorem tile_win (hS : SS) (h8 : 8 ≤ k) (hH : k ≤ H) (h : 0 < N) (y : Ray) (hf : Sp f (ex H y)) :
    ∑ s ∈ range ((ex H y).length-N), (av f N s-psi H y)^2 ≤ (ex H y).length*Bw k N := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hH
  have ln := ms_length k i [true] y
  have ex_e : Ex k (Ex i [true] y) (sh i y) = ex (k+i) y := by rw [← Ex_add,add_comm i k]
  have w := window (L := (ex (k+i) y).length) (N := N) (f := f)
    (m := fun j => (ms k i [true] y).getD j 0) (D := 2*2^k) (fun j hj => by
      have a := part k (Ex i [true] y) (sh i y) j
      rw [ex_e,d_take _ hj] at a
      have b := l_take (ms k i [true] y) (j := j) (by rw [ln]; exact hj)
      rw [ms] at b
      rw [b] at a
      rw [Finset.sum_congr rfl fun q hq => hf q ((Finset.mem_range.1 hq).trans_le hj)]
      exact a) h (psi (k+i) y)
  have t := theorem_one' hS h8 (Nat.le_add_right k i) y
  have p : (0:ℝ) < (ex (k+i) y).length := ex_pos _ _
  rw [mq,div_le_iff₀ p,Nat.add_sub_cancel_left,l_sum,ln] at t
  have e : 8*(2*2^k:ℝ)^2/N^2 = 32*4^k/N^2 := by
    rw [show (4:ℝ)^k = (2^k)^2 by rw [← pow_mul,mul_comm k 2,pow_mul]; norm_num]; ring
  rw [e] at w
  refine w.trans ?_
  unfold Bw
  change _ ≤ _ at t
  have t2 : ∑ j ∈ range (ex (k+i) y).length, ((ms k i [true] y).getD j 0-psi (k+i) y)^2 ≤
    De k*(ex (k+i) y).length := t
  linarith

lemma four {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : (a-b)^2 ≤ 4 := by
  have a := abs_le.1 ha; have b := abs_le.1 hb; nlinarith

/-- With the last N sites. -/
lemma tail_le (g : ℕ → ℝ) (g0 : ∀ i, g i ≤ 4) (L N : ℕ) :
    ∑ s ∈ range L, g s ≤ ∑ s ∈ range (L-N), g s+4*N := by
  have e : L = (L-N)+min L N := by omega
  conv_lhs => rw [e]
  rw [Finset.sum_range_add]
  refine add_le_add le_rfl ((Finset.sum_le_sum fun i _ => g0 _).trans ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm]
  have : ((min L N:ℕ):ℝ) ≤ N := Nat.cast_le.2 (min_le_right _ _)
  linarith

theorem tile_win' (hS : SS) (h8 : 8 ≤ k) (hH : k ≤ H) (h : 0 < N) (y : Ray) (hf : Sp f (ex H y))
    (f1 : ∀ i, |f i| ≤ 1) :
    ∑ s ∈ range (ex H y).length, (av f N s-psi H y)^2 ≤ (ex H y).length*Bw k N+4*N :=
  (tail_le _ (fun s => four (av_abs f1 N s) (abs_psi H y)) _ N).trans
    (add_le_add (tile_win hS h8 hH h y hf) le_rfl)

/-- The mean of the window means over a stretch is near the mean of the stretch. -/
lemma mean_win (f1 : ∀ i, |f i| ≤ 1) (h : 0 < N) (L : ℕ) :
    |∑ s ∈ range L, av f N s-∑ i ∈ range L, f i| ≤ 2*N := by
  have h' : (0:ℝ) < N := Nat.cast_pos.2 h
  have e : ∑ s ∈ range L, av f N s = (∑ t ∈ range N, ∑ s ∈ range L, f (s+t))/N := by
    unfold av; rw [← Finset.sum_div,Finset.sum_comm]
  have b (t : ℕ) (ht : t ∈ range N) : |∑ s ∈ range L, f (s+t)-∑ i ∈ range L, f i| ≤ 2*N := by
    have ht : t < N := Finset.mem_range.1 ht
    have a1 : ∑ i ∈ range (t+L), f i = ∑ i ∈ range t, f i+∑ s ∈ range L, f (s+t) := by
      rw [Finset.sum_range_add]; simp only [add_comm t]
    have a2 : ∑ i ∈ range (L+t), f i = ∑ i ∈ range L, f i+∑ s ∈ range t, f (L+s) := Finset.sum_range_add _ _ _
    have q (g : ℕ → ℝ) (hg : ∀ i, |g i| ≤ 1) : |∑ i ∈ range t, g i| ≤ N := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hg _).trans ?_)
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
      exact Nat.cast_le.2 ht.le
    have q1 := abs_le.1 (q f f1)
    have q2 := abs_le.1 (q (fun s => f (L+s)) fun _ => f1 _)
    rw [add_comm t L] at a1
    exact abs_le.2 ⟨by linarith [q1.2,q2.1],by linarith [q1.1,q2.2]⟩
  have r : (∑ t ∈ range N, ∑ s ∈ range L, f (s+t))/N-∑ i ∈ range L, f i =
      (∑ t ∈ range N, (∑ s ∈ range L, f (s+t)-∑ i ∈ range L, f i))/N := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]; field_simp
  rw [e,r,abs_div,Nat.abs_cast,div_le_iff₀ h']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum b).trans ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm]

/-- The bias of a tile against c, by window means of any length. -/
lemma bias_win (f1 : ∀ i, |f i| ≤ 1) (h : 0 < N) (hw : 0 < w.length) (hf : Sp f w) (c : ℝ) :
    w.length*(be w-c)^2 ≤ 2*∑ s ∈ range w.length, (av f N s-c)^2+8*N^2 := by
  have p : (1:ℝ) ≤ w.length := by exact_mod_cast hw
  have a := mean_win f1 h w.length
  have e : ∑ i ∈ range w.length, f i = be w*w.length := by
    rw [be_mul,d_sum]; exact Finset.sum_congr rfl fun i hi => hf i (Finset.mem_range.1 hi)
  rw [e] at a
  have q := sq_sum_le_card_mul_sum_sq (s := range w.length) (f := fun s => av f N s-c)
  rw [Finset.card_range,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at q
  generalize ∑ s ∈ range w.length, (av f N s-c)^2 = Q at q ⊢
  generalize ∑ s ∈ range w.length, av f N s = A at a q
  generalize (w.length:ℝ) = l at p a q ⊢
  have a := abs_le.1 a
  have s1 : (A-be w*l)^2 ≤ (2*N)^2 := sq_le_sq' (by linarith [a.1]) a.2
  have s2 : (l*(be w-c))^2 ≤ 2*(A-l*c)^2+2*(A-be w*l)^2 := by
    nlinarith [sq_nonneg ((A-l*c)+(A-be w*l))]
  have s3 : l*(l*(be w-c)^2) ≤ l*(2*Q+8*N^2) := by
    have : (0:ℝ) ≤ 8*N^2 := by positivity
    nlinarith
  exact le_of_mul_le_mul_left s3 (by linarith)

/-- The error of one tile. -/
noncomputable def Er1 (k N N' : ℕ) : ℝ := 8*N+16*N'^2+4*2^k

/-- One 2-tile against c. -/
lemma two_tile (hS : SS) (h8 : 8 ≤ k) (h : 0 < N) (h' : 0 < N') (n : ℕ) (y : Ray) (hf : Sp f (ex n y))
    (f1 : ∀ i, |f i| ≤ 1) {c : ℝ} (hc : |c| ≤ 1) :
    ∑ s ∈ range (ex n y).length, (av f N s-c)^2 ≤ 2*(ex n y).length*Bw k N+
      4*∑ s ∈ range (ex n y).length, (av f N' s-c)^2+Er1 k N N' := by
  have q0 : 0 ≤ ∑ s ∈ range (ex n y).length, (av f N' s-c)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have B0 := Bw_nonneg k N
  unfold Er1
  rcases le_or_gt k n with hn | hn
  · have a := tile_win' hS h8 hn h y hf f1
    have b := bias_win f1 h' (Nat.cast_pos.1 (ex_pos n y)) hf c
    have e : ∑ s ∈ range (ex n y).length, (av f N s-c)^2 ≤
        ∑ s ∈ range (ex n y).length, (2*(av f N s-psi n y)^2+2*(psi n y-c)^2) :=
      Finset.sum_le_sum fun s _ => by nlinarith [sq_nonneg ((av f N s-psi n y)-(psi n y-c))]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at e
    have b : (ex n y).length*(psi n y-c)^2 ≤ _ := b
    have : (0:ℝ) ≤ 4*2^k := by positivity
    linarith
  · have a : ∑ s ∈ range (ex n y).length, (av f N s-c)^2 ≤ ∑ s ∈ range (ex n y).length, (4:ℝ) :=
      Finset.sum_le_sum fun s _ => four (av_abs f1 N s) hc
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at a
    have l : ((ex n y).length:ℝ) ≤ 2^n := by exact_mod_cast len_le n true y
    have l' : (2:ℝ)^n ≤ 2^k := pow_le_pow_right₀ (by norm_num) hn.le
    have : 0 ≤ 2*((ex n y).length:ℝ)*Bw k N := by positivity
    have : (0:ℝ) ≤ 8*N+16*N'^2 := by positivity
    linarith

/-- The tile of a letter 1 is a 2-tile of a smaller height or one letter. -/
lemma one_tile (n : ℕ) (y : Ray) : (∃ m z, Ex n [false] y = ex m z) ∨ (Ex n [false] y).length = 1 := by
  induction n generalizing y with
  | zero => exact Or.inr rfl
  | succ n ih =>
    have e : Ex (n+1) [false] y = Ex n [y 0] (tl y) := by
      change Ex n (E (y 0) [false]) (tl y) = _
      cases y 0 <;> rfl
    rw [e]
    cases y 0 with
    | true => exact Or.inl ⟨n,tl y,rfl⟩
    | false => exact ih _

lemma any_tile (hS : SS) (h8 : 8 ≤ k) (h : 0 < N) (h' : 0 < N') (n : ℕ) (b : Bool) (y : Ray)
    (hf : Sp f (Ex n [b] y)) (f1 : ∀ i, |f i| ≤ 1) {c : ℝ} (hc : |c| ≤ 1) :
    ∑ s ∈ range (Ex n [b] y).length, (av f N s-c)^2 ≤ 2*(Ex n [b] y).length*Bw k N+
      4*∑ s ∈ range (Ex n [b] y).length, (av f N' s-c)^2+Er1 k N N' := by
  cases b with
  | true => exact two_tile hS h8 h h' n y hf f1 hc
  | false =>
    rcases one_tile n y with ⟨m,z,e⟩ | e
    · rw [e] at hf ⊢; exact two_tile hS h8 h h' m z hf f1 hc
    · rw [e,Finset.sum_range_one,Finset.sum_range_one]
      have a := four (av_abs f1 N 0) hc
      have B0 := Bw_nonneg k N
      have p : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
      have q := sq_nonneg (av f N' 0-c)
      have : (0:ℝ) ≤ 8*N+16*N'^2 := by positivity
      unfold Er1; push_cast; linarith

lemma av_shift (f : ℕ → ℝ) (N a s : ℕ) : av f N (a+s) = av (fun i => f (a+i)) N s := by
  unfold av; simp only [add_assoc]

/-- A row of whole tiles of height n. -/
lemma row_win (hS : SS) (h8 : 8 ≤ k) (h : 0 < N) (h' : 0 < N') (n : ℕ) {c : ℝ} (hc : |c| ≤ 1)
    (v : List Bool) : ∀ (y : Ray) (f : ℕ → ℝ), Sp f (Ex n v y) → (∀ i, |f i| ≤ 1) →
    ∑ s ∈ range (Ex n v y).length, (av f N s-c)^2 ≤ 2*(Ex n v y).length*Bw k N+
      4*∑ s ∈ range (Ex n v y).length, (av f N' s-c)^2+v.length*Er1 k N N' := by
  induction v with
  | nil => intro y f _ _; rw [Ex_nil]; simp
  | cons b v ih =>
    intro y f hf f1
    rw [Ex_cons] at hf ⊢
    have a := any_tile hS h8 h h' n b y hf.left f1 hc
    have b := ih (Lc.g b y) _ hf.right fun i => f1 _
    rw [length_append,Finset.sum_range_add,Finset.sum_range_add,length_cons]
    simp only [av_shift f]
    push_cast
    linarith

/-- **Windows in a smooth word.** The heights n are free; ln is a lower bound for the 2-tiles. -/
theorem word_win (hS : SS) (h8 : 8 ≤ k) (h : 0 < N) (h' : 0 < N') (n : ℕ) {l : ℝ} (l0 : 0 < l)
    (hl : ∀ y, l ≤ (ex n y).length) {c : ℝ} (hc : |c| ≤ 1) (hw : DB.Smooth w) (hf : Sp f w)
    (f1 : ∀ i, |f i| ≤ 1) :
    ∑ s ∈ range w.length, (av f N s-c)^2 ≤ (2*Bw k N+3*Er1 k N N'/l)*w.length+
      4*∑ s ∈ range w.length, (av f N' s-c)^2+(2*Er1 k N N'+8*2^n) := by
  have B0 := Bw_nonneg k N
  have E0 : 0 ≤ Er1 k N N' := by unfold Er1; positivity
  have q0 (g : ℕ → ℝ) (L : ℕ) : 0 ≤ ∑ s ∈ range L, (av g N' s-c)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have crude (g : ℕ → ℝ) (hg : ∀ i, |g i| ≤ 1) (L : ℕ) (hL : L ≤ 2^n) :
      ∑ s ∈ range L, (av g N s-c)^2 ≤ 4*2^n := by
    refine (Finset.sum_le_sum fun s _ => four (av_abs hg N s) hc).trans ?_
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    have : (L:ℝ) ≤ 2^n := by exact_mod_cast hL
    linarith
  have p2 : (0:ℝ) ≤ 2^n := by positivity
  have R0 : 0 ≤ (2*Bw k N+3*Er1 k N N'/l)*w.length := by positivity
  have short (hs : w.length ≤ 2^n) : ∑ s ∈ range w.length, (av f N s-c)^2 ≤
      (2*Bw k N+3*Er1 k N N'/l)*w.length+4*∑ s ∈ range w.length, (av f N' s-c)^2+(2*Er1 k N N'+8*2^n) := by
    have := crude f f1 _ hs
    have := q0 f w.length
    linarith
  obtain ⟨m,b,y,ht⟩ := tile hw
  rcases le_or_gt m n with hm | hm
  · exact short (ht.length_le.trans ((len_le m b y).trans (Nat.pow_le_pow_right (by norm_num) hm)))
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hm.le
  rw [add_comm,Ex_add] at ht
  rcases cover n _ w _ ht with ⟨a,z,hz⟩ | ⟨v1,v,v2,A,B,a,b',z,z',hv,rfl,hA,hB⟩
  · exact short (hz.length_le.trans (len_le n a z))
  have lA : A.length ≤ 2^n := hA.length_le.trans (len_le n a z)
  have lB : B.length ≤ 2^n := hB.length_le.trans (len_le n b' z')
  have sv : DB.Smooth v := by
    have : DB.Smooth (v1++v++v2) := hv ▸ smooth_Ex (smooth_one b) q y
    exact DB.smooth_infix ⟨v1,v2,rfl⟩ this
  have cv := count_len n hl v (cr v1 (sh q y))
  have tv := third v (CX.smooth_nt v sv)
  have vl : (v.length:ℝ) ≤ 3*((Ex n v (cr v1 (sh q y))).length/l)+2 := by
    have : (v.count true:ℝ) ≤ (Ex n v (cr v1 (sh q y))).length/l := (le_div_iff₀ l0).2 cv
    have : (v.length:ℝ) ≤ 3*v.count true+2 := by exact_mod_cast tv
    linarith
  have a1 := crude f f1 _ lA
  have a2 := row_win hS h8 h h' n hc v _ _ hf.left.right fun i => f1 _
  have a3 := crude (fun i => f (A.length+(Ex n v (cr v1 (sh q y))).length+i)) (fun i => f1 _) _ lB
  rw [length_append,length_append,Finset.sum_range_add,Finset.sum_range_add,Finset.sum_range_add,
    Finset.sum_range_add]
  simp only [av_shift f]
  have q1 := q0 f A.length
  have q3 := q0 (fun i => f (A.length+(Ex n v (cr v1 (sh q y))).length+i)) B.length
  generalize Ex n v (cr v1 (sh q y)) = V at cv vl a2 a3 q3 ⊢
  have m1 := mul_le_mul_of_nonneg_right vl E0
  have m2 : 0 ≤ (2*Bw k N+3*Er1 k N N'/l)*(A.length+B.length) := by positivity
  have m3 : (3*((V.length:ℝ)/l)+2)*Er1 k N N' = 3*Er1 k N N'/l*V.length+2*Er1 k N N' := by ring
  rw [m3] at m1
  push_cast
  linarith

end Kol.Om
