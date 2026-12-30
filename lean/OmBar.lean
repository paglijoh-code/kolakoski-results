import Mathlib

/-! structure/one-mean, Section 7: the barrier model, Proposition 4.

The signs here follow triangle waves instead of cosines, and the sum of the waves is cut off at ±1
instead of using the sine. The bounds are those of the note, with room to spare, and no Bessel
function is needed. -/
namespace Kol.Om.Bar
open Finset Filter Topology

/-! ### The triangle wave with period 4q -/

def tr (q r : ℤ) : ℤ := if r ≤ q then r else if r ≤ 3*q then 2*q-r else r-4*q
def W (q : ℕ) (t : ℤ) : ℤ := tr q (t % (4*q))

variable {q : ℕ} {t : ℤ}

lemma W_rep {a r : ℤ} (h : t = r+4*q*a) (h0 : 0 ≤ r) (h1 : r < 4*q) : W q t = tr q r := by
  rw [W,h,Int.add_mul_emod_self_left,Int.emod_eq_of_lt h0 h1]

lemma rep (hq : 0 < q) (t : ℤ) : ∃ a r : ℤ, t = r+4*q*a ∧ 0 ≤ r ∧ r < 4*q :=
  ⟨t/(4*q),t % (4*q),(Int.emod_add_mul_ediv _ _).symm,Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩

lemma W_half (hq : 0 < q) (t : ℤ) : W q (t+2*q) = -W q t := by
  obtain ⟨a,r,h,h0,h1⟩ := rep hq t
  rw [W_rep h h0 h1]
  by_cases c : r < 2*q
  · rw [W_rep (a := a) (r := r+2*q) (by rw [h]; ring) (by omega) (by omega)]
    unfold tr; split_ifs <;> omega
  · rw [W_rep (a := a+1) (r := r-2*q) (by rw [h]; ring) (by omega) (by omega)]
    unfold tr; split_ifs <;> omega

lemma W_quarter (hq : 0 < q) (t : ℤ) : |W q t|+|W q (t+q)| = q := by
  obtain ⟨a,r,h,h0,h1⟩ := rep hq t
  rw [W_rep h h0 h1,abs_eq_max_neg,abs_eq_max_neg]
  by_cases c : r < 3*q
  · rw [W_rep (a := a) (r := r+q) (by rw [h]; ring) (by omega) (by omega)]
    unfold tr; split_ifs <;> omega
  · rw [W_rep (a := a+1) (r := r-3*q) (by rw [h]; ring) (by omega) (by omega)]
    unfold tr; split_ifs <;> omega

lemma W_neg (hq : 0 < q) (t : ℤ) : W q (-t) = -W q t := by
  obtain ⟨a,r,h,h0,h1⟩ := rep hq t
  rw [W_rep h h0 h1]
  by_cases c : r = 0
  · rw [W_rep (a := -a) (r := 0) (by rw [h,c]; ring) (by omega) (by omega),c]
    unfold tr; split_ifs <;> omega
  · rw [W_rep (a := -a-1) (r := 4*q-r) (by rw [h]; ring) (by omega) (by omega)]
    unfold tr; split_ifs <;> omega

lemma W_step (hq : 0 < q) (t : ℤ) : |W q (t+1)-W q t| ≤ 1 := by
  obtain ⟨a,r,h,h0,h1⟩ := rep hq t
  rw [W_rep h h0 h1]
  by_cases c : r+1 < 4*q
  · rw [W_rep (a := a) (r := r+1) (by rw [h]; ring) (by omega) (by omega)]
    unfold tr; split_ifs <;> rw [abs_le] <;> constructor <;> omega
  · have e : r+1 = 4*(q:ℤ) := by omega
    rw [W_rep (a := a+1) (r := 0) (by linear_combination h+e) (by omega) (by omega)]
    unfold tr; split_ifs <;> rw [abs_le] <;> constructor <;> omega

lemma W_per (t c : ℤ) : W q (t+4*q*c) = W q t := by rw [W,W,Int.add_mul_emod_self_left]

lemma W_lip (hq : 0 < q) (t : ℤ) (m : ℕ) : |W q (t+m)-W q t| ≤ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have a := W_step hq (t+m)
    have b := abs_sub_le (W q (t+(m+1:ℕ))) (W q (t+m)) (W q t)
    rw [show t+((m+1:ℕ):ℤ) = t+m+1 by push_cast; ring] at b ⊢
    push_cast; linarith

/-! ### Sums over a period -/

lemma per_shift {M : ℕ} {u : ℤ → ℝ} (h : ∀ t, u (t+M) = u t) (c : ℕ) :
    ∑ t ∈ range M, u ((t:ℤ)+c) = ∑ t ∈ range M, u t := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [← ih]
    have a := sum_range_succ (fun t : ℕ => u ((t:ℤ)+c)) M
    have b := sum_range_succ' (fun t : ℕ => u ((t:ℤ)+c)) M
    have e : u ((M:ℤ)+c) = u (((0:ℕ):ℤ)+c) := by rw [add_comm,h]; simp
    rw [a,e] at b
    have : ∑ t ∈ range M, u (((t+1:ℕ):ℤ)+c) = ∑ t ∈ range M, u ((t:ℤ)+(c+1:ℕ)) :=
      sum_congr rfl fun t _ => by congr 1; push_cast; ring
    linarith

lemma per_neg {M : ℕ} {u : ℤ → ℝ} (h : ∀ t, u (t+M) = u t) :
    ∑ t ∈ range M, u (-(t:ℤ)) = ∑ t ∈ range M, u t := by
  have a := sum_range_reflect (fun t : ℕ => u (t:ℤ)) M
  have h' : ∀ t, (fun t => u (-t)) (t+M) = (fun t => u (-t)) t := fun t => by
    change u (-(t+M)) = u (-t); rw [← h (-(t+M))]; congr 1; ring
  have b := per_shift (u := fun t => u (-t)) h' 1
  rw [← b,← a]
  refine sum_congr rfl fun t ht => ?_
  have := mem_range.1 ht
  rw [← h]; congr 1; omega

/-! ### The sum of the waves -/

/-- A quarter of the period 2^{2^i}. -/
def qq (i : ℕ) : ℕ := 2^(2^i-2)
noncomputable def w (i : ℕ) (t : ℤ) : ℝ := W (qq i) t/qq i

variable {i j k m a H p : ℕ} {s : ℕ → ℝ}

lemma two_le (h : 1 ≤ i) : 2 ≤ 2^i := by
  calc 2 = 2^1 := rfl
    _ ≤ 2^i := Nat.pow_le_pow_right (by norm_num) h

lemma qq_pos (i : ℕ) : 0 < qq i := by unfold qq; positivity
lemma qr_pos (i : ℕ) : (0:ℝ) < qq i := by exact_mod_cast qq_pos i
lemma qq_four (h : 1 ≤ i) : 4*qq i = 2^(2^i) := by
  have := two_le h
  unfold qq; rw [show 4 = 2^2 from rfl,← pow_add]; congr 1; omega
lemma qr_four (h : 1 ≤ i) : 4*(qq i:ℝ) = 2^(2^i) := by exact_mod_cast qq_four h

lemma w_half (i : ℕ) (t : ℤ) : w i (t+(2*qq i:ℕ)) = -w i t := by
  unfold w; rw [show t+((2*qq i:ℕ):ℤ) = t+2*qq i by push_cast; ring,W_half (qq_pos i)]; push_cast; ring
lemma w_neg (i : ℕ) (t : ℤ) : w i (-t) = -w i t := by
  unfold w; rw [W_neg (qq_pos i)]; push_cast; ring
lemma w_quarter (i : ℕ) (t : ℤ) : |w i t|+|w i (t+qq i)| = 1 := by
  have := W_quarter (qq_pos i) t
  have : |(W (qq i) t:ℝ)|+|(W (qq i) (t+qq i):ℝ)| = qq i := by exact_mod_cast this
  unfold w
  rw [abs_div,abs_div,abs_of_pos (qr_pos i),← add_div,this,div_self (qr_pos i).ne']
lemma w_abs (i : ℕ) (t : ℤ) : |w i t| ≤ 1 := by linarith [w_quarter i t,abs_nonneg (w i (t+qq i))]
lemma w_per (h : 1 ≤ i) (h' : 2^i ≤ j) (t : ℤ) : w i (t+(2^j:ℕ)) = w i t := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h'
  unfold w
  rw [show t+((2^(2^i+c):ℕ):ℤ) = t+4*qq i*2^c by
    rw [pow_add,← qq_four h]; push_cast; ring,W_per]
lemma w_lip (h : 1 ≤ i) (t : ℤ) (m : ℕ) : |w i (t+m)-w i t| ≤ 4*(m/2^(2^i)) := by
  have := W_lip (qq_pos i) t m
  have : |(W (qq i) (t+m):ℝ)-W (qq i) t| ≤ m := by exact_mod_cast this
  unfold w
  rw [← sub_div,abs_div,abs_of_pos (qr_pos i),← qr_four h]
  refine (div_le_div_of_nonneg_right this (qr_pos i).le).trans (le_of_eq ?_)
  have := qr_pos i
  field_simp

/-- θ, with the waves a ≤ i < m. -/
noncomputable def th (s : ℕ → ℝ) (a m : ℕ) (t : ℤ) : ℝ := ∑ i ∈ Ico a m, s i*w i t
noncomputable def Sq (s : ℕ → ℝ) (a m : ℕ) : ℝ := ∑ i ∈ Ico a m, s i^2

lemma th_per (ha : 2 ≤ a) (h : ∀ i < m, 2^i ≤ j) (t : ℤ) : th s a m (t+(2^j:ℕ)) = th s a m t :=
  sum_congr rfl fun i hi => by
    have := mem_Ico.1 hi
    rw [w_per (by omega) (h i this.2)]

lemma th_quarter (ha : 2 ≤ a) (hm : a ≤ m) (t : ℤ) : th s a m (t+qq m) = th s a m t := by
  unfold qq
  refine th_per ha (fun i hi => ?_) t
  have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show i ≤ m-1 by omega)
  have e : 2^m = 2*2^(m-1) := by rw [← pow_succ']; congr 1; omega
  have := two_le (show 1 ≤ m-1 by omega)
  omega

lemma th_neg (a m : ℕ) (t : ℤ) : th s a m (-t) = -th s a m t := by
  unfold th; rw [← sum_neg_distrib]; exact sum_congr rfl fun i _ => by rw [w_neg]; ring

/-- The second and the fourth moment of θ. -/
lemma moments (ha : 2 ≤ a) (hm : a ≤ m) (hH : ∀ i < m, 2^i ≤ H) :
    2^H*(Sq s a m/4) ≤ ∑ t ∈ range (2^H), th s a m t^2 ∧ ∑ t ∈ range (2^H), th s a m t^2 ≤ 2^H*(Sq s a m/2) ∧
    ∑ t ∈ range (2^H), th s a m t^4 ≤ 2^H*(3/4*Sq s a m^2) := by
  induction m, hm using Nat.le_induction with
  | base => simp [Sq,th]
  | succ m hm ih =>
    obtain ⟨i1,i2,i3⟩ := ih fun i hi => hH i (by omega)
    have pt := fun t => th_per (s := s) ha (fun i (hi : i < m) => hH i (by omega)) t
    have pw := fun t => w_per (i := m) (by omega) (hH m (by omega)) t
    have e : ∀ t : ℤ, th s a (m+1) t = th s a m t+s m*w m t := fun t => sum_Ico_succ_top hm _
    have eS : Sq s a (m+1) = Sq s a m+s m^2 := sum_Ico_succ_top hm _
    have qt := fun t => th_quarter (s := s) ha hm t
    have ht : ∀ t, th s a m (t+(2*qq m:ℕ)) = th s a m t := fun t => by
      rw [show t+((2*qq m:ℕ):ℤ) = t+qq m+qq m by push_cast; ring,qt,qt]
    -- odd terms vanish
    have odd : ∀ F : ℝ → ℝ → ℝ, (∀ x y, F x (-y) = -F x y) → ∑ t ∈ range (2^H), F (th s a m t) (w m t) = 0 := by
      intro F hF
      have := per_shift (M := 2^H) (u := fun t => F (th s a m t) (w m t)) (fun t => by rw [pt,pw]) (2*qq m)
      simp only [ht,w_half,hF,sum_neg_distrib] at this
      linarith
    have quar : ∀ F : ℝ → ℝ, ∑ t ∈ range (2^H), F (th s a m t)*w m t^2 =
        ∑ t ∈ range (2^H), F (th s a m t)*((w m t^2+w m (t+qq m)^2)/2) := by
      intro F
      have := per_shift (M := 2^H) (u := fun t => F (th s a m t)*w m t^2) (fun t => by rw [pt,pw]) (qq m)
      simp only [qt] at this
      have e : ∑ t ∈ range (2^H), F (th s a m t)*((w m t^2+w m (t+qq m)^2)/2) =
          (∑ t ∈ range (2^H), F (th s a m t)*w m t^2+∑ t ∈ range (2^H), F (th s a m t)*w m (t+qq m)^2)/2 := by
        rw [← sum_add_distrib,sum_div]; exact sum_congr rfl fun t _ => by ring
      rw [e]; linarith
    have half : ∀ t : ℤ, 1/2 ≤ w m t^2+w m (t+qq m)^2 ∧ w m t^2+w m (t+qq m)^2 ≤ 1 := by
      intro t
      have h := w_quarter m t
      rw [← sq_abs (w m t),← sq_abs (w m (t+qq m))]
      have x0 := abs_nonneg (w m t)
      have y0 := abs_nonneg (w m (t+qq m))
      constructor
      · nlinarith [sq_nonneg (|w m t|-|w m (t+qq m)|)]
      · nlinarith
    have w2 := quar fun _ => 1
    simp only [one_mul] at w2
    have w2a : 2^H*(1/4) ≤ ∑ t ∈ range (2^H), w m t^2 := by
      rw [w2]
      have := card_nsmul_le_sum (range (2^H)) (fun t : ℕ => (w m t^2+w m (t+qq m)^2)/2) (1/4) fun t _ => by linarith [(half t).1]
      rw [card_range,nsmul_eq_mul] at this; push_cast at this; exact this
    have w2b : ∑ t ∈ range (2^H), w m t^2 ≤ 2^H*(1/2) := by
      rw [w2]
      have := sum_le_card_nsmul (range (2^H)) (fun t : ℕ => (w m t^2+w m (t+qq m)^2)/2) (1/2) fun t _ => by linarith [(half t).2]
      rw [card_range,nsmul_eq_mul] at this; push_cast at this; exact this
    have x2 : ∑ t ∈ range (2^H), th s a m t^2*w m t^2 ≤ (∑ t ∈ range (2^H), th s a m t^2)/2 := by
      rw [quar fun x => x^2,sum_div]
      refine sum_le_sum fun t _ => ?_
      have := mul_le_mul_of_nonneg_left (half t).2 (sq_nonneg (th s a m t))
      linarith
    have w4 : ∑ t ∈ range (2^H), w m t^4 ≤ ∑ t ∈ range (2^H), w m t^2 := by
      refine sum_le_sum fun t _ => ?_
      have := w_abs m t
      have : w m t^2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (w m t)]
      nlinarith [sq_nonneg (w m t)]
    have o1 := odd (fun x y => x*y) fun x y => by ring
    have o3 := odd (fun x y => x^3*y) fun x y => by ring
    have o4 := odd (fun x y => x*y^3) fun x y => by ring
    have sec : ∑ t ∈ range (2^H), th s a (m+1) t^2 =
        ∑ t ∈ range (2^H), th s a m t^2+s m^2*∑ t ∈ range (2^H), w m t^2 := by
      have : ∑ t ∈ range (2^H), th s a (m+1) t^2 = ∑ t ∈ range (2^H), th s a m t^2+
          2*s m*∑ t ∈ range (2^H), th s a m t*w m t+s m^2*∑ t ∈ range (2^H), w m t^2 := by
        rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
        exact sum_congr rfl fun t _ => by rw [e]; ring
      rw [this,o1]; ring
    have fou : ∑ t ∈ range (2^H), th s a (m+1) t^4 = ∑ t ∈ range (2^H), th s a m t^4+
        6*s m^2*∑ t ∈ range (2^H), th s a m t^2*w m t^2+s m^4*∑ t ∈ range (2^H), w m t^4 := by
      have : ∑ t ∈ range (2^H), th s a (m+1) t^4 = ∑ t ∈ range (2^H), th s a m t^4+
          4*s m*∑ t ∈ range (2^H), th s a m t^3*w m t+6*s m^2*∑ t ∈ range (2^H), th s a m t^2*w m t^2+
          4*s m^3*∑ t ∈ range (2^H), th s a m t*w m t^3+s m^4*∑ t ∈ range (2^H), w m t^4 := by
        rw [mul_sum,mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
        exact sum_congr rfl fun t _ => by rw [e]; ring
      rw [this,o3,o4]; ring
    have s2 := sq_nonneg (s m)
    have M0 : (0:ℝ) < 2^H := by positivity
    rw [sec,fou,eS]
    refine ⟨?_,?_,?_⟩
    · have := mul_le_mul_of_nonneg_left w2a s2; linarith
    · have := mul_le_mul_of_nonneg_left w2b s2; linarith
    · have b1 := mul_le_mul_of_nonneg_left (x2.trans (div_le_div_of_nonneg_right i2 zero_le_two)) (show 0 ≤ 6*s m^2 by positivity)
      have b2 := mul_le_mul_of_nonneg_left (w4.trans w2b) (show 0 ≤ s m^4 by positivity)
      have : (0:ℝ) ≤ 2^H*s m^4 := by positivity
      nlinarith

/-! ### The cut-off -/

noncomputable def cl (x : ℝ) : ℝ := max (-1) (min 1 x)
lemma cl_abs (x : ℝ) : |cl x| ≤ 1 := abs_le.2 ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
lemma cl_neg (x : ℝ) : cl (-x) = -cl x := by
  unfold cl
  rcases le_total x 1 with h | h <;> rcases le_total (-1) x with h' | h'
  · rw [min_eq_right h,max_eq_right h',min_eq_right (by linarith),max_eq_right (by linarith)]
  · rw [min_eq_right h,max_eq_left h',min_eq_left (by linarith),max_eq_right (by linarith)]; ring
  · rw [min_eq_left h,min_eq_right (by linarith),max_eq_left (by linarith),max_eq_right (by norm_num)]
  · linarith
lemma cl_lip (x y : ℝ) : |cl x-cl y| ≤ |x-y| := by
  unfold cl
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self,abs_zero,max_eq_right (abs_nonneg _)]
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self,abs_zero,max_eq_right (abs_nonneg _)]
lemma cl_sq (x : ℝ) : x^2-x^4/4 ≤ cl x^2 := by
  unfold cl
  rcases le_total x 1 with h | h <;> rcases le_total (-1) x with h' | h'
  · rw [min_eq_right h,max_eq_right h']; nlinarith [sq_nonneg (x^2)]
  · rw [min_eq_right h,max_eq_left h']; nlinarith [sq_nonneg (x^2-2)]
  · rw [min_eq_left h,max_eq_right (by norm_num)]; nlinarith [sq_nonneg (x^2-2)]
  · linarith

/-! ### The signs -/

/-- G(r). -/
noncomputable def G (g : ℕ → ℝ) (r : ℕ) : ℝ := ∑ t ∈ range r, g t
/-- X(r), the integer in (G(r)−1,G(r)+1] with the parity of r. -/
noncomputable def X (g : ℕ → ℝ) (r : ℕ) : ℤ := 2*⌊(G g r+1-r)/2⌋+r
noncomputable def sg (g : ℕ → ℝ) (r : ℕ) : ℤ := X g (r+1)-X g r

variable {g : ℕ → ℝ}

lemma X_near (g : ℕ → ℝ) (r : ℕ) : G g r-1 < X g r ∧ (X g r:ℝ) ≤ G g r+1 := by
  have a := Int.floor_le ((G g r+1-r)/2)
  have b := Int.lt_floor_add_one ((G g r+1-r)/2)
  unfold X; push_cast; constructor <;> linarith

lemma sg_pm (hg : ∀ t, |g t| ≤ 1) (r : ℕ) : sg g r = 1 ∨ sg g r = -1 := by
  have a := X_near g r
  have b := X_near g (r+1)
  have e : G g (r+1) = G g r+g r := sum_range_succ _ _
  have h := abs_le.1 (hg r)
  have u1 : (sg g r:ℝ) < 3 := by unfold sg; push_cast; linarith
  have u2 : -3 < (sg g r:ℝ) := by unfold sg; push_cast; linarith
  have u1 : sg g r < 3 := by exact_mod_cast u1
  have u2 : -3 < sg g r := by exact_mod_cast u2
  have par : ∃ c, sg g r = 2*c+1 := ⟨⌊(G g (r+1)+1-(r+1:ℕ))/2⌋-⌊(G g r+1-r)/2⌋,by unfold sg X; push_cast; ring⟩
  obtain ⟨c,hc⟩ := par
  omega

/-- The mean of x over the dyadic block p2^j ≤ t < (p+1)2^j. -/
noncomputable def f (x : ℕ → ℤ) (j p : ℕ) : ℝ := (∑ t ∈ range (2^j), (x (p*2^j+t):ℝ))/2^j

lemma f_near (g : ℕ → ℝ) (j p : ℕ) : |f (sg g) j p-(∑ t ∈ range (2^j), g (p*2^j+t))/2^j| ≤ 2/2^j := by
  have tel : ∀ n, ∑ t ∈ range n, (sg g (p*2^j+t):ℝ) = X g (p*2^j+n)-X g (p*2^j) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih,sg,← add_assoc]; push_cast; ring
  have tG : ∑ t ∈ range (2^j), g (p*2^j+t) = G g (p*2^j+2^j)-G g (p*2^j) := by
    unfold G; rw [sum_range_add]; ring
  have a := X_near g (p*2^j)
  have b := X_near g (p*2^j+2^j)
  rw [f,tel,tG,← sub_div,abs_div,abs_of_pos (show (0:ℝ) < 2^j by positivity)]
  refine div_le_div_of_nonneg_right (abs_le.2 ⟨?_,?_⟩) (by positivity) <;> linarith

lemma f_two (x : ℕ → ℤ) (j p : ℕ) : f x (j+1) p = (f x j (2*p)+f x j (2*p+1))/2 := by
  unfold f
  rw [pow_succ,mul_two,sum_range_add]
  have a : ∑ t ∈ range (2^j), (x (p*(2^j+2^j)+t):ℝ) = ∑ t ∈ range (2^j), (x (2*p*2^j+t):ℝ) :=
    sum_congr rfl fun t _ => by congr 2; ring
  have b : ∑ t ∈ range (2^j), (x (p*(2^j+2^j)+(2^j+t)):ℝ) = ∑ t ∈ range (2^j), (x ((2*p+1)*2^j+t):ℝ) :=
    sum_congr rfl fun t _ => by congr 2; ring
  rw [a,b,show (2:ℝ)^(j+1) = 2^j*2 from pow_succ _ _]
  field_simp

/-- E|M_H−M_k|² for a uniform site t < 2^H and M_j = f_j(⌊t/2^j⌋). -/
noncomputable def En (x : ℕ → ℤ) (k H : ℕ) : ℝ :=
  (∑ t ∈ range (2^H), (f x H (t/2^H)-f x k (t/2^k))^2)/2^H

/-! ### ε_j -/

noncomputable def tm (s : ℕ → ℝ) (j i : ℕ) : ℝ := if 2 ≤ i ∧ j < 2^i then s i*(2^j/2^(2^i)) else 0
/-- ε_j. -/
noncomputable def ep (s : ℕ → ℝ) (j : ℕ) : ℝ := 1/2^j+∑' i, tm s j i

variable (hs : ∀ i, 2 ≤ i → 0 < s i ∧ s i < 1)
include hs

lemma tm_nonneg (j i : ℕ) : 0 ≤ tm s j i := by
  unfold tm; split_ifs with h
  · have := (hs i h.1).1; positivity
  · exact le_rfl

lemma tm_sum (j : ℕ) : Summable (tm s j) := by
  have g : Summable fun i : ℕ => 2^j*(1/2:ℝ)^i :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine Summable.of_nonneg_of_le (tm_nonneg hs j) (fun i => ?_) g
  unfold tm; split_ifs with h
  · have a := (hs i h.1).2.le
    have b : (2:ℝ)^j/2^(2^i) ≤ 2^j*(1/2)^i := by
      rw [div_eq_mul_inv,one_div,inv_pow]
      have : (2:ℝ)^i ≤ 2^(2^i) := pow_le_pow_right₀ (by norm_num) Nat.lt_two_pow_self.le
      gcongr
    calc s i*(2^j/2^(2^i)) ≤ 1*(2^j/2^(2^i)) := mul_le_mul_of_nonneg_right a (by positivity)
      _ ≤ _ := by rw [one_mul]; exact b
  · positivity

lemma ep_pos (j : ℕ) : 0 < ep s j := add_pos_of_pos_of_nonneg (by positivity) (tsum_nonneg (tm_nonneg hs j))

lemma ep_fin (j : ℕ) (I : Finset ℕ) : 1/2^j+∑ i ∈ I, tm s j i ≤ ep s j :=
  add_le_add_right ((tm_sum hs j).sum_le_tsum I fun i _ => tm_nonneg hs j i) _

/-- In the block 2^i ≤ j < 2^{i+1} only the waves above i count. -/
lemma ep_block {δ : ℝ} (hi : 1 ≤ i) (h : ∀ l, i < l → s l ≤ δ) (hj : 2^i ≤ j) :
    ep s j ≤ 1/2^j+2*δ*(2^j/2^(2^(i+1))) := by
  have t0 := (tm_sum hs j).sum_add_tsum_nat_add (i+1)
  have z : ∑ l ∈ range (i+1), tm s j l = 0 := sum_eq_zero fun l hl => by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show l ≤ i by have := mem_range.1 hl; omega)
    exact ite_eq_right (by omega)
  rw [z,zero_add] at t0
  have δ0 : 0 ≤ δ := (hs (i+1) (by omega)).1.le.trans (h _ (Nat.lt_succ_self i))
  have g : Summable fun l : ℕ => δ*(2^j/2^(2^(i+1)))*(1/2:ℝ)^l :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have b : ∑' l, tm s j (l+(i+1)) ≤ ∑' l, δ*(2^j/2^(2^(i+1)))*(1/2:ℝ)^l := by
    refine Summable.tsum_le_tsum (fun l => ?_) ((summable_nat_add_iff (i+1)).2 (tm_sum hs j)) g
    unfold tm; split_ifs with c
    · have a := h (l+(i+1)) (by omega)
      have e : 2^(i+1)+l ≤ 2^(l+(i+1)) := by
        rw [pow_add 2 l (i+1)]
        have h1 : l+1 ≤ 2^l := Nat.lt_two_pow_self
        have h2 := two_le (show 1 ≤ i+1 by omega)
        nlinarith
      have r : (2:ℝ)^j/2^(2^(l+(i+1))) ≤ 2^j/2^(2^(i+1))*(1/2)^l := by
        rw [one_div,inv_pow,← div_eq_mul_inv,div_div,← pow_add]
        have : (2:ℝ)^(2^(i+1)+l) ≤ 2^(2^(l+(i+1))) := pow_le_pow_right₀ (by norm_num) e
        gcongr
      rw [mul_assoc]
      exact mul_le_mul a r (by positivity) δ0
    · positivity
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at b
  rw [ep,← t0]
  have : (1-1/2:ℝ)⁻¹ = 2 := by norm_num
  rw [this] at b
  linarith

omit hs in
lemma two_sum (n : ℕ) : ∑ j ∈ range n, (2:ℝ)^j ≤ 2^n := by
  rw [geom_sum_eq (by norm_num)]; norm_num

omit hs in
lemma two_ico (a b : ℕ) : ∑ j ∈ Ico a b, 1/(2:ℝ)^j ≤ 2*(1/2)^a := by
  rcases le_total a b with h | h
  · obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
    have : ∑ j ∈ range c, 1/(2:ℝ)^(a+j) = (1/2)^a*∑ j ∈ range c, (1/2:ℝ)^j := by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by rw [← pow_add,one_div_pow]
    rw [this,geom_sum_eq (by norm_num)]
    have p : (0:ℝ) < (1/2)^c := by positivity
    have q : (0:ℝ) < (1/2)^a := by positivity
    rw [show ((1/2:ℝ)^c-1)/(1/2-1) = 2-2*(1/2)^c by ring]
    nlinarith
  · rw [Ico_eq_empty (by omega),sum_empty]; positivity

/-- **Proposition 4**, the block sums of ε_j tend to 0. -/
theorem block_sums (h0 : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun i => ∑ j ∈ Ico (2^i) (2^(i+1)), ep s j) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun b hb => .of_forall fun i => hb.trans_le (sum_nonneg fun j _ => (ep_pos hs j).le),fun b b0 => ?_⟩
  obtain ⟨i0,h⟩ := eventually_atTop.1 (h0.eventually (gt_mem_nhds (show 0 < b/4 by linarith)))
  have g : Tendsto (fun i : ℕ => 2*(1/2:ℝ)^i) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).const_mul 2
    rwa [mul_zero] at this
  filter_upwards [g.eventually (gt_mem_nhds (show 0 < b/2 by linarith)),eventually_ge_atTop (i0+1)] with i h1 h2
  have : ∑ j ∈ Ico (2^i) (2^(i+1)), ep s j ≤ ∑ j ∈ Ico (2^i) (2^(i+1)), (1/2^j+2*(b/4)*(2^j/2^(2^(i+1)))) :=
    sum_le_sum fun j hj => ep_block hs (by omega) (fun l hl => (h l (by omega)).le) (mem_Ico.1 hj).1
  rw [sum_add_distrib,← mul_sum,← sum_div] at this
  have a := two_ico (2^i) (2^(i+1))
  have c : ∑ j ∈ Ico (2^i) (2^(i+1)), (2:ℝ)^j ≤ 2^(2^(i+1)) :=
    (sum_le_sum_of_subset_of_nonneg (fun j hj => mem_range.2 (mem_Ico.1 hj).2) fun _ _ _ => by positivity).trans (two_sum _)
  have c' := div_le_one_of_le₀ c (by positivity)
  have e : (1/2:ℝ)^(2^i) ≤ (1/2)^i := pow_le_pow_of_le_one (by norm_num) (by norm_num) Nat.lt_two_pow_self.le
  have := mul_le_mul_of_nonneg_left c' (show 0 ≤ 2*(b/4) by linarith)
  linarith

/-! ### The bounds for the signs -/

omit hs in
/-- The signs with the waves a ≤ i < m. -/
noncomputable def gg (s : ℕ → ℝ) (a m : ℕ) (t : ℕ) : ℝ := cl (th s a m t)

lemma gg_shift (ha : 2 ≤ a) (t : ℤ) (n j : ℕ) (hn : n ≤ 2^j)
    (h : n = 2^j ∨ ∀ i, a ≤ i → j < 2^i) : |th s a m (t+n)-th s a m t| ≤ 4*(ep s j-1/2^j) := by
  have e := ep_fin hs j (Ico a m)
  have : |th s a m (t+n)-th s a m t| ≤ ∑ i ∈ Ico a m, 4*tm s j i := by
    unfold th; rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
    have hi := mem_Ico.1 hi
    obtain ⟨s0,-⟩ := hs i (by omega)
    rw [← mul_sub,abs_mul,abs_of_pos s0]
    by_cases c : j < 2^i
    · have := w_lip (i := i) (by omega) t n
      have n' : (n:ℝ) ≤ 2^j := by exact_mod_cast hn
      have r : 4*((n:ℝ)/2^(2^i)) ≤ 4*(2^j/2^(2^i)) := by gcongr
      rw [tm,ite_eq_left ⟨by omega,c⟩]
      have := mul_le_mul_of_nonneg_left (this.trans r) s0.le
      linarith
    · rcases h with h | h
      · rw [h,w_per (by omega) (by omega),sub_self,abs_zero,mul_zero]
        linarith [tm_nonneg hs j i]
      · exact absurd (h i hi.1) c
  rw [← mul_sum] at this
  linarith

/-- Neighbours. -/
lemma nbr (ha : 2 ≤ a) (j p : ℕ) : |f (sg (gg s a m)) j (p+1)-f (sg (gg s a m)) j p| ≤ 4*ep s j := by
  have n1 := f_near (gg s a m) j p
  have n2 := f_near (gg s a m) j (p+1)
  have M0 : (0:ℝ) < 2^j := by positivity
  have d : |(∑ t ∈ range (2^j), gg s a m ((p+1)*2^j+t))/2^j-(∑ t ∈ range (2^j), gg s a m (p*2^j+t))/2^j| ≤ 4*(ep s j-1/2^j) := by
    rw [← sub_div,← sum_sub_distrib,abs_div,abs_of_pos M0,div_le_iff₀ M0]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have := sum_le_card_nsmul (range (2^j)) (fun t => |gg s a m ((p+1)*2^j+t)-gg s a m (p*2^j+t)|) (4*(ep s j-1/2^j))
      fun t _ => by
        refine (cl_lip _ _).trans ?_
        have := gg_shift (m := m) hs ha ((p*2^j+t:ℕ):ℤ) (2^j) j le_rfl (.inl rfl)
        rwa [show ((p*2^j+t:ℕ):ℤ)+(2^j:ℕ) = (((p+1)*2^j+t:ℕ):ℤ) by push_cast; ring] at this
    rw [card_range,nsmul_eq_mul] at this; push_cast at this; linarith
  have e : 2/(2:ℝ)^j = 2*(1/2^j) := by ring
  rw [e] at n1 n2
  rw [abs_le] at *
  constructor <;> linarith [n1.1,n1.2,n2.1,n2.2,d.1,d.2]

omit hs in
lemma hts {x : ℕ → ℤ} {j : ℕ} {c : ℝ} (h : ∀ p, |f x j (p+1)-f x j p| ≤ 2*c) (p : ℕ) :
    |f x (j+1) (p/2)-f x j p| ≤ c := by
  rw [f_two]
  have h := abs_le.1 (h (2*(p/2)))
  rcases Nat.mod_two_eq_zero_or_one p with e | e
  · have : 2*(p/2) = p := by omega
    rw [this] at h ⊢; rw [abs_le]; constructor <;> linarith [h.1,h.2]
  · have : 2*(p/2)+1 = p := by omega
    rw [this] at h ⊢; rw [abs_le]; constructor <;> linarith [h.1,h.2]

/-- The energy, with the waves a < i ≤ m between the heights 2^a and 2^m. -/
lemma energy (ha : 2 ≤ a) (hm : a < m) :
    Sq s (a+1) (m+1)/4-3/16*Sq s (a+1) (m+1)^2-16*ep s (2^a) ≤ En (sg (gg s (a+1) (m+1))) (2^a) (2^m) := by
  set k := 2^a with hk
  set H := 2^m with hH
  have kH : k ≤ H := Nat.pow_le_pow_right (by norm_num) hm.le
  set u := gg s (a+1) (m+1) with hu
  have M0 : (0:ℝ) < 2^H := by positivity
  have K0 : (0:ℝ) < 2^k := by positivity
  have hH' : ∀ i < m+1, 2^i ≤ H := fun i hi => Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨m2,-,m4⟩ := moments (s := s) (show 2 ≤ a+1 by omega) (show a+1 ≤ m+1 by omega) hH'
  have zero : ∑ t ∈ range (2^H), u t = 0 := by
    have := per_neg (M := 2^H) (u := fun t => cl (th s (a+1) (m+1) t)) fun t => by rw [th_per (by omega) hH']
    simp only [th_neg,cl_neg,sum_neg_distrib] at this
    change ∑ t ∈ range (2^H), cl (th s (a+1) (m+1) (t:ℤ)) = 0
    linarith
  have top : ∀ t < 2^H, |f (sg u) H (t/2^H)| ≤ 2/2^k := by
    intro t ht
    have := f_near u H 0
    simp only [zero_mul,zero_add,zero,zero_div,sub_zero] at this
    rw [Nat.div_eq_of_lt ht]
    refine this.trans ?_
    have : (2:ℝ)^k ≤ 2^H := pow_le_pow_right₀ (by norm_num) kH
    gcongr
  have bot : ∀ t : ℕ, |f (sg u) k (t/2^k)-u t| ≤ 2/2^k+4*(ep s k-1/2^k) := by
    intro t
    have n := f_near u k (t/2^k)
    have d : |(∑ r ∈ range (2^k), u (t/2^k*2^k+r))/2^k-u t| ≤ 4*(ep s k-1/2^k) := by
      have e : (∑ r ∈ range (2^k), u (t/2^k*2^k+r))/2^k-u t = (∑ r ∈ range (2^k), (u (t/2^k*2^k+r)-u t))/2^k := by
        rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]; push_cast; field_simp
      rw [e,abs_div,abs_of_pos K0,div_le_iff₀ K0]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have := sum_le_card_nsmul (range (2^k)) (fun r => |u (t/2^k*2^k+r)-u t|) (4*(ep s k-1/2^k)) fun r hr => by
        refine (cl_lip _ _).trans ?_
        have hr := mem_range.1 hr
        have dm := Nat.div_add_mod t (2^k)
        have ml := Nat.mod_lt t (show 0 < 2^k by positivity)
        rw [mul_comm] at dm
        have far : ∀ i, a+1 ≤ i → k < 2^i := fun i hi => Nat.pow_lt_pow_right (by norm_num) (by omega)
        rcases le_total (t % 2^k) r with c | c
        · have := gg_shift (m := m+1) hs (show 2 ≤ a+1 by omega) (t:ℤ) (r-t%2^k) k (by omega) (.inr far)
          rwa [show (t:ℤ)+((r-t%2^k:ℕ):ℤ) = ((t/2^k*2^k+r:ℕ):ℤ) by omega] at this
        · have := gg_shift (m := m+1) hs (show 2 ≤ a+1 by omega) ((t/2^k*2^k+r:ℕ):ℤ) (t%2^k-r) k (by omega) (.inr far)
          rw [show ((t/2^k*2^k+r:ℕ):ℤ)+((t%2^k-r:ℕ):ℤ) = (t:ℤ) by omega] at this
          rwa [abs_sub_comm]
      rw [card_range,nsmul_eq_mul] at this; push_cast at this; linarith
    exact (abs_sub_le _ _ _).trans (add_le_add n d)
  have low : ∀ t ∈ range (2^H), th s (a+1) (m+1) t^2-th s (a+1) (m+1) t^4/4-16*ep s k ≤
      (f (sg u) H (t/2^H)-f (sg u) k (t/2^k))^2 := by
    intro t ht
    have a1 := top t (mem_range.1 ht)
    have a2 := bot t
    have a3 := cl_sq (th s (a+1) (m+1) t)
    have a4 : |u t| ≤ 1 := cl_abs _
    change _ ≤ u t^2 at a3
    set v := f (sg u) H (t/2^H)-f (sg u) k (t/2^k)+u t with hv
    have a5 : |v| ≤ 8*ep s k := by
      have e : 2/(2:ℝ)^k = 2*(1/2^k) := by ring
      have := ep_pos hs k
      rw [e] at a1 a2
      rw [abs_le] at *
      constructor <;> linarith [a1.1,a1.2,a2.1,a2.2]
    have a6 : |v*u t| ≤ 8*ep s k := by
      rw [abs_mul]
      have := mul_le_mul a5 a4 (abs_nonneg _) (by linarith [ep_pos hs k])
      linarith
    have a7 := (abs_le.1 a6).2
    rw [show f (sg u) H (t/2^H)-f (sg u) k (t/2^k) = v-u t by rw [hv]; ring]
    nlinarith [sq_nonneg v]
  have := sum_le_sum low
  rw [sum_sub_distrib,sum_sub_distrib,← sum_div,sum_const,card_range,nsmul_eq_mul] at this
  push_cast at this
  rw [En,le_div_iff₀ M0]
  linarith

omit hs in
lemma pick (h0 : Tendsto s atTop (𝓝 0)) (hd : ¬Summable fun i => s i^2) :
    ∃ i0, ∀ a ≥ i0, ∃ m, a < m ∧ 2/3 ≤ Sq s (a+1) (m+1) ∧ Sq s (a+1) (m+1) ≤ 3/4 := by
  obtain ⟨i0,h⟩ := eventually_atTop.1 (h0.eventually (Metric.ball_mem_nhds 0 (show (0:ℝ) < 1/4 by norm_num)))
  refine ⟨i0,fun a ha => ?_⟩
  have ex : ∃ n, 2/3 ≤ Sq s (a+1) (a+1+n) := by
    by_contra no
    push Not at no
    refine hd ((summable_nat_add_iff (a+1)).1 (summable_of_sum_range_le (c := 2/3) (fun _ => sq_nonneg _) fun n => ?_))
    have := (no n).le
    unfold Sq at this
    rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left] at this
    exact (sum_congr rfl fun i _ => by rw [add_comm]).trans_le this
  classical
  have hf := Nat.find_spec ex
  set n := Nat.find ex with hn
  have n0 : n ≠ 0 := by
    intro e; rw [e] at hf; simp only [Sq,add_zero,Ico_self,sum_empty] at hf; norm_num at hf
  obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero n0
  have small := Nat.find_min ex (show l < Nat.find ex by omega)
  rw [not_le] at small
  refine ⟨a+n,by omega,by rwa [show a+n+1 = a+1+n by omega],?_⟩
  have e : Sq s (a+1) (a+n+1) = Sq s (a+1) (a+1+l)+s (a+1+l)^2 := by
    rw [show a+n+1 = a+1+l+1 by omega]; exact sum_Ico_succ_top (by omega) _
  have b := h (a+1+l) (by omega)
  rw [dist_zero_right,Real.norm_eq_abs] at b
  have : s (a+1+l)^2 ≤ 1/16 := by rw [← sq_abs]; nlinarith [abs_nonneg (s (a+1+l))]
  rw [e]; linarith

/-- **Proposition 4 (barrier model)**. The signs x n are defined on all of ℕ; the note uses the first
2^{H_n} of them. -/
theorem four (h0 : Tendsto s atTop (𝓝 0)) (hd : ¬Summable fun i => s i^2) :
    ∃ (H K : ℕ → ℕ) (x : ℕ → ℕ → ℤ), (∀ n, K n < H n) ∧ Tendsto K atTop atTop ∧ (∀ n t, x n t = 1 ∨ x n t = -1) ∧
      (∀ n j p, |f (x n) j (p+1)-f (x n) j p| ≤ 14*ep s j) ∧
      (∀ n j p, |f (x n) (j+1) (p/2)-f (x n) j p| ≤ 7*ep s j) ∧
      ∀ᶠ n in atTop, 0.07 < En (x n) (K n) (H n) := by
  obtain ⟨i0,h⟩ := pick h0 hd
  choose! m h1 h2 h3 using h
  have pw : ∀ n, n ≤ 2^(i0+2+n) := fun n => (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have nb : ∀ n j p, |f (sg (gg s (i0+2+n+1) (m (i0+2+n)+1))) j (p+1)-f (sg (gg s (i0+2+n+1) (m (i0+2+n)+1))) j p| ≤ 14*ep s j :=
    fun n j p => (nbr hs (by omega) j p).trans (by linarith [ep_pos hs j])
  refine ⟨fun n => 2^m (i0+2+n),fun n => 2^(i0+2+n),fun n => sg (gg s (i0+2+n+1) (m (i0+2+n)+1)),
    fun n => Nat.pow_lt_pow_right (by norm_num) (h1 _ (by omega)),tendsto_atTop_mono pw tendsto_id,
    fun n t => sg_pm (fun _ => cl_abs _) t,nb,
    fun n j p => hts (fun p => (nb n j p).trans_eq (by ring)) p,?_⟩
  have shift : Tendsto (fun n => i0+2+n) atTop atTop := tendsto_atTop_mono (fun n => Nat.le_add_left _ _) tendsto_id
  filter_upwards [((block_sums hs h0).comp shift).eventually (gt_mem_nhds (show (0:ℝ) < 1/2000 by norm_num))] with n hn
  have e : ep s (2^(i0+2+n)) ≤ ∑ j ∈ Ico (2^(i0+2+n)) (2^(i0+2+n+1)), ep s j :=
    single_le_sum (f := ep s) (fun j _ => (ep_pos hs j).le) (mem_Ico.2 ⟨le_rfl,Nat.pow_lt_pow_right (by norm_num) (by omega)⟩)
  have := energy hs (show 2 ≤ i0+2+n by omega) (h1 _ (by omega))
  refine lt_of_lt_of_le ?_ this
  have a1 := h2 (i0+2+n) (by omega)
  have a2 := h3 (i0+2+n) (by omega)
  change ∑ j ∈ Ico (2^(i0+2+n)) (2^(i0+2+n+1)), ep s j < 1/2000 at hn
  nlinarith

/-! ### §7.2 -/

/-- Σε_j² = ∞. -/
theorem ep_sq (hd : ¬Summable fun i => s i^2) : ¬Summable fun j => ep s j^2 := by
  intro h
  have inj : Function.Injective fun i : ℕ => 2^(i+2)-1 := fun a b e => by
    have e : 2^(a+2)-1 = 2^(b+2)-1 := e
    have p := Nat.one_le_two_pow (n := a+2)
    have q := Nat.one_le_two_pow (n := b+2)
    have := Nat.pow_right_injective le_rfl (show 2^(a+2) = 2^(b+2) by omega)
    omega
  have c := (h.comp_injective inj).mul_left 4
  refine hd ((summable_nat_add_iff 2).1 (Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => ?_) c))
  change s (i+2)^2 ≤ 4*ep s (2^(i+2)-1)^2
  have p := Nat.one_le_two_pow (n := i+2)
  have a := ep_fin hs (2^(i+2)-1) {i+2}
  rw [sum_singleton,tm,ite_eq_left ⟨by omega,by omega⟩] at a
  have e : (2:ℝ)^(2^(i+2)-1)/2^(2^(i+2)) = 1/2 := by
    rw [div_eq_div_iff (by positivity) (by norm_num),one_mul,← pow_succ]; congr 1; omega
  rw [e] at a
  have s0 := (hs (i+2) (by omega)).1
  have : (0:ℝ) < 1/2^(2^(i+2)-1) := by positivity
  nlinarith

omit hs in
/-- The first three facts of §3 give an energy bound C·Σε_j²: in a dyadic model orthogonality and
the bound between consecutive heights suffice. -/
theorem energy_le {x : ℕ → ℤ} {e : ℕ → ℝ} (h : ∀ j p, |f x (j+1) (p/2)-f x j p| ≤ e j) (hkH : k ≤ H) :
    En x k H ≤ ∑ j ∈ Ico k H, e j^2 := by
  have blk : ∀ k n, ∀ F : ℕ → ℝ, ∑ t ∈ range (2^(k+n)), F (t/2^k) = 2^k*∑ p ∈ range (2^n), F p := by
    intro k n F
    rw [pow_add,mul_comm (2^k)]
    induction (2^n) with
    | zero => simp
    | succ N ih =>
      rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ,mul_add]
      congr 1
      rw [sum_congr rfl fun t ht => show F ((N*2^k+t)/2^k) = F N by
        rw [mul_comm,Nat.mul_add_div (by positivity),Nat.div_eq_of_lt (mem_range.1 ht),add_zero],
        sum_const,card_range,nsmul_eq_mul]
      push_cast; ring
  have one : ∀ k n, k+n = H → (∑ t ∈ range (2^H), (f x H (t/2^H)-f x k (t/2^k))^2) =
      2^k*∑ p ∈ range (2^n), (f x H 0-f x k p)^2 := by
    intro k n e
    rw [← blk k n fun p => (f x H 0-f x k p)^2,e]
    exact sum_congr rfl fun t ht => by rw [Nat.div_eq_of_lt (mem_range.1 ht)]
  have pair : ∀ n (F : ℕ → ℝ), ∑ p ∈ range (2^(n+1)), F p = ∑ p ∈ range (2^n), (F (2*p)+F (2*p+1)) := by
    intro n F
    rw [pow_succ]
    induction (2^n) with
    | zero => simp
    | succ N ih => rw [Nat.succ_mul,sum_range_succ,sum_range_succ,ih,sum_range_succ,mul_comm N 2]; ring
  have key : ∀ n k, k+n = H → 2^k*∑ p ∈ range (2^n), (f x H 0-f x k p)^2 ≤ 2^H*∑ j ∈ Ico k H, e j^2 := by
    intro n
    induction n with
    | zero => intro k e; rw [Nat.add_zero] at e; simp [e]
    | succ n ih =>
      intro k ek
      have a := ih (k+1) (by omega)
      rw [sum_eq_sum_Ico_succ_bot (by omega)]
      have b : ∑ p ∈ range (2^(n+1)), (f x H 0-f x k p)^2 ≤
          2*∑ p ∈ range (2^n), (f x H 0-f x (k+1) p)^2+2^n*(2*e k^2) := by
        rw [pair,mul_sum]
        have : (2:ℝ)^n*(2*e k^2) = ∑ p ∈ range (2^n), 2*e k^2 := by
          rw [sum_const,card_range,nsmul_eq_mul]; push_cast; ring
        rw [this,← sum_add_distrib]
        refine sum_le_sum fun p _ => ?_
        have c := h k (2*p)
        rw [Nat.mul_div_cancel_left _ (by norm_num),f_two] at c
        have : ((f x k (2*p)+f x k (2*p+1))/2-f x k (2*p))^2 ≤ e k^2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) c 2
        rw [f_two]
        nlinarith
      have M : (2:ℝ)^H = 2^k*2^n*2 := by rw [← ek,← add_assoc,pow_succ,pow_add]
      have b' := mul_le_mul_of_nonneg_left b (show (0:ℝ) ≤ 2^k by positivity)
      rw [pow_succ] at a
      rw [mul_add]
      have : (2:ℝ)^k*(2^n*(2*e k^2)) = 2^H*e k^2 := by rw [M]; ring
      linarith
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hkH
  rw [En,div_le_iff₀ (by positivity),one k n hn.symm]
  linarith [key n k hn.symm]

/-! The choice s_i = i^{-1/2}. -/

omit hs in
/-- s_i = i^{-1/2}. -/
noncomputable def rt (i : ℕ) : ℝ := (i:ℝ)^(-(1/2):ℝ)

omit hs in
lemma rt_ok (i : ℕ) (h : 2 ≤ i) : 0 < rt i ∧ rt i < 1 := by
  have : (1:ℝ) < i := by exact_mod_cast h
  exact ⟨Real.rpow_pos_of_pos (by linarith) _,Real.rpow_lt_one_of_one_lt_of_neg this (by norm_num)⟩

omit hs in
lemma rt_lim : Tendsto rt atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop

omit hs in
lemma rt_sq : ¬Summable fun i => rt i^2 := by
  have e : (fun i => rt i^2) = fun i : ℕ => 1/(i:ℝ) := by
    funext i
    rw [rt,← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg i),one_div (i:ℝ),← Real.rpow_neg_one (i:ℝ)]
    congr 1; norm_num
  rw [e]; exact Real.not_summable_one_div_natCast

omit hs in
lemma rt_block (i : ℕ) {j : ℕ} (hj : 2^(i+1) ≤ j) :
    ep rt j ≤ 1/2^j+2*rt (i+2)*(2^j/2^(2^(i+2))) := by
  refine ep_block rt_ok (by omega) (fun l hl => ?_) hj
  have a : (0:ℝ) < (i+2:ℕ) := by positivity
  have b : ((i+2:ℕ):ℝ) ≤ l := by exact_mod_cast hl
  exact Real.rpow_le_rpow_of_nonpos a b (by norm_num)

omit hs in
lemma rt_low (i : ℕ) {m : ℕ} (hm : 2^(i+1) ≤ m) : (1/2:ℝ)^m ≤ rt (i+2) := by
  have a : (1:ℝ) ≤ (i+2:ℕ) := by exact_mod_cast (by omega : 1 ≤ i+2)
  have b : i+2 ≤ 2^m := by
    have h1 : i+1 < 2^(i+1) := Nat.lt_two_pow_self
    have h2 : m < 2^m := Nat.lt_two_pow_self
    omega
  have b : ((i+2:ℕ):ℝ) ≤ 2^m := by exact_mod_cast b
  have c : ((i+2:ℕ):ℝ)^(-1:ℝ) ≤ rt (i+2) := Real.rpow_le_rpow_of_exponent_le a (by norm_num)
  rw [Real.rpow_neg_one] at c
  rw [one_div,inv_pow]
  exact (inv_anti₀ (by linarith) b).trans c

omit hs in
/-- For s_i = i^{-1/2} the sum Σε_j^p is finite for every p > 2. -/
theorem ep_pow {p : ℝ} (hp : 2 < p) : Summable fun j => ep rt j^p := by
  have e0 := fun j => (ep_pos rt_ok j).le
  have blk : ∀ i, ∑ j ∈ Ico (2^(i+1)) (2^(i+2)), ep rt j^p ≤ 4*3^(p-1)*((i+2:ℕ):ℝ)^(-(p/2)) := by
    intro i
    set δ := rt (i+2) with hδ
    have δ0 : 0 < δ := (rt_ok (i+2) (by omega)).1
    have pt : ∀ j ∈ Ico (2^(i+1)) (2^(i+2)), ep rt j^p ≤ (3*δ)^(p-1)*(1/2^j+2*δ*(2^j/2^(2^(i+2)))) := by
      intro j hj
      obtain ⟨h1,h2⟩ := mem_Ico.1 hj
      have a := rt_block i h1
      have b := rt_low i h1
      have c : (2:ℝ)^j/2^(2^(i+2)) ≤ 1 :=
        div_le_one_of_le₀ (pow_le_pow_right₀ (by norm_num) h2.le) (by positivity)
      have d := mul_le_mul_of_nonneg_left c (show 0 ≤ 2*δ by linarith)
      rw [one_div_pow] at b
      have f : ep rt j ≤ 3*δ := by linarith
      have g : ep rt j^p = ep rt j^(p-1)*ep rt j := by
        rw [← Real.rpow_add_one (ep_pos rt_ok j).ne']; congr 1; ring
      rw [g]
      exact mul_le_mul (Real.rpow_le_rpow (e0 j) f (by linarith)) a (e0 j) (by positivity)
    have := sum_le_sum pt
    rw [← mul_sum,sum_add_distrib,← mul_sum,← sum_div] at this
    have a := two_ico (2^(i+1)) (2^(i+2))
    have b := rt_low i (le_refl (2^(i+1)))
    have c : ∑ j ∈ Ico (2^(i+1)) (2^(i+2)), (2:ℝ)^j ≤ 2^(2^(i+2)) :=
      (sum_le_sum_of_subset_of_nonneg (fun j hj => mem_range.2 (mem_Ico.1 hj).2) fun _ _ _ => by positivity).trans (two_sum _)
    have d := mul_le_mul_of_nonneg_left (div_le_one_of_le₀ c (by positivity)) (show 0 ≤ 2*δ by linarith)
    refine this.trans ((mul_le_mul_of_nonneg_left (show _ ≤ 4*δ by linarith) (by positivity)).trans_eq ?_)
    have e : ((i+2:ℕ):ℝ)^(-(p/2)) = δ^(p-1)*δ := by
      rw [← Real.rpow_add_one δ0.ne',hδ,rt,← Real.rpow_mul (Nat.cast_nonneg _)]; congr 1; ring
    rw [e,Real.mul_rpow (by norm_num) δ0.le]; ring
  have maj : Summable fun i : ℕ => 4*3^(p-1)*((i+2:ℕ):ℝ)^(-(p/2)) :=
    ((summable_nat_add_iff 2).2 (Real.summable_nat_rpow.2 (by linarith : -(p/2) < -1))).mul_left _
  have m0 : ∀ i : ℕ, 0 ≤ 4*3^(p-1)*((i+2:ℕ):ℝ)^(-(p/2)) := fun i => by positivity
  have step : ∀ n, ∑ j ∈ range (2^(n+1)), ep rt j^p ≤
      ∑ j ∈ range 2, ep rt j^p+∑ i ∈ range n, 4*3^(p-1)*((i+2:ℕ):ℝ)^(-(p/2)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← sum_range_add_sum_Ico _ (Nat.pow_le_pow_right (show 0 < 2 by norm_num) (Nat.le_succ (n+1))),
        sum_range_succ _ n]
      linarith [blk n]
  refine summable_of_sum_range_le (fun j => Real.rpow_nonneg (e0 j) p) (c := ∑ j ∈ range 2, ep rt j^p+∑' i : ℕ, 4*3^(p-1)*((i+2:ℕ):ℝ)^(-(p/2))) fun n => ?_
  have sub : range n ⊆ range (2^(n+1)) := fun j hj => mem_range.2 <| by
    have := mem_range.1 hj
    have := Nat.lt_two_pow_self (n := n+1)
    omega
  refine (sum_le_sum_of_subset_of_nonneg sub fun j _ _ => Real.rpow_nonneg (e0 j) p).trans ((step n).trans ?_)
  linarith [maj.sum_le_tsum (range n) fun i _ => m0 i]

omit hs in
/-- §7.2 in one statement: a sequence ε whose block sums tend to 0 and with Σε_j^p < ∞ for all p > 2,
and models with the bounds of Proposition 4 in which the energy between two heights that tend to
infinity stays above 0.07. -/
theorem seven_two : ∃ e : ℕ → ℝ, Tendsto (fun i => ∑ j ∈ Ico (2^i) (2^(i+1)), e j) atTop (𝓝 0) ∧
    (∀ p : ℝ, 2 < p → Summable fun j => e j^p) ∧
    ∃ (H K : ℕ → ℕ) (x : ℕ → ℕ → ℤ), (∀ n, K n < H n) ∧ Tendsto K atTop atTop ∧ (∀ n t, x n t = 1 ∨ x n t = -1) ∧
      (∀ n j p, |f (x n) j (p+1)-f (x n) j p| ≤ 14*e j) ∧
      (∀ n j p, |f (x n) (j+1) (p/2)-f (x n) j p| ≤ 7*e j) ∧
      ∀ᶠ n in atTop, 0.07 < En (x n) (K n) (H n) :=
  ⟨ep rt,block_sums rt_ok rt_lim,fun _ => ep_pow,four rt_ok rt_lim rt_sq⟩

end Kol.Om.Bar
