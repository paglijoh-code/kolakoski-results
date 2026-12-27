import MixRuns
import MixRecur

/-! mixed-alphabets, Theorem 1(b) and (c): the matrix of the table is primitive, x is linearly
recurrent, and the letter b has a uniform frequency. -/
namespace Kol.MA
open Finset Matrix Kol.Perron
variable {k : ℕ}

/-- M(t,s) is the number of symbols s in σ(t). -/
def Mx (k : ℕ) : Matrix Symb Symb ℝ := fun t s => ((sigma k t).count s : ℝ)

lemma list_count (l : List Symb) (q : Symb → ℝ) :
    (l.map q).sum = ∑ s, (l.count s : ℝ)*q s := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons,List.sum_cons,ih]
    simp only [List.count_cons,Nat.cast_add,add_mul,sum_add_distrib]
    rw [add_comm]
    congr 1
    rw [sum_eq_single x (fun z _ h => by simp [Ne.symm h]) (fun h => absurd (mem_univ x) h)]
    simp

lemma mx_sigma (t : Symb) (q : Symb → ℝ) : ((sigma k t).map q).sum = (Mx k *ᵥ q) t :=
  list_count _ _

lemma mx_tau (t : Symb) (q : Symb → ℝ) : ((tau k t).map q).sum = (Mx k *ᵥ q) t := by
  rw [← mx_sigma]; unfold tau; rw [List.map_reverse,List.sum_reverse]

/-- Symbols that n steps of the table reach from t. -/
def reach : ℕ → Symb → List Symb
  | 0, t => [t]
  | n+1, t => ((w t).flatMap (reach n)).dedup

lemma mx_nn (n : ℕ) : ∀ t s, 0 ≤ (Mx k^n) t s := by
  induction n with
  | zero => intro t s; rw [pow_zero,Matrix.one_apply]; split <;> norm_num
  | succ n ih =>
    intro t s
    rw [pow_succ',Matrix.mul_apply]
    exact sum_nonneg fun z _ => mul_nonneg (Nat.cast_nonneg _) (ih z s)

lemma mx_one {t s : Symb} (h : s ∈ sigma k t) : 1 ≤ Mx k t s := by
  show (1:ℝ) ≤ ((sigma k t).count s : ℝ)
  exact_mod_cast List.count_pos_iff.mpr h

lemma reach_pow (hk : 1 ≤ k) (n : ℕ) : ∀ t, ∀ s ∈ reach n t, 1 ≤ (Mx k^n) t s := by
  induction n with
  | zero =>
    intro t s h
    obtain rfl : s = t := List.mem_singleton.mp h
    rw [pow_zero,Matrix.one_apply_eq]
  | succ n ih =>
    intro t s h
    obtain ⟨z,hz,h⟩ := List.mem_flatMap.mp (List.mem_dedup.mp h)
    have a : (1:ℝ) ≤ Mx k t z := mx_one ((sigma_mem hk t z).mpr hz)
    rw [pow_succ',Matrix.mul_apply]
    exact (one_le_mul_of_one_le_of_one_le a (ih z s h)).trans
      (single_le_sum (f := fun z => Mx k t z*(Mx k^n) z s)
        (fun z _ => mul_nonneg (Nat.cast_nonneg _) (mx_nn n z s)) (mem_univ z))

lemma reach_all : ∀ t s, s ∈ reach 11 t := by decide +kernel

/-- M is primitive: all entries of M¹¹ are positive. -/
theorem whole (hk : 1 ≤ k) : Whole (Mx k) 11 where
  nn _ _ := Nat.cast_nonneg _
  row t := by
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (sigma_ne hk t)
    exact ⟨x,mx_one hx⟩
  all t s := reach_pow hk 11 t s (reach_all t s)
  two := by decide

/-- The two symbol sequences. -/
def uv (k : ℕ) (a : Bool) : ℕ → Symb := if a then u k else v k

lemma par_v (hk : 1 ≤ k) : Par (Mx k) (v k) (u k) (sigma k) (Su (xs k)) where
  zero := rfl
  suc i := by rw [Su_succ,sigma_length]; rfl
  at' i j hj := v_block hk i j (by rwa [sigma_length] at hj)
  cnt := mx_sigma

lemma par_u (hk : 1 ≤ k) : Par (Mx k) (u k) (v k) (tau k) (Su (ys k)) where
  zero := rfl
  suc i := by rw [Su_succ,tau_length]; rfl
  at' i j hj := u_block hk i j (by rwa [tau_length] at hj)
  cnt := mx_tau

lemma fam (hk : 1 ≤ k) : Fam (Mx k) (uv k)
  | true => ⟨false,_,_,par_u hk⟩
  | false => ⟨true,_,_,par_v hk⟩

/-- Theorem 1(b). -/
theorem x_linrec (hk : 1 ≤ k) : LinRec (xs k) := (linrec (whole hk) (fam hk) true).map (pi k)

theorem x_complexity (hk : 1 ≤ k) :
    ∃ L : ℕ, ∀ n ≥ 1, (Fac (xs k) n).Finite ∧ (Fac (xs k) n).ncard ≤ L*n+1 :=
  (x_linrec hk).complexity

/-- The letter b has the uniform frequency f in x: windows of length l hold f·l + o(l) letters b,
uniformly in the place. -/
def UFreq (b : ℕ) (x : ℕ → ℕ) (f : ℝ) : Prop := ∀ ε > 0, ∃ N : ℕ, ∀ l ≥ N, ∀ a,
  |(((range l).filter fun j => x (a+j) = b).card : ℝ)-f*l| ≤ ε*l

/-- The indicator of the capitals. -/
def cap (t : Symb) : ℝ := if isCap t then 1 else 0

lemma ufreq (hk : 1 ≤ k) {f : ℝ} (F : Lim (Mx k) cap f) : UFreq (8*k) (xs k) f := fun ε he => by
  obtain ⟨N,h⟩ := freq (whole hk).prim (fam hk) F true ε he
  refine ⟨N,fun l hl a => ?_⟩
  have := h l hl a
  have e : ∑ j ∈ range l, cap (uv k true (a+j)) =
      (((range l).filter fun j => xs k (a+j) = 8*k).card : ℝ) := by
    rw [card_filter,Nat.cast_sum]
    refine sum_congr rfl fun j _ => ?_
    show cap (u k (a+j)) = _
    unfold cap xs pi lt
    cases isCap (u k (a+j)) <;> simp
    omega
  rwa [e] at this

/-- A uniform frequency is unique. -/
lemma UFreq.unique {b : ℕ} {x : ℕ → ℕ} {f g : ℝ} (F : UFreq b x f) (G : UFreq b x g) : f = g := by
  by_contra ne
  have p : 0 < |f-g|/3 := div_pos (abs_pos.mpr (sub_ne_zero.mpr ne)) three_pos
  obtain ⟨A,hA⟩ := F _ p
  obtain ⟨B,hB⟩ := G _ p
  have a := hA (A+B+1) (by omega) 0
  have b := hB (A+B+1) (by omega) 0
  have L : (0:ℝ) < (A+B+1 : ℕ) := by positivity
  set l : ℝ := ((A+B+1 : ℕ) : ℝ)
  rw [abs_le] at a b
  rcases abs_cases (f-g) with c | c <;> nlinarith

/-- The mean of a column under the limit frequencies. -/
noncomputable def mean (hk : 1 ≤ k) (q : Symb → ℝ) : ℝ := (lim_ex (whole hk).prim q).choose

lemma mean_lim (hk : 1 ≤ k) (q : Symb → ℝ) : Lim (Mx k) q (mean hk q) :=
  (lim_ex (whole hk).prim q).choose_spec

lemma mean_lin (hk : 1 ≤ k) (a b : ℝ) (q r : Symb → ℝ) :
    mean hk (fun t => a*q t+b*r t) = a*mean hk q+b*mean hk r :=
  (mean_lim hk _).unique (whole hk).prim ((mean_lim hk q).lin (whole hk).prim (mean_lim hk r) a b)

lemma mean_one (hk : 1 ≤ k) : mean hk (fun _ => 1) = 1 :=
  (mean_lim hk _).unique (whole hk).prim (lim_one (whole hk).prim)

lemma mean_mono (hk : 1 ≤ k) {q r : Symb → ℝ} (h : ∀ t, q t ≤ r t) : mean hk q ≤ mean hk r :=
  (mean_lim hk q).le (whole hk).prim (mean_lim hk r) ⟨0,fun m _ s => by
    show ∑ t, (Mx k^m) s t*q t ≤ ∑ t, (Mx k^m) s t*r t
    exact sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (h t) (mx_nn m s t)⟩

/-- The largest eigenvalue, as the mean of the row sums. -/
noncomputable def lam (hk : 1 ≤ k) : ℝ := mean hk (Mx k *ᵥ fun _ => 1)

/-- The frequencies are a left eigenvector: φ(Mq) = λ φ(q). -/
lemma mean_step (hk : 1 ≤ k) (q : Symb → ℝ) : mean hk (Mx k *ᵥ q) = lam hk*mean hk q := by
  have H := (whole hk).prim
  refine (mean_lim hk _).unique H fun ε he => ?_
  obtain ⟨R,hR⟩ : ∃ R : ℝ, 0 < R ∧ ∀ m s, len (Mx k) (m+1) s ≤ R*len (Mx k) m s := by
    obtain ⟨y,hy⟩ := Finite.exists_max fun t => len (Mx k) 1 t
    refine ⟨len (Mx k) 1 y,len_pos H 1 y,fun m s => ?_⟩
    rw [len_add,show len (Mx k) m s = ∑ z, (Mx k^m) s z*1 from rfl,mul_sum]
    refine sum_le_sum fun z _ => ?_
    rw [mul_one,mul_comm]
    exact mul_le_mul_of_nonneg_right (hy z) (mx_nn m s z)
  have K : 0 < R+|mean hk q|+1 := by have := abs_nonneg (mean hk q); linarith [hR.1]
  obtain ⟨A,hA⟩ := mean_lim hk q (ε/(R+|mean hk q|+1)) (div_pos he K)
  obtain ⟨B,hB⟩ := mean_lim hk (Mx k *ᵥ fun _ => 1) (ε/(R+|mean hk q|+1)) (div_pos he K)
  refine ⟨A+B,fun m hm s => ?_⟩
  have a := hA (m+1) (by omega) s
  have b := hB m (by omega) s
  rw [← it_succ'] at b ⊢
  change |len (Mx k) (m+1) s-lam hk*len (Mx k) m s| ≤ _ at b
  have L := len_pos H m s
  have r := hR.2 m s
  set δ := ε/(R+|mean hk q|+1)
  have δ0 : 0 < δ := div_pos he K
  have e : δ*(R+|mean hk q|+1) = ε := div_mul_cancel₀ _ K.ne'
  calc _ = |(It (Mx k) (m+1) q s-mean hk q*len (Mx k) (m+1) s)+
        mean hk q*(len (Mx k) (m+1) s-lam hk*len (Mx k) m s)| := by congr 1; ring
    _ ≤ δ*len (Mx k) (m+1) s+|mean hk q| * (δ*len (Mx k) m s) := by
        refine (abs_add_le _ _).trans (add_le_add a ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left b (abs_nonneg _)
    _ ≤ δ*(R*len (Mx k) m s)+|mean hk q| * (δ*len (Mx k) m s) :=
        add_le_add (mul_le_mul_of_nonneg_left r δ0.le) le_rfl
    _ ≤ _ := by rw [← e]; nlinarith [mul_pos δ0 L]

lemma lam_ge (hk : 1 ≤ k) : 1 ≤ lam hk := by
  rw [← mean_one hk]
  exact mean_mono hk fun t => by
    have := (whole hk).one 1 t
    unfold len It at this
    rwa [pow_one] at this

lemma it_entry {q : Symb → ℝ} (h : ∀ t, 0 ≤ q t) (n : ℕ) (t z : Symb) :
    (Mx k^n) t z*q z ≤ It (Mx k) n q t := by
  show _ ≤ ∑ z, (Mx k^n) t z*q z
  exact single_le_sum (f := fun z => (Mx k^n) t z*q z)
    (fun z _ => mul_nonneg (mx_nn n t z) (h z)) (mem_univ z)

/-- Nonnegative columns that are not zero have a positive mean. -/
lemma mean_pos (hk : 1 ≤ k) {q : Symb → ℝ} (h : ∀ t, 0 ≤ q t) (z : Symb) (hz : 0 < q z) :
    0 < mean hk q := by
  have it (n : ℕ) : mean hk (It (Mx k) n q) = lam hk^n*mean hk q := by
    induction n with
    | zero => rw [it_zero,pow_zero,one_mul]
    | succ n ih => rw [it_succ,mean_step,ih]; ring
  have low : mean hk (fun t => q z*1+0*1) ≤ mean hk (It (Mx k) 11 q) := mean_mono hk fun t => by
    rw [mul_one,zero_mul,add_zero]
    refine (le_mul_of_one_le_left hz.le ((whole hk).all t z)).trans ?_
    exact it_entry h 11 t z
  rw [mean_lin hk (q z) 0 (fun _ => 1) (fun _ => 1),mean_one,it] at low
  have L : 0 < lam hk^11 := by have := lam_ge hk; positivity
  by_contra! w
  nlinarith

/-- The frequency of the letter b. -/
noncomputable def fb (hk : 1 ≤ k) : ℝ := mean hk cap

/-- (1): λ = 1 + (b-1) f. -/
lemma lam_eq (hk : 1 ≤ k) : lam hk = 1+(8*k-1)*fb hk := by
  unfold lam fb
  rw [show (Mx k *ᵥ fun _ => 1) = fun t => 1*1+(8*k-1)*cap t by
    funext t
    rw [← mx_sigma,List.map_const',List.sum_replicate,nsmul_eq_mul,mul_one,sigma_length]
    unfold pi lt cap
    cases isCap t <;> simp]
  rw [mean_lin hk 1 (8*k-1) (fun _ => 1) cap,mean_one,mul_one]

#print axioms x_linrec
#print axioms x_complexity
#print axioms ufreq
#print axioms mean_pos
#print axioms lam_eq
end Kol.MA
