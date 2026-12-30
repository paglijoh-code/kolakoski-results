import StrongRows
import Mathlib.Topology.Sequences
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! descendant-shares: long padded images at one common scale, one limiting profile of descendant
shares, and finitely many paths through it that pass near all late failures. -/
namespace Kol.Desc
open Kol.Pairs Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Filter Topology
variable {a b e i m n s t x y z M : ℕ} {C η : ℝ} {ω : ℕ → ℕ} {c : ℕ → ℕ → ℝ} {T : ℕ → ℕ}

/-! ### Counting last occurrences at separated places -/

/-- Short last occurrences at `M` separated places give many words with a last occurrence. -/
lemma ages_sep (y w : ℕ → ℕ) (big : ∀ i < M, n ≤ y i)
    (sep : ∀ i, i+1 < M → y i+n < y (i+1)) (short : ∀ i < M, w i ≤ n-n/2)
    (no : ∀ i < M, ¬ Hit 0 (y i) (y i+w i)) : M*(n/2+1) ≤ F n := by
  classical
  have mono {i j : ℕ} (ij : i < j) (hj : j < M) : y i+n < y j := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_lt ij
    clear ij
    induction d with
    | zero => exact sep i hj
    | succ d ih =>
      have a := ih (by omega)
      have b := sep (i+d+1) (by omega)
      rw [show i+(d+1)+1 = i+d+1+1 by omega]
      omega
  let T := ((Finset.range M) ×ˢ (Finset.range (n/2+1))).image fun p => y p.1-p.2
  have inj : Set.InjOn (fun p : ℕ × ℕ => y p.1-p.2)
      ((Finset.range M ×ˢ Finset.range (n/2+1) : Finset _) : Set (ℕ × ℕ)) := by
    rintro ⟨i,j⟩ hp ⟨i',j'⟩ hp' e
    have hp := Finset.mem_product.mp (Finset.mem_coe.mp hp)
    have hp' := Finset.mem_product.mp (Finset.mem_coe.mp hp')
    simp only [Finset.mem_range] at hp hp'
    have e : y i-j = y i'-j' := e
    have a := big i hp.1
    have a' := big i' hp'.1
    rcases lt_trichotomy i i' with l | rfl | l
    · have := mono l hp'.1; omega
    · rw [show j = j' by omega]
    · have := mono l hp.1; omega
  have card : T.card = M*(n/2+1) := by
    unfold T
    rw [Finset.card_image_of_injOn inj,Finset.card_product,Finset.card_range,Finset.card_range]
  rw [← card]
  apply count_F
  intro s hs hit
  obtain ⟨⟨i,j⟩,hp,rfl⟩ := Finset.mem_image.mp hs
  have hp := Finset.mem_product.mp hp
  simp only [Finset.mem_range] at hp
  have a := big i hp.1
  have b := short i hp.1
  exact no i hp.1 (hit.sub (show y i-j ≤ y i by omega) (Nat.le_add_right _ _)
    (show y i+w i ≤ y i-j+n by omega))

/-- If `F n ≤ C n` and `M > 2C+1`, then one of `M` separated last occurrences is longer than
half of `n`. -/
lemma one_long (hn : 1 ≤ n) (hM : 2*C+1 < M) (cnt : (F n : ℝ) ≤ C*n) (y w : ℕ → ℕ)
    (big : ∀ i < M, n ≤ y i) (sep : ∀ i, i+1 < M → y i+n < y (i+1))
    (no : ∀ i < M, ¬ Hit 0 (y i) (y i+w i)) : ∃ i < M, n < 2*w i+1 := by
  by_contra! h
  have g := ages_sep y w big sep (fun i hi => by have := h i hi; omega) no
  have g' : (M:ℝ)*((n/2:ℕ)+1) ≤ F n := by exact_mod_cast g
  have half : (n:ℝ)/2 ≤ ((n/2:ℕ):ℝ)+1 := by
    have : n ≤ 2*(n/2)+2 := by omega
    have : (n:ℝ) ≤ 2*((n/2:ℕ):ℝ)+2 := by exact_mod_cast this
    linarith
  have np : (1:ℝ) ≤ n := by exact_mod_cast hn
  have M0 : (0:ℝ) ≤ M := Nat.cast_nonneg M
  nlinarith [mul_le_mul_of_nonneg_left half M0]

/-! ### Margins and scales -/

lemma three_gain (x : ℕ) : P x+4 ≤ P (x+3) := SQ.P_add3 x

lemma pad_left3 {lo : ℕ} (h : lo+3 ≤ x) (t : ℕ) : P^[t] lo+3 ≤ left^[t] x := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    have := three_gain (P^[t] lo)
    have := P_mono ih
    change _ ≤ P (left^[t] x)-1
    omega

lemma pad_right3 {hi : ℕ} (h : z+3 ≤ hi) (t : ℕ) : right^[t] z+3 ≤ P^[t] hi := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    have := three_gain (right^[t] z)
    have := P_mono ih
    change P (right^[t] z)+1+3 ≤ _
    omega

/-- Late rows have length at least three. -/
lemma row_three (hs : 4 ≤ s) : Kol.u s+3 ≤ Kol.u (s+1) := by
  have a : Kol.u 4 ≤ Kol.u s := row_mono hs
  have b : Kol.u 4 = 10 := by decide +kernel
  have c := P_extra (Kol.u s)
  have d := row_iter s 1
  rw [Function.iterate_one] at d
  omega

/-- The least row whose left end is at least `12n`. -/
noncomputable def Jn (n : ℕ) : ℕ := sInf {j | 12*n ≤ Kol.u j}
/-- The final level of the comparison. -/
noncomputable def Tn (M n : ℕ) : ℕ := Jn n+4*(M-1)
/-- The constant of the note. -/
noncomputable def δ (M : ℕ) : ℝ := 1/(48*2^(4*M))

lemma δ_pos (M : ℕ) : 0 < δ M := by unfold δ; positivity

lemma Jn_ge (n : ℕ) : 12*n ≤ Kol.u (Jn n) := by
  apply Nat.sInf_mem (s := {j | 12*n ≤ Kol.u j})
  exact ⟨12*n,by have := u_ge (12*n); change 12*n ≤ _; omega⟩

lemma Jn_lt (hn : 1 ≤ n) : Kol.u (Jn n) < 24*n := by
  have g := Jn_ge n
  have z : Kol.u 0 = 2 := rfl
  rcases h : Jn n with _ | j
  · rw [h] at g; omega
  · have l : ¬ 12*n ≤ Kol.u j := Nat.notMem_of_lt_sInf (s := {j | 12*n ≤ Kol.u j})
      (show j < Jn n by omega)
    have d := row_iter j 1
    rw [Function.iterate_one] at d
    have := double (Kol.u j)
    omega

lemma Jn_large {K : ℕ} (h : Kol.u K ≤ n) : K ≤ Jn n := by
  by_contra! l
  have := Jn_ge n
  have : Kol.u (Jn n) ≤ Kol.u K := row_mono l.le
  have := u_ge K
  omega

lemma Jn_tendsto {n : ℕ → ℕ} (h : Tendsto n atTop atTop) : Tendsto (fun j => Jn (n j)) atTop atTop :=
  tendsto_atTop.mpr fun K => (tendsto_atTop.mp h (Kol.u K)).mono fun _ => Jn_large

/-- A length above `n/2` is a fixed share of a row a bounded number of levels after `Jn n`. -/
lemma share_of (hn : 1 ≤ n) {w p q : ℕ} (h : n < 2*w+1) (pq : p ≤ q) :
    1/(48*2^q)*(Kol.u (Jn n+p):ℝ) ≤ w := by
  have a := u_double (Jn n) p
  have b := Jn_lt hn
  have c : Kol.u (Jn n+p) ≤ 2^p*(24*(2*w)) := a.trans (Nat.mul_le_mul_left _ (by omega))
  have d : (Kol.u (Jn n+p):ℝ) ≤ 2^p*(24*(2*w)) := by exact_mod_cast c
  have e : (2:ℝ)^p ≤ 2^q := pow_le_pow_right₀ (by norm_num) (by omega)
  have w0 : (0:ℝ) ≤ w := Nat.cast_nonneg w
  rw [one_div,inv_mul_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right e w0]

lemma late_no_hit (hx : 3 ≤ x) (xz : x ≤ z) (bad : ¬ Supply x z) :
    ∃ T, ∀ t ≥ T, ¬ Hit 0 (left^[t] x) (right^[t] z) := by
  obtain ⟨T,h⟩ := no_hit xz bad
  exact ⟨T,fun t l g => h t l (by simpa using (full_test hx xz t 0).mp g)⟩

lemma row_big (hs : 5 ≤ s) (hx : Kol.u s ≤ x) (t : ℕ) : Kol.u (s-1+t)+3 ≤ left^[t] x := by
  have := row_three (s := s-1) (by omega)
  rw [show s-1+1 = s by omega] at this
  have := pad_left3 (lo := Kol.u (s-1)) (x := x) (by omega) t
  rwa [row_iter] at this

/-- **Common scale.** -/
theorem common_scale (hM : 2*C+2 < M) (hs : 5 ≤ s) (hx : Kol.u s ≤ x) (xz : x < z)
    (bad : ¬ Supply x z) : ∃ n₀, ∀ n ≥ n₀, (F n : ℝ) ≤ C*n →
      δ M*Kol.u (Tn M n+2) ≤ (right^[Tn M n-s] z:ℝ)-left^[Tn M n-s] x := by
  have x3 : 3 ≤ x := by have := u_ge s; omega
  obtain ⟨T,no⟩ := late_no_hit x3 xz.le bad
  refine ⟨Kol.u (s+T),fun n hn cnt => ?_⟩
  have J := Jn_large hn
  have n1 : 1 ≤ n := by have := u_ge (s+T); omega
  have np : (1:ℝ) ≤ n := by exact_mod_cast n1
  have C0 : 0 ≤ C := by
    have : (0:ℝ) ≤ C*n := le_trans (Nat.cast_nonneg _) cnt
    by_contra! g
    nlinarith
  have M2 : 2 ≤ M := by
    have : (2:ℝ) < M := by linarith
    exact_mod_cast this.le
  have full (t) : left^[t] x+width x z t = right^[t] z := by
    have := pads_le xz.le t
    unfold width; omega
  have big (i : ℕ) : 12*n ≤ left^[Jn n+1-s+i] x := by
    have := row_big hs hx (Jn n+1-s+i)
    have := Jn_ge n
    have : Kol.u (Jn n) ≤ Kol.u (s-1+(Jn n+1-s+i)) := row_mono (by omega)
    omega
  obtain ⟨i,hi,w⟩ := one_long (M := M) n1 (by linarith) cnt (fun i => left^[Jn n+1-s+i] x)
    (fun i => width x z (Jn n+1-s+i)) (fun i _ => by have := big i; omega) (fun i _ => by
      have a := left_gain (left^[Jn n+1-s+i] x)
      have b := big i
      change _ < left^[Jn n+1-s+(i+1)] x
      rw [← Nat.add_assoc,Function.iterate_succ_apply']
      omega) (fun i _ => by
      rw [full]
      exact no _ (by omega))
  have wm : width x z (Jn n+1-s+i) ≤ width x z (Tn M n-s) :=
    width_mono x3 xz (by unfold Tn; omega)
  have g := share_of n1 (w := width x z (Tn M n-s)) (p := 4*(M-1)+2) (q := 4*M)
    (by change n < 2*width x z (Jn n+1-s+i)+1 at w; omega) (by omega)
  have f : (left^[Tn M n-s] x:ℝ)+width x z (Tn M n-s) = right^[Tn M n-s] z := by
    exact_mod_cast full _
  rw [← Nat.add_assoc] at g
  change δ M*Kol.u (Tn M n+2) ≤ _ at g
  linarith

/-- The padded image lies in the ordinary image of the interval enlarged by three sites. -/
lemma padded_le (hx : 3 ≤ x) (t : ℕ) :
    (right^[t] z:ℝ)-left^[t] x ≤ (P^[t] (z+3):ℝ)-P^[t] (x-3) := by
  have a := pad_left3 (lo := x-3) (x := x) (by omega) t
  have b := pad_right3 (z := z) le_rfl t
  have a' : (P^[t] (x-3):ℝ)+3 ≤ left^[t] x := by exact_mod_cast a
  have b' : (right^[t] z:ℝ)+3 ≤ P^[t] (z+3) := by exact_mod_cast b
  linarith

/-! ### One profile -/

/-- The scaled positions of all cuts of `(0, N_{s+e}]`, at every level `s`, converge along the
final levels `T j`. The limiting share of the site `x+1` at level `s` is `share c s x`. -/
structure Prof (T : ℕ → ℕ) (e : ℕ) (c : ℕ → ℕ → ℝ) : Prop where
  top : Tendsto T atTop atTop
  lim : ∀ s x, x ≤ Kol.u (s+e) →
    Tendsto (fun j => (P^[T j-s] x:ℝ)/Kol.u (T j+e)) atTop (𝓝 (c s x))

/-- The limiting share of descendants of the site `x+1` of level `s`. -/
def share (c : ℕ → ℕ → ℝ) (s x : ℕ) : ℝ := c s (x+1)-c s x

lemma u_pos (i : ℕ) : (0:ℝ) < Kol.u i := by
  have := u_ge i
  exact_mod_cast (show 0 < Kol.u i by omega)

lemma iter_mono (t : ℕ) : Monotone P^[t] := Monotone.iterate (fun _ _ h => P_mono h) t

lemma pos_le (hx : x ≤ Kol.u (s+e)) (hs : s ≤ t) : P^[t-s] x ≤ Kol.u (t+e) := by
  have := iter_mono (t-s) hx
  rwa [row_iter,show s+e+(t-s) = t+e by omega] at this

lemma cut_le (hx : x ≤ Kol.u (s+e)) : P x ≤ Kol.u (s+1+e) := by
  have := P_mono hx
  have d := row_iter (s+e) 1
  rw [Function.iterate_one] at d
  rwa [d,show s+e+1 = s+1+e by omega] at this

/-- The diagonal choice. -/
theorem exists_prof (hT : Tendsto T atTop atTop) (e : ℕ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c, Prof (T ∘ φ) e c := by
  let q : ℕ → ℕ × ℕ → Set.Icc (0:ℝ) 1 := fun j p =>
    ⟨min 1 ((P^[T j-p.1] p.2:ℝ)/Kol.u (T j+e)),
      le_min zero_le_one (div_nonneg (Nat.cast_nonneg _) (u_pos _).le),min_le_left _ _⟩
  obtain ⟨c,φ,hφ,h⟩ := CompactSpace.tendsto_subseq q
  refine ⟨φ,hφ,fun s x => c (s,x),hT.comp hφ.tendsto_atTop,fun s x hx => ?_⟩
  have g := (continuous_subtype_val.tendsto _).comp ((tendsto_pi_nhds.mp h) (s,x))
  refine g.congr' ?_
  filter_upwards [tendsto_atTop.mp (hT.comp hφ.tendsto_atTop) s] with j hj
  change min 1 _ = _
  apply min_eq_right
  rw [div_le_one (u_pos _)]
  exact_mod_cast pos_le hx hj

namespace Prof
variable (h : Prof T e c)
include h

lemma zero (s : ℕ) : c s 0 = 0 := by
  refine tendsto_nhds_unique (h.lim s 0 (Nat.zero_le _)) (tendsto_const_nhds.congr fun j => ?_)
  have : ∀ t, P^[t] 0 = 0 := fun t => Function.iterate_fixed P_zero t
  rw [this,Nat.cast_zero,zero_div]

lemma one (s : ℕ) : c s (Kol.u (s+e)) = 1 := by
  refine tendsto_nhds_unique (h.lim s _ le_rfl) (tendsto_const_nhds.congr' ?_)
  filter_upwards [tendsto_atTop.mp h.top s] with j hj
  rw [row_iter,show s+e+(T j-s) = T j+e by omega,div_self (u_pos _).ne']

lemma mono (xy : x ≤ y) (hy : y ≤ Kol.u (s+e)) : c s x ≤ c s y :=
  le_of_tendsto_of_tendsto' (h.lim s x (xy.trans hy)) (h.lim s y hy) fun j =>
    div_le_div_of_nonneg_right (by exact_mod_cast iter_mono _ xy) (u_pos _).le

lemma nonneg (hx : x ≤ Kol.u (s+e)) : 0 ≤ c s x := by
  rw [← h.zero s]; exact h.mono (Nat.zero_le x) hx

lemma le_one (hx : x ≤ Kol.u (s+e)) : c s x ≤ 1 := by
  rw [← h.one s]; exact h.mono hx le_rfl

/-- The share of a site is the sum of the shares of its children. -/
lemma next (hx : x ≤ Kol.u (s+e)) : c (s+1) (P x) = c s x := by
  refine tendsto_nhds_unique (h.lim (s+1) _ (cut_le hx)) ((h.lim s x hx).congr' ?_)
  filter_upwards [tendsto_atTop.mp h.top (s+1)] with j hj
  rw [← Function.iterate_succ_apply,show (T j-(s+1)).succ = T j-s by omega]

lemma share_nonneg (hx : x < Kol.u (s+e)) : 0 ≤ share c s x :=
  sub_nonneg.mpr (h.mono (Nat.le_succ x) hx)

/-- `share` is the limit of the actual shares. -/
lemma share_lim (hx : x < Kol.u (s+e)) : Tendsto (fun j =>
    ((P^[T j-s] (x+1):ℝ)-P^[T j-s] x)/Kol.u (T j+e)) atTop (𝓝 (share c s x)) := by
  refine ((h.lim s (x+1) hx).sub (h.lim s x hx.le)).congr fun j => ?_
  rw [sub_div]

end Prof

/-- A path through the levels: the site `ω s+1` of `(0, N_{s+e}]` at level `s`, and at the next
level a site of the run indexed by it. -/
def Path (e : ℕ) (ω : ℕ → ℕ) : Prop :=
  ∀ s, ω s < Kol.u (s+e) ∧ P (ω s) ≤ ω (s+1) ∧ ω (s+1) < P (ω s+1)

/-- The mass of a path. -/
noncomputable def mass (c : ℕ → ℕ → ℝ) (ω : ℕ → ℕ) : ℝ := ⨅ s, share c s (ω s)

lemma Path.share_step (hω : Path e ω) (h : Prof T e c) (s : ℕ) :
    share c (s+1) (ω (s+1)) ≤ share c s (ω s) := by
  obtain ⟨a,b,d⟩ := hω s
  have := h.next (s := s) (x := ω s) a.le
  have := h.next (s := s) (x := ω s+1) a
  have := h.mono (s := s+1) b (hω (s+1)).1.le
  have := h.mono (s := s+1) (x := ω (s+1)+1) d (cut_le a)
  unfold share
  linarith

lemma Path.share_anti (hω : Path e ω) (h : Prof T e c) : Antitone fun s => share c s (ω s) :=
  antitone_nat_of_succ_le (hω.share_step h)

lemma mass_le (hω : Path e ω) (h : Prof T e c) (s : ℕ) : mass c ω ≤ share c s (ω s) :=
  ciInf_le ⟨0,by rintro _ ⟨s,rfl⟩; exact h.share_nonneg (hω s).1⟩ s

open Classical in
/-- The path of the point `g` of `[0,1)`. -/
noncomputable def gp (c : ℕ → ℕ → ℝ) (e : ℕ) (g : ℝ) (s : ℕ) : ℕ :=
  Nat.findGreatest (fun x => c s x ≤ g) (Kol.u (s+e))

lemma gp_spec (h : Prof T e c) {g : ℝ} (g0 : 0 ≤ g) (g1 : g < 1) (s : ℕ) :
    c s (gp c e g s) ≤ g ∧ gp c e g s < Kol.u (s+e) ∧ g < c s (gp c e g s+1) := by
  classical
  have a : c s (gp c e g s) ≤ g := Nat.findGreatest_spec (P := fun x => c s x ≤ g)
    (Nat.zero_le (Kol.u (s+e))) (by rw [h.zero s]; exact g0)
  have l : gp c e g s ≤ Kol.u (s+e) := Nat.findGreatest_le _
  have b : gp c e g s < Kol.u (s+e) := by
    refine lt_of_le_of_ne l fun q => ?_
    rw [q,h.one s] at a
    linarith
  exact ⟨a,b,not_le.mp (Nat.findGreatest_is_greatest (P := fun x => c s x ≤ g)
    (Nat.lt_succ_self _) b)⟩

lemma gp_path (h : Prof T e c) {g : ℝ} (g0 : 0 ≤ g) (g1 : g < 1) : Path e (gp c e g) := by
  intro s
  obtain ⟨a,b,d⟩ := gp_spec h g0 g1 s
  obtain ⟨a',b',d'⟩ := gp_spec h g0 g1 (s+1)
  refine ⟨b,?_,?_⟩
  · by_contra! l
    have := h.mono (s := s+1) (x := gp c e g (s+1)+1) l (cut_le b.le)
    have := h.next (s := s) b.le
    linarith
  · by_contra! l
    have := h.mono (s := s+1) l b'.le
    have := h.next (s := s) (x := gp c e g s+1) b
    linarith

open Classical in
/-- The paths of the multiples of `η`. -/
noncomputable def grid (c : ℕ → ℕ → ℝ) (e : ℕ) (η : ℝ) : Finset (ℕ → ℕ) :=
  (Finset.range ⌈1/η⌉₊).image fun i : ℕ => gp c e (i*η)

lemma grid_path (h : Prof T e c) (hη : 0 < η) (hω : ω ∈ grid c e η) : Path e ω := by
  classical
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hω
  have := (lt_div_iff₀ hη).mp (Nat.lt_ceil.mp (Finset.mem_range.mp hi))
  exact gp_path h (by positivity) this

/-- Every stretch of limiting share at least `η` meets a path of the grid. -/
lemma grid_meets (h : Prof T e c) (hη : 0 < η) (hy : y ≤ Kol.u (s+e)) (xy : x ≤ y)
    (l : η ≤ c s y-c s x) : ∃ ω ∈ grid c e η, x ≤ ω s ∧ ω s < y := by
  classical
  have c0 := h.nonneg (s := s) (xy.trans hy)
  have c1 := h.le_one (s := s) hy
  have a := Nat.le_ceil (c s x/η)
  have b := Nat.ceil_lt_add_one (div_nonneg c0 hη.le)
  rw [div_le_iff₀ hη] at a
  have b' : (⌈c s x/η⌉₊:ℝ)*η < c s x+η := by
    have := mul_lt_mul_of_pos_right b hη
    rwa [add_mul,div_mul_cancel₀ _ hη.ne',one_mul] at this
  have g1 : (⌈c s x/η⌉₊:ℝ)*η < 1 := by linarith
  obtain ⟨p,q,r⟩ := gp_spec h (g := (⌈c s x/η⌉₊:ℝ)*η) (by positivity) g1 s
  refine ⟨_,Finset.mem_image.mpr ⟨⌈c s x/η⌉₊,Finset.mem_range.mpr
    (Nat.lt_ceil.mpr ((lt_div_iff₀ hη).mpr g1)),rfl⟩,?_,?_⟩
  · by_contra! g
    have := h.mono (s := s) (x := gp c e (⌈c s x/η⌉₊*η) s+1) g (xy.trans hy)
    linarith
  · by_contra! g
    have := h.mono (s := s) g q.le
    linarith

/-- A sequence of lengths with `F n ≤ C n`, and one profile for its final levels. -/
structure Profile (C : ℝ) (M : ℕ) (n : ℕ → ℕ) (c : ℕ → ℕ → ℝ) : Prop where
  strict : StrictMono n
  count : ∀ j, (F (n j) : ℝ) ≤ C*n j
  prof : Prof (fun j => Tn M (n j)) 2 c

theorem exists_profile (h : ∀ N, ∃ n ≥ N, (F n : ℝ) ≤ C*n) (M : ℕ) :
    ∃ n c, Profile C M n c := by
  obtain ⟨n,hn,cn⟩ := extraction_of_frequently_atTop (frequently_atTop.mpr h)
  have t : Tendsto (fun j => Tn M (n j)) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_add_right _ _) (Jn_tendsto hn.tendsto_atTop)
  obtain ⟨φ,hφ,c,p⟩ := exists_prof t 2
  exact ⟨n ∘ φ,c,hn.comp hφ,fun j => cn (φ j),p⟩

section
variable {n : ℕ → ℕ} (h : Profile C M n c) (hM : 2*C+2 < M)
include h hM

/-- The enlarged interval keeps a limiting share of at least `δ`. -/
theorem enlarged (hs : 5 ≤ s) (hx : Kol.u s ≤ x) (xz : x < z) (hz : z ≤ Kol.u (s+1))
    (bad : ¬ Supply x z) : δ M ≤ c s (z+3)-c s (x-3) := by
  obtain ⟨n₀,w⟩ := common_scale hM hs hx xz bad
  have x3 : 3 ≤ x := by have := u_ge s; omega
  have r : Kol.u (s+1)+3 ≤ Kol.u (s+2) := row_three (by omega)
  refine ge_of_tendsto ((h.prof.lim s (z+3) (by omega)).sub (h.prof.lim s (x-3) (by omega))) ?_
  filter_upwards [tendsto_atTop.mp h.strict.tendsto_atTop n₀] with j hj
  have a := (w (n j) hj (h.count j)).trans (padded_le x3 _)
  rw [← sub_div,le_div_iff₀ (u_pos _)]
  exact a

/-- **Conclusion 1.** Finitely many paths meet every enlarged failure at its own level. -/
theorem paths_meet : ∃ Ω : Finset (ℕ → ℕ), (∀ ω ∈ Ω, Path 2 ω) ∧
    ∀ s ≥ 5, ∀ x z, Kol.u s ≤ x → x < z → z ≤ Kol.u (s+1) → ¬ Supply x z →
      ∃ ω ∈ Ω, x ≤ ω s+3 ∧ ω s+1 ≤ z+3 := by
  refine ⟨grid c 2 (δ M),fun ω => grid_path h.prof (δ_pos M),fun s hs x z hx xz hz bad => ?_⟩
  have r : Kol.u (s+1)+3 ≤ Kol.u (s+2) := row_three (by omega)
  obtain ⟨ω,hω,a,b⟩ := grid_meets h.prof (δ_pos M) (s := s) (x := x-3) (y := z+3) (by omega)
    (by omega) (enlarged h hM hs hx xz hz bad)
  exact ⟨ω,hω,by omega,b⟩

/-- **Conclusion 2.** Every late bad site lies within three sites of one of finitely many paths
of mass at least `δ/7`. -/
theorem heavy_paths : ∃ Ω : Finset (ℕ → ℕ), (∀ ω ∈ Ω, Path 2 ω ∧ δ M/7 ≤ mass c ω) ∧
    ∃ S, ∀ s ≥ S, ∀ x, Kol.u s ≤ x → x < Kol.u (s+1) → ¬ Supply x (x+1) →
      ∃ ω ∈ Ω, x ≤ ω s+3 ∧ ω s ≤ x+3 := by
  classical
  have η0 : 0 < δ M/7 := by have := δ_pos M; positivity
  have light (ω : ℕ → ℕ) : ∃ S, ω ∈ grid c 2 (δ M/7) → ¬ δ M/7 ≤ mass c ω →
      ∀ s ≥ S, share c s (ω s) < δ M/7 := by
    by_cases hω : ω ∈ grid c 2 (δ M/7)
    · by_cases l : δ M/7 ≤ mass c ω
      · exact ⟨0,fun _ g => absurd l g⟩
      · obtain ⟨S,hS⟩ := exists_lt_of_ciInf_lt (not_le.mp l)
        exact ⟨S,fun _ _ s hs =>
          ((grid_path h.prof η0 hω).share_anti h.prof hs).trans_lt hS⟩
    · exact ⟨0,fun g => absurd g hω⟩
  choose S hS using light
  refine ⟨(grid c 2 (δ M/7)).filter fun ω => δ M/7 ≤ mass c ω,fun ω hω => ?_,
    (grid c 2 (δ M/7)).sup S+5,fun s hs x hx hx' bad => ?_⟩
  · obtain ⟨a,b⟩ := Finset.mem_filter.mp hω
    exact ⟨grid_path h.prof η0 a,b⟩
  · have r : Kol.u (s+1)+3 ≤ Kol.u (s+2) := row_three (by omega)
    have big := enlarged h hM (by omega) hx (Nat.lt_succ_self x) hx' bad
    have x3 : 3 ≤ x := by have := u_ge s; omega
    have : ∃ i < 7, δ M/7 ≤ share c s (x-3+i) := by
      by_contra! l
      have l0 := l 0 (by omega)
      have l1 := l 1 (by omega)
      have l2 := l 2 (by omega)
      have l3 := l 3 (by omega)
      have l4 := l 4 (by omega)
      have l5 := l 5 (by omega)
      have l6 := l 6 (by omega)
      rw [show x.succ+3 = x-3+7 by omega] at big
      unfold share at l0 l1 l2 l3 l4 l5 l6
      simp only [Nat.add_assoc,Nat.reduceAdd,Nat.add_zero] at l0 l1 l2 l3 l4 l5 l6
      linarith
    obtain ⟨i,hi,w⟩ := this
    obtain ⟨ω,hω,a,b⟩ := grid_meets h.prof η0 (s := s) (x := x-3+i) (y := x-3+i+1) (by omega)
      (by omega) w
    have e : ω s = x-3+i := by omega
    refine ⟨ω,Finset.mem_filter.mpr ⟨hω,?_⟩,by omega,by omega⟩
    by_contra g
    have := hS ω hω g s (by have := Finset.le_sup (f := S) hω; omega)
    rw [e] at this
    linarith

end

/-! ### Location near bad sites -/

/-- The row of a cut. -/
lemma row_of (hx : Kol.u a ≤ x) : ∃ s ≥ a, Kol.u s ≤ x ∧ x < Kol.u (s+1) := by
  classical
  have ex : ∃ s, x < Kol.u (s+1) := ⟨x,by have := u_ge (x+1); omega⟩
  have g := Nat.find_spec ex
  refine ⟨Nat.find ex,?_,?_,g⟩
  · by_contra! l
    have : Kol.u (Nat.find ex+1) ≤ Kol.u a := row_mono l
    omega
  · rcases q : Nat.find ex with _ | r
    · exact (row_mono (Nat.zero_le a)).trans hx
    · exact not_lt.mp (Nat.find_min ex (show r < Nat.find ex by omega))

lemma P_add_ge (x d : ℕ) : P x+d ≤ P (x+d) := by
  induction d with
  | zero => exact le_rfl
  | succ d ih => have := P_lt_succ (x+d); rw [← Nat.add_assoc x]; omega

lemma supply_sub (h : Supply a b) (lo : a ≤ x) (xz : x ≤ z) (hi : z ≤ b) : Supply x z :=
  (hit_supply xz).mp fun r => ((hit_supply (by omega)).mpr h r).sub lo xz hi

/-- After `d` steps every descendant of a good site has `d` good neighbours on either side. -/
lemma good_run (hω : Path e ω) (big : 4 ≤ ω s) (g : Supply (ω s) (ω s+1)) (d : ℕ) :
    ∃ a b, 3 ≤ a ∧ Supply a b ∧ a+d ≤ ω (s+d) ∧ ω (s+d)+1+d ≤ b := by
  induction d with
  | zero => exact ⟨_,_,by omega,g,le_rfl,le_rfl⟩
  | succ d ih =>
    obtain ⟨a,b,a3,h,l,r⟩ := ih
    obtain ⟨-,p,q⟩ := hω (s+d)
    refine ⟨left a,right b,by have := left_grows a3; omega,supply_pad (by omega) (by omega) h,
      ?_,?_⟩
    · have := P_mono l
      have := P_add_ge a d
      have := left_grows a3
      change P a-1+(d+1) ≤ ω (s+d+1)
      unfold left at this
      omega
    · have := P_mono r
      have := P_add_ge (ω (s+d)+1) d
      change ω (s+d+1)+1+(d+1) ≤ P b+1
      omega

/-- A path that comes within three sites of bad sites at arbitrarily late levels consists of bad
sites, once its index is at least 5. -/
theorem near_bad (hω : Path e ω) (near : ∀ S, ∃ s ≥ S, ∃ x, ¬ Supply x (x+1) ∧
    x ≤ ω s+3 ∧ ω s ≤ x+3) (big : 4 ≤ ω s) : ¬ Supply (ω s) (ω s+1) := by
  intro g
  obtain ⟨r,hr,x,bad,l,u⟩ := near (s+3)
  obtain ⟨a,b,-,h,p,q⟩ := good_run hω big g (r-s)
  rw [show s+(r-s) = r by omega] at p q
  exact bad (supply_sub h (by omega) (by omega) (by omega))

lemma Path.le_next (hω : Path e ω) (s : ℕ) : ω s ≤ ω (s+1) := (le_P _).trans (hω s).2.1

section
variable {n : ℕ → ℕ} (h : Profile C M n c) (hM : 2*C+2 < M)
include h hM

/-- Conclusion 2 with paths that consist of bad sites from some level on. -/
theorem bad_paths : ∃ Ω : Finset (ℕ → ℕ), (∀ ω ∈ Ω, Path 2 ω ∧ δ M/7 ≤ mass c ω) ∧
    ∃ S, (∀ ω ∈ Ω, ∀ s ≥ S, ¬ Supply (ω s) (ω s+1)) ∧
      ∀ s ≥ S, ∀ x, Kol.u s ≤ x → x < Kol.u (s+1) → ¬ Supply x (x+1) →
        ∃ ω ∈ Ω, x ≤ ω s+3 ∧ ω s ≤ x+3 := by
  classical
  obtain ⟨Ω,hΩ,S,cov⟩ := heavy_paths h hM
  let N (ω : ℕ → ℕ) : Prop := ∀ S, ∃ s ≥ S, ∃ x, Kol.u s ≤ x ∧ ¬ Supply x (x+1) ∧
    x ≤ ω s+3 ∧ ω s ≤ x+3
  have ex (ω : ℕ → ℕ) : ∃ R, ω ∈ Ω → (N ω → ∀ s ≥ R, ¬ Supply (ω s) (ω s+1)) ∧
      (¬ N ω → ∀ s ≥ R, ∀ x, Kol.u s ≤ x → ¬ Supply x (x+1) → ¬ (x ≤ ω s+3 ∧ ω s ≤ x+3)) := by
    by_cases hω : ω ∈ Ω
    · by_cases near : N ω
      · obtain ⟨r,hr,x,hx,-,l,-⟩ := near 5
        have m : Monotone ω := monotone_nat_of_le_succ (hΩ ω hω).1.le_next
        refine ⟨r,fun _ => ⟨fun _ s hs => near_bad (hΩ ω hω).1 (fun S => ?_) ?_,
          fun g => absurd near g⟩⟩
        · obtain ⟨s,hs,x,-,b⟩ := near S
          exact ⟨s,hs,x,b⟩
        · have := m hs
          have := u_ge r
          omega
      · have near' := near
        unfold N at near'
        push Not at near'
        obtain ⟨R,hR⟩ := near'
        exact ⟨R,fun _ => ⟨fun g => absurd g near,fun _ s hs x hx b g => by
          have := hR s hs x hx b g.1; omega⟩⟩
    · exact ⟨0,fun g => absurd g hω⟩
  choose R hR using ex
  have le {ω s} (hω : ω ∈ Ω) (hs : s ≥ Ω.sup R+S) : s ≥ R ω := by
    have := Finset.le_sup (f := R) hω; omega
  refine ⟨Ω.filter N,fun ω hω => hΩ ω (Finset.mem_filter.mp hω).1,Ω.sup R+S,
    fun ω hω s hs => ?_,fun s hs x hx hx' bad => ?_⟩
  · obtain ⟨a,b⟩ := Finset.mem_filter.mp hω
    exact (hR ω a).1 b s (le a hs)
  · obtain ⟨ω,hω,q⟩ := cov s (by omega) x hx hx' bad
    refine ⟨ω,Finset.mem_filter.mpr ⟨hω,?_⟩,q⟩
    by_contra g
    exact (hR ω hω).2 g s (le hω hs) x hx bad q

/-- Infinitely many bad sites force an atom. -/
theorem atom (inf : {x | ¬ Supply x (x+1)}.Infinite) :
    ∃ ω, Path 2 ω ∧ δ M/7 ≤ mass c ω := by
  obtain ⟨Ω,hΩ,S,cov⟩ := heavy_paths h hM
  obtain ⟨x,bad,hx⟩ := inf.exists_gt (Kol.u S)
  obtain ⟨s,hs,a,b⟩ := row_of hx.le
  obtain ⟨ω,hω,-⟩ := cov s hs x a b bad
  exact ⟨ω,hΩ ω hω⟩

end

#print axioms common_scale
#print axioms exists_profile
#print axioms paths_meet
#print axioms heavy_paths
#print axioms near_bad
#print axioms bad_paths
#print axioms atom
end Kol.Desc
