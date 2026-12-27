import LcNine
import FinExp
import KolakoskiCore.FGRow

/-!
# local-comparison, §9.2 (weaker rate) and Corollary 10

* `uniform`: `spread` with one length bound for all rows and all Φ.
* `weak_rate`: if m·2^√m·e_m → 0, long smooth words are balanced.
* `ten_CR`, `ten_freq`, `ten_K`: Corollary 10.
-/

namespace Kol.Lc.Cut
open List Kol.FS Kol.Lc.Schr Filter Topology

lemma tile_true {u : List Bool} (h : DB.Smooth u) : ∃ n y, u <:+: Ex n [true] y := by
  obtain ⟨n,c,y,h⟩ := tile h
  revert c y
  induction n with
  | zero =>
    intro c y h
    cases c
    · exact ⟨1,fun _ => false,h.trans ⟨[],[false],rfl⟩⟩
    · exact ⟨0,y,h⟩
  | succ n ih =>
    intro c y h
    cases c
    · exact ih _ _ h
    · exact ⟨_,_,h⟩

lemma len_geo : ∃ a : ℝ, 0 < a ∧ ∀ n y, a*(71/50)^n ≤ (ex n y).length := by
  obtain ⟨a,ha,l⟩ := DZ.Ray.lm_geo
  refine ⟨a,ha,fun n y => (l n).trans ?_⟩
  obtain ⟨ts,e1,e2⟩ := ex_Wf n [true] y
  have := DZ.Ray.lm_le ts
  rw [e1] at this
  rw [show ex n y = Wf [true] ts from e2]; exact_mod_cast this

theorem uniform {ε : ℝ} (he : 0 < ε) (k : ℕ) : ∃ N : ℕ, 0 < N ∧
    ∀ (Q : ℕ → List Bool → Ray → Prop) (φ : ℝ), Her Q → |φ| ≤ 1 →
    (∀ n y, k ≤ n → Q n [true] y → |psi n y-φ| ≤ ε/4) → ∀ T x,
    (∀ m n, m+n = T → Q n (Ex m [true] x) (sh m x)) →
    ∀ w, w <:+: Ex T [true] x → N ≤ w.length → |F φ w| ≤ ε*w.length := by
  obtain ⟨a,ha,l⟩ := len_geo
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (24*2^k/(ε*a)) (by norm_num : (1 : ℝ) < 71/50)
  obtain ⟨N,hN⟩ := exists_nat_gt (max ((4*2^n+4*2^k)/(ε/2)) (2^n))
  refine ⟨N+1,by omega,fun Q φ hQ h0 h T x hT w hw hl => ?_⟩
  have h1 := (le_max_left _ _).trans_lt hN
  have h2 := (le_max_right _ _).trans_lt hN
  have h3 : (N : ℝ) ≤ w.length := by exact_mod_cast (Nat.le_succ N).trans hl
  have c1 : n ≤ T := by
    by_contra! g
    have := hw.length_le.trans ((len_le T true x).trans (Nat.pow_le_pow_right two_pos g.le))
    have : (w.length : ℝ) ≤ 2^n := by exact_mod_cast this
    linarith
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' c1
  have q := hT m n rfl
  rw [Ex_add] at hw
  have p : 0 < a*(71/50)^n := by positivity
  have s := spread hQ h0 (by positivity : 0 ≤ ε/4) h p (l n) (smooth_Ex (smooth_one true) m x) q hw
  have h4 : 6*2^k/(a*(71/50)^n) ≤ ε/4 := by
    rw [div_lt_iff₀ (by positivity)] at hn
    rw [div_le_iff₀ p]; linarith
  rw [div_lt_iff₀ (by positivity)] at h1
  have W := Nat.cast_nonneg (α := ℝ) w.length
  have h5 := mul_le_mul_of_nonneg_right h4 W
  have h6 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ ε/2)
  linarith

/-- The biases of the expansions of one letter tend to 0, uniformly. -/
def Van : Prop := ∀ ε > 0, ∃ k : ℕ, ∀ n ≥ k, ∀ y, |psi n y| ≤ ε

theorem balance (h : Van) : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ u : List Bool, DB.Smooth u →
    N ≤ u.length → |(d u : ℝ)| ≤ ε*u.length := by
  intro ε he
  obtain ⟨k,hk⟩ := h (ε/4) (by positivity)
  obtain ⟨N,-,hN⟩ := uniform he k
  refine ⟨N,fun u hu hl => ?_⟩
  obtain ⟨T,x,hx⟩ := tile_true hu
  have := hN (fun _ _ _ => True) 0 ⟨fun _ => trivial,fun _ => trivial,fun _ => trivial⟩ (by simp)
    (fun n y hn _ => by rw [sub_zero]; exact hk n hn y) T x (fun _ _ _ => trivial) u hx hl
  simpa [F] using this

lemma van_of_weak (h : Tendsto (fun m : ℕ => (m : ℝ)*2^(√(m : ℝ))*ee m) atTop (𝓝 0)) : Van := by
  obtain ⟨B,hB,b⟩ := nine_two'
  -- the three terms at the height m+1 are at most eight times those of the hypothesis
  have key (m : ℕ) (hm : 1 ≤ m) (i : ℕ) :
      ((m+1 : ℕ) : ℝ)*2^(√((m+1 : ℕ) : ℝ))*ee (m+i) ≤
        4*(((m+i : ℕ) : ℝ)*2^(√((m+i : ℕ) : ℝ))*ee (m+i)) := by
    have e := ee_nonneg (m+i)
    have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have i0 := Nat.cast_nonneg (α := ℝ) i
    have a1 : ((m+1 : ℕ) : ℝ) ≤ 2*(m+i : ℕ) := by push_cast; linarith
    have a2 : (2 : ℝ)^(√((m+1 : ℕ) : ℝ)) ≤ 2*2^(√((m+i : ℕ) : ℝ)) := by
      have : √((m+1 : ℕ) : ℝ) ≤ √((m+i : ℕ) : ℝ)+1 := by
        refine Real.sqrt_le_iff.2 ⟨by positivity,?_⟩
        have := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (m+i))
        have := Real.sqrt_nonneg ((m+i : ℕ) : ℝ)
        push_cast at *; nlinarith
      calc _ ≤ (2 : ℝ)^(√((m+i : ℕ) : ℝ)+1) := Real.rpow_le_rpow_of_exponent_le one_le_two this
        _ = _ := by rw [Real.rpow_add_one two_ne_zero]; ring
    calc _ ≤ (2*(m+i : ℕ))*(2*2^(√((m+i : ℕ) : ℝ)))*ee (m+i) := by gcongr
      _ = _ := by ring
  intro ε he
  have ev := (h.eventually (gt_mem_nhds (show (0 : ℝ) < ε/(48*B) by positivity)))
  obtain ⟨k,hk⟩ := eventually_atTop.1 ev
  refine ⟨k+2,fun n hn y => ?_⟩
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  rw [← abs_rr]
  have z (i : ℕ) := (key m (by omega) i).trans
    (mul_le_mul_of_nonneg_left (hk (m+i) (by omega)).le (by norm_num : (0 : ℝ) ≤ 4))
  have z0 : ((m+1 : ℕ) : ℝ)*2^(√((m+1 : ℕ) : ℝ))*ee m ≤ _ := z 0
  have z1 := z 1
  have z2 := z 2
  have e : 12*(4*(ε/(48*B)))*B = ε := by field_simp; norm_num
  set X := ((m+1 : ℕ) : ℝ)*2^(√((m+1 : ℕ) : ℝ)) with hX
  calc |rr m y| ≤ _ := b m y
    _ = (5*(X*ee m)+5*(X*ee (m+1))+2*(X*ee (m+2)))*B := by rw [hX]; ring
    _ ≤ (12*(4*(ε/(48*B))))*B := mul_le_mul_of_nonneg_right (by linarith) hB.le
    _ = ε := e

/-- The weaker rate: long smooth words are balanced, uniformly. -/
theorem weak_rate (h : Tendsto (fun m : ℕ => (m : ℝ)*2^(√(m : ℝ))*ee m) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ u : List Bool, DB.Smooth u → N ≤ u.length →
      |(d u : ℝ)| ≤ ε*u.length := balance (van_of_weak h)

/-- … and the letter 2 has density ½ in K. -/
theorem weak_rate_K (h : Tendsto (fun m : ℕ => (m : ℝ)*2^(√(m : ℝ))*ee m) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => ((pre N).count true : ℝ)/N) atTop (𝓝 (1/2)) := by
  rw [Metric.tendsto_atTop]
  intro ε he
  obtain ⟨N,hN⟩ := weak_rate h ε he
  refine ⟨N+1,fun n hn => ?_⟩
  have a := hN (pre n) (DB.smooth_pre n) (by rw [length_pre]; omega)
  have b := DZ.count_add (pre n)
  rw [length_pre] at a b
  have p : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have e : (d (pre n) : ℝ) = 2*(pre n).count true-n := by
    have : d (pre n) = 2*((pre n).count true : ℤ)-n := by unfold d; omega
    rw [this]; push_cast; ring
  have f : ((pre n).count true : ℝ)/n-1/2 = (2*(pre n).count true-n)/(2*n) := by field_simp
  rw [Real.dist_eq,f,abs_div,abs_of_pos (by positivity : (0 : ℝ) < 2*n),div_lt_iff₀ (by positivity),
    ← e]
  nlinarith

/-! ### Corollary 10 -/

lemma eta_zero : eta 0 = 0 := by
  have : ∀ y, |psi 0 y-psi 0 (C y)| = 0 := fun y => by
    rw [show psi 0 (C y) = psi 0 y from rfl,sub_self,abs_zero]
  unfold eta; simp only [this,ciSup_const]

lemma eta_summable (h : Summable ee) : Summable eta := by
  rw [← summable_nat_add_iff 1]
  exact h.congr fun m => (eta_ee m).symm

lemma eta_tsum (h : Summable ee) : ∑' m, eta m = ∑' m, ee m := by
  rw [(eta_summable h).tsum_eq_zero_add,eta_zero,zero_add]
  exact tsum_congr eta_ee

/-- The bound for (CR): |log(L_n(x)/L_n(Cx))| ≤ ½Σe_m. -/
theorem ten_log (h : Summable ee) (n : ℕ) (x : Ray) :
    |Real.log (ex n x).length-Real.log (ex n (C x)).length| ≤ 1/2*∑' m, ee m := by
  have one (n : ℕ) (x : Ray) : Real.log ((3+psi n x)/2)-Real.log ((3+psi n (C x))/2) ≤
      1/2*|psi n x-psi n (C x)| := by
    have a := abs_le.1 (abs_psi n x)
    have a' := abs_le.1 (abs_psi n (C x))
    have p : 0 < (3+psi n x)/2 := by linarith
    have q : 0 < (3+psi n (C x))/2 := by linarith
    rw [← Real.log_div p.ne' q.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos p q)).trans ?_
    rw [div_sub_one q.ne',div_le_iff₀ q]
    have := le_abs_self (psi n x-psi n (C x))
    have := abs_nonneg (psi n x-psi n (C x))
    nlinarith
  have key (n : ℕ) (x : Ray) : Real.log (ex n x).length-Real.log (ex n (C x)).length ≤
      1/2*∑ i ∈ Finset.range n, eta i := by
    induction n with
    | zero => simp [ex,Ex]
    | succ n ih =>
      have a := abs_le.1 (abs_psi n x)
      have a' := abs_le.1 (abs_psi n (C x))
      rw [len_succ,len_succ,Real.log_mul (ex_pos n x).ne' (by linarith),
        Real.log_mul (ex_pos n _).ne' (by linarith),Finset.sum_range_succ]
      linarith [one n x,eta_le n x]
  have b := (eta_summable h).sum_le_tsum (Finset.range n) fun i _ => eta_nonneg i
  rw [eta_tsum h] at b
  have k1 := key n x
  have k2 := key n (C x)
  rw [C_C] at k2
  rw [abs_le]; constructor <;> linarith

/-- (CR) from a summable e_m. -/
theorem ten_CR (h : Summable ee) : CR := by
  obtain ⟨Q,hQ⟩ := exists_nat_gt (Real.exp (1/2*∑' i, ee i))
  refine ⟨Q,fun n x => ?_⟩
  have a := (le_abs_self _).trans (ten_log h n x)
  have p := ex_pos n x
  have q := ex_pos n (C x)
  rw [← Real.log_div p.ne' q.ne'] at a
  have c := (Real.log_le_iff_le_exp (div_pos p q)).1 a
  rw [div_le_iff₀ q] at c
  have : ((ex n x).length : ℝ) ≤ Q*(ex n (C x)).length := by nlinarith
  have : (ex n x).length ≤ Q*(ex n (C x)).length := by exact_mod_cast this
  exact this

lemma AA_summable (h : Summable ee) : Summable AA := by
  have e := eta_summable h
  exact ((e.mul_left 5).add (((summable_nat_add_iff 1).2 e).mul_left 5)).add
    (((summable_nat_add_iff 2).2 e).mul_left 2)

/-- Twice the tail of the A_j. -/
noncomputable def ta (n : ℕ) : ℝ := 2*∑' j, AA (j+n)

lemma ta_succ (h : Summable ee) (n : ℕ) : ta n = 2*AA n+ta (n+1) := by
  unfold ta
  rw [((summable_nat_add_iff n).2 (AA_summable h)).tsum_eq_zero_add,zero_add,mul_add]
  congr 3; funext j; congr 1; omega

lemma ta_nonneg (n : ℕ) : 0 ≤ ta n :=
  mul_nonneg zero_le_two (tsum_nonneg fun j => (eta_AA (j+n)).2)

lemma ta_small {ε : ℝ} (he : 0 < ε) : ∃ k, ∀ n ≥ k, ta n ≤ ε := by
  have h := (tendsto_sum_nat_add AA).const_mul 2
  rw [mul_zero] at h
  obtain ⟨k,hk⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds he))
  exact ⟨k,fun n hn => (hk n hn).le⟩

/-- All biases at the cuts of a row are near φ. -/
def Qs (φ : ℝ) (n : ℕ) (v : List Bool) (y : Ray) : Prop :=
  ∀ p, p <+: v → |psi n (cr p y)-φ| ≤ ta n

lemma pre_E : ∀ (v : List Bool) (b : Bool) (p : List Bool), p <+: E b v →
    ∃ q s, q <+: v ∧ s.length ≤ 1 ∧ p = E b q++s := by
  intro v
  induction v with
  | nil => intro b p h; exact ⟨[],[],prefix_rfl,by simp,prefix_nil.1 h⟩
  | cons c v ih =>
    intro b p h
    have e (q : List Bool) : E b (c::q) = replicate (val c) b++E (!b) q := rfl
    rw [e] at h
    obtain h | ⟨r,rfl,h'⟩ := pre_app h
    · obtain ⟨l,rfl⟩ : ∃ l, p = replicate l b := ⟨_,(prefix_replicate_iff.1 h).2⟩
      have := h.length_le
      simp only [length_replicate] at this
      by_cases c1 : l ≤ 1
      · exact ⟨[],replicate l b,nil_prefix,by simpa using c1,rfl⟩
      · refine ⟨[c],[],⟨v,rfl⟩,by simp,?_⟩
        have : l = val c := by cases c <;> simp only [val_true,val_false] at * <;> omega
        rw [e,this,append_nil]; exact (append_nil _).symm
    · obtain ⟨q,s,h1,h2,rfl⟩ := ih _ r h'
      exact ⟨c::q,s,(cons_prefix_cons).2 ⟨rfl,h1⟩,h2,by rw [e,append_assoc]⟩

lemma her (h : Summable ee) (φ : ℝ) : Her (Qs φ) where
  left := fun q p hp => q p (hp.trans (prefix_append _ _))
  right := fun {n u v y} q p hp => by
    have := q (u++p) ((prefix_append_right_inj u).2 hp)
    rwa [cr_append] at this
  next := fun {n v y} q p hp => by
    obtain ⟨r,s,h1,h2,rfl⟩ := pre_E v _ p hp
    have a := q r h1
    rw [← co_tl y,cr_co] at a
    change |psi (n+1) (co _ (cr (E (y 0) r) (tl y)))-φ| ≤ _ at a
    set z := cr (E (y 0) r) (tl y) with hz
    have b := lemma_seven_a n (y 0 ^^ r.length.bodd) z
    have c := eta_AA n
    rw [ta_succ h n,cr_append,← hz]
    have e : |psi n (cr s z)-psi n z| ≤ AA n := by
      match s,h2 with
      | [],_ => rw [cr,sub_self,abs_zero]; exact c.2
      | [i],_ => exact lemma_seven_b n i z
    rw [abs_le] at *
    constructor <;> linarith [a.1,a.2,b.1,b.2,e.1,e.2,c.1]

/-- One bias for each smooth word, seen in all its long factors. -/
theorem ten_word (h : Summable ee) {ε : ℝ} (he : 0 < ε) : ∃ N : ℕ, 0 < N ∧
    ∀ w, DB.Smooth w → ∃ φ, ∀ u, u <:+: w → N ≤ u.length → |F φ u| ≤ ε*u.length := by
  obtain ⟨k,hk⟩ := ta_small (by positivity : 0 < ε/4)
  obtain ⟨N,N0,hN⟩ := uniform he k
  refine ⟨N,N0,fun w hw => ?_⟩
  obtain ⟨T,x,hx⟩ := tile_true hw
  refine ⟨psi T x,fun u hu => ?_⟩
  refine hN (Qs (psi T x)) _ (her h _) (abs_psi _ _)
    (fun n y hn q => (q [] nil_prefix).trans (hk n hn)) T x ?_ u (hu.trans hx)
  have base : Qs (psi T x) T [true] x := by
    intro p hp
    have a := eta_AA T
    have b := ta_succ h T
    have c := ta_nonneg (T+1)
    match p,hp with
    | [],_ => rw [cr,sub_self,abs_zero]; linarith
    | [i],_ => exact (lemma_seven_b T i x).trans (by linarith)
    | _::_::_,hp => exact absurd hp.length_le (by simp)
  have go : ∀ (m n : ℕ) (v : List Bool) (y : Ray), Qs (psi T x) (m+n) v y →
      Qs (psi T x) n (Ex m v y) (sh m y) := by
    intro m
    induction m with
    | zero =>
      intro n v y q
      rw [Nat.zero_add] at q
      rw [show sh 0 y = y by funext i; exact congrArg y (Nat.zero_add i)]; exact q
    | succ m ih =>
      intro n v y q
      rw [show m+1+n = m+n+1 by omega] at q
      rw [sh_succ]; exact ih n _ _ ((her h _).next q)
  intro m n e
  exact go m n _ _ (e ▸ base)

/-- The share of 2s. -/
noncomputable def shr (u : List Bool) : ℝ := (u.count true : ℝ)/u.length

lemma shr_near {φ ε : ℝ} {u : List Bool} (p : 0 < u.length) (h : |F φ u| ≤ ε*u.length) :
    |shr u-(1+φ)/2| ≤ ε/2 := by
  have p : (0 : ℝ) < u.length := by exact_mod_cast p
  have b := DZ.count_add u
  have e : (d u : ℝ) = 2*u.count true-u.length := by
    have : d u = 2*(u.count true : ℤ)-u.length := by unfold d; omega
    rw [this]; push_cast; ring
  have f : shr u-(1+φ)/2 = F φ u/(2*u.length) := by unfold shr F; rw [e]; field_simp; ring
  rw [f,abs_div,abs_of_pos (by positivity : (0 : ℝ) < 2*u.length),div_le_iff₀ (by positivity)]
  linarith

/-- Windows W a n of n letters, any two of them in a common smooth word. -/
structure Win {α : Type} (W : α → ℕ → List Bool) : Prop where
  len : ∀ a n, (W a n).length = n
  com : ∀ a n b m, ∃ w, DB.Smooth w ∧ W a n <:+: w ∧ W b m <:+: w

theorem ten_win (h : Summable ee) : ∀ ε > 0, ∃ N : ℕ, ∀ {α : Type} [Nonempty α]
    (W : α → ℕ → List Bool), Win W → ∀ φ, (∀ a, Tendsto (fun n => shr (W a n)) atTop (𝓝 φ)) →
      ∀ a, ∀ n ≥ N, |shr (W a n)-φ| ≤ ε := by
  intro ε he
  obtain ⟨N,N0,hN⟩ := ten_word h he
  refine ⟨N,fun W hW φ hφ a n hn => ?_⟩
  refine le_of_tendsto ((tendsto_const_nhds.sub (hφ a)).abs)
    (eventually_atTop.2 ⟨N,fun m hm => ?_⟩)
  obtain ⟨w,h1,h2,h3⟩ := hW.com a n a m
  obtain ⟨ψ,hψ⟩ := hN w h1
  have a1 := shr_near (by rw [hW.len]; omega) (hψ _ h2 (by rw [hW.len]; exact hn))
  have a2 := shr_near (by rw [hW.len]; omega) (hψ _ h3 (by rw [hW.len]; exact hm))
  rw [abs_le] at *; constructor <;> linarith [a1.1,a1.2,a2.1,a2.2]

theorem ten_lim (h : Summable ee) {α : Type} [Nonempty α] (W : α → ℕ → List Bool) (hW : Win W) :
    ∃ φ, ∀ a, Tendsto (fun n => shr (W a n)) atTop (𝓝 φ) := by
  have cl : ∀ ε > 0, ∃ N : ℕ, ∀ a b, ∀ n ≥ N, ∀ m ≥ N, |shr (W a n)-shr (W b m)| ≤ ε := by
    intro ε he
    obtain ⟨N,N0,hN⟩ := ten_word h he
    refine ⟨N,fun a b n hn m hm => ?_⟩
    obtain ⟨w,h1,h2,h3⟩ := hW.com a n b m
    obtain ⟨ψ,hψ⟩ := hN w h1
    have a1 := shr_near (by rw [hW.len]; omega) (hψ _ h2 (by rw [hW.len]; exact hn))
    have a2 := shr_near (by rw [hW.len]; omega) (hψ _ h3 (by rw [hW.len]; exact hm))
    rw [abs_le] at *; constructor <;> linarith [a1.1,a1.2,a2.1,a2.2]
  obtain ⟨o⟩ := ‹Nonempty α›
  have c : CauchySeq fun n => shr (W o n) := by
    rw [Metric.cauchySeq_iff]
    intro ε he
    obtain ⟨N,hN⟩ := cl (ε/2) (by positivity)
    exact ⟨N,fun n hn m hm => (hN o o n hn m hm).trans_lt (by linarith)⟩
  obtain ⟨φ,hφ⟩ := cauchySeq_tendsto_of_complete c
  refine ⟨φ,fun a => ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε he
  obtain ⟨N,hN⟩ := cl (ε/2) (by positivity)
  refine ⟨N,fun n hn => lt_of_le_of_lt ?_ (by linarith : ε/2 < ε)⟩
  exact le_of_tendsto ((tendsto_const_nhds.sub hφ).abs)
    (eventually_atTop.2 ⟨N,fun m hm => hN a o n hn m hm⟩)

/-- **Corollary 10**, frequencies: every smooth row x has a frequency Φ(x) of 2s, uniformly in the
window and in x. -/
theorem ten_freq (h : Summable ee) : ∃ φ : (ℤ → Bool) → ℝ, ∀ ε > 0, ∃ N : ℕ, ∀ x ∈ TT.Xs,
    ∀ a : ℤ, ∀ n ≥ N, |((TT.wd x a n).count true : ℝ)/n-φ x| ≤ ε := by
  have W (x : ℤ → Bool) (hx : x ∈ TT.Xs) : Win (TT.wd x) := by
    refine ⟨TT.length_wd x,fun a n b m => ⟨TT.wd x (min a b)
      ((max (a+n) (b+m)-min a b).toNat),hx _ _,?_,?_⟩⟩ <;>
    exact FG.wd_infix x (by omega) (by omega)
  classical
  refine ⟨fun x => if hx : x ∈ TT.Xs then (ten_lim h _ (W x hx)).choose else 0,fun ε he => ?_⟩
  obtain ⟨N,hN⟩ := ten_win h ε he
  refine ⟨N,fun x hx a n hn => ?_⟩
  have := hN _ (W x hx) _ (ten_lim h _ (W x hx)).choose_spec a n hn
  rw [shr,TT.length_wd] at this
  simp only [hx,dite_true]; exact this

/-- **Corollary 10** for K. -/
theorem ten_K (h : Summable ee) : ∃ φ : ℝ, ∀ ε > 0, ∃ N : ℕ, ∀ a : ℕ, ∀ n ≥ N,
    |((seg a (a+n)).count true : ℝ)/n-φ| ≤ ε := by
  have l (a n : ℕ) : (seg a (a+n)).length = n := by rw [length_seg]; omega
  have W : Win fun a n : ℕ => seg a (a+n) := by
    refine ⟨l,fun a n b m => ⟨seg 0 (max (a+n) (b+m)),DB.smooth_seg _ _,?_,?_⟩⟩ <;>
    exact FS.seg_infix (by omega) (by omega) (by omega)
  obtain ⟨φ,hφ⟩ := ten_lim h _ W
  refine ⟨φ,fun ε he => ?_⟩
  obtain ⟨N,hN⟩ := ten_win h ε he
  refine ⟨N,fun a n hn => ?_⟩
  have := hN _ W φ hφ a n hn
  rwa [shr,l] at this

end Kol.Lc.Cut
#print axioms Kol.Lc.Cut.weak_rate
#print axioms Kol.Lc.Cut.weak_rate_K
#print axioms Kol.Lc.Cut.ten_CR
#print axioms Kol.Lc.Cut.ten_freq
#print axioms Kol.Lc.Cut.ten_K
