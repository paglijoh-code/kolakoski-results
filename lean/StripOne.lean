import StripRoot

/-! ordinary-strip-tests: the one-expansion test when cut 3 lacks supply
(results/returns/ordinary-strip-tests). -/
namespace Kol.StripTest
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.EndsTest
open Kol.Pairs Kol.One Filter Topology
variable {a b c d p q u v w x y z r t n m N L j i M C : ℕ}

/-- Condition (3): cut 5 has supply, or a root lies in the list of eight. -/
def Listed := Supply 5 5 ∨ ∃ e ∈ left8, Mx Supply e.1 e.2

/-- The exponent log(4/3)/log(5/3). -/
noncomputable def α : ℝ := Real.log (4/3)/Real.log (5/3)

lemma α_pos : 0 < α := div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
lemma α_le : α ≤ 1 := by
  unfold α
  rw [div_le_one (Real.log_pos (by norm_num))]
  exact Real.log_le_log (by norm_num) (by norm_num)
lemma α_pow : (5/3:ℝ)^α = 4/3 := by
  have h : Real.log (5/3) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [Real.rpow_def_of_pos (by norm_num)]
  unfold α
  rw [mul_div_cancel₀ _ h,Real.exp_log (by norm_num)]

lemma fifth (n : ℕ) : 3*P n ≤ 5*n+3 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases (show n < 3 ∨ 3 ≤ n by omega) with l | l
    · interval_cases n <;> decide
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' l
      have := ih m (by omega)
      have a := P_succ m
      have b := P_succ (m+1)
      have c := P_succ (m+2)
      have g := no_222 m
      have : P (m+3) ≤ P m+5 := by
        rw [show m+3 = m+2+1 by omega,c,b,a]
        revert g
        cases k m <;> cases k (m+1) <;> cases k (m+2) <;> simp [val]
      omega

/-- Decoding from a start at 36 or later, stopping below 72 or at width at most one. -/
theorem climb : ∀ x z r, 36 ≤ x → x ≤ z → Hit r x z → ∃ t a b, a ≤ b ∧ Hit (r+t) a b ∧
    left^[t] a ≤ x ∧ z ≤ right^[t] b ∧ 3^t*(x+3) ≤ 5^t*(a+3) ∧
    ((36 ≤ a ∧ a < 72) ∨ (72 ≤ a ∧ b ≤ a+1)) := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
  intro z r x36 xz h
  by_cases s : x < 72 ∨ z ≤ x+1
  · exact ⟨0,x,z,xz,h,le_rfl,le_rfl,le_rfl,by omega⟩
  obtain ⟨u,v,d⟩ := decoded_ex (x := x) (z := z) (by omega)
  obtain ⟨uv,e⟩ := reduce (r := r) (by omega) (by omega) d
  have hf := d.first
  have hn := d.next
  have hl := d.last
  have pn := P_next u
  have dn := double (u+1)
  have gr := P_growth (Nat.zero_le u)
  rw [show P 0 = 0 by decide] at gr
  have fi := fifth u
  obtain ⟨t,a,b,ab,q,l,l',m,g⟩ := ih u (by omega) v (r+1) (by omega) uv (e.mp h)
  refine ⟨t+1,a,b,ab,by rwa [show r+(t+1) = r+1+t by omega],?_,?_,?_,g⟩
  · rw [Function.iterate_succ_apply',left_eq]
    have := P_mono l
    omega
  · rw [Function.iterate_succ_apply',right_eq]
    have := P_mono l'
    omega
  · calc 3^(t+1)*(x+3) = 3^t*(3*(x+3)) := by ring
      _ ≤ 3^t*(5*(u+3)) := Nat.mul_le_mul_left _ (by omega)
      _ = 5*(3^t*(u+3)) := by ring
      _ ≤ 5*(5^t*(a+3)) := Nat.mul_le_mul_left _ m
      _ = _ := by ring

/-- Outside (3) every interval with copies of unbounded precision opens a gap of nine to its own
image. -/
lemma opens (A : ¬ Supply 3 3) (no : ¬ Listed) (a4 : 4 ≤ a) (ab : a ≤ b) :
    ∃ T, Hit T a b → right^[T] b+9 ≤ left^[T] (left a) := by
  by_cases s : Supply a b
  · obtain ⟨c,d,ca,bd,g⟩ := cover A sup_supply a4 ab s
    obtain ⟨j,p,q,h,qp,rfl,rfl⟩ := from_root A c d g
    have F : ¬ Supply 5 5 := fun h => no (Or.inl h)
    obtain ⟨t,e⟩ := root_test h (root_six F h) qp fun m => no (Or.inr ⟨_,m,h⟩)
    obtain ⟨T,e⟩ := nine e
    refine ⟨T,fun _ => ?_⟩
    have e := stay e (Nat.le_add_right T j)
    rw [Function.iterate_add_apply,Function.iterate_add_apply,← Function.iterate_succ_apply,
      Function.iterate_succ_apply'] at e
    have := (left_monotone.iterate T) (left_monotone ca)
    have := (right_monotone.iterate T) bd
    omega
  · rw [← hit_supply ab] at s
    push Not at s
    obtain ⟨T,h⟩ := s
    exact ⟨T,fun g => (h g).elim⟩

/-- One precision for all starts below 72. -/
lemma window (A : ¬ Supply 3 3) (no : ¬ Listed) : ∃ T, ∀ a b t, 4 ≤ a → a < 72 → a ≤ b → T ≤ t →
    Hit t a b → right^[T] b+9 ≤ left^[T] (left a) := by
  have ex (a b : ℕ) : ∃ T, 4 ≤ a → a ≤ b → Hit T a b → right^[T] b+9 ≤ left^[T] (left a) := by
    by_cases h : 4 ≤ a ∧ a ≤ b
    · obtain ⟨T,g⟩ := opens A no h.1 h.2
      exact ⟨T,fun _ _ => g⟩
    · exact ⟨0,fun h1 h2 => (h ⟨h1,h2⟩).elim⟩
  choose f hf using ex
  refine ⟨∑ a ∈ Finset.range 72,∑ b ∈ Finset.range 144,f a b,fun a b t a4 a72 ab Tt h => ?_⟩
  set T := ∑ a ∈ Finset.range 72,∑ b ∈ Finset.range 144,f a b with hT
  have dl := double a
  have gl := left_grows (show 3 ≤ a by omega)
  have key (b' : ℕ) (h1 : a ≤ b') (h2 : b' ≤ left a) (g : Hit t a b') :
      right^[T] b'+9 ≤ left^[T] (left a) := by
    have le : f a b' ≤ T := by
      have s1 := Finset.single_le_sum (f := fun b => f a b) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (show b' < 144 by rw [left_eq] at h2; omega))
      have s2 := Finset.single_le_sum (f := fun a => ∑ b ∈ Finset.range 144,f a b)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr a72)
      exact s1.trans s2
    exact stay (hf a b' a4 h1 (g.weaken (le.trans Tt))) le
  rcases Nat.le_total b (left a) with l | l
  · exact key b ab l h
  · have := key (left a) (by omega) le_rfl (h.sub le_rfl (by omega) l)
    have := pads_le (le_refl (left a)) T
    omega

lemma pow_bound (h : 3^t*(x+3) ≤ 5^t*m) (m1 : 1 ≤ m) : (x:ℝ)^α ≤ (4/3)^t*m := by
  have h' : (3:ℝ)^t*(x+3) ≤ 5^t*m := by exact_mod_cast h
  have e : (x:ℝ) ≤ (5/3)^t*m := by
    rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    have : (0:ℝ) < 3^t := by positivity
    nlinarith
  have m1' : (1:ℝ) ≤ m := by exact_mod_cast m1
  calc (x:ℝ)^α ≤ ((5/3)^t*m)^α := Real.rpow_le_rpow (by positivity) e α_pos.le
    _ = (4/3)^t*(m:ℝ)^α := by
      rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num),mul_comm (t:ℝ),Real.rpow_mul (by norm_num),α_pow,
        Real.rpow_natCast]
    _ ≤ (4/3)^t*m := by
      gcongr
      exact (Real.rpow_le_rpow_of_exponent_le m1' α_le).trans_eq (Real.rpow_one _)

/-- Outside (3) the later copies at a late cut x end at least a constant times x^α before P(x). -/
theorem deficit (A : ¬ Supply 3 3) (no : ¬ Listed) : ∃ C > (0:ℝ), ∃ N, ∀ x ≥ N, ∀ z, Hit 0 x z →
    (z:ℝ)+C*(x:ℝ)^α ≤ P x := by
  obtain ⟨T,hT⟩ := window A no
  let B : ℝ := (4/3)^T*75
  have B9 : 9 ≤ B := by
    have : (1:ℝ) ≤ (4/3)^T := one_le_pow₀ (by norm_num)
    change 9 ≤ (4/3)^T*75
    linarith
  have key (x z : ℕ) (hx : 5^T*75+36 ≤ x) (xz : x ≤ z) (h : Hit 0 x z) :
      ∃ w : ℕ, z+w ≤ P x ∧ (x:ℝ)^α ≤ B*w := by
    obtain ⟨t,a,b,ab,q,l,l',m,g⟩ := climb x z 0 (by omega) xz h
    rw [Nat.zero_add] at q
    have up : left^[t] (left a) ≤ left x := by
      rw [← Function.iterate_succ_apply,Function.iterate_succ_apply']
      exact left_monotone l
    have lx : left x ≤ P x := Nat.sub_le _ _
    rcases g with ⟨a36,a72⟩ | ⟨a72,ba⟩
    · have tT : T ≤ t := by
        by_contra! s
        have p := Nat.pow_le_pow_right (show 0 < 5 by decide) s.le
        have p3 : 0 < 3^t := by positivity
        have : 1*(x+3) ≤ 5^T*75 := (Nat.mul_le_mul_right _ p3).trans
          (m.trans (Nat.mul_le_mul p (by omega)))
        omega
      have e := hT a b t (by omega) a72 ab tT q
      obtain ⟨w,f,h4⟩ := rate (w := 1) (show right^[T] b+8+1 ≤ left^[T] (left a) by omega) (t-T)
      rw [← Function.iterate_add_apply,← Function.iterate_add_apply,Nat.sub_add_cancel tT] at f
      refine ⟨w,by omega,(pow_bound (m := 75)
        (m.trans (Nat.mul_le_mul_left _ (by omega))) (by decide)).trans ?_⟩
      have h4' : (4:ℝ)^(t-T)*1 ≤ 3^(t-T)*w := by exact_mod_cast h4
      have h5 : ((4/3:ℝ))^(t-T) ≤ w := by
        rw [div_pow,div_le_iff₀ (by positivity)]; linarith
      have e' : ((4/3:ℝ))^t = (4/3)^T*(4/3)^(t-T) := by
        rw [← pow_add,Nat.add_sub_of_le tT]
      rw [e']
      change _ ≤ (4/3)^T*75*(w:ℝ)
      have : (0:ℝ) < (4/3)^T := by positivity
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left h5 this.le]
    · have gr := P_growth (Nat.zero_le a)
      rw [show P 0 = 0 by decide] at gr
      have le := left_eq a
      obtain ⟨w,f,h4⟩ := rate (w := left a-b-8) (show b+8+(left a-b-8) ≤ left a by omega) t
      refine ⟨w,by omega,(pow_bound m (by omega)).trans ?_⟩
      have h6 : a+3 ≤ 9*(left a-b-8) := by omega
      have h7 : 4^t*(a+3) ≤ 3^t*(9*w) := by
        calc 4^t*(a+3) ≤ 4^t*(9*(left a-b-8)) := Nat.mul_le_mul_left _ h6
          _ = 9*(4^t*(left a-b-8)) := by ring
          _ ≤ 9*(3^t*w) := Nat.mul_le_mul_left _ h4
          _ = _ := by ring
      have h7' : (4:ℝ)^t*((a+3:ℕ):ℝ) ≤ 3^t*(9*w) := by exact_mod_cast h7
      have h8 : (4/3:ℝ)^t*((a+3:ℕ):ℝ) ≤ 9*w := by
        rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]; linarith
      exact h8.trans (mul_le_mul_of_nonneg_right B9 (Nat.cast_nonneg w))
  have B0 : 0 < B := by linarith
  refine ⟨1/B,by positivity,5^T*75+36,fun x hx z h => ?_⟩
  have fin (z : ℕ) (xz : x ≤ z) (h : Hit 0 x z) : (z:ℝ)+1/B*(x:ℝ)^α ≤ P x := by
    obtain ⟨w,e,f⟩ := key x z hx xz h
    have e' : (z:ℝ)+w ≤ P x := by exact_mod_cast e
    have : 1/B*(x:ℝ)^α ≤ w := by
      rw [one_div,inv_mul_le_iff₀ B0]; exact f
    linarith
  rcases Nat.le_total x z with s | s
  · exact fin z s h
  · have := fin x le_rfl (hit_self x)
    have : (z:ℝ) ≤ x := by exact_mod_cast s
    linarith

/-- How far the later copies at x stay behind P(x): this is max(0,T(x)-L(x)). -/
noncomputable def lack (x : ℕ) : ℕ := ((P x : ℕ∞)-Pairs.E x).toNat

lemma lack_iff (h : x+n ≤ P x) : lack x ≤ n ↔ Hit 0 x (P x-n) := by
  have fin : (P x : ℕ∞)-Pairs.E x ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) tsub_le_self
  have e : lack x ≤ n ↔ (P x : ℕ∞)-Pairs.E x ≤ n := by
    unfold lack
    conv_rhs => rw [← ENat.natCast_toNat fin]
    exact Nat.cast_le.symm
  rw [e,← le_E (by omega),tsub_le_iff_right,ENat.natCast_sub,tsub_le_iff_left]

/-- Condition (1): copies reaching P(x)-3 at arbitrarily late cuts. -/
def Near3 := ∀ N, ∃ x ≥ N, Hit 0 x (P x-3)
/-- Condition (2): the lower limit of max(0,T(x)-L(x))/x^α is zero. -/
def Slow := liminf (fun x : ℕ => ENNReal.ofReal ((lack x:ℝ)/(x:ℝ)^α)) atTop = 0
/-- Condition (4): supplied intervals ending arbitrarily far beyond P(x). -/
def Beyond := ∀ C N, ∃ x ≥ N, ∃ z ≥ P x+C, Supply x z

lemma listed_beyond (h : Listed) : Beyond := by
  have go (a b : ℕ) (a4 : 4 ≤ a) (ab : a ≤ b) (l : ∃ i, left^[i] (left a) ≤ right^[i] b)
      (s : Supply a b) : Beyond := by
    intro C N
    obtain ⟨i,g⟩ := l
    have gl := left_grows (show 3 ≤ a by omega)
    have g := surplus g (C+N+1)
    have g3 := left_iter_ge (show 3 ≤ left a by omega) (i+(C+N+1))
    have g4 := left_iter_ge (show 3 ≤ a by omega) (i+(C+N+1))
    rw [← Function.iterate_succ_apply,Function.iterate_succ_apply',left_eq] at g g3
    refine ⟨left^[i+(C+N+1)] a,by omega,right^[i+(C+N+1)] b,?_,?_⟩
    · have := le_P (left^[i+(C+N+1)] a)
      omega
    · exact (hit_supply (pads_le ab _)).mp fun r =>
        (full_test (by omega) ab _ r).mpr ((hit_supply ab).mpr s _)
  rcases h with s | ⟨⟨a,b⟩,m,s⟩
  · exact go 5 5 (by omega) le_rfl ⟨4,by decide +kernel⟩ s
  · exact go a b s.1 s.2.1 (meet m) s.2.2.1

lemma extra_big (x : ℕ) : 4*x ≤ 3*P x+2 := by
  have := P_growth (Nat.zero_le x)
  rwa [show P 0 = 0 by decide,Nat.sub_zero,Nat.sub_zero] at this

lemma near_slow (h : Near3) : Slow := by
  unfold Slow
  refine le_antisymm (le_of_forall_gt fun ε pos => ?_) zero_le
  have t : Tendsto (fun x : ℕ => ENNReal.ofReal (3/(x:ℝ)^α)) atTop (𝓝 0) := by
    have := ((tendsto_rpow_atTop α_pos).comp tendsto_natCast_atTop_atTop).const_div_atTop (3:ℝ)
    simpa using ENNReal.tendsto_ofReal this
  obtain ⟨δ,d0,dε⟩ := exists_between pos
  obtain ⟨N,hN⟩ := eventually_atTop.mp (t.eventually (gt_mem_nhds d0))
  refine lt_of_le_of_lt (liminf_le_of_frequently_le' (frequently_atTop.mpr fun M => ?_)) dε
  obtain ⟨x,hx,g⟩ := h (max (max M N) 20)
  have b := extra_big x
  have l := (lack_iff (n := 3) (by omega)).mpr g
  refine ⟨x,by omega,le_trans (ENNReal.ofReal_le_ofReal ?_) (hN x (by omega)).le⟩
  have : (lack x:ℝ) ≤ 3 := by exact_mod_cast l
  gcongr

lemma slow_listed (A : ¬ Supply 3 3) (h : Slow) : Listed := by
  by_contra no
  obtain ⟨C,C0,N,hC⟩ := deficit A no
  have ev : ∀ᶠ x : ℕ in atTop, ENNReal.ofReal C ≤ ENNReal.ofReal ((lack x:ℝ)/(x:ℝ)^α) := by
    filter_upwards [eventually_ge_atTop (max N 20)] with x hx
    apply ENNReal.ofReal_le_ofReal
    have x0 : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
    rw [le_div_iff₀ (Real.rpow_pos_of_pos x0 _)]
    have b := extra_big x
    by_cases s : x+lack x ≤ P x
    · have g := hC x (by omega) _ ((lack_iff s).mp le_rfl)
      rw [Nat.cast_sub (by omega)] at g
      linarith
    · have g := hC x (by omega) x (hit_self x)
      have : (P x:ℝ) ≤ x+lack x := by exact_mod_cast (show P x ≤ x+lack x by omega)
      linarith
  have := le_liminf_of_le (by isBoundedDefault) ev
  unfold Slow at h
  rw [h] at this
  exact (ENNReal.ofReal_pos.mpr C0).not_ge this

/-- The one-expansion test: the four conditions are equivalent when cut 3 lacks supply. -/
theorem one_expansion (A : ¬ Supply 3 3) : List.TFAE [Near3, Slow, Listed, Beyond] := by
  tfae_have 1 → 2 := near_slow
  tfae_have 2 → 3 := slow_listed A
  tfae_have 3 → 4 := listed_beyond
  tfae_have 4 → 1 := fun h N => by
    obtain ⟨x,hx,z,hz,s⟩ := h 0 (N+20)
    have := extra_big x
    exact ⟨x,by omega,((hit_supply (by omega)).mpr s 0).sub le_rfl (by omega) (by omega)⟩
  tfae_finish

/-- The lengths of later copies at one cut are bounded when cut 3 lacks supply. -/
lemma bounded (A : ¬ Supply 3 3) (x : ℕ) : ∃ B, ∀ n ≥ B, ¬ Hit 0 x (x+n) := by
  by_contra! h
  refine A (three_of_long x fun M => ?_)
  obtain ⟨n,hn,c,xc,g⟩ := h M
  exact ⟨x+n,by omega,c-x,⟨by omega,by
    have w := g.word
    rw [show x+(c-x) = c by omega,show x+n+(c-x) = c+(x+n-x) by omega,w],rfl⟩⟩

lemma bounded_upto (A : ¬ Supply 3 3) (M : ℕ) : ∃ B, ∀ x < M, ∀ n ≥ B, ¬ Hit 0 x (x+n) := by
  choose f hf using bounded A
  refine ⟨∑ x ∈ Finset.range M,f x,fun x hx n hn => hf x n (le_trans ?_ hn)⟩
  exact Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hx)

/-- Outside (3) the words of length n at all cuts x with T(x) ≤ n+c n^α occur once. -/
theorem single_words (A : ¬ Supply 3 3) (no : ¬ Listed) : ∃ C > (0:ℝ), ∃ N, ∀ n : ℕ, n ≥ N → ∀ x : ℕ,
    (P x:ℝ)-x ≤ n+C*(n:ℝ)^α → Single x (x+n) := by
  obtain ⟨C,C0,M,hC⟩ := deficit A no
  obtain ⟨B,hB⟩ := bounded_upto A M
  refine ⟨C/2,by positivity,B+1,fun n hn x hx => ?_⟩
  have n0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have np := Real.rpow_pos_of_pos n0 α
  have none (y : ℕ) (hy : (P y:ℝ)-y ≤ n+C/2*(n:ℝ)^α) : ¬ Hit 0 y (y+n) := by
    intro h
    rcases Nat.lt_or_ge y M with s | s
    · exact hB y s n (by omega) h
    have g := hC y s _ h
    push_cast at g
    rcases Nat.lt_or_ge y n with l | l
    · have d := double y
      have d' : (P y:ℝ) ≤ 2*y := by exact_mod_cast d
      have l' : (y:ℝ) < n := by exact_mod_cast l
      have : (0:ℝ) ≤ C*(y:ℝ)^α := by positivity
      linarith
    · have : (n:ℝ)^α ≤ (y:ℝ)^α :=
        Real.rpow_le_rpow n0.le (by exact_mod_cast l) α_pos.le
      nlinarith
  intro c cx p
  rcases Nat.lt_or_gt_of_ne cx with l | l
  · refine none c ?_ ⟨x,l,⟨?_,rfl⟩⟩
    · have := SQ.P_add_ge l.le
      have : (P c:ℝ)+x ≤ P x+c := by exact_mod_cast (show P c+x ≤ P x+c by omega)
      linarith
    · have w := p.word
      rw [Nat.add_sub_cancel_left] at w
      rw [Nat.add_sub_cancel_left,w]
  · exact none x hx ⟨c,l,p⟩

/-- Outside (3) the number of words occurring once is at least the site of the
(⌊n+c n^α⌋+1)-st two. -/
theorem single_count (A : ¬ Supply 3 3) (no : ¬ Listed) : ∃ C > (0:ℝ), ∃ N, ∀ n : ℕ, n ≥ N → ∀ s ≥ 1,
    k (s-1) = true → P s-s = ⌊(n:ℝ)+C*(n:ℝ)^α⌋₊+1 → s ≤ Pairs.U n := by
  obtain ⟨C,C0,N,h⟩ := single_words A no
  refine ⟨C,C0,N,fun n hn s s1 two e => ?_⟩
  have := count_U n (Finset.range s) fun x hx => h n hn x ?_
  · rwa [Finset.card_range] at this
  have xs : x ≤ s-1 := by have := Finset.mem_range.mp hx; omega
  have g := SQ.P_add_ge xs
  have f := P_succ (s-1)
  rw [Nat.sub_add_cancel s1,two] at f
  change P s = P (s-1)+2 at f
  have l := le_P x
  have q : P x-x ≤ ⌊(n:ℝ)+C*(n:ℝ)^α⌋₊ := by omega
  have := (Nat.le_floor_iff (by positivity)).mp q
  rwa [Nat.cast_sub l] at this

#print axioms deficit
#print axioms one_expansion
#print axioms single_words
#print axioms single_count
end Kol.StripTest
