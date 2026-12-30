import TdTest
import TdFive
import WeCode
import RestartParse

/-!
# `structure/two-decays`, §9: the remark on `entropy/window-entropy`

`found`: two equal windows contain a common tile of height t with the same type. `coll`: the number of pairs
of equal windows. `entropy` is the remark for any bounds α, β on the growth of P; `entropy_hand` has
2·log(14/13).
-/
namespace Kol.Td
open Kol Filter Topology Finset
open Kol.Runs (Et R mem_Et)
open Kol.FS (Band)
variable {a b c i j m n t s x y z N M : ℕ} {α β C r : ℝ}

/-! ### Equal windows -/

/-- Four boundaries in a row do not occur. -/
lemma three_runs (c : ℕ) : P c+4 ≤ P (c+3) := by
  have h := no_111 c
  have h1 := val_pos (Kol.k c)
  have h2 := val_pos (Kol.k (c+1))
  have h3 := val_pos (Kol.k (c+2))
  rw [show c+3 = c+1+1+1 by ring,P_succ,P_succ,P_succ]
  rcases h with h | h | h
  · have e : val (Kol.k c) = 2 := by rw [h]; rfl
    omega
  · have e : val (Kol.k (c+1)) = 2 := by rw [h]; rfl
    omega
  · have e : val (Kol.k (c+2)) = 2 := by rw [h]; rfl
    omega

/-- What the windows at x and y have in common at height s. -/
structure Lev (n x y s a b m : ℕ) : Prop where
  pos : 1 ≤ m
  let' : ∀ i < m, Kol.k (a+i) = Kol.k (b+i)
  ph : ∀ i ≤ m, phs s (a+i) = phs s (b+i)
  al : ∀ i ≤ m, P^[s] (a+i)+y = P^[s] (b+i)+x
  l0 : x ≤ P^[s] a
  r0 : P^[s] (a+m) ≤ x+n
  l1 : a < 4 ∨ P^[s] (a-4) < x
  r1 : x+n < P^[s] (a+m+4)

variable {B : ℕ}

lemma many (hB : ∀ x, P^[s] (x+1) ≤ P^[s] x+B) (x : ℕ) : ∀ i, P^[s] (x+i) ≤ P^[s] x+i*B
  | 0 => by simp
  | i+1 => by
    have := many hB x i
    have := hB (x+i)
    rw [← Nat.add_assoc,Nat.succ_mul]; omega

/-- One height more. -/
lemma lev_succ (h : Lev (8*B+1) x y s a b m) (hB : ∀ x, P^[s+1] (x+1) ≤ P^[s+1] x+B) :
    ∃ a' b' m', Lev (8*B+1) x y (s+1) a' b' m' := by
  obtain ⟨c,c1,c2⟩ := exists_run a
  obtain ⟨e,e1,e2⟩ := exists_run (a+m-1)
  have hm := h.pos
  have l1 : c+1 < 4 ∨ P^[s+1] (c+1-4) < x := by
    rcases Nat.lt_or_ge c 3 with g | g
    · exact .inl (by omega)
    · right
      have t := three_runs (c-3)
      rw [Nat.sub_add_cancel g] at t
      rw [Function.iterate_succ_apply,show c+1-4 = c-3 by omega]
      rcases h.l1 with q | q
      · omega
      · exact (P_iter_mono s (show P (c-3) ≤ a-4 by omega)).trans_lt q
  have r1 : x+(8*B+1) < P^[s+1] (e+4) := by
    have t := three_runs (e+1)
    rw [Function.iterate_succ_apply]
    exact h.r1.trans_le (P_iter_mono s (show a+m+4 ≤ P (e+4) by rw [show e+4 = e+1+3 by ring]; omega))
  have ce : c+1 < e := by
    by_contra q
    have q1 := P_iter_mono (s+1) (show e+4 ≤ c+1+4 by omega)
    rcases l1 with g | g
    · have := many hB 0 (c+1+4)
      rw [Hf.P_zero_iter,Nat.zero_add,Nat.zero_add] at this
      have := Nat.mul_le_mul_right B (show c+1+4 ≤ 8 by omega)
      omega
    · rcases Nat.lt_or_ge (c+1) 4 with g4 | g4
      · have := many hB 0 (c+1+4)
        rw [Hf.P_zero_iter,Nat.zero_add,Nat.zero_add] at this
        have := Nat.mul_le_mul_right B (show c+1+4 ≤ 8 by omega)
        omega
      · have := many hB (c+1-4) 8
        rw [show c+1-4+8 = c+1+4 by omega] at this
        omega
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_lt ce
  have pe := P_mono (show c+1 ≤ c+1+u+1 by omega)
  -- the corresponding boundary
  obtain ⟨b',hb'⟩ : ∃ b', P b' = b+(P (c+1)-a) := by
    have h1 := h.let' (P (c+1)-a) (by omega)
    have h2 := h.let' (P (c+1)-a-1) (by omega)
    have h3 : Kol.k (P (c+1)-1) ≠ Kol.k (P (c+1)) := by
      rw [SQ.k_pred_P (by omega),k_P]; cases (c+1).bodd <;> simp
    refine Restart.start (by omega) ?_
    rw [show a+(P (c+1)-a) = P (c+1) by omega] at h1
    rw [show a+(P (c+1)-a-1) = P (c+1)-1 by omega,show b+(P (c+1)-a-1) = b+(P (c+1)-a)-1 by omega] at h2
    rw [← h1,← h2]; exact h3
  have first (i : ℕ) (hi : i ≤ u+1) : P (c+1+i) ≤ a+m-1 := (P_mono (by omega)).trans e1
  have low (i : ℕ) : a < P (c+1+i) := c2.trans_le (P_mono (by omega))
  -- parities and letters
  have par (i : ℕ) (hi : i ≤ u+1) (q : P (b'+i)+a = P (c+1+i)+b) : (c+1+i).bodd = (b'+i).bodd := by
    have h1 := h.let' (P (c+1+i)-a) (by have := first i hi; have := low i; omega)
    have := low i
    rwa [show a+(P (c+1+i)-a) = P (c+1+i) by omega,show b+(P (c+1+i)-a) = P (b'+i) by omega,k_P,k_P] at h1
  have lt (i : ℕ) (hi : i < u+1) (q : P (b'+i)+a = P (c+1+i)+b) : Kol.k (c+1+i) = Kol.k (b'+i) := by
    have p := par i hi.le q
    have := low i
    have := first (i+1) hi
    have := P_lt_succ (c+1+i)
    rw [show c+1+(i+1) = c+1+i+1 by ring] at *
    have h1 := h.let' (P (c+1+i)+1-a) (by omega)
    rw [show a+(P (c+1+i)+1-a) = P (c+1+i)+1 by omega,show b+(P (c+1+i)+1-a) = P (b'+i)+1 by omega,Restart.second,
      Restart.second,p] at h1
    revert h1
    cases (b'+i).bodd <;> cases Kol.k (c+1+i) <;> cases Kol.k (b'+i) <;> simp
  have al : ∀ i ≤ u+1, P (b'+i)+a = P (c+1+i)+b := by
    intro i
    induction i with
    | zero => intro _; rw [Nat.add_zero,Nat.add_zero,hb']; omega
    | succ i ih =>
      intro hi
      have q := ih (by omega)
      have l := lt i (by omega) q
      rw [← Nat.add_assoc,← Nat.add_assoc,P_succ,P_succ,l]; omega
  have up (i : ℕ) (hi : i ≤ u+1) : ∃ j ≤ m, P (c+1+i) = a+j ∧ P (b'+i) = b+j := by
    have := al i hi
    have := low i
    have := first i hi
    exact ⟨P (c+1+i)-a,by omega,by omega,by omega⟩
  refine ⟨c+1,b',u+1,by omega,fun i hi => lt i hi (al i hi.le),fun i hi => ?_,fun i hi => ?_,?_,?_,l1,?_⟩
  · obtain ⟨j,j1,j2,j3⟩ := up i hi
    rw [phs_succ,phs_succ,par i hi (al i hi),j2,j3,h.ph j j1]
  · obtain ⟨j,j1,j2,j3⟩ := up i hi
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,j2,j3]; exact h.al j j1
  · rw [Function.iterate_succ_apply]
    exact h.l0.trans (P_iter_mono s (by have := low 0; rw [Nat.add_zero] at this; omega))
  · rw [Function.iterate_succ_apply]
    exact (P_iter_mono s (by have := first (u+1) le_rfl; omega)).trans h.r0
  · rwa [show c+1+(u+1)+4 = c+1+u+1+4 by ring]

/-- Equal windows contain a common tile of height t with the same type. -/
theorem found (hB : ∀ s ≤ t, ∀ x, P^[s] (x+1) ≤ P^[s] x+B)
    (h : ∀ i < 8*B+1, Kol.k (x+i) = Kol.k (y+i)) :
    ∃ z z', ty t z = ty t z' ∧ P^[t] z+y = P^[t] z'+x ∧ x ≤ P^[t] z ∧ P^[t] z < x+(8*B+1) := by
  have key : ∀ s ≤ t, ∃ a b m, Lev (8*B+1) x y s a b m := by
    intro s
    induction s with
    | zero =>
      intro _
      refine ⟨x,y,8*B+1,by omega,h,fun i _ => by simp [phs],fun i _ => ?_,le_rfl,le_rfl,?_,?_⟩
      · change x+i+y = y+i+x; ring
      · change x < 4 ∨ x-4 < x; omega
      · change x+(8*B+1) < x+(8*B+1)+4; omega
    | succ s ih =>
      intro hs
      obtain ⟨a,b,m,l⟩ := ih (by omega)
      exact lev_succ l (hB _ hs)
  obtain ⟨a,b,m,l⟩ := key t le_rfl
  have h1 := l.let' 0 l.pos
  have h2 := l.ph 0 (Nat.zero_le _)
  have h3 := l.al 0 (Nat.zero_le _)
  rw [Nat.add_zero,Nat.add_zero] at h1 h2 h3
  refine ⟨a,b,by unfold ty; rw [h1,h2],h3,l.l0,?_⟩
  exact ((RO.P_strictMono.iterate t) (show a < a+m by have := l.pos; omega)).trans_le l.r0

/-! ### Counting -/

/-- The pairs of places with equal windows. -/
def Eq2 (n N : ℕ) : Finset (ℕ × ℕ) :=
  (range N ×ˢ range N).filter fun z => We.wn Kol.k z.1 n = We.wn Kol.k z.2 n

lemma wn_iff : We.wn Kol.k x n = We.wn Kol.k y n ↔ ∀ i < n, Kol.k (x+i) = Kol.k (y+i) := by
  unfold We.wn; rw [List.map_inj_left]; simp

theorem coll (hB : ∀ s ≤ t, ∀ x, P^[s] (x+1) ≤ P^[s] x+B) (hM : N+(8*B+1) ≤ P^[t] M) :
    ((Eq2 (8*B+1) N).card:ℝ) ≤ (8*B+1:ℕ)*((M:ℝ)^2*ps t M) := by
  rcases Nat.eq_zero_or_pos M with rfl | M0
  · rw [Hf.P_zero_iter] at hM; omega
  have hE : ((M:ℝ)^2*ps t M) = ((Et t M).filter fun z => Kol.k z.1 = Kol.k z.2).card := by
    have := card_filter_add_card_filter_not (s := Et t M) (fun z => Kol.k z.1 = Kol.k z.2)
    have : (((Et t M).filter fun z => Kol.k z.1 = Kol.k z.2).card:ℝ)+(R t M).card = (Et t M).card := by
      exact_mod_cast this
    have p : (0:ℝ) < M := Nat.cast_pos.2 M0
    rw [ps_pairs,mul_div_cancel₀ _ (by positivity)]; linarith
  rw [hE]
  have h (u : ℕ × ℕ) : ∃ v : ℕ × ℕ, u ∈ Eq2 (8*B+1) N → ty t v.1 = ty t v.2 ∧ P^[t] v.1+u.2 = P^[t] v.2+u.1 ∧
      u.1 ≤ P^[t] v.1 ∧ P^[t] v.1 < u.1+(8*B+1) := by
    by_cases hu : u ∈ Eq2 (8*B+1) N
    · obtain ⟨z,z',q⟩ := found (t := t) hB (wn_iff.1 (mem_filter.1 hu).2)
      exact ⟨(z,z'),fun _ => q⟩
    · exact ⟨(0,0),fun q => absurd q hu⟩
  choose v hv using h
  have hc := card_le_card_of_injOn (s := Eq2 (8*B+1) N)
    (t := range (8*B+1) ×ˢ ((Et t M).filter fun z => Kol.k z.1 = Kol.k z.2))
    (fun u => (P^[t] (v u).1-u.1,v u)) (fun u hu => ?_) (fun u hu u' hu' e => ?_)
  · rw [card_product,card_range] at hc
    exact_mod_cast hc
  · obtain ⟨h1,h2,h3,h4⟩ := hv u hu
    have hu' := mem_product.1 (mem_filter.1 (mem_coe.1 hu)).1
    have x1 := mem_range.1 hu'.1
    have x2 := mem_range.1 hu'.2
    have lt {z : ℕ} (hz : P^[t] z < N+(8*B+1)) : z < M := by
      by_contra q
      have := P_iter_mono t (show M ≤ z by omega)
      omega
    have e := Prod.mk.inj h1
    have l1 : (v u).1 < M := lt (by omega)
    have l2 : (v u).2 < M := lt (by omega)
    exact mem_coe.2 (mem_product.2 ⟨mem_range.2 (by dsimp only; omega),mem_filter.2
      ⟨mem_Et.2 ⟨⟨l1,l2⟩,e.2⟩,e.1⟩⟩)
  · obtain ⟨-,h2,h3,-⟩ := hv u hu
    obtain ⟨-,h2',h3',-⟩ := hv u' hu'
    obtain ⟨e1,e2⟩ := Prod.mk.inj e
    rw [← e2] at e1 h2' h3'
    exact Prod.ext (by omega) (by omega)

/-- The entropy is at least minus the logarithm of the collision probability. -/
theorem ent_coll (hN : 0 < N) : -Real.log ((Eq2 n N).card/(N:ℝ)^2) ≤ We.Hw Kol.k n N := by
  classical
  have N0 : (0:ℝ) < N := Nat.cast_pos.2 hN
  set f := fun x => We.wn Kol.k x n
  have pp : ∀ x ∈ range N, 0 < We.pr N f (f x) := fun x hx => We.pr_pos f (mem_range.1 hx)
  have h1 := jens' (S := range N) (p := fun _ => 1/(N:ℝ)) (g := fun x => Real.log (We.pr N f (f x)))
    (fun _ _ => by positivity) (by rw [sum_const,card_range,nsmul_eq_mul]; field_simp)
  have h2 : ∑ x ∈ range N, 1/(N:ℝ)*Real.exp (Real.log (We.pr N f (f x))) = (Eq2 n N).card/(N:ℝ)^2 := by
    rw [sum_congr rfl fun x hx => by rw [Real.exp_log (pp x hx)]]
    have : (Eq2 n N).card = ∑ x ∈ range N, ((range N).filter fun y => f y = f x).card := by
      refine (card_eq_sum_card_fiberwise (s := Eq2 n N) (f := Prod.fst) (t := range N) fun z hz =>
        (mem_product.1 (mem_filter.1 (mem_coe.1 hz)).1).1).trans ?_
      refine sum_congr rfl fun x hx => ?_
      refine card_bij (fun z _ => z.2) (fun z hz => ?_) (fun z hz z' hz' e => ?_) (fun y hy => ?_)
      · obtain ⟨h3,h4⟩ := mem_filter.1 hz
        obtain ⟨h5,h6⟩ := mem_filter.1 h3
        exact mem_filter.2 ⟨(mem_product.1 h5).2,by rw [← h4]; exact h6.symm⟩
      · exact Prod.ext ((mem_filter.1 hz).2.trans (mem_filter.1 hz').2.symm) e
      · obtain ⟨h3,h4⟩ := mem_filter.1 hy
        exact ⟨(x,y),mem_filter.2 ⟨mem_filter.2 ⟨mem_product.2 ⟨hx,h3⟩,h4.symm⟩,rfl⟩,rfl⟩
    rw [this,Nat.cast_sum,sum_div]
    refine sum_congr rfl fun x _ => ?_
    have e : We.pr N f (f x) = (((range N).filter fun y => f y = f x).card:ℝ)/N := by unfold We.pr; congr!
    rw [e]; field_simp
  have h3 : ∑ x ∈ range N, 1/(N:ℝ)*Real.log (We.pr N f (f x)) = -We.Hw Kol.k n N := by
    have := We.ent_eq f hN
    rw [sum_neg_distrib] at this
    rw [← mul_sum]
    change _ = -We.ent N f
    field_simp; linarith
  rw [h2,h3] at h1
  have := Real.log_le_log (Real.exp_pos _) h1
  rw [Real.log_exp] at this
  linarith

/-! ### Growth -/

lemma band_up (h : Band α β C) (b1 : 1 < β) (x : ℕ) : ∀ s, (P^[s] (x+1):ℝ)-P^[s] x+C/(β-1) ≤ β^s*(1+C/(β-1))
  | 0 => by simp
  | s+1 => by
    have ih := band_up h b1 x s
    have g := (h _ _ (P_iter_mono s (Nat.le_succ x))).2
    have q : β*(C/(β-1)) = C+C/(β-1) := by
      have : β-1 ≠ 0 := by linarith
      field_simp; ring
    have := mul_le_mul_of_nonneg_left ih (show 0 ≤ β by linarith)
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',pow_succ]
    linarith

lemma band_low (h : Band α β C) (a1 : 1 < α) (x : ℕ) : ∀ s, α^s*(x-C/(α-1)) ≤ (P^[s] x:ℝ)-C/(α-1)
  | 0 => by simp
  | s+1 => by
    have ih := band_low h a1 x s
    have g := (h 0 _ (Nat.zero_le (P^[s] x))).1
    rw [P_zero] at g
    have q : α*(C/(α-1)) = C+C/(α-1) := by
      have : α-1 ≠ 0 := by linarith
      field_simp; ring
    have := mul_le_mul_of_nonneg_left ih (show 0 ≤ α by linarith)
    rw [Function.iterate_succ_apply',pow_succ]
    push_cast at g
    linarith

/-- The entropy bound at one height. -/
lemma one_height (h : Band α β C) (a1 : 1 < α) (b1 : 1 < β) (c0 : 0 ≤ C) (t : ℕ) : ∃ n N : ℕ, 1 ≤ n ∧ n ≤ N ∧
    -Real.log (2*((17+8*(C/(β-1)))*β^t*(8/α^t))^2*pt t) ≤ We.Hw Kol.k n N-Real.log n := by
  have β0 : 0 < β := by linarith
  have α0 : 0 < α := by linarith
  have k0 : 0 ≤ C/(β-1) := div_nonneg c0 (by linarith)
  have l0 : 0 ≤ C/(α-1) := div_nonneg c0 (by linarith)
  have p0 : 0 < pt t := lt_of_lt_of_le (by positivity) (pt_low t)
  set B := ⌈β^t*(1+C/(β-1))⌉₊ with hBdef
  have hB : ∀ s ≤ t, ∀ x, P^[s] (x+1) ≤ P^[s] x+B := by
    intro s hs x
    have h1 := band_up h b1 x s
    have h2 : β^s ≤ β^t := pow_le_pow_right₀ b1.le hs
    have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 1+C/(β-1) by linarith)
    have h4 := Nat.le_ceil (β^t*(1+C/(β-1)))
    rw [← hBdef] at h4
    have : (P^[s] (x+1):ℝ) ≤ P^[s] x+B := by linarith
    exact_mod_cast this
  have hn : ((8*B+1:ℕ):ℝ) ≤ (17+8*(C/(β-1)))*β^t := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ β^t*(1+C/(β-1)) by positivity)
    rw [← hBdef] at h1
    have h2 : 1 ≤ β^t := one_le_pow₀ b1.le
    push_cast; linarith
  -- a large N
  obtain ⟨M1,hM1⟩ := eventually_atTop.1 (ls_ev (ps_one t) (show pt t < 2*pt t by linarith))
  set M0 := max (M1+1) (⌈2*(C/(α-1))⌉₊+2)
  set N := P^[t] M0+(8*B+1)
  have N1 : 0 < N := by omega
  have hex : ∃ M, N+(8*B+1) ≤ P^[t] M := ⟨N+(8*B+1),le_P_iter t _⟩
  classical
  set M := Nat.find hex
  have m1 : N+(8*B+1) ≤ P^[t] M := Nat.find_spec hex
  have m2 : M0 < M := by
    by_contra q
    have := P_iter_mono t (show M ≤ M0 by omega)
    omega
  have m3 : P^[t] (M-1) < N+(8*B+1) := by
    have := Nat.find_min hex (show M-1 < Nat.find hex by omega)
    omega
  have big := le_max_right (M1+1) (⌈2*(C/(α-1))⌉₊+2)
  have big' := le_max_left (M1+1) (⌈2*(C/(α-1))⌉₊+2)
  have Nr : (0:ℝ) < N := Nat.cast_pos.2 N1
  have αt : 0 < α^t := pow_pos α0 t
  have ratio : (M:ℝ)/N ≤ 8/α^t := by
    have h1 := band_low h a1 (M-1) t
    have h2 : (P^[t] (M-1):ℝ) ≤ 2*N := by
      have : P^[t] (M-1) ≤ 2*N := by omega
      exact_mod_cast this
    have h3 : 2*(C/(α-1)) ≤ ((M-1:ℕ):ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.2 (by omega))
    have h4 : (M:ℝ) ≤ 2*((M-1:ℕ):ℝ) := by
      have : M ≤ 2*(M-1) := by omega
      exact_mod_cast this
    rw [div_le_div_iff₀ Nr αt]
    have h5 := mul_le_mul_of_nonneg_left (show (M:ℝ)/4 ≤ ((M-1:ℕ):ℝ)-C/(α-1) by linarith) αt.le
    linarith
  refine ⟨8*B+1,N,by omega,by omega,?_⟩
  have col := coll hB m1
  have hps : ps t M ≤ 2*pt t := (hM1 M (by omega)).le
  have c1 : ((Eq2 (8*B+1) N).card:ℝ)/(N:ℝ)^2 ≤ (8*B+1:ℕ)*((M/N:ℝ)^2*(2*pt t)) := by
    rw [div_le_iff₀ (by positivity)]
    refine col.trans ?_
    have : ((8*B+1:ℕ):ℝ)*((M/N:ℝ)^2*(2*pt t))*(N:ℝ)^2 = (8*B+1:ℕ)*((M:ℝ)^2*(2*pt t)) := by field_simp
    rw [this]; gcongr
  have e0 : 0 < ((Eq2 (8*B+1) N).card:ℝ) := Nat.cast_pos.2 (card_pos.2 ⟨(0,0),mem_filter.2
    ⟨mem_product.2 ⟨mem_range.2 N1,mem_range.2 N1⟩,rfl⟩⟩)
  have n0 : (0:ℝ) < (8*B+1:ℕ) := Nat.cast_pos.2 (by omega)
  have h1 := ent_coll (n := 8*B+1) N1
  have h2 : Real.log ((8*B+1:ℕ):ℝ)+Real.log ((Eq2 (8*B+1) N).card/(N:ℝ)^2) ≤
      Real.log (2*((17+8*(C/(β-1)))*β^t*(8/α^t))^2*pt t) := by
    rw [← Real.log_mul n0.ne' (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    calc ((8*B+1:ℕ):ℝ)*((Eq2 (8*B+1) N).card/(N:ℝ)^2) ≤ (8*B+1:ℕ)*((8*B+1:ℕ)*((M/N:ℝ)^2*(2*pt t))) :=
          mul_le_mul_of_nonneg_left c1 n0.le
      _ = 2*(((8*B+1:ℕ):ℝ)*(M/N))^2*pt t := by ring
      _ ≤ _ := by gcongr
  linarith

/-- The remark, for bounds α and β on the growth of P: if p_t ≤ C'e^{-rt} for infinitely many t and
r > 2·log(β/α), the entropy minus log n is unbounded. -/
theorem entropy (h : Band α β C) (a1 : 1 < α) (b1 : 1 < β) (c0 : 0 ≤ C) (hr : 2*Real.log (β/α) < r) {C' : ℝ}
    (hp : ∃ᶠ t : ℕ in atTop, pt t ≤ C'*Real.exp (-r*t)) (A : ℝ) :
    ∃ n N : ℕ, 1 ≤ n ∧ n ≤ N ∧ A ≤ We.Hw Kol.k n N-Real.log n := by
  have β0 : 0 < β := by linarith
  have α0 : 0 < α := by linarith
  have k0 : 0 ≤ C/(β-1) := div_nonneg c0 (by linarith)
  have C0 : 0 < C' := by
    obtain ⟨t,ht⟩ := hp.exists
    have p0 : 0 < pt t := lt_of_lt_of_le (by positivity) (pt_low t)
    exact pos_of_mul_pos_left (p0.trans_le ht) (Real.exp_pos _).le
  set D := 2*((17+8*(C/(β-1)))*8)^2*C'
  have D0 : 0 < D := by positivity
  have δ0 : 0 < r-2*Real.log (β/α) := by linarith
  obtain ⟨t,ht,hb⟩ := (hp.and_eventually ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
    ((A+Real.log D)/(r-2*Real.log (β/α))))).exists
  obtain ⟨n,N,h1,h2,h3⟩ := one_height h a1 b1 c0 t
  refine ⟨n,N,h1,h2,le_trans ?_ h3⟩
  have p0 : 0 < pt t := lt_of_lt_of_le (by positivity) (pt_low t)
  rw [div_le_iff₀ δ0] at hb
  have e : D*Real.exp ((2*Real.log (β/α)-r)*t) = 2*((17+8*(C/(β-1)))*β^t*(8/α^t))^2*(C'*Real.exp (-r*t)) := by
    have e1 : Real.exp ((2*Real.log (β/α)-r)*t) = ((β/α)^t)^2*Real.exp (-r*t) := by
      rw [← pow_mul,← Real.exp_log (show 0 < β/α by positivity),← Real.exp_nat_mul,← Real.exp_add,Real.log_exp]
      congr 1; push_cast; ring
    rw [e1,div_pow]; simp only [D]; ring
  have l : Real.log (2*((17+8*(C/(β-1)))*β^t*(8/α^t))^2*pt t) ≤ Real.log D+(2*Real.log (β/α)-r)*t := by
    rw [← Real.log_exp ((2*Real.log (β/α)-r)*t),← Real.log_mul D0.ne' (Real.exp_pos _).ne',e]
    refine Real.log_le_log (by positivity) ?_
    gcongr
  linarith

/-- The remark by hand: r > 2·log(14/13). -/
theorem entropy_hand (hr : 2*Real.log (14/13) < r) {C' : ℝ} (hp : ∃ᶠ t : ℕ in atTop, pt t ≤ C'*Real.exp (-r*t)) (A : ℝ) :
    ∃ n N : ℕ, 1 ≤ n ∧ n ≤ N ∧ A ≤ We.Hw Kol.k n N-Real.log n :=
  entropy Ll.band_hand (by norm_num) (by norm_num) (by norm_num)
    (by rw [show (14/9:ℝ)/(13/9) = 14/13 by norm_num]; exact hr) hp A

end Kol.Td
