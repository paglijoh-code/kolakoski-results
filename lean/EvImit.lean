import EvSix
import EvDens

/-!
# structure/even-spreading, Theorem 6: the first imitation
-/

namespace Kol.Ev
open Fx Rg
open GS (sc0 sc1 aiG ajG)
open DZ.Ray (R cons tl Agr agr_succ eq_of_agr)
open Filter Topology

/-! ### Lengths grow like (3/2)^n -/

/-- One step: s ± 10√s against 3/2. -/
lemma grow_step {s t : ℕ} {a : ℤ} (h : 2*(t:ℤ) = 3*s+a) (h2 : a^2 ≤ 9*s) (h3 : 5*|a| ≤ 3*s) :
    3/2*((s:ℝ)-10*√s) ≤ t-10*√t ∧ (t:ℝ)+10*√t ≤ 3/2*(s+10*√s) ∧ 6/5*(s:ℝ) ≤ t := by
  have h : 2*(t:ℝ) = 3*s+a := by exact_mod_cast h
  have h2 : (a:ℝ)^2 ≤ 9*s := by exact_mod_cast h2
  have h3 : 5*|(a:ℝ)| ≤ 3*s := by exact_mod_cast h3
  have p := Real.sqrt_nonneg (s:ℝ)
  have q := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) s)
  have a1 : |(a:ℝ)| ≤ 3*√s := abs_le_of_sq_le_sq (by nlinarith) (by positivity)
  have b := abs_le.1 a1
  have b1 := le_abs_self (a:ℝ)
  have b2 := neg_abs_le (a:ℝ)
  have c : √(t:ℝ) ≤ 1.35*√s := by
    refine Real.sqrt_le_iff.2 ⟨by positivity,?_⟩
    nlinarith
  refine ⟨by linarith,by linarith,by linarith⟩

/-- Below a node where all bounds hold, lengths are s(3/2)^n up to 10√s(3/2)^n. -/
lemma grow_str (v : List Bool) : ∀ {g : Au}, PL g → (∀ w, Str (sv w g)) → ∀ {s : ℕ}, X g = s →
    ∃ t : ℕ, ln v g = t ∧ (3/2:ℝ)^v.length*(s-10*√s) ≤ t-10*√t ∧
      (t:ℝ)+10*√t ≤ (3/2:ℝ)^v.length*(s+10*√s) ∧ (6/5:ℝ)^v.length*s ≤ t := by
  induction v with
  | nil => intro g _ _ s hs; exact ⟨s,hs,by simp,by simp,by simp⟩
  | cons c v ih =>
    intro g h st s hs
    obtain ⟨s',a,k1,k2,-,k3,k4⟩ := st []
    have k1 : X g = s' := k1
    obtain rfl : s = s' := by exact_mod_cast hs.symm.trans k1
    obtain ⟨t,t1,t2⟩ := child h hs k2 c
    obtain ⟨g1,g2,g3⟩ := grow_step (s := s) (t := t) (a := if c then a else -a) t2
      (by split_ifs <;> simpa using k3) (by split_ifs <;> simpa using k4)
    obtain ⟨u,u1,u2,u3,u4⟩ := ih (h.sc c) (fun w => st (c::w)) t1
    refine ⟨u,u1,?_,?_,?_⟩ <;> rw [List.length_cons,pow_succ]
    · refine le_trans ?_ u2
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left g1 (by positivity)
    · refine u3.trans ?_
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left g2 (by positivity)
    · refine le_trans ?_ u4
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left g3 (by positivity)

lemma PL.sv {g : Au} (h : PL g) (v : List Bool) : PL (sv v g) := by
  induction v generalizing g with
  | nil => exact h
  | cons c v ih => exact ih (h.sc c)

/-- Lengths are at most s·2^n. -/
lemma grow_two (v : List Bool) : ∀ {g : Au}, PL g → ∀ {s : ℕ}, X g = s →
    ∃ t : ℕ, 1 ≤ t ∧ ln v g = t ∧ t ≤ 2^v.length*s := by
  induction v with
  | nil =>
    intro g h s hs
    obtain ⟨s',a,k1,-,k3,-⟩ := h.2 []
    have k1 : X g = s' := k1
    obtain rfl : s = s' := by exact_mod_cast hs.symm.trans k1
    exact ⟨s,k3,hs,by simp⟩
  | cons c v ih =>
    intro g h s hs
    obtain ⟨s',a,k1,k2,-,k4⟩ := h.2 []
    have k1 : X g = s' := k1
    obtain rfl : s = s' := by exact_mod_cast hs.symm.trans k1
    obtain ⟨t,t1,t2⟩ := child h hs k2 c
    rw [abs_le] at k4
    obtain ⟨u,u0,u1,u2⟩ := ih (h.sc c) t1
    refine ⟨u,u0,u1,u2.trans ?_⟩
    rw [List.length_cons,pow_succ,mul_assoc]
    exact Nat.mul_le_mul_left _ (by split_ifs at t2 <;> omega)

/-- **(d)** The lengths of a good element lie between two multiples of (3/2)^n. -/
theorem Good.size {N : ℕ} {C : ℝ} {g : Au} (h : Good N C g) : ∃ c D : ℝ, 0 < c ∧ 0 < D ∧
    ∀ v, ∃ t : ℕ, ln v g = t ∧ c*(3/2)^v.length ≤ t ∧ (t:ℝ) ≤ D*(3/2)^v.length := by
  obtain ⟨s,-,hs,-⟩ := h.loc []
  have hs : X g = s := hs
  have one : ∀ n : ℕ, (1:ℝ) ≤ (3/2)^n := fun n => one_le_pow₀ (by norm_num)
  let M := N+24
  let S : ℝ := 2^M*s
  have S0 : 0 ≤ S := by positivity
  refine ⟨1/(3/2)^M,S+10*√S+1,by positivity,by positivity,fun v => ?_⟩
  by_cases hv : v.length ≤ M
  · obtain ⟨t,t0,t1,t2⟩ := grow_two v h.pl hs
    have t0 : (1:ℝ) ≤ t := by exact_mod_cast t0
    have t2 : (t:ℝ) ≤ 2^v.length*s := by exact_mod_cast t2
    refine ⟨t,t1,?_,?_⟩
    · refine le_trans ?_ t0
      rw [one_div,inv_mul_le_iff₀ (by positivity),mul_one]
      exact pow_le_pow_right₀ (by norm_num) hv
    · have : (2:ℝ)^v.length*s ≤ S := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hv) (by positivity)
      have p := Real.sqrt_nonneg S
      have := one v.length
      nlinarith
  · have hv : M ≤ v.length := by omega
    -- first to depth N, then 24 steps, then the rest
    obtain ⟨u,w,x,rfl,lu,lw⟩ : ∃ u w x, v = u++(w++x) ∧ u.length = N ∧ w.length = 24 :=
      ⟨v.take N,(v.drop N).take 24,(v.drop N).drop 24,by simp only [List.take_append_drop],
        by rw [List.length_take]; omega,by rw [List.length_take,List.length_drop]; omega⟩
    have st : ∀ y, Str (Ev.sv y (Ev.sv u g)) := fun y => by
      rw [← sv_append]; exact h.str _ (by rw [List.length_append]; omega)
    have pu := h.pl.sv u
    obtain ⟨a,a0,a1,-⟩ := grow_two u h.pl hs
    obtain ⟨a',b',c1,-,c2,-⟩ := st []
    have c1 : X (Ev.sv u g) = a' := c1
    have a1' : X (Ev.sv u g) = a := a1
    obtain rfl : a = a' := by exact_mod_cast a1'.symm.trans c1
    obtain ⟨b,b1,-,-,b4⟩ := grow_str w pu st a1'
    obtain ⟨b'',b5,b6,b7⟩ := grow_two (u++w) h.pl hs
    have b1' : X (Ev.sv w (Ev.sv u g)) = b := b1
    have b6' : X (Ev.sv (u++w) g) = b'' := b6
    rw [sv_append,b1'] at b6'
    obtain rfl : b = b'' := by exact_mod_cast b6'
    have b8 : (b:ℝ) ≤ S := by
      have : (b:ℝ) ≤ 2^(u++w).length*s := by exact_mod_cast b7
      rwa [List.length_append,lu,lw] at this
    obtain ⟨t,t1,t2,t3,-⟩ := grow_str x (pu.sv w) (fun y => by rw [← sv_append]; exact st _) b1'
    refine ⟨t,by show X _ = _; rw [sv_append,sv_append]; exact t1,?_,?_⟩
    · have a2 : (2:ℝ) ≤ a := by exact_mod_cast c2
      rw [lw] at b4
      have b9 : (150:ℝ) ≤ b := by
        have : (75:ℝ) ≤ (6/5)^24 := by norm_num
        nlinarith
      have r : 10*√(b:ℝ) ≤ b-1 := by
        have : √(b:ℝ) ≤ (b-1)/10 := Real.sqrt_le_iff.2 ⟨by linarith,by nlinarith⟩
        linarith
      have q := Real.sqrt_nonneg (t:ℝ)
      have k : (3/2:ℝ)^x.length*1 ≤ (3/2)^x.length*(b-10*√b) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have e : 1/(3/2:ℝ)^M*(3/2)^(u++(w++x)).length = (3/2)^x.length := by
        rw [List.length_append,List.length_append,lu,lw,← add_assoc,pow_add _ (N+24),
          ← mul_assoc,one_div_mul_cancel (by positivity),one_mul]
      rw [e]; linarith
    · have q := Real.sqrt_nonneg (t:ℝ)
      have r : √(b:ℝ) ≤ √S := Real.sqrt_le_sqrt b8
      have k : (3/2:ℝ)^x.length*(b+10*√b) ≤ (3/2)^(u++(w++x)).length*(S+10*√S+1) :=
        mul_le_mul (pow_le_pow_right₀ (by norm_num) (by simp only [List.length_append]; omega))
          (by linarith) (by positivity) (by positivity)
      linarith

/-! ### The laws tend to the point mass at the identity -/

lemma pr_or (n : ℕ) (E F : List Bool → Prop) : Sr.pr n (fun v => E v ∨ F v) ≤ Sr.pr n E+Sr.pr n F := by
  induction n generalizing E F with
  | zero =>
    classical
    rw [Sr.pr_zero,Sr.pr_zero,Sr.pr_zero]
    by_cases a : E [] <;> by_cases b : F [] <;> simp [a,b]
  | succ n ih =>
    rw [Sr.pr_succ,Sr.pr_succ,Sr.pr_succ]
    have a := ih (fun v => E (false::v)) (fun v => F (false::v))
    have b := ih (fun v => E (true::v)) (fun v => F (true::v))
    linarith

lemma pr_snoc (n : ℕ) (E : List Bool → Prop) : Sr.pr (n+1) E =
    (Sr.pr n (fun v => E (v++[false]))+Sr.pr n (fun v => E (v++[true])))/2 := by
  induction n generalizing E with
  | zero => rw [Sr.pr_succ]; classical rw [Sr.pr_zero,Sr.pr_zero,Sr.pr_zero,Sr.pr_zero]; rfl
  | succ n ih =>
    rw [Sr.pr_succ,ih,ih,Sr.pr_succ n (fun v => E (v++[false])),Sr.pr_succ n (fun v => E (v++[true]))]
    simp only [List.cons_append]; ring

/-- If the share of odd lengths tends to 0, the sections tend to the identity in probability. -/
theorem to_one {g : Au} (hg : g ∈ Gb) (h : Tendsto (fun n => sh n g) atTop (𝓝 0)) (m : ℕ) :
    Tendsto (fun n => Sr.pr n fun v => ¬Near m (sv v g) 1) atTop (𝓝 0) := by
  induction m with
  | zero =>
    refine tendsto_const_nhds.congr fun n => ?_
    exact (Sr.pr_false n fun v k => k fun _ i hi => absurd hi (by omega)).symm
  | succ m ih =>
    rw [← tendsto_add_atTop_iff_nat 1]
    have lim : Tendsto (fun n => sh n g+2*Sr.pr (n+2) (fun v => ¬Near m (sv v g) 1)) atTop (𝓝 0) := by
      have := h.add (((tendsto_add_atTop_iff_nat 2).2 ih).const_mul 2)
      simpa using this
    refine squeeze_zero (fun n => Sr.pr_nonneg _ _) (fun n => ?_) lim
    have key : ∀ e : Au, ¬Near (m+1) e 1 → p e = true ∨ (¬Near m (sc false e) 1 ∨ ¬Near m (sc true e) 1) := by
      intro e k
      by_contra c
      push Not at c
      refine k (Near.of_sec ((Bool.eq_false_iff.2 c.1).trans p_one.symm) fun b => ?_)
      rw [sc_one]; cases b
      · exact c.2.1
      · exact c.2.2
    refine (Sr.pr_mono (n+1) fun v _ k => key _ k).trans ((pr_or _ _ _).trans (add_le_add ?_ ((pr_or _ _ _).trans ?_)))
    · rw [pr_snoc]
      have e : ∀ c v, (p (sv (v++[c]) g) = true ↔ od (ln v g) = true) := fun c v => by
        rw [sv_append]; show p (sc c (sv v g)) = true ↔ _
        rw [p_sc (sv_mem hg v)]; rfl
      simp only [e]
      rw [sh]; linarith
    · rw [pr_snoc (n+1)]
      have e : ∀ c v, sv (v++[c]) g = sc c (sv v g) := fun c v => by rw [sv_append]; rfl
      simp only [e]
      linarith

/-! ### Theorem 6 -/

/-- (A', B') imitates (A, B) to depth h. -/
structure Imit (h : ℕ) (A' B' : Au) : Prop where
  /-- (a) Both are in Ḡ. -/
  mem : A' ∈ Gb ∧ B' ∈ Gb
  /-- (b) They act as A and B on strings of length h, -/
  act : ∀ u, Agr h (A'.1 u) ((eA false).1 u) ∧ Agr h (B'.1 u) ((eA true).1 u)
  /-- and have the same lengths down to depth h. -/
  len : ∀ v : List Bool, v.length ≤ h → ln v A' = ln v (eA false) ∧ ln v B' = ln v (eA true)
  /-- (c) All lengths of all products are positive integers with s_v ≤ s_{vc} ≤ 2s_v. -/
  pos : ∀ g ∈ Subsemigroup.closure {A',B'}, ∀ v, ∃ s : ℕ, 1 ≤ s ∧ ln v g = s ∧
    ∀ c, ∃ t : ℕ, ln (v++[c]) g = t ∧ s ≤ t ∧ t ≤ 2*s
  /-- (d) The lengths of B' have the size (3/2)^n. -/
  size : ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ v, ∃ t : ℕ, ln v B' = t ∧ c ≤ t/(3/2)^v.length ∧ t/(3/2)^v.length ≤ D
  /-- (e) Both have the reversal property, -/
  rev : Jf*A'*Jf = A'⁻¹ ∧ Jf*B'*Jf = B'⁻¹
  /-- and they generate a dense subgroup of Ḡ. -/
  dense : ∀ g ∈ Gb, ∀ n, ∃ e ∈ Subgroup.closure {A',B'}, ∀ u, Agr n (g.1 u) (e.1 u)

lemma PL.pos {g : Au} (h : PL g) (v : List Bool) : ∃ s : ℕ, 1 ≤ s ∧ ln v g = s ∧
    ∀ c, ∃ t : ℕ, ln (v++[c]) g = t ∧ s ≤ t ∧ t ≤ 2*s := by
  obtain ⟨s,a,k1,k2,k3,k4⟩ := h.2 v
  refine ⟨s,k3,k1,fun c => ?_⟩
  obtain ⟨t,t1,t2⟩ := child (h.sv v) k1 k2 c
  rw [abs_le] at k4
  exact ⟨t,by rw [ln_snoc]; exact t1,by split_ifs at t2 <;> omega,by split_ifs at t2 <;> omega⟩

lemma rv_iff {g : Au} (h : rv g = g) : Jf*g*Jf = g⁻¹ := by
  have : (rv g)⁻¹ = g⁻¹ := by rw [h]
  rw [← this,rv]
  have j : Jf⁻¹ = Jf := inv_eq_of_mul_eq_one_left Jf_sq
  rw [mul_inv_rev,mul_inv_rev,inv_inv,j,mul_assoc]

/-- **Theorem 6 (first imitation).** The first rule holds at every depth, the odd share of H dies out
exponentially fast, and the laws of the sections of H and K tend to the point mass at the identity. -/
theorem theorem_six (h : ℕ) : ∃ H K : Au, Imit h H K ∧
    (p H = true ∧ sc false H = H ∧ sc true H = K) ∧
    (∃ C ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ n, Sr.pr n (fun v => od (ln v H) = true) ≤ C*ρ^n) ∧
    (∀ m, Tendsto (fun n => Sr.pr n fun v => ¬∀ u, Agr m ((sv v H).1 u) u) atTop (𝓝 0)) ∧
    ∀ m, Tendsto (fun n => Sr.pr n fun v => ¬∀ u, Agr m ((sv v K).1 u) u) atTop (𝓝 0) := by
  have xB : X (eA true) = (2:ℕ) := X_eA true
  obtain ⟨K,N,C,gK,rK,sK⟩ := fix_top_one h (PL_eA true) (rv_eA true) (eA_sec true false).1 xB le_rfl
  have pK : p K = true := sK.1.trans (eA_sec true false).1
  have xK : X K = (2:ℕ) := (sK.2.2 [] (Nat.zero_le _)).trans xB
  have dK : df K = 2 := sK.2.1.trans (by
    obtain ⟨s,a,k⟩ := (PL_eA true).2 []
    have h1 := (eA_sec true false).2
    have h2 := (eA_sec true true).2
    unfold df
    rw [h1,h2]
    show X (eA true^2)-X (eA false^2) = 2
    rw [pow_two,pow_two,X_mul (eA_Gb _) (eA_Gb _),X_mul (eA_Gb _) (eA_Gb _),X_eA,X_eA]
    norm_num [val])
  have mK : Sd K := ⟨gK.mem,pK,rK⟩
  obtain ⟨F,hF⟩ := chain (S := Unit) (fun c _ => if c then .inr K else .inl ()) (fun _ => 1) (fun _ => 1)
    (fun _ => True) (fun _ _ c => by
      cases c
      · exact trivial
      · exact mK)
    (fun _ _ => by have := od_nat 1; rw [Nat.cast_one] at this; rw [this]; decide)
    (fun _ _ => by show (1:Z2)+X K = 3*1; rw [xK]; norm_num)
    (fun _ _ => by show X K-(1:Z2) = 1; rw [xK]; norm_num)
    (fun _ _ => by show (1:Z2)+df K = 3; rw [dK]; norm_num)
  obtain ⟨a1,a2,a3,a4,a5,a6⟩ := hF () trivial
  obtain ⟨H,hH⟩ : ∃ H, H = F () := ⟨_,rfl⟩
  have s0 : sc false (F ()) = F () := a6 false
  have s1 : sc true (F ()) = K := a6 true
  rw [← hH] at a1 a2 a3 a4 a5 s0 s1
  have plH : PL H := by
    refine ⟨a1,fun v => ?_⟩
    induction v with
    | nil => exact ⟨1,1,by rw [Nat.cast_one]; exact a3,by rw [Int.cast_one]; exact a4,le_rfl,by norm_num⟩
    | cons c v ih =>
      show Loc (sv v (sc c H))
      cases c
      · rw [s0]; exact ih
      · rw [s1]; exact gK.loc v
  have dH : ∀ n, sh n H ≤ 2*C*rh^n := fun n =>
    chain_dec (S := Unit) (F := fun _ => H) (V := fun _ => True) gK.one
      (fun _ _ => ⟨false,(),trivial,s0,fun n => by
        show sh n (sc true H) ≤ _
        rw [s1]; exact gK.dec n⟩) n () trivial
  have sH : ∀ n, n ≤ h → ∀ v : List Bool, v.length ≤ n → ln v H = ln v (eA false) := by
    have e0 : sc false (eA false) = eA false := by
      have := (eA_sec false false).2; rwa [show val false = 1 from rfl,pow_one] at this
    have e1 : sc true (eA false) = eA true := by
      have := (eA_sec false true).2; rwa [show val false = 1 from rfl,pow_one] at this
    have x0 : X H = X (eA false) := by rw [a3,X_eA]; simp [val]
    intro n _ v
    induction v with
    | nil => exact fun _ => x0
    | cons c v ih =>
      intro hv
      have hw : v.length ≤ n := by rw [List.length_cons] at hv; omega
      show ln v (sc c H) = ln v (sc c (eA false))
      cases c
      · rw [s0,e0]; exact ih hw
      · rw [s1,e1]; exact sK.2.2 v (by omega)
  have sH := sH h le_rfl
  have r1 : rh < 1 := by rw [rh]; norm_num
  have t0 : ∀ D : ℝ, Tendsto (fun n => D*rh^n) atTop (𝓝 0) := fun D => by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one rh_pos.le r1).const_mul D
    rwa [mul_zero] at this
  refine ⟨H,K,⟨⟨a1,gK.mem⟩,?_,fun v hv => ⟨sH v hv,sK.2.2 v hv⟩,?_,?_,⟨rv_iff a5,rv_iff rK⟩,?_⟩,⟨a2,s0,s1⟩,
    ⟨2*C,rh,rh_pos,r1,dH⟩,?_,?_⟩
  · have n1 := near_of a1 (eA_Gb false) (a2.trans (eA_sec false false).1.symm) sH
    have n2 := near_of gK.mem (eA_Gb true) sK.1 sK.2.2
    exact fun u => ⟨(n1 u).mono (Nat.le_succ h),(n2 u).mono (Nat.le_succ h)⟩
  · intro g hg
    have : PL g := by
      induction hg using Subsemigroup.closure_induction with
      | mem x hx =>
        rcases hx with rfl | rfl
        · exact plH
        · exact gK.pl
      | mul x y _ _ a b => exact a.mul b
    exact this.pos
  · obtain ⟨c,D,c0,D0,k⟩ := gK.size
    refine ⟨c,D,c0,D0,fun v => ?_⟩
    obtain ⟨t,t1,t2,t3⟩ := k v
    exact ⟨t,t1,(le_div_iff₀ (by positivity)).2 t2,(div_le_iff₀ (by positivity)).2 t3⟩
  · intro g hg n
    exact dense_pair a1 gK.mem a2 pK
      (by rw [a3]; have := od_nat 1; rw [Nat.cast_one] at this; rw [this]; decide)
      (by rw [xK,od_nat]; decide) n g hg
  · exact fun m => to_one a1 (squeeze_zero (fun n => Sr.pr_nonneg _ _) dH (t0 _)) m
  · exact fun m => to_one gK.mem (squeeze_zero (fun n => Sr.pr_nonneg _ _) gK.dec (t0 _)) m

end Kol.Ev
#print axioms Kol.Ev.theorem_six
