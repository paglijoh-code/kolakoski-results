import CrTile

/-! critical-order, Proposition 5.2: if λ ~ β, the entropies E φ(X_k) are bounded. -/
namespace Kol.Cr
open Kol.Dk hiding Y
open Kol.CX Filter Topology Finset MeasureTheory
open Kol.DZ (Wt)
open Kol.DZ.Ray hiding EX
variable {t w u v : List Bool} {k n f j : ℕ} {c M K A : ℝ} {F G : List Bool → ℝ}

/-- The length of the next row. -/
noncomputable def vs (u : List Bool) : ℝ := (valsum u:ℕ)
lemma vs_eq (u : List Bool) : vs u = u.length+u.count true := by
  unfold vs; rw [valsum_eq]; push_cast; rfl
lemma vs_nonneg (u : List Bool) : 0 ≤ vs u := Nat.cast_nonneg _
lemma vs_app (u v : List Bool) : vs (u++v) = vs u+vs v := by
  rw [vs_eq,vs_eq,vs_eq,List.length_append,List.count_append]; push_cast; ring
lemma vs_len (e : Bool) (u : List Bool) : ((E e u).length:ℝ) = vs u := by rw [length_E]; rfl
lemma vs_two (e : Bool) (u : List Bool) : vs (E e u) ≤ 2*vs u := by
  rw [vs_eq,vs_len]
  have : ((E e u).count true:ℝ) ≤ (E e u).length := by exact_mod_cast List.count_le_length
  rw [vs_len] at this; linarith
lemma count_not : ∀ w : List Bool, (w.map (!·)).count true+w.count true = w.length
  | [] => rfl
  | a::w => by
    have := count_not w
    cases a <;> simp_all <;> omega
lemma count_E (u : List Bool) : ((E true u).count true:ℝ)+(E false u).count true = vs u := by
  have h := count_not (E false u)
  rw [← Kol.DZ.Ray.E_not',Bool.not_false] at h
  rw [← vs_len false]; exact_mod_cast h
lemma vs_mean (u : List Bool) : vs (E true u)+vs (E false u) = 3*vs u := by
  rw [vs_eq,vs_eq,vs_len,vs_len]; linarith [count_E u]

/-! ### Step 2: the convex bound -/

lemma split {G : ℝ → ℝ} (hG : ConvexOn ℝ (Set.Ici 0) G) (n : ℕ) : ∀ w : List Bool, w ≠ [] →
    Sw n (fun p => G (vs (Wf w p)/w.length)) ≤
      ((w.length-w.count true)*Sw n (fun p => G (vs (Wf [false] p)))+
        w.count true*Sw n (fun p => G (vs (Wf [true] p))))/w.length
  | [],h => (h rfl).elim
  | a :: w,_ => by
    rcases eq_or_ne w [] with rfl | hw
    · cases a <;> simp
    have ih := split hG n w hw
    have L : (0:ℝ) < w.length := by exact_mod_cast List.length_pos_iff.2 hw
    have pt (p : List Bool) : G (vs (Wf (a::w) p)/(a::w).length) ≤
        1/(w.length+1:ℝ)*G (vs (Wf [a] p))+
          w.length/(w.length+1:ℝ)*G (vs (Wf w (Bf [a] p))/w.length) := by
      have c := hG.2 (show vs (Wf [a] p) ∈ Set.Ici 0 from vs_nonneg _)
        (show vs (Wf w (Bf [a] p))/w.length ∈ Set.Ici 0 from div_nonneg (vs_nonneg _) L.le)
        (show 0 ≤ 1/(w.length+1:ℝ) by positivity) (show 0 ≤ w.length/(w.length+1:ℝ) by positivity)
        (by field_simp; ring)
      simp only [smul_eq_mul] at c
      refine le_trans (le_of_eq (congrArg G ?_)) c
      rw [show a::w = [a]++w from rfl,Wf_append,vs_app,List.length_append,List.length_singleton]
      push_cast; field_simp; ring
    refine (Sw_mono n fun p _ => pt p).trans ?_
    rw [Sw_add,Sw_mul,Sw_mul,Sw_Bf (fun q => G (vs (Wf w q)/w.length))]
    refine (add_le_add_right (mul_le_mul_of_nonneg_left ih (by positivity)) _).trans (le_of_eq ?_)
    cases a
    · simp only [List.length_cons,List.count_cons]; push_cast; norm_num; field_simp; ring
    · simp only [List.length_cons,List.count_cons]; push_cast; norm_num; field_simp; ring

/-- **Step 2**: E f(W_(i+j)/W_i | A_i) ≤ E f(W_j) for convex f; the row u is any nonempty word. -/
theorem step_two {G : ℝ → ℝ} (hG : ConvexOn ℝ (Set.Ici 0) G) (hu : u ≠ []) : ∀ n : ℕ,
    Ew E n (fun x => G (vs x/vs u)) u ≤ Ew E n (fun x => G (vs x)) [false]
  | 0 => by
    have : 0 < vs u := by
      have : (0:ℝ) < u.length := by exact_mod_cast List.length_pos_iff.2 hu
      rw [vs_eq]; positivity
    change G (vs u/vs u) ≤ G (vs [false])
    rw [div_self this.ne']; norm_num [vs_eq]
  | n+1 => by
    have p : 0 < vs u := by
      have : (0:ℝ) < u.length := by exact_mod_cast List.length_pos_iff.2 hu
      rw [vs_eq]; positivity
    have h (e : Bool) := split hG n (E e u) (by
      intro z; have := vs_len e u; rw [z] at this; simp at this; linarith)
    simp only [vs_len] at h
    have q (x : List Bool) (c : ℝ) : Sw n (fun p => G (vs (Wf x p)/c)) = 2^n*Ew E n (fun x => G (vs x/c)) x :=
      Sw_W x n fun x => G (vs x/c)
    have q' (x : List Bool) : Sw n (fun p => G (vs (Wf x p))) = 2^n*Ew E n (fun x => G (vs x)) x :=
      Sw_W x n fun x => G (vs x)
    simp only [q,q'] at h
    have a := add_le_add (h true) (h false)
    have c := count_E u
    rw [Ew,Ew]
    change _ ≤ (Ew E n _ [true]+Ew E n _ [false])/2
    set x := Ew E n (fun x => G (vs x)) [true]
    set y := Ew E n (fun x => G (vs x)) [false]
    have r : ((vs u-(E true u).count true)*(2^n*y)+(E true u).count true*(2^n*x))/vs u+
        ((vs u-(E false u).count true)*(2^n*y)+(E false u).count true*(2^n*x))/vs u = 2^n*(x+y) := by
      rw [← c] at p ⊢; field_simp; ring
    rw [r,← mul_add] at a
    linarith [le_of_mul_le_mul_left a (by positivity)]

/-! ### Step 3: stopping -/

/-- The mass E(W_n; max W ≥ M), after j steps at the row u, with f steps to go. -/
noncomputable def Hh (M : ℝ) : ℕ → ℕ → List Bool → ℝ
  | 0,j,u => if M ≤ vs u/(3/2)^j then vs u/(3/2)^j else 0
  | f+1,j,u => if M ≤ vs u/(3/2)^j then vs u/(3/2)^j
    else (Hh M f (j+1) (E true u)+Hh M f (j+1) (E false u))/2
/-- The probability that max W ≥ M. -/
noncomputable def Ph (M : ℝ) : ℕ → ℕ → List Bool → ℝ
  | 0,j,u => if M ≤ vs u/(3/2)^j then 1 else 0
  | f+1,j,u => if M ≤ vs u/(3/2)^j then 1 else (Ph M f (j+1) (E true u)+Ph M f (j+1) (E false u))/2

lemma ww_nonneg (j : ℕ) (u : List Bool) : 0 ≤ vs u/(3/2)^j := div_nonneg (vs_nonneg u) (by positivity)
lemma ww_mean (j : ℕ) (u : List Bool) :
    vs (E true u)/(3/2)^(j+1)+vs (E false u)/(3/2)^(j+1) = 2*(vs u/(3/2)^j) := by
  rw [← add_div,vs_mean,pow_succ]; field_simp
lemma ww_jump (j : ℕ) (e : Bool) (u : List Bool) : vs (E e u)/(3/2)^(j+1) ≤ 4/3*(vs u/(3/2)^j) := by
  have := div_le_div_of_nonneg_right (vs_two e u) (show (0:ℝ) ≤ (3/2)^(j+1) by positivity)
  refine this.trans (le_of_eq ?_); rw [pow_succ]; field_simp; ring

lemma Hh_le (M : ℝ) : ∀ (f j : ℕ) (u : List Bool), Hh M f j u ≤ vs u/(3/2)^j
  | 0,j,u => by unfold Hh; split_ifs; exacts [le_rfl,ww_nonneg j u]
  | f+1,j,u => by
    unfold Hh; split_ifs
    · exact le_rfl
    · linarith [Hh_le M f (j+1) (E true u),Hh_le M f (j+1) (E false u),ww_mean j u]
lemma Ph_le (hM : 0 ≤ M) : ∀ (f j : ℕ) (u : List Bool), M*Ph M f j u ≤ vs u/(3/2)^j
  | 0,j,u => by unfold Ph; split_ifs with h; exacts [by rwa [mul_one],by rw [mul_zero]; exact ww_nonneg j u]
  | f+1,j,u => by
    unfold Ph; split_ifs
    · rwa [mul_one]
    · linarith [Ph_le hM f (j+1) (E true u),Ph_le hM f (j+1) (E false u),ww_mean j u]

lemma low_mean (c : ℝ) : ∀ (f j : ℕ) (u : List Bool),
    vs u/(3/2)^j-c ≤ Ew E f (fun x => max (vs x/(3/2)^(j+f)-c) 0) u
  | 0,_,_ => le_max_left _ _
  | f+1,j,u => by
    have h (e : Bool) := low_mean c f (j+1) (E e u)
    simp only [Nat.add_right_comm j 1 f,Nat.add_assoc j f 1] at h
    rw [Ew]; linarith [h true,h false,ww_mean j u]

lemma Hh_cut (hc : 0 ≤ c) : ∀ (f j : ℕ) (u : List Bool),
    Hh M f j u ≤ Ew E f (fun x => max (vs x/(3/2)^(j+f)-c) 0) u+c*Ph M f j u
  | 0,j,u => by
    have := low_mean c 0 j u
    unfold Hh Ph; split_ifs
    · linarith
    · rw [mul_zero,add_zero]; exact le_max_right _ _
  | f+1,j,u => by
    have := low_mean c (f+1) j u
    unfold Hh Ph; split_ifs
    · linarith
    · have h (e : Bool) := Hh_cut hc f (j+1) (E e u)
      simp only [Nat.add_right_comm j 1 f,Nat.add_assoc j f 1] at h
      rw [Ew]; linarith [h true,h false]

lemma top_le : ∀ (f j : ℕ) (u : List Bool), Ew E f (fun x =>
    vs x/(3/2)^(j+f)*(if M ≤ vs x/(3/2)^(j+f) then 1 else 0)) u ≤ Hh M f j u
  | 0,j,u => by
    change vs u/(3/2)^j*(if M ≤ vs u/(3/2)^j then 1 else 0) ≤ _
    unfold Hh; split_ifs <;> simp
  | f+1,j,u => by
    unfold Hh; split_ifs
    · have : ∀ (f j : ℕ) (u : List Bool), Ew E f (fun x =>
          vs x/(3/2)^(j+f)*(if M ≤ vs x/(3/2)^(j+f) then 1 else 0)) u ≤ vs u/(3/2)^j := by
        intro f
        induction f with
        | zero =>
          intro j u
          change vs u/(3/2)^j*(if M ≤ vs u/(3/2)^j then 1 else 0) ≤ _
          split_ifs
          · rw [mul_one]
          · rw [mul_zero]; exact ww_nonneg j u
        | succ f ih =>
          intro j u
          have h (e : Bool) := ih (j+1) (E e u)
          simp only [Nat.add_right_comm j 1 f,Nat.add_assoc j f 1] at h
          rw [Ew]; linarith [h true,h false,ww_mean j u]
      exact this _ _ _
    · have h (e : Bool) := top_le f (j+1) (E e u)
      simp only [Nat.add_right_comm j 1 f,Nat.add_assoc j f 1] at h
      rw [Ew]; linarith [h true,h false]

/-- Step 1 as a hypothesis: sup_n E(W_n−K)₊ ≤ 1/4 for the fair tile. -/
def Small (K : ℝ) : Prop := ∀ n, Ew E n (fun x => max (vs x/(3/2)^n-K) 0) [false] ≤ 1/4

lemma conv_cut (a K : ℝ) : ConvexOn ℝ (Set.Ici 0) fun x : ℝ => max (x*a-K) 0 := by
  refine ⟨convex_Ici 0,fun x _ y _ p q hp hq hpq => ?_⟩
  simp only [smul_eq_mul]
  have x1 := mul_le_mul_of_nonneg_left (le_max_left (x*a-K) 0) hp
  have y1 := mul_le_mul_of_nonneg_left (le_max_left (y*a-K) 0) hq
  have x0 := mul_nonneg hp (le_max_right (x*a-K) 0)
  have y0 := mul_nonneg hq (le_max_right (y*a-K) 0)
  refine max_le ?_ (by linarith)
  have : K = p*K+q*K := by rw [← add_mul,hpq,one_mul]
  linarith

/-- One factor 4K costs half of the mass. -/
lemma halve (hK : 1 ≤ K) (h : Small K) (hu : u ≠ []) (hM : 4*K*(vs u/(3/2)^j) ≤ M) (f : ℕ) :
    Hh M f j u ≤ 1/2*(vs u/(3/2)^j) := by
  have p : 0 < vs u := by
    have : (0:ℝ) < u.length := by exact_mod_cast List.length_pos_iff.2 hu
    rw [vs_eq]; positivity
  set x := vs u/(3/2)^j with hx
  have x0 : 0 < x := by rw [hx]; positivity
  have a := Hh_cut (M := M) (show 0 ≤ K*x by positivity) f j u
  have b := Ph_le (M := M) (by nlinarith [mul_pos (by linarith : 0 < K) x0]) f j u
  have s := step_two (conv_cut (1/(3/2)^f) K) hu f
  have e : (fun y => max (vs y/(3/2)^(j+f)-K*x) 0) =
      fun y => x*max (vs y/vs u*(1/(3/2)^f)-K) 0 := by
    funext y
    rw [← mul_max_of_nonneg _ _ x0.le |>.symm,mul_zero]
    congr 1; rw [hx,pow_add]; field_simp
  rw [e,Ew_mul] at a
  have s' := s.trans (le_trans (le_of_eq (by simp only [mul_one_div])) (h f))
  have a2 := mul_le_mul_of_nonneg_left s' x0.le
  have P0 : 0 ≤ Ph M f j u := by
    have : ∀ (f j : ℕ) (u : List Bool), 0 ≤ Ph M f j u := by
      intro f
      induction f with
      | zero => intro j u; unfold Ph; split_ifs <;> norm_num
      | succ f ih => intro j u; unfold Ph; split_ifs; exacts [zero_le_one,by linarith [ih (j+1) (E true u),ih (j+1) (E false u)]]
    exact this _ _ _
  have b2 : 4*K*x*Ph M f j u ≤ x := (mul_le_mul_of_nonneg_right hM P0).trans b
  linarith

lemma E_ne (e : Bool) (hu : u ≠ []) : E e u ≠ [] := by
  intro z
  have h := vs_len e u
  have : (0:ℝ) < u.length := by exact_mod_cast List.length_pos_iff.2 hu
  rw [z,vs_eq] at h; simp at h; have := Nat.cast_nonneg (α := ℝ) (u.count true); linarith

lemma next_level (hK : 1 ≤ K) (h : Small K) (hM : 0 ≤ M) : ∀ (f j : ℕ) (u : List Bool), u ≠ [] →
    vs u/(3/2)^j ≤ 4/3*M → Hh (M*(16/3*K)) f j u ≤ 1/2*Hh M f j u := by
  have big : M ≤ M*(16/3*K) := le_mul_of_one_le_right hM (by linarith)
  intro f
  induction f with
  | zero =>
    intro j u hu q
    by_cases c : M ≤ vs u/(3/2)^j
    · have := halve hK h hu (j := j) (M := M*(16/3*K)) (by nlinarith) 0
      rwa [show Hh M 0 j u = vs u/(3/2)^j from ite_eq_left c]
    · rw [Hh,Hh,ite_eq_right c,ite_eq_right fun z => c (big.trans z)]; norm_num
  | succ f ih =>
    intro j u hu q
    by_cases c : M ≤ vs u/(3/2)^j
    · have := halve hK h hu (j := j) (M := M*(16/3*K)) (by nlinarith) (f+1)
      rwa [show Hh M (f+1) j u = vs u/(3/2)^j from ite_eq_left c]
    · rw [Hh,Hh,ite_eq_right c,ite_eq_right fun z => c (big.trans z)]
      have r (e : Bool) := ih (j+1) (E e u) (E_ne e hu) (by linarith [ww_jump j e u,not_le.1 c])
      linarith [r true,r false]

lemma levels (hK : 1 ≤ K) (h : Small K) (f : ℕ) : ∀ r : ℕ, Hh ((16/3*K)^r) f 0 [false] ≤ (1/2)^r
  | 0 => by have := Hh_le ((16/3*K)^0) f 0 [false]; norm_num [vs_eq] at this ⊢; exact this
  | r+1 => by
    have o : 1 ≤ (16/3*K)^r := one_le_pow₀ (by linarith)
    have a := next_level hK h (by linarith) f 0 [false] (by simp) (by norm_num [vs_eq]; linarith)
    rw [pow_succ,pow_succ]; linarith [levels hK h f r]

/-- x log⁺ x. -/
noncomputable def lp (x : ℝ) : ℝ := x*max (Real.log x) 0
lemma lp_sum {B x : ℝ} (hB : 1 < B) (hx : 0 ≤ x) : ∀ m : ℕ, x ≤ B^m →
    lp x ≤ Real.log B*∑ r ∈ range m, x*(if B^r ≤ x then 1 else 0)
  | 0,h => by
    rw [pow_zero] at h
    unfold lp; rw [max_eq_right (Real.log_nonpos hx h)]; simp
  | m+1,h => by
    have L := Real.log_pos hB
    rw [sum_range_succ,mul_add]
    by_cases c : x ≤ B^m
    · have := lp_sum hB hx m c
      have : 0 ≤ Real.log B*(x*(if B^m ≤ x then 1 else 0)) :=
        mul_nonneg L.le (mul_nonneg hx (by split_ifs <;> norm_num))
      linarith
    · have c := (not_le.1 c).le
      have all : ∑ r ∈ range m, x*(if B^r ≤ x then 1 else 0) = m*x := by
        rw [sum_congr rfl fun r hr => by
          rw [ite_eq_left ((pow_le_pow_right₀ hB.le (mem_range.1 hr).le).trans c),mul_one]]
        simp
      have o : 1 ≤ x := (one_le_pow₀ hB.le).trans c
      rw [all,ite_eq_left c]
      have : Real.log x ≤ (m+1)*Real.log B := by
        have := Real.log_le_log (by linarith) h
        rw [Real.log_pow] at this; push_cast at this; exact this
      unfold lp; rw [max_eq_left (Real.log_nonneg o)]
      nlinarith

lemma Ew_sum (F : ℕ → List Bool → ℝ) (n : ℕ) (w : List Bool) : ∀ m : ℕ,
    Ew E n (fun u => ∑ r ∈ range m, F r u) w = ∑ r ∈ range m, Ew E n (F r) w
  | 0 => by simp only [range_zero,sum_empty]; exact Ew_const 0 n w
  | m+1 => by simp only [sum_range_succ]; rw [Ew_add,Ew_sum F n w m]

/-- **(5.1)**: E W_n log⁺ W_n ≤ 2 log B for every n, B = 16K/3. -/
theorem five_one (hK : 1 ≤ K) (h : Small K) (n : ℕ) :
    Ew E n (fun x => lp (vs x/(3/2)^n)) [false] ≤ 2*Real.log (16/3*K) := by
  have B1 : 1 < 16/3*K := by linarith
  have L := Real.log_pos B1
  have grow : ∀ (n : ℕ), ∃ m : ℕ, ∀ v : R, vs (ch E [false] v n)/(3/2)^n ≤ (16/3*K)^m := by
    intro n
    obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt ((4/3:ℝ)^n) B1
    refine ⟨m,fun v => le_trans ?_ hm.le⟩
    clear hm m
    induction n with
    | zero => norm_num [ch,vs_eq]
    | succ n ih => rw [ch,pow_succ (4/3:ℝ)]; exact (ww_jump _ _ _).trans (by linarith)
  obtain ⟨m,hm⟩ := grow n
  rw [← int_ch]
  have dp (F : List Bool → ℝ) : Integrable (fun v => F (ch E [false] v n)) fm := (dep_F F n).integrable
  refine (integral_mono (dp fun x => lp (vs x/(3/2)^n)) (dp fun x => Real.log (16/3*K)*
    ∑ r ∈ range m, vs x/(3/2)^n*(if (16/3*K)^r ≤ vs x/(3/2)^n then 1 else 0))
    fun v => lp_sum B1 (ww_nonneg _ _) m (hm v)).trans ?_
  rw [int_ch n fun x => Real.log (16/3*K)*
    ∑ r ∈ range m, vs x/(3/2)^n*(if (16/3*K)^r ≤ vs x/(3/2)^n then 1 else 0),Ew_mul,Ew_sum]
  have s : ∑ r ∈ range m, Ew E n (fun x => vs x/(3/2)^n*
      (if (16/3*K)^r ≤ vs x/(3/2)^n then 1 else 0)) [false] ≤ ∑ r ∈ range m, (1/2:ℝ)^r :=
    sum_le_sum fun r _ => by
      have := (top_le (M := (16/3*K)^r) n 0 [false]).trans (levels hK h n r)
      simpa only [zero_add] using this
  have g := (summable_geometric_two).sum_le_tsum (range m) fun r _ => by positivity
  rw [tsum_geometric_two] at g
  nlinarith

/-! ### Step 1 -/

lemma vs_lr (v : R) (n : ℕ) : vs (ch E [true] v n)/(3/2)^n = 2*lr n v := by
  rw [ch_E,lr,LL,show Wt v (n+1) = E (v n) (Wt v n) from rfl,vs_len]; field_simp

/-- **Step 1**: if λ ≪ β, the fair tile is uniformly integrable. -/
theorem small (h : nm ≪ fm) : ∃ K, 1 ≤ K ∧ Small K := by
  obtain ⟨δ,d0,hδ⟩ := exists_pos_setLIntegral_lt_of_measure_lt (μ := fm) (f := nm.rnDeriv fm)
    (Measure.lintegral_rnDeriv_lt_top nm fm).ne (ε := ENNReal.ofReal (1/8)) (by simp)
  obtain ⟨m,hm⟩ := ENNReal.exists_inv_nat_lt d0.ne'
  have m0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | q
    · simp at hm
    · exact q
  refine ⟨2*m,by have : (1:ℝ) ≤ m := by exact_mod_cast m0
                 linarith,?_⟩
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast m0
  have T (n : ℕ) : Ew E n (fun x => max (vs x/(3/2)^n-2*m) 0) [true] ≤ 1/4 := by
    rw [← int_ch]
    simp only [vs_lr]
    set S : Set R := {v | (m:ℝ) ≤ lr n v}
    have hS : MeasurableSet[Fil n] S := mem_Fil.2 fun v w a => by
      change (m:ℝ) ≤ lr n v ↔ (m:ℝ) ≤ lr n w; rw [show lr n v = lr n w from lr_dep n v w a]
    have hS' : MeasurableSet S := Fil.le n _ hS
    have i := (lr_dep n).integrable (μ := fm)
    have mean : ∫ v, lr n v ∂fm = 1 := by
      have := nm_Fil_real (n := n) (S := Set.univ) MeasurableSet.univ
      simpa using this
    have mk := mul_meas_ge_le_integral_of_nonneg (ae_of_all fm fun v => (lr_pos n v).le) i (m:ℝ)
    have fS : fm S < δ := by
      refine lt_of_le_of_lt ?_ hm
      rw [← ENNReal.ofReal_natCast m,← ENNReal.ofReal_inv_of_pos (by linarith),
        ← ENNReal.ofReal_toReal (measure_ne_top fm S)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mean] at mk
      rw [← one_div,le_div_iff₀ (by linarith),mul_comm]; exact mk
    have nS := hδ S fS
    rw [Measure.setLIntegral_rnDeriv h] at nS
    have nr : nm.real S ≤ 1/8 := by
      have := ENNReal.toReal_mono (by simp) nS.le
      rwa [ENNReal.toReal_ofReal (by norm_num)] at this
    have e := nm_Fil_real hS
    have pt (v : R) : max (2*lr n v-2*m) 0 ≤ S.indicator (fun v => 2*lr n v) v := by
      by_cases c : v ∈ S
      · rw [Set.indicator_of_mem c]
        exact max_le (by linarith) (by linarith [lr_pos n v])
      · rw [Set.indicator_of_notMem c]
        exact max_le (by linarith [not_le.1 (show ¬(m:ℝ) ≤ lr n v from c)]) le_rfl
    have dp : DepN n fun v => max (2*lr n v-2*m) 0 :=
      fun v w a => congrArg (fun x : ℝ => max (2*x-2*(m:ℝ)) 0) (lr_dep n v w a)
    refine (integral_mono dp.integrable ((i.const_mul 2).indicator hS') pt).trans ?_
    rw [integral_indicator hS',integral_const_mul]
    linarith
  intro n
  induction n with
  | zero => change max (vs [false]/(3/2)^0-2*m) 0 ≤ _; exact max_le (by norm_num [vs_eq]; linarith) (by norm_num)
  | succ n ih =>
    have dn (x : List Bool) : max (vs x/(3/2)^(n+1)-2*(m:ℝ)) 0 ≤ max (vs x/(3/2)^n-2*m) 0 := by
      refine max_le_max ?_ le_rfl
      have := div_le_div_of_nonneg_left (vs_nonneg x) (show (0:ℝ) < (3/2)^n by positivity)
        (pow_le_pow_right₀ (show (1:ℝ) ≤ 3/2 by norm_num) n.le_succ)
      rw [Nat.succ_eq_add_one] at this; linarith
    have a := Ew_mono (S := E) dn n [true]
    have b := Ew_mono (S := E) dn n [false]
    change (Ew E n _ [true]+Ew E n _ [false])/2 ≤ _
    linarith [T n]

/-! ### Proposition 5.2 -/

lemma lp_nonneg {x : ℝ} (h : 0 ≤ x) : 0 ≤ lp x := mul_nonneg h (le_max_right _ _)
lemma lp_mono {x y : ℝ} (h : 0 ≤ x) (hxy : x ≤ y) : lp x ≤ lp y := by
  rcases h.eq_or_lt with rfl | h'
  · unfold lp; rw [zero_mul]; exact lp_nonneg hxy
  · exact mul_le_mul hxy (max_le_max (Real.log_le_log h' hxy) le_rfl) (le_max_right _ _) (h.trans hxy)
lemma ph_lp {x : ℝ} (h : 0 ≤ x) : ph x ≤ lp x := mul_le_mul_of_nonneg_left (le_max_left _ _) h
lemma lp_scale {x : ℝ} (h : 0 ≤ x) : lp (3/2*x) ≤ 3/2*lp x+3/2*Real.log (3/2)*x := by
  have L := Real.log_pos (show (1:ℝ) < 3/2 by norm_num)
  rcases h.eq_or_lt with rfl | h'
  · simp [lp]
  · unfold lp
    rw [Real.log_mul (by norm_num) h'.ne']
    have : max (Real.log (3/2)+Real.log x) 0 ≤ Real.log (3/2)+max (Real.log x) 0 :=
      max_le (by linarith [le_max_left (Real.log x) 0]) (by linarith [le_max_right (Real.log x) 0])
    nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ 3/2*x by linarith)]
lemma W_mean : ∀ (n : ℕ) (u : List Bool), Ew E n (fun x => vs x/(3/2)^n) u = vs u
  | 0,u => by simp [Ew]
  | n+1,u => by
    have e : (fun x => vs x/(3/2:ℝ)^(n+1)) = fun x => 2/3*(vs x/(3/2)^n) := by
      funext x; rw [pow_succ]; field_simp
    rw [e,Ew_mul,Ew,W_mean n,W_mean n]; linarith [vs_mean u]

/-- The bound of Proposition 5.2 in terms of the K of Step 1. -/
theorem prop_52' (hK : 1 ≤ K) (h : Small K) (a : Option Bool) (j : ℕ) :
    Ep a j ≤ 32*(3/2*(2*Real.log (16/3*K))+3/2*Real.log (3/2)) := by
  have z6 : 6 ≤ zz (rt a) := by unfold zz; linarith [Nat.cast_nonneg (α := ℝ) (rt a).length,Nat.cast_nonneg (α := ℝ) ((rt a).count true)]
  set φ : ℕ → ℝ := fun m => lp ((m:ℝ)/(6*(3/2)^j)) with hφ
  have mφ : Monotone φ := fun m n hmn => lp_mono (by positivity)
    (div_le_div_of_nonneg_right (by exact_mod_cast hmn) (by positivity))
  have t := tree_le mφ (fun n => lp_nonneg (by positivity)) a (j+1)
  have l : Ep a j ≤ Ew Pd (j+1) (fun u => φ (u.length+4)) (rt a) := by
    rw [Ew_snoc]
    refine Ew_mono (fun u => (ph_lp (Xx_pos _ _ _).le).trans ?_) j _
    have r (e : Bool) : φ ((Pd e u).length+4) = lp (zz u/(6*(3/2)^j)) := by
      rw [hφ]; change lp _ = _; rw [← yy_Pd e u]; unfold yy; push_cast; rfl
    rw [r,r,add_self_div_two]
    exact lp_mono (Xx_pos _ _ _).le (div_le_div_of_nonneg_left (zz_pos u).le (by positivity)
      (mul_le_mul_of_nonneg_right z6 (by positivity)))
  have r : Ew E (j+1+4) (fun u => φ u.length) [true] ≤ Ew E (j+4) (fun x => lp (vs x/(3/2)^(j+4))) [true] := by
    rw [show j+1+4 = j+4+1 by ring,Ew_snoc]
    refine Ew_mono (fun u => ?_) _ _
    rw [hφ]; simp only [vs_len]
    rw [add_self_div_two]
    refine lp_mono (div_nonneg (vs_nonneg u) (by positivity)) ?_
    exact div_le_div_of_nonneg_left (vs_nonneg u) (by positivity) (by rw [pow_add]; nlinarith [show (0:ℝ) < (3/2)^j by positivity])
  have p (u : List Bool) : 0 ≤ Ew E (j+4) (fun x => lp (vs x/(3/2)^(j+4))) u :=
    Ew_nonneg (fun x => lp_nonneg (ww_nonneg _ _)) _ _
  have q : Ew E (j+4) (fun x => lp (vs x/(3/2)^(j+4))) [true] ≤
      2*Ew E (j+5) (fun x => lp (vs x/(3/2)^(j+4))) [false] := by
    have := p [false]
    change _ ≤ 2*((Ew E (j+4) _ [true]+Ew E (j+4) _ [false])/2)
    linarith
  have s : Ew E (j+5) (fun x => lp (vs x/(3/2)^(j+4))) [false] ≤
      3/2*(2*Real.log (16/3*K))+3/2*Real.log (3/2) := by
    have e : ∀ x, lp (vs x/(3/2)^(j+4)) ≤ 3/2*lp (vs x/(3/2)^(j+5))+3/2*Real.log (3/2)*(vs x/(3/2)^(j+5)) := by
      intro x
      have := lp_scale (ww_nonneg (j+5) x)
      rwa [show 3/2*(vs x/(3/2)^(j+5)) = vs x/(3/2)^(j+4) by rw [pow_succ _ (j+4)]; field_simp] at this
    refine (Ew_mono e _ _).trans ?_
    rw [Ew_add,Ew_mul,Ew_mul,W_mean]
    have := five_one hK h (j+5)
    norm_num [vs_eq] at this ⊢
    linarith
  linarith

/-- **Proposition 5.2**: if λ ~ β, then K_a(∞) < ∞ for every root. -/
theorem prop_52 (h : nm ≪ fm) : ∃ C : ℝ, ∀ a j, Ep a j ≤ C := by
  obtain ⟨K,a,b⟩ := small h
  exact ⟨_,prop_52' a b⟩

end Kol.Cr
