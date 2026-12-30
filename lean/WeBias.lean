import WeCost

/-! entropy/window-entropy, §4.4: Theorem 3 and Corollary 4. -/
namespace Kol.We
open Finset Filter Topology Kol.Tr
variable {v : ℕ × ℕ} {m lam c C : ℝ} {h n N w : ℕ}

/-- Row j from left to right. -/
def rowl : ℕ → List (ℕ × ℕ)
  | 0 => [root]
  | j+1 => (rowl j).flatMap kl

lemma rowl_pc : ∀ j, ∀ v ∈ rowl j, Pc v
  | 0 => fun v hv => by rw [List.mem_singleton.1 hv]; exact root_pc
  | j+1 => fun v hv => by
    obtain ⟨u,hu,hc⟩ := List.mem_flatMap.1 hv
    exact kl_pc (rowl_pc j u hu) hc

lemma kl_sum (hv : Pc v) (f : ℕ × ℕ → ℝ) : ((kl v).map f).sum = ∑ c ∈ kids v, f c := by
  by_cases s : Sp v
  · rw [kids_sp hv s,show kl v = [lc v,rc v] from ite_eq_left s]; simp
  · rw [kids_ns s,show kl v = [(P v.1,P v.2)] from ite_eq_right s]; simp

lemma flat_sum (l : List (ℕ × ℕ)) (hl : ∀ v ∈ l, Pc v) (f : ℕ × ℕ → ℝ) :
    ((l.flatMap kl).map f).sum = (l.map fun v => ∑ c ∈ kids v, f c).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
      kl_sum (hl a List.mem_cons_self),ih fun v hv => hl v (List.mem_cons_of_mem _ hv)]

lemma rowl_sum : ∀ (j : ℕ) (f : ℕ × ℕ → ℝ), ((rowl j).map f).sum = ∑ v ∈ Tr.row j, f v
  | 0, f => by simp [rowl,show Tr.row 0 = {root} from rfl]
  | j+1, f => by
    rw [sum_succ,← rowl_sum j]
    exact flat_sum _ (rowl_pc j) f

/-- The h-th image of a piece. -/
def im (h : ℕ) (v : ℕ × ℕ) : List Bool := seg (P^[h] v.1) (P^[h] v.2)

lemma kl_im (hv : Pc v) (h : ℕ) : ((kl v).map (im h)).flatten = im (h+1) v := by
  obtain ⟨m1,m2,-,-⟩ := mid_spec hv
  unfold im
  rw [Function.iterate_succ_apply,Function.iterate_succ_apply]
  by_cases s : Sp v
  · rw [show kl v = [lc v,rc v] from ite_eq_left s]
    simp only [List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil]
    exact seg_append (P_iter_mono h m1.le) (P_iter_mono h m2)
  · rw [show kl v = [(P v.1,P v.2)] from ite_eq_right s]
    simp only [List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil]

lemma flat_im (h : ℕ) (l : List (ℕ × ℕ)) (hl : ∀ v ∈ l, Pc v) :
    ((l.flatMap kl).map (im h)).flatten = (l.map (im (h+1))).flatten := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,List.map_append,List.flatten_append,List.map_cons,List.flatten_cons,
      kl_im (hl a List.mem_cons_self),ih fun v hv => hl v (List.mem_cons_of_mem _ hv)]

lemma rowl_im : ∀ j h, ((rowl j).map (im h)).flatten = im (h+j) root
  | 0, h => by simp [rowl]
  | j+1, h => by
    rw [show h+(j+1) = h+1+j by omega,← rowl_im j]
    exact flat_im h _ (rowl_pc j)

lemma im_root (h : ℕ) : im h root = wn k 1 (P^[h] 2-1) := by
  have := (it_lt h).2 (show 1 < 2 by omega)
  change seg (P^[h] 1) (P^[h] 2) = _
  rw [it_one] at this ⊢
  conv_lhs => rw [show P^[h] 2 = 1+(P^[h] 2-1) by omega]
  rw [SQ.seg_eq_map]
  rfl

lemma im_len (hv : Pc v) (h : ℕ) : ((im h v).length:ℝ) = L h v := by
  have := (it_lt h).2 hv.lt
  unfold im L
  rw [length_seg,Nat.cast_sub this.le]

/-- **The window**, for any weights on the h-types: the two mean costs, for the first block under Q_{w+h} and for
the later blocks under Q_w. -/
theorem window (hn : 1 ≤ n) (hN : 0 < N) (hl : 1 ≤ lam^h) (hA : (N:ℝ)+n ≤ A (w+h))
    {q : List Bool × (Fin h → Bool) → ℝ} (s : Sub q) (q0 : ∀ v, Pc v → 0 < q (ht h v)) :
    N*Hw k n N ≤ N*(2*Real.log 2+Real.log (lam^h))+
      A (w+h)*(Tr.En (w+h) w (fun v => -Real.log (q (ht h v)))+
        Tr.En (w+h) w fun v => max 0 (Real.log (L h v/lam^h)))+
      n*(A w*(Tr.En w w (fun v => -Real.log (q (ht h v)))+Real.log 2)) := by
  let T := List Bool × (Fin h → Bool)
  let word : T → List Bool := fun t => im h (rep h t)
  have wd (v : ℕ × ℕ) (hv : Pc v) : word (ht h v) = im h v := by
    obtain ⟨a,b⟩ := rep_spec (h := h) ⟨v,hv,rfl⟩
    exact (pre_img a hv (ht_word b) fun j hj => ht_col b j hj).1
  have q1 (v : ℕ × ℕ) : 0 ≤ -Real.log (q (ht h v)) := by
    have := s.2 {ht h v}
    rw [sum_singleton] at this
    linarith [Real.log_nonpos (s.1 _) this]
  let l := (rowl w).map (ht h)
  have lm : ∀ t ∈ l, ∃ v, Pc v ∧ ht h v = t := fun t ht' => by
    obtain ⟨v,hv,e⟩ := List.mem_map.1 ht'
    exact ⟨v,rowl_pc w v hv,e⟩
  have fl : (l.map word).flatten = wn k 1 (P^[w+h] 2-1) := by
    rw [← im_root,Nat.add_comm w,← rowl_im,List.map_map]
    exact congrArg List.flatten (List.map_congr_left fun v hv => wd v (rowl_pc w v hv))
  have ln : (l.map word).flatten.length = P^[w+h] 2-1 := by rw [fl,length_wn]
  have big : N+n ≤ P^[w+h] 2-1 := by
    have := (it_lt (w+h)).2 (show 1 < 2 by omega)
    rw [it_one] at this
    rw [A_eq,Tr.N] at hA
    have : (N:ℝ)+n+1 ≤ P^[w+h] 2 := by linarith
    have : N+n+1 ≤ P^[w+h] 2 := by exact_mod_cast this
    omega
  have lp : 0 < lam^h := by linarith
  have key := list_bound (T := T) k word l (fun e => by
      rw [e] at ln; simp only [List.map_nil,List.flatten_nil,List.length_nil] at ln; omega)
    (e := 1) le_rfl hn hN (by rw [ln]; exact fl) (by rw [ln]; omega)
    (fun t m e => by
      obtain ⟨v,hv,rfl⟩ := lm t m
      rw [wd v hv] at e
      have := im_len hv h
      rw [e] at this
      simp only [List.length_nil,Nat.cast_zero] at this
      linarith [L_pos hv h])
    s s (fun t m => by obtain ⟨v,hv,rfl⟩ := lm t m; exact q0 v hv)
    (fun t m => by obtain ⟨v,hv,rfl⟩ := lm t m; exact q0 v hv)
    (B := Real.log (lam^h)) (Real.log_nonneg hl)
    (G := fun t => -Real.log (q t)+max 0 (Real.log ((word t).length/lam^h)))
    (J := fun t => -Real.log (q t)+Real.log 2)
    (fun t m => by obtain ⟨v,hv,rfl⟩ := lm t m; exact add_nonneg (q1 v) (le_max_left _ _))
    (fun t m => by obtain ⟨v,hv,rfl⟩ := lm t m; exact add_nonneg (q1 v) (Real.log_nonneg (by norm_num)))
    (fun t m => by
      obtain ⟨v,hv,rfl⟩ := lm t m
      rw [wd v hv,im_len hv]
      have := le_max_right 0 (Real.log (L h v/lam^h))
      rw [Real.log_div (by linarith [L_pos hv h]) lp.ne'] at this ⊢
      linarith)
    fun t m => le_rfl
  have an := A_pos (w+h)
  have aw := A_pos w
  have e1 : (l.map fun u => ((word u).length:ℝ)*(-Real.log (q u)+
      max 0 (Real.log ((word u).length/lam^h)))).sum = A (w+h)*(Tr.En (w+h) w (fun v => -Real.log (q (ht h v)))+
        Tr.En (w+h) w fun v => max 0 (Real.log (L h v/lam^h))) := by
    rw [← En_add,List.map_map]
    have : (rowl w).map ((fun u => ((word u).length:ℝ)*(-Real.log (q u)+
        max 0 (Real.log ((word u).length/lam^h)))) ∘ ht h) = (rowl w).map fun v =>
          L h v*(-Real.log (q (ht h v))+max 0 (Real.log (L h v/lam^h))) :=
      List.map_congr_left fun v hv => by
        have hv := rowl_pc w v hv
        simp only [Function.comp_apply]
        rw [wd v hv,im_len hv]
    rw [this,rowl_sum]
    unfold Tr.En wq
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [Nat.add_sub_cancel_left]
    field_simp
  have e2 : (l.map fun u => -Real.log (q u)+Real.log 2).sum ≤
      A w*(Tr.En w w (fun v => -Real.log (q (ht h v)))+Real.log 2) := by
    rw [show Tr.En w w (fun v => -Real.log (q (ht h v)))+Real.log 2 =
      Tr.En w w fun v => -Real.log (q (ht h v))+Real.log 2 by rw [En_add,En_const le_rfl],List.map_map]
    have : (rowl w).map ((fun u => -Real.log (q u)+Real.log 2) ∘ ht h) =
        (rowl w).map fun v => -Real.log (q (ht h v))+Real.log 2 := rfl
    rw [this,rowl_sum]
    unfold Tr.En wq
    rw [mul_sum]
    refine sum_le_sum fun v hv => ?_
    have l1 := L_pos (row_pc hv) 0
    rw [Nat.sub_self]
    have e : A w*(L 0 v/A w*(-Real.log (q (ht h v))+Real.log 2)) =
      L 0 v*(-Real.log (q (ht h v))+Real.log 2) := by field_simp
    rw [e]
    exact le_mul_of_one_le_left (add_nonneg (q1 v) (Real.log_nonneg (by norm_num))) l1
  rw [e1] at key
  have := mul_le_mul_of_nonneg_left e2 (Nat.cast_nonneg (α := ℝ) n)
  linarith

/-- (4.1). -/
theorem four_one (hC : CC) (hm : Tendsto M atTop (𝓝 m)) (m0 : m ≠ 0) : ∃ c C : ℝ, 0 < c ∧
    ∀ i, c*((3+m)/2)^i ≤ A i ∧ A i ≤ C*((3+m)/2)^i := by
  obtain ⟨c,c0,hc⟩ := three_b hC hm m0
  have l0 : 0 < (3+m)/2 := by linarith [lam_ge hm]
  obtain ⟨C,hC⟩ := hc.bddAbove_range
  obtain ⟨D,hD⟩ := (hc.inv₀ c0.ne').bddAbove_range
  have ap (i : ℕ) : 0 < A i := by linarith [A_pos i]
  have D0 : 0 < D := lt_of_lt_of_le (inv_pos.2 (div_pos (ap 0) (pow_pos l0 0))) (hD ⟨0,rfl⟩)
  refine ⟨D⁻¹,C,inv_pos.2 D0,fun i => ⟨?_,?_⟩⟩
  · have : (A i/((3+m)/2)^i)⁻¹ ≤ D := hD ⟨i,rfl⟩
    rw [inv_div,div_le_iff₀ (ap i)] at this
    rw [inv_mul_le_iff₀ D0]; exact this
  · have : A i/((3+m)/2)^i ≤ C := hC ⟨i,rfl⟩
    rwa [div_le_iff₀ (pow_pos l0 i)] at this

/-- The assembly: a bound X for the mean costs of the h-types and Y for the length give the entropy. -/
theorem assemble (l1 : 4/3 ≤ lam) (c0 : 0 < c) (hA : ∀ i, c*lam^i ≤ A i ∧ A i ≤ C*lam^i) :
    ∃ K, 0 ≤ K ∧ ∀ n N : ℕ, 1 ≤ n → n ≤ N → ∃ h : ℕ, h*Real.log lam ≤ Real.log n+Real.log lam ∧
      ∀ (q : List Bool × (Fin h → Bool) → ℝ) (X Y : ℝ), Sub q → (∀ v, Pc v → 0 < q (ht h v)) → 0 ≤ X → 0 ≤ Y →
        (∀ n w, w ≤ n → Tr.En n w (fun v => -Real.log (q (ht h v))) ≤ X) →
        (∀ w, Tr.En (w+h) w (fun v => max 0 (Real.log (L h v/lam^h))) ≤ Y) →
        Hw k n N ≤ Real.log n+K*(1+X+Y) := by
  have lp : 0 < lam := by linarith
  have l2 := Real.log_two_lt_d9
  have l3 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ll : 0 < Real.log lam := Real.log_pos (by linarith)
  have cC : c ≤ C := by have := hA 0; simp only [pow_zero,mul_one] at this; linarith
  have C0 : 0 < C := c0.trans_le cC
  set K₁ := 4+C*lam with hK
  have k1 : 0 < K₁ := by positivity
  refine ⟨2+Real.log lam+K₁+C/c*K₁,by positivity,fun n N hn hN => ?_⟩
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have nN : (n:ℝ) ≤ N := by exact_mod_cast hN
  have ex : ∃ h : ℕ, (n:ℝ) ≤ lam^h := by
    obtain ⟨h,hh⟩ := pow_unbounded_of_one_lt (n:ℝ) (show 1 < lam by linarith)
    exact ⟨h,hh.le⟩
  classical
  obtain ⟨h,h1,h2⟩ : ∃ h : ℕ, (n:ℝ) ≤ lam^h ∧ lam^h ≤ lam*n := by
    refine ⟨Nat.find ex,Nat.find_spec ex,?_⟩
    rcases Nat.eq_zero_or_pos (Nat.find ex) with e | e
    · rw [e,pow_zero]; nlinarith
    · have := Nat.find_min ex (Nat.sub_lt e one_pos)
      push Not at this
      obtain ⟨r,hr⟩ : ∃ r, Nat.find ex = r+1 := ⟨_,(Nat.sub_add_cancel e).symm⟩
      rw [hr,Nat.add_sub_cancel] at this
      rw [hr,pow_succ,mul_comm]
      exact mul_le_mul_of_nonneg_left this.le lp.le
  have lh : Real.log (lam^h) ≤ Real.log n+Real.log lam := by
    have := Real.log_le_log (by positivity) h2
    rwa [Real.log_mul lp.ne' (by linarith),add_comm] at this
  refine ⟨h,by rwa [Real.log_pow] at lh,fun q X Y s q0 X0 Y0 hX hY => ?_⟩
  have ex2 : ∃ w : ℕ, (N:ℝ)+n ≤ A (w+h) := by
    obtain ⟨S,hS⟩ := A_unbounded ((N:ℝ)+n)
    exact ⟨S,hS.trans (A_mono (Nat.le_add_right S h))⟩
  obtain ⟨w,w1,w2⟩ : ∃ w : ℕ, (N:ℝ)+n ≤ A (w+h) ∧ A (w+h) ≤ K₁*N := by
    refine ⟨Nat.find ex2,Nat.find_spec ex2,?_⟩
    rcases Nat.eq_zero_or_pos (Nat.find ex2) with e | e
    · rw [e,Nat.zero_add]
      calc A h ≤ C*lam^h := (hA h).2
        _ ≤ C*(lam*N) := by gcongr; exact h2.trans (by gcongr)
        _ ≤ _ := by rw [hK]; nlinarith
    · have := Nat.find_min ex2 (Nat.sub_lt e one_pos)
      push Not at this
      obtain ⟨r,hr⟩ : ∃ r, Nat.find ex2 = r+1 := ⟨_,(Nat.sub_add_cancel e).symm⟩
      rw [hr,Nat.add_sub_cancel] at this
      have d := A_double (r+h)
      rw [hr,show r+1+h = r+h+1 by omega]
      have : 0 ≤ C*lam*N := by positivity
      rw [hK]; linarith
  have w3 : n*A w ≤ C/c*K₁*N := by
    have a := (hA w).2
    have b := (hA (w+h)).1
    rw [pow_add] at b
    have p : 0 < lam^w := by positivity
    calc n*A w ≤ lam^h*(C*lam^w) := mul_le_mul h1 a (by linarith [A_pos w]) (by positivity)
      _ = C/c*(c*(lam^w*lam^h)) := by field_simp
      _ ≤ C/c*(K₁*N) := mul_le_mul_of_nonneg_left (b.trans w2) (by positivity)
      _ = _ := by ring
  have key := window (w := w) hn (by omega) (n1.trans h1) w1 s q0
  have np : (0:ℝ) < N := by linarith
  have e1 := mul_le_mul_of_nonneg_right w2 (show 0 ≤ X+Y by linarith)
  have e2 := mul_le_mul_of_nonneg_right w3 (show 0 ≤ X+Real.log 2 by linarith)
  have f1 := mul_le_mul_of_nonneg_left (add_le_add (hX (w+h) w (by omega)) (hY w))
    (show 0 ≤ A (w+h) by linarith [A_pos (w+h)])
  have f2 := mul_le_mul_of_nonneg_left (add_le_add_left (hX w w le_rfl) (Real.log 2))
    (show 0 ≤ n*A w by have := A_pos w; positivity)
  rw [mul_assoc] at f2
  have g : N*Hw k n N ≤ N*(2*Real.log 2+(Real.log n+Real.log lam)+K₁*(X+Y)+C/c*K₁*(X+Real.log 2)) := by
    have := mul_le_mul_of_nonneg_left lh np.le
    linarith
  have g := le_of_mul_le_mul_left g np
  have r1 : 0 ≤ C/c*K₁ := by positivity
  have r2 := mul_nonneg r1 (show 0 ≤ 1-Real.log 2+Y by linarith)
  have r3 : 0 ≤ (2+Real.log lam)*(X+Y) := by positivity
  linarith

/-- H(n, N) ≤ log n for N ≤ n. -/
lemma short (hN : 1 ≤ N) (h : N ≤ n) : Hw k n N ≤ Real.log n :=
  (ent_le_log _ hN).trans (Real.log_le_log (by exact_mod_cast hN) (by exact_mod_cast h))

/-- **window-entropy, Theorem 3 (a)**, with the limit m of the biases. -/
theorem three_a_bias (hC : C2) (hm : Tendsto M atTop (𝓝 m)) (m0 : m ≠ 0) :
    ∃ B, ∀ n N : ℕ, 1 ≤ n → 1 ≤ N → Hw k n N ≤ Real.log n+B := by
  obtain ⟨c,C,c0,hA⟩ := four_one hC.cc hm m0
  have l1 := lam_ge hm
  obtain ⟨K,K0,hK⟩ := assemble l1 c0 hA
  obtain ⟨X,X0,hX⟩ := lemma_six_a hC hm m0
  set Y := |Real.log (2*C/c)|+Real.exp (-1)+(∑' a : ℕ, (1+(a:ℝ))^2*gt2 a)/2 with hYd
  have t0 : 0 ≤ ∑' a : ℕ, (1+(a:ℝ))^2*gt2 a :=
    tsum_nonneg fun a => mul_nonneg (sq_nonneg _) (gt2_nonneg a)
  have Y0 : 0 ≤ Y := by positivity
  refine ⟨K*(1+X+Y),fun n N hn hN => ?_⟩
  rcases le_total N n with l | l
  · exact (short hN l).trans (le_add_of_nonneg_right (by positivity))
  · obtain ⟨h,-,H⟩ := hK n N hn l
    obtain ⟨q,s,q0,b⟩ := hX h
    exact H q X Y s q0 X0 Y0 b fun w => (lemma_seven (by linarith) c0 hA w h).trans (by
      have := RR_two hC w h
      have := le_abs_self (Real.log (2*C/c))
      rw [hYd]
      linarith)

/-- **window-entropy, Theorem 3 (b)**, with the limit m of the biases, for all n ≥ 1. -/
theorem three_b_bias (hC : CC) (hm : Tendsto M atTop (𝓝 m)) (m0 : m ≠ 0) {η : ℝ} (hη : 0 < η) :
    ∃ B, ∀ n N : ℕ, 1 ≤ n → 1 ≤ N → Hw k n N ≤ Real.log n+η*√(Real.log n)+B := by
  obtain ⟨c,C,c0,hA⟩ := four_one hC hm m0
  have l1 := lam_ge hm
  have ll : 0 < Real.log ((3+m)/2) := Real.log_pos (by linarith)
  obtain ⟨K,K0,hK⟩ := assemble l1 c0 hA
  set R := √(1/Real.log ((3+m)/2)) with hR
  have R0 : 0 < R := Real.sqrt_pos.2 (by positivity)
  set θ := η/(2*(K+1)*R) with hθ
  have θ0 : 0 < θ := by positivity
  obtain ⟨X,X0,hX⟩ := lemma_six_b hC hm m0 θ0
  obtain ⟨Z,Z0,hZ⟩ := RR_half hC θ0
  set Y := |Real.log (2*C/c)|+Real.exp (-1)+Z with hYd
  have Y0 : 0 ≤ Y := by positivity
  refine ⟨K*(1+X+Y+2*θ),fun n N hn hN => ?_⟩
  rcases le_total N n with l | l
  · have := short hN l
    have : 0 ≤ η*√(Real.log n) := by positivity
    have : 0 ≤ K*(1+X+Y+2*θ) := by positivity
    linarith
  · obtain ⟨h,hh,H⟩ := hK n N hn l
    obtain ⟨q,s,q0,b⟩ := hX h
    have sh := Real.sqrt_nonneg (h:ℝ)
    have key := H q (θ*√h+X) (θ*√h+Y) s q0 (by positivity) (by positivity) b fun w =>
      (lemma_seven (by linarith) c0 hA w h).trans (by
        have := hZ w h
        have := le_abs_self (Real.log (2*C/c))
        rw [hYd]
        have := RR_nonneg w h
        linarith)
    have n0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    have sq : √h ≤ R*√(Real.log n)+1 := by
      refine Real.sqrt_le_iff.2 ⟨by positivity,?_⟩
      have a : (h:ℝ) ≤ 1/Real.log ((3+m)/2)*Real.log n+1 := by
        rw [← sub_nonneg]
        have : 1/Real.log ((3+m)/2)*Real.log n+1-h =
          (Real.log n+Real.log ((3+m)/2)-h*Real.log ((3+m)/2))/Real.log ((3+m)/2) := by field_simp
        rw [this]
        exact div_nonneg (by linarith) ll.le
      have b1 : R^2 = 1/Real.log ((3+m)/2) := Real.sq_sqrt (by positivity)
      have b2 := Real.sq_sqrt n0
      have : 0 ≤ R*√(Real.log n) := by positivity
      rw [add_sq,mul_pow,b1,b2]
      linarith
    have k2 : 2*K*θ*R ≤ η := by
      have : 2*(K+1)*θ*R = η := by rw [hθ]; field_simp
      have : 0 ≤ θ*R := by positivity
      linarith
    have k3 := mul_le_mul_of_nonneg_left sq (show 0 ≤ 2*K*θ by positivity)
    have k4 := mul_le_mul_of_nonneg_right k2 (Real.sqrt_nonneg (Real.log n))
    linarith

/-- 2 has density x in K. -/
def Dens (x : ℝ) : Prop := Tendsto (fun N : ℕ => ((seg 0 N).count true:ℝ)/N) atTop (𝓝 x)

/-- Under (C) the density exists; if it is not 1/2, the biases have a limit different from 0. -/
lemma dens (hC : CC) (hd : ¬ Dens (1/2)) : ∃ m, Tendsto M atTop (𝓝 m) ∧ m ≠ 0 := by
  obtain ⟨m,h1,h2,-⟩ := thm_two hC.dd
  refine ⟨m,h1,fun e => hd ?_⟩
  rw [e,add_zero] at h2
  exact h2

/-- **window-entropy, Theorem 3 (a).** -/
theorem theorem_three_a (hC : C2) (hd : ¬ Dens (1/2)) :
    ∃ B, ∀ n N : ℕ, 1 ≤ n → 1 ≤ N → Hw k n N ≤ Real.log n+B := by
  obtain ⟨m,hm,m0⟩ := dens hC.cc hd
  exact three_a_bias hC hm m0

/-- **window-entropy, Theorem 3 (b).** sup_N H(n, N) ≤ log n + o(√log n). -/
theorem theorem_three_b (hC : CC) (hd : ¬ Dens (1/2)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, 1 ≤ N → Hw k n N ≤ Real.log n+ε*√(Real.log n) := by
  obtain ⟨m,hm,m0⟩ := dens hC hd
  obtain ⟨B,hB⟩ := three_b_bias hC hm m0 (half_pos hε)
  have t : Tendsto (fun n : ℕ => ε/2*√(Real.log n)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul_atTop
      (half_pos hε)
  filter_upwards [t.eventually_ge_atTop B,eventually_ge_atTop 1] with n h1 h2 N hN
  linarith [hB n N h2 hN]

/-- **window-entropy, Corollary 4, second claim.** -/
theorem four_two (hC : C2) (h : ∀ B : ℝ, ∃ n N : ℕ, 1 ≤ n ∧ n ≤ N ∧ B < Hw k n N-Real.log n) :
    Dens (1/2) := by
  by_contra hd
  obtain ⟨B,hB⟩ := theorem_three_a hC hd
  obtain ⟨n,N,hn,hN,g⟩ := h B
  linarith [hB n N hn (hn.trans hN)]

/-- **window-entropy, Corollary 4, third claim.** -/
theorem four_three (hC : CC) {b : ℝ} (hb : 0 < b)
    (h : ∀ n₀ : ℕ, ∃ n N : ℕ, n₀ ≤ n ∧ n ≤ N ∧ b*√(Real.log n) ≤ Hw k n N-Real.log n) : Dens (1/2) := by
  by_contra hd
  obtain ⟨n₀,H⟩ := eventually_atTop.1 (theorem_three_b hC hd (half_pos hb))
  obtain ⟨n,N,hn,hN,g⟩ := h (max n₀ 2)
  have n2 : 2 ≤ n := (le_max_right _ _).trans hn
  have := H n ((le_max_left _ _).trans hn) N (by omega)
  have : 0 < √(Real.log n) := Real.sqrt_pos.2 (Real.log_pos (by exact_mod_cast n2))
  have := mul_pos hb this
  linarith

end Kol.We
