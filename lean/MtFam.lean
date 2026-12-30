import MtPres

/-!
# structure/matched-counts, §5: Lemma 6 for exponents in [0,1]
-/

namespace Kol.Mt
open List hiding cons
open Set MeasureTheory Filter Topology
open Kol.Dk (Sw Sw_congr Sw_mono Sw_add Sw_mul Sw_nonneg Sw_end Sw_one Sw_bool Sw_Bf
  Sw_app MM MM_pos one_le_W)
open Kol.DZ.Ray (Wf_app)
variable {t : ℝ}

/-- The laws of Lemma 6 for the exponent t and the loss ε. -/
def Fam (t ε : ℝ) : Prop := ∃ κ : ℝ, 1/2*Real.log 2 < κ ∧ ∃ σ : ℕ → ℝ, Monotone σ ∧ (∀ m, 0 ≤ σ m) ∧
  Tendsto (fun m : ℕ => σ m/m) atTop (𝓝 0) ∧ ∀ m, ∃ be : List Bool → ℝ, Add m be ∧ be [] = 1 ∧
    (∀ c, 0 ≤ be c) ∧
    (∀ c : List Bool, c.length = m →
      be c ≤ ((W true c).length:ℝ)^t*Real.exp (-(m*(Pr t-ε))+σ m)) ∧
    ∀ c : List Bool, c.length ≤ m → be c ≤ Real.exp (σ m-c.length*κ)

/-- The sum of |W^{(2)}(τ_y(δ))|^t over the letters 2 of w. -/
noncomputable def Bs (t : ℝ) : List Bool → List Bool → ℝ
  | [], _ => 0
  | a::w, p => (if a then ((W true p).length:ℝ)^t else 0)+Bs t w (Bf [a] p)

lemma Bs_nonneg : ∀ w p, 0 ≤ Bs t w p
  | [], _ => le_rfl
  | a::w, p => add_nonneg (by split_ifs <;> positivity) (Bs_nonneg w _)

lemma Bs_sum (l : ℕ) : ∀ w : List Bool, Sw l (Bs t w) = w.count true*MM l t
  | [] => by
    have := Sw_mul (A := Bool) 0 (fun _ => 0) l
    simp only [zero_mul] at this
    simpa [Bs] using this
  | a::w => by
    have e : Bs t (a::w) = fun p => (if a then ((W true p).length:ℝ)^t else 0)+Bs t w (Bf [a] p) := rfl
    rw [e,Sw_add,Sw_Bf (Bs t w) l [a],Bs_sum l w,List.count_cons]
    cases a
    · have := Sw_mul (A := Bool) 0 (fun _ => 0) l
      simp only [zero_mul] at this
      simp [this]
    · simp only [ite_true,beq_self_eq_true]; push_cast; rw [MM]; ring

lemma Bs_le (h0 : 0 ≤ t) (h1 : t ≤ 1) : ∀ w p : List Bool,
    Bs t w p ≤ (w.count true:ℝ)^(1-t)*((Wf w p).length:ℝ)^t
  | [], p => by rw [Bs]; positivity
  | a::w, p => by
    have ih := Bs_le h0 h1 w (Bf [a] p)
    have e : ((Wf (a::w) p).length:ℝ) = (W a p).length+(Wf w (Bf [a] p)).length := by
      rw [← List.singleton_append,Wf_append,List.length_append]; push_cast; rfl
    rw [Bs,e]
    set y : ℝ := ((Wf w (Bf [a] p)).length:ℝ)
    have y0 : 0 ≤ y := Nat.cast_nonneg _
    cases a with
    | false =>
      simp only [Bool.false_eq_true,ite_false,zero_add]
      have : (false::w).count true = w.count true := by simp
      rw [this]
      refine ih.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow y0 ?_ h0) (by positivity))
      exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    | true =>
      simp only [ite_true]
      have : (((true::w).count true:ℕ):ℝ) = w.count true+1 := by simp
      rw [this]
      set x : ℝ := ((W true p).length:ℝ)
      have x0 : 0 ≤ x := Nat.cast_nonneg _
      set c : ℝ := (w.count true:ℝ) with hc
      rcases (Nat.cast_nonneg (α := ℝ) (w.count true)).eq_or_lt with z | z
      · have b0 : Bs t w (Bf [true] p) ≤ 0 := by
          have : w.count true = 0 := by exact_mod_cast z.symm
          have k : ∀ (w p : List Bool), w.count true = 0 → Bs t w p = 0 := by
            intro w
            induction w with
            | nil => exact fun _ _ => rfl
            | cons a w ih =>
              intro p h
              cases a
              · rw [Bs,ih _ (by simpa using h)]; simp
              · simp at h
          exact (k _ _ this).le
        rw [← hc] at z
        rw [← z,zero_add,Real.one_rpow,one_mul]
        have := Real.rpow_le_rpow x0 (show x ≤ x+y by linarith) h0
        linarith
      have L : 0 < c := z
      have q := (Real.concaveOn_rpow h0 h1).2 (show x ∈ Set.Ici 0 from x0)
        (show y/c ∈ Set.Ici 0 from div_nonneg y0 L.le)
        (show 0 ≤ 1/(c+1) by positivity) (show 0 ≤ c/(c+1) by positivity) (by field_simp; ring)
      simp only [smul_eq_mul] at q
      rw [show 1/(c+1)*x+c/(c+1)*(y/c) = (x+y)/(c+1) by field_simp,Real.div_rpow y0 L.le,
        Real.div_rpow (by positivity) (by positivity),le_div_iff₀ (by positivity)] at q
      have r1 : c^(1-t) = c/c^t := by rw [Real.rpow_sub L,Real.rpow_one]
      have r2 : (c+1)^(1-t) = (c+1)/(c+1)^t := by rw [Real.rpow_sub (by positivity),Real.rpow_one]
      rw [r1] at ih
      rw [r2]
      have p1 : 0 < (c+1)^t := by positivity
      have p2 : 0 < c^t := by positivity
      calc _ ≤ x^t+c/c^t*y^t := by linarith
        _ = (c+1)/(c+1)^t*((1/(c+1)*x^t+c/(c+1)*(y^t/c^t))*(c+1)^t) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left q (by positivity)

/-- A word that can serve as a state: smooth, with a letter 2. -/
def Ok (w : List Bool) : Prop := DB.Smooth w ∧ 1 ≤ w.count true

lemma Ok.len {w : List Bool} (h : Ok w) : (w.length:ℝ) ≤ 5*w.count true := by
  have a := three_low h.1
  have b : (1:ℝ) ≤ w.count true := by exact_mod_cast h.2
  linarith

lemma len_Wf_ge (p : List Bool) : ∀ w : List Bool, w.length ≤ (Wf w p).length := by
  induction p with
  | nil => exact fun w => le_rfl
  | cons a p ih => exact fun w => le_trans (by rw [length_E,valsum_eq]; omega) (ih (E a w))

lemma smooth_Wf (p : List Bool) : ∀ {w : List Bool}, DB.Smooth w → DB.Smooth (Wf w p) := by
  induction p with
  | nil => exact fun h => h
  | cons a p ih => exact fun h => ih (DB.smooth_E h a)

lemma two_letters (e : Bool) {w : List Bool} (h : 2 ≤ w.length) : 1 ≤ (E e w).count true := by
  obtain ⟨x,y,w,rfl⟩ : ∃ x y v, w = x::y::v := by
    rcases w with _ | ⟨x,_ | ⟨y,v⟩⟩
    · simp at h
    · simp at h
    · exact ⟨x,y,v,rfl⟩
  apply List.count_pos_iff.2
  cases e <;> cases x <;> cases y <;> simp [E,val,List.replicate]

lemma Ok.next {w : List Bool} (h : Ok w) {p : List Bool} (hp : 2 ≤ p.length) : Ok (Wf w p) := by
  refine ⟨smooth_Wf p h.1,?_⟩
  obtain ⟨p,e,rfl⟩ := (List.eq_nil_or_concat' p).resolve_left (by rintro rfl; simp at hp)
  obtain ⟨a,p,rfl⟩ := List.exists_cons_of_ne_nil (show p ≠ [] by rintro rfl; simp at hp)
  rw [Wf_app]
  refine two_letters e (le_trans ?_ (len_Wf_ge p (E a w)))
  rw [length_E,valsum_eq]
  have := h.2
  have := List.count_le_length (a := true) (l := w)
  omega

/-- The block law. -/
noncomputable def qb (t : ℝ) (l : ℕ) (w p : List Bool) : ℝ := Bs t w p/(w.count true*MM l t)

lemma qb_nonneg (h0 : 0 ≤ t) (l : ℕ) (w p : List Bool) : 0 ≤ qb t l w p :=
  div_nonneg (Bs_nonneg _ _) (mul_nonneg (Nat.cast_nonneg _) (MM_pos h0 l).le)

lemma qb_sum (h0 : 0 ≤ t) (l : ℕ) {w : List Bool} (h : Ok w) : Sw l (qb t l w) = 1 := by
  have e : qb t l w = fun p => (w.count true*MM l t)⁻¹*Bs t w p := by
    funext p; rw [qb,div_eq_inv_mul]
  have c : (0:ℝ) < w.count true := by exact_mod_cast h.2
  have m := MM_pos h0 l
  rw [e,Sw_mul,Bs_sum]; field_simp

lemma qb_le (h0 : 0 ≤ t) (h1 : t ≤ 1) (l : ℕ) {w : List Bool} (h : Ok w) (p : List Bool) :
    qb t l w p ≤ ((Wf w p).length/(w.length:ℝ))^t*(5^t/MM l t) := by
  have c : (0:ℝ) < w.count true := by exact_mod_cast h.2
  have m := MM_pos h0 l
  have L : (0:ℝ) < w.length := by
    have : (w.count true:ℝ) ≤ w.length := by exact_mod_cast List.count_le_length
    linarith
  have a := Bs_le h0 h1 w p
  rw [qb,div_le_iff₀ (by positivity)]
  refine a.trans ?_
  set y : ℝ := ((Wf w p).length:ℝ)
  have y0 : 0 ≤ y := Nat.cast_nonneg _
  set k : ℝ := (w.count true:ℝ)
  have e : (y/(w.length:ℝ))^t*(5^t/MM l t)*(k*MM l t) = (y*5/w.length)^t*k := by
    rw [show y*5/(w.length:ℝ) = y/w.length*5 by ring,Real.mul_rpow (by positivity) (by norm_num)]
    field_simp
  have e' : k^(1-t)*y^t = (y/k)^t*k := by
    rw [Real.rpow_sub c,Real.rpow_one,Real.div_rpow y0 c.le]; ring
  rw [e,e']
  refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) ?_ h0) c.le
  rw [div_le_div_iff₀ c L]
  nlinarith [mul_le_mul_of_nonneg_left h.len y0]

/-- The law on words of length ≤ K l that is made of K blocks of length l. -/
noncomputable def Gb (t : ℝ) (l : ℕ) : ℕ → List Bool → List Bool → ℝ
  | 0, _, _ => 1
  | K+1, w, p => if p.length < l then Sw (l-p.length) fun x => qb t l w (p++x)
      else qb t l w (p.take l)*Gb t l K (Wf w (p.take l)) (p.drop l)

lemma Gb_nonneg (h0 : 0 ≤ t) (l : ℕ) : ∀ K w p, 0 ≤ Gb t l K w p
  | 0, _, _ => zero_le_one
  | K+1, w, p => by
    rw [Gb]; split_ifs
    · exact Sw_nonneg (fun _ => qb_nonneg h0 _ _ _) _
    · exact mul_nonneg (qb_nonneg h0 _ _ _) (Gb_nonneg h0 l K _ _)

lemma Gb_one (h0 : 0 ≤ t) {l : ℕ} (hl : 2 ≤ l) (K : ℕ) {w : List Bool} (h : Ok w) :
    Gb t l K w [] = 1 := by
  cases K with
  | zero => rfl
  | succ K =>
    rw [Gb,ite_eq_left (by simp; omega)]
    exact qb_sum h0 l h

lemma Gb_add (h0 : 0 ≤ t) {l : ℕ} (hl : 2 ≤ l) : ∀ (K : ℕ) {w : List Bool}, Ok w → Add (K*l) (Gb t l K w)
  | 0, w, _ => fun v hv => by simp at hv
  | K+1, w, h => fun v hv => by
    have len (i : Bool) : (v++[i]).length = v.length+1 := by simp
    rcases lt_trichotomy (v.length+1) l with g | g | g
    · rw [Gb,Gb,Gb,ite_eq_left (by rw [len]; exact g),ite_eq_left (by rw [len]; exact g),
        ite_eq_left (by omega),len,len,show l-v.length = l-(v.length+1)+1 by omega,Sw_bool]
      simp only [List.append_assoc,List.singleton_append]
      exact add_comm _ _
    · have tk (i : Bool) : (v++[i]).take l = v++[i] := List.take_of_length_le (by rw [len]; omega)
      have dp (i : Bool) : (v++[i]).drop l = [] := List.drop_of_length_le (by rw [len]; omega)
      rw [Gb,Gb,Gb,ite_eq_right (by rw [len]; omega),ite_eq_right (by rw [len]; omega),
        ite_eq_left (by omega),tk,tk,dp,dp,Gb_one h0 hl K (h.next (by rw [len]; omega)),
        Gb_one h0 hl K (h.next (by rw [len]; omega)),show l-v.length = 0+1 by omega,Sw_bool,mul_one,mul_one]
      exact add_comm _ _
    · have tk (i : Bool) : (v++[i]).take l = v.take l := List.take_append_of_le_length (by omega)
      have dp (i : Bool) : (v++[i]).drop l = v.drop l++[i] := List.drop_append_of_le_length (by omega)
      rw [Gb,Gb,Gb,ite_eq_right (by rw [len]; omega),ite_eq_right (by rw [len]; omega),
        ite_eq_right (by omega),tk,tk,dp,dp,← mul_add,
        Gb_add h0 hl K (h.next (by rw [List.length_take]; omega)) _
          (by rw [List.length_drop]; rw [add_mul,one_mul] at hv; omega)]

lemma Sw_sub {f : List Bool → ℝ} (h : ∀ v, 0 ≤ f v) {l : ℕ} (p : List Bool)
    (hp : p.length ≤ l) : Sw (l-p.length) (fun x => f (p++x)) ≤ Sw l f := by
  have := Kol.Dk.part_le p (f := fun u => Sw (l-p.length) fun v => f (u++v)) (fun u => Sw_nonneg (fun _ => h _) _) 0
  rw [← Sw_app,show 0+p.length+(l-p.length) = l by omega] at this
  change Sw (l-p.length) (fun v => f (p++[]++v)) ≤ _ at this
  rwa [List.append_nil] at this

lemma Gb_le (h0 : 0 ≤ t) (h1 : t ≤ 1) {l : ℕ} (hl : 2 ≤ l) {f : ℝ} (hf : 0 ≤ f)
    (hz : 5^t/MM l t ≤ Real.exp (-(l*f))) : ∀ (K : ℕ) {w : List Bool}, Ok w → ∀ p : List Bool,
      p.length ≤ K*l →
      Gb t l K w p ≤ Real.exp (l*f)*((Wf w p).length/(w.length:ℝ))^t*Real.exp (-(p.length*f))
  | 0, w, h, p, hp => by
    have : p = [] := List.eq_nil_of_length_eq_zero (by omega)
    have L : (0:ℝ) < w.length := by
      have : (w.count true:ℝ) ≤ w.length := by exact_mod_cast List.count_le_length
      have : (1:ℝ) ≤ w.count true := by exact_mod_cast h.2
      linarith
    rw [this,Gb,Wf,div_self L.ne',Real.one_rpow,mul_one,← Real.exp_add]
    apply Real.one_le_exp
    simp; positivity
  | K+1, w, h, p, hp => by
    have L : (0:ℝ) < w.length := by
      have : (w.count true:ℝ) ≤ w.length := by exact_mod_cast List.count_le_length
      have : (1:ℝ) ≤ w.count true := by exact_mod_cast h.2
      linarith
    rw [Gb]
    split_ifs with g
    · refine (Sw_sub (qb_nonneg h0 l w) p g.le).trans ((qb_sum h0 l h).le.trans ?_)
      have a : 1 ≤ ((Wf w p).length/(w.length:ℝ))^t := Real.one_le_rpow
        ((one_le_div L).2 (by exact_mod_cast len_Wf_ge p w)) h0
      have b : 1 ≤ Real.exp (l*f)*Real.exp (-(p.length*f)) := by
        rw [← Real.exp_add]; apply Real.one_le_exp
        have : (p.length:ℝ) ≤ l := by exact_mod_cast g.le
        nlinarith
      calc (1:ℝ) = 1*1 := (one_mul 1).symm
        _ ≤ (Real.exp (l*f)*Real.exp (-(p.length*f)))*((Wf w p).length/(w.length:ℝ))^t :=
          mul_le_mul b a zero_le_one (by positivity)
        _ = _ := by ring
    · have ok : Ok (Wf w (p.take l)) := h.next (by rw [List.length_take]; omega)
      have ih := Gb_le h0 h1 hl hf hz K ok (p.drop l)
        (by rw [List.length_drop]; rw [add_mul,one_mul] at hp; omega)
      rw [← Wf_app,List.take_append_drop,List.length_drop,Nat.cast_sub (by omega)] at ih
      have q := (qb_le h0 h1 l h (p.take l)).trans (mul_le_mul_of_nonneg_left hz (by positivity))
      set A : ℝ := ((Wf w (p.take l)).length:ℝ)
      have A0 : 0 < A := L.trans_le (Nat.cast_le.2 (len_Wf_ge _ w))
      refine (mul_le_mul q ih (Gb_nonneg h0 _ _ _ _) (by positivity)).trans (le_of_eq ?_)
      have e1 : (((Wf w p).length:ℝ)/w.length)^t = (A/w.length)^t*((Wf w p).length/A)^t := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; field_simp
      have e2 : Real.exp (-(p.length*f)) = Real.exp (-(l*f))*Real.exp (-(((p.length:ℝ)-l)*f)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [e1,e2]; ring

/-- **Lemma 6 for 0 ≤ t ≤ 1.** -/
theorem six_low (h0 : 0 ≤ t) (h1 : t ≤ 1) {ε : ℝ} (hε : 0 < ε) : Fam t ε := by
  have g0 : 1/2*Real.log 2 < Real.log (9/5) := by
    have : Real.log 2 < Real.log ((9/5)^2) := Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at this; push_cast at this; linarith
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l5 : 0 < Real.log (5/3) := Real.log_pos (by norm_num)
  obtain ⟨e,he,e1,e2⟩ : ∃ e, 0 < e ∧ e ≤ ε ∧ e < Real.log (9/5)-1/2*Real.log 2 :=
    ⟨min ε ((Real.log (9/5)-1/2*Real.log 2)/2),lt_min hε (by linarith),min_le_left _ _,
      (min_le_right _ _).trans_lt (by linarith)⟩
  have s1 : Real.log (9/5)+t*Real.log (5/3) ≤ Pr t := by
    have := (Pr_inc h0 (δ := 1-t) (by linarith)).2
    rw [show t+(1-t) = 1 by ring,Pr_one] at this
    have h : Real.log 3 = Real.log (9/5)+Real.log (5/3) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    rw [h] at this; linarith
  -- the block length
  obtain ⟨l,hl,hZ⟩ : ∃ l : ℕ, 2 ≤ l ∧ 5^t/MM l t ≤ Real.exp (-(l*(Pr t-e))) := by
    have z : Tendsto (fun n : ℕ => (t*Real.log 5)/n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
    have a := (tendsto_Pr h0).sub z
    rw [sub_zero] at a
    obtain ⟨l,a,b⟩ := ((a.eventually (lt_mem_nhds (show Pr t-e < Pr t by linarith))).and
      (eventually_ge_atTop 2)).exists
    refine ⟨l,b,?_⟩
    have hl : (0:ℝ) < l := by exact_mod_cast (by omega : 0 < l)
    rw [← sub_div,lt_div_iff₀ hl] at a
    have m := MM_pos h0 l
    rw [← Real.exp_log m,Real.rpow_def_of_pos (by norm_num),← Real.exp_sub]
    exact Real.exp_le_exp.2 (by linarith)
  set f := Pr t-e with hf
  have f0 : 0 ≤ f := by nlinarith [mul_nonneg h0 l5.le]
  have ok : Ok [true] := ⟨Kol.DZ.smooth_W true [],by simp⟩
  refine ⟨f-t*Real.log (5/3),by linarith,fun _ => Real.log 2+l*f,fun _ _ _ => le_rfl,
    fun _ => by positivity,tendsto_const_div_atTop_nhds_zero_nat _,fun m => ⟨Gb t l m [true],?_,
      Gb_one h0 hl m ok,Gb_nonneg h0 l m _,fun c hc => ?_,fun c hc => ?_⟩⟩
  · intro v hv
    exact Gb_add h0 hl m ok v (hv.trans_le (Nat.le_mul_of_pos_right m (by omega)))
  · have b := Gb_le h0 h1 hl f0 hZ m ok c (by rw [hc]; exact Nat.le_mul_of_pos_right m (by omega))
    rw [List.length_singleton,Nat.cast_one,div_one] at b
    refine b.trans ?_
    rw [mul_comm (Real.exp _),mul_assoc,← Real.exp_add,hc]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have : (m:ℝ)*(Pr t-ε) ≤ m*f := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    linarith
  · have b := Gb_le h0 h1 hl f0 hZ m ok c (hc.trans (Nat.le_mul_of_pos_right m (by omega)))
    rw [List.length_singleton,Nat.cast_one,div_one] at b
    have u : ((Wf [true] c).length:ℝ)^t ≤ Real.exp (Real.log 2+c.length*(t*Real.log (5/3))) := by
      have := len_up c
      have : ((Wf [true] c).length:ℝ)^t ≤ (2*(5/3:ℝ)^c.length)^t :=
        Real.rpow_le_rpow (by positivity) (by change ((W true c).length:ℝ) ≤ _; linarith) h0
      refine this.trans ?_
      rw [Real.rpow_def_of_pos (by positivity),Real.log_mul (by norm_num) (by positivity),Real.log_pow]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left h1 l2.le
      linarith
    refine b.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left u (Real.exp_pos _).le)
      (Real.exp_pos _).le).trans (le_of_eq ?_))
    rw [← Real.exp_add,← Real.exp_add]; congr 1; ring

#print axioms six_low
end Kol.Mt
