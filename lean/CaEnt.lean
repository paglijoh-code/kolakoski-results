import CaBase
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! structure/cut-averages, Sections 1.3 and 2: entropies on strings of length `m`, the
Jensen–Shannon divergences `J₁`, `J₂`, the defect `B`, and Proposition 1(a), (b). -/
namespace Kol.Ca
open List Filter Topology
open DZ.Ray (Sg Sg_congr Sg_mono Sg_add Sg_mul Sg_const Sg_snoc)
open Real (negMulLog log)

/-! ### The log-sum inequality -/

/-- a·log(a/b). -/
noncomputable def ll (a b : ℝ) : ℝ := a*log (a/b)
lemma ll_ge {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : a-b ≤ ll a b := by
  have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at h
  have e : a*(b/a-1) = b-a := by field_simp
  have := mul_le_mul_of_nonneg_left h ha.le
  rw [e] at this
  rw [ll,Real.log_div ha.ne' hb.ne']; linarith
lemma ll_gt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ≠ b) : a-b < ll a b := by
  have h := Real.log_lt_sub_one_of_pos (div_pos hb ha) fun e => h ((div_eq_one_iff_eq ha.ne').1 e).symm
  rw [Real.log_div hb.ne' ha.ne'] at h
  have e : a*(b/a-1) = b-a := by field_simp
  have := mul_lt_mul_of_pos_left h ha
  rw [e] at this
  rw [ll,Real.log_div ha.ne' hb.ne']; linarith
lemma ll_scale {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ll a b = ll a (b*c)+a*log c := by
  rw [ll,ll,Real.log_div ha.ne' hb.ne',Real.log_div ha.ne' (mul_pos hb hc).ne',
    Real.log_mul hb.ne' hc.ne']; ring
/-- The log-sum inequality for two terms. -/
lemma log_sum {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y) :
    ll (a+b) (x+y) ≤ ll a x+ll b y := by
  have hc : 0 < (a+b)/(x+y) := by positivity
  have h1 := ll_ge ha (mul_pos hx hc)
  have h2 := ll_ge hb (mul_pos hy hc)
  have e : x*((a+b)/(x+y))+y*((a+b)/(x+y)) = a+b := by field_simp
  rw [ll_scale ha hx hc,ll_scale hb hy hc,ll]; linarith
lemma log_sum_lt {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y)
    (h : a*y ≠ b*x) : ll (a+b) (x+y) < ll a x+ll b y := by
  have hc : 0 < (a+b)/(x+y) := by positivity
  have h1 := ll_gt ha (mul_pos hx hc) fun e => h (by
    rw [mul_div_assoc',eq_div_iff (by positivity)] at e; linarith)
  have h2 := ll_ge hb (mul_pos hy hc)
  have e : x*((a+b)/(x+y))+y*((a+b)/(x+y)) = a+b := by field_simp
  rw [ll_scale ha hx hc,ll_scale hb hy hc,ll]; linarith

/-! ### Entropy and divergence on strings -/

/-- The entropy of a mass function on the strings of length m. -/
noncomputable def He (m : ℕ) (p : List Bool → ℝ) : ℝ := Sg m fun w => negMulLog (p w)
/-- JS(p,q) = H((p+q)/2)-(H(p)+H(q))/2 on the strings of length m. -/
noncomputable def js (m : ℕ) (p q : List Bool → ℝ) : ℝ :=
  He m (fun w => (p w+q w)/2)-(He m p+He m q)/2
/-- The term of one string: (a log(2a/(a+b))+b log(2b/(a+b)))/2. -/
noncomputable def jt (a b : ℝ) : ℝ := (ll a ((a+b)/2)+ll b ((a+b)/2))/2

lemma jt_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    jt a b = negMulLog ((a+b)/2)-(negMulLog a+negMulLog b)/2 := by
  have h : 0 < (a+b)/2 := by positivity
  rw [jt,ll,ll,Real.log_div ha.ne' h.ne',Real.log_div hb.ne' h.ne']
  simp only [Real.negMulLog]; ring
lemma jt_comm (a b : ℝ) : jt a b = jt b a := by rw [jt,jt,add_comm b a,add_comm]
lemma jt_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 ≤ jt a b := by
  have h : 0 < (a+b)/2 := by positivity
  have := ll_ge ha h; have := ll_ge hb h; rw [jt]; linarith
lemma jt_add {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y) :
    jt (a+b) (x+y) ≤ jt a x+jt b y := by
  have h1 := log_sum ha hb (x := (a+x)/2) (y := (b+y)/2) (by positivity) (by positivity)
  have h2 := log_sum hx hy (x := (a+x)/2) (y := (b+y)/2) (by positivity) (by positivity)
  have e : (a+x)/2+(b+y)/2 = (a+b+(x+y))/2 := by ring
  rw [e] at h1 h2
  simp only [jt]; linarith
lemma jt_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : jt a b ≤ (a+b)/2*log 2 := by
  have h : 0 < (a+b)/2 := by positivity
  have k {c d : ℝ} (hc : 0 < c) (hd : 0 < d) : ll c ((c+d)/2) ≤ c*log 2 := by
    rw [ll]
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) hc.le
    rw [div_le_iff₀ (by positivity)]; linarith
  have h1 := k ha hb
  have h2 := k hb ha
  rw [add_comm b a] at h2
  rw [jt]; linarith

lemma js_eq {p q : List Bool → ℝ} (hp : ∀ w, 0 < p w) (hq : ∀ w, 0 < q w) (m : ℕ) :
    js m p q = Sg m fun w => jt (p w) (q w) := by
  have e : (fun w => jt (p w) (q w)) = fun w => negMulLog ((p w+q w)/2)+
      ((-1/2)*negMulLog (p w)+(-1/2)*negMulLog (q w)) := by
    funext w; rw [jt_eq (hp w) (hq w)]; ring
  rw [e,Sg_add,Sg_add,Sg_mul,Sg_mul,js,He,He,He]; ring
lemma js_nonneg {p q : List Bool → ℝ} (hp : ∀ w, 0 < p w) (hq : ∀ w, 0 < q w) (m : ℕ) :
    0 ≤ js m p q := by
  rw [js_eq hp hq]; exact Sg_nonneg fun w _ => jt_nonneg (hp w) (hq w)
/-- The divergence does not decrease with the number of letters. -/
lemma js_mono {p q : List Bool → ℝ} (hp : ∀ w, 0 < p w) (hq : ∀ w, 0 < q w)
    (cp : ∀ w, p (w++[true])+p (w++[false]) = p w)
    (cq : ∀ w, q (w++[true])+q (w++[false]) = q w) : Monotone fun m => js m p q := by
  refine monotone_nat_of_le_succ fun m => ?_
  rw [js_eq hp hq,js_eq hp hq,Sg_snoc]
  refine Sg_mono fun w _ => ?_
  rw [← cp w,← cq w]; exact jt_add (hp _) (hp _) (hq _) (hq _)
lemma js_le {p q : List Bool → ℝ} (hp : ∀ w, 0 < p w) (hq : ∀ w, 0 < q w) {m : ℕ}
    (sp : Sg m p = 1) (sq : Sg m q = 1) : js m p q ≤ log 2 := by
  rw [js_eq hp hq]
  refine (Sg_mono fun w _ => jt_le (hp w) (hq w)).trans ?_
  have e : (fun w => (p w+q w)/2*log 2) = fun w => log 2/2*p w+log 2/2*q w := by funext w; ring
  rw [e,Sg_add,Sg_mul,Sg_mul,sp,sq]; linarith
/-- A permutation of the strings that respects `Sg` preserves entropy. -/
lemma He_g (m : ℕ) (c : Bool) (p : List Bool → ℝ) : He m (fun w => p (g c w)) = He m p :=
  Sg_g m c fun w => negMulLog (p w)
lemma He_J (m : ℕ) (p : List Bool → ℝ) : He m (fun w => p (J w)) = He m p :=
  Sg_J m fun w => negMulLog (p w)

/-- J_{1,m} = JS(σ, σ∘C). -/
noncomputable def J1 (m : ℕ) : ℝ := js m sg fun w => sg (J w)
/-- J_{2,m} = JS(ν, ν∘C). -/
noncomputable def J2 (m : ℕ) : ℝ := js m nu fun w => nu (J w)

/-- (2.1): J_{1,m} = JS(σ, σ∘g₁). -/
lemma J1_eq (m : ℕ) : J1 m = js m sg fun w => sg (g false w) := by
  rw [J1,js_eq sg_pos fun w => sg_pos _,js_eq sg_pos fun w => sg_pos _,← Sg_g m false]
  simp only [sg_refl]
  exact Sg_congr fun w _ => jt_comm _ _
/-- (2.1): J_{2,m} = JS(ν, ν∘g₂). -/
lemma J2_eq (m : ℕ) : J2 m = js m nu fun w => nu (g true w) := by
  rw [J2,js_eq nu_pos fun w => nu_pos _,js_eq nu_pos fun w => nu_pos _,← Sg_g m true]
  simp only [nu_refl]
  exact Sg_congr fun w _ => jt_comm _ _

lemma J_app (w : List Bool) (b : Bool) : J (w++[b]) = J w++[!b] := by simp [J]
lemma sg_J_snoc (w : List Bool) : sg (J (w++[true]))+sg (J (w++[false])) = sg (J w) := by
  rw [J_app,J_app,add_comm]; exact sg_snoc _
lemma nu_J_snoc (w : List Bool) : nu (J (w++[true]))+nu (J (w++[false])) = nu (J w) := by
  rw [J_app,J_app,add_comm]; exact nu_snoc _
lemma J1_mono : Monotone J1 := js_mono sg_pos (fun _ => sg_pos _) sg_snoc sg_J_snoc
lemma J2_mono : Monotone J2 := js_mono nu_pos (fun _ => nu_pos _) nu_snoc nu_J_snoc
lemma J1_nonneg (m : ℕ) : 0 ≤ J1 m := js_nonneg sg_pos (fun _ => sg_pos _) m
lemma J2_nonneg (m : ℕ) : 0 ≤ J2 m := js_nonneg nu_pos (fun _ => nu_pos _) m
lemma J1_le (m : ℕ) : J1 m ≤ log 2 :=
  js_le sg_pos (fun _ => sg_pos _) (sg_sum m) ((Sg_J m sg).trans (sg_sum m))
lemma J2_le (m : ℕ) : J2 m ≤ log 2 :=
  js_le nu_pos (fun _ => nu_pos _) (nu_sum m) ((Sg_J m nu).trans (nu_sum m))

/-- h(1/3) = log 3-(2/3) log 2. -/
lemma h_third : Real.binEntropy (1/3) = negMulLog (2/3)+negMulLog (1/3) ∧
    Real.binEntropy (1/3) = log 3-2/3*log 2 := by
  have e : Real.binEntropy (1/3) = negMulLog (2/3)+negMulLog (1/3) := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,add_comm]; norm_num
  refine ⟨e,?_⟩
  rw [e,Real.negMulLog,Real.negMulLog,Real.log_div two_ne_zero three_ne_zero,one_div,Real.log_inv]
  ring
lemma He_scale (m : ℕ) (c : ℝ) {p : List Bool → ℝ} (hp : Sg m p = 1) :
    He m (fun w => c*p w) = c*He m p+negMulLog c := by
  have e : (fun w => negMulLog (c*p w)) = fun w => c*negMulLog (p w)+negMulLog c*p w := by
    funext w; rw [Real.negMulLog_mul]; ring
  rw [He,e,Sg_add,Sg_mul,Sg_mul,hp,He]; ring

/-- The entropy of σ on one more letter. -/
lemma He_sg (m : ℕ) :
    He (m+1) sg = Real.binEntropy (1/3)+He m sg/3+2*He m nu/3 := by
  have h1 := He_scale m (2/3) (nu_sum m)
  have h2 := He_scale m (1/3) (sg_sum m)
  have e : He (m+1) sg = He m (fun w => 2/3*nu w)+He m (fun w => 1/3*sg w) := by
    simp only [He,Sg,sg_true,sg_false]
    congr 1 <;> exact Sg_congr fun w _ => by ring_nf
  rw [e,h1,h2,h_third.1]; ring
/-- The entropy of ν on one more letter. -/
lemma He_nu (m : ℕ) : He (m+1) nu =
    Real.binEntropy (1/3)+(He m sg+J1 m)/3+2*(He m nu+J2 m)/3 := by
  have s1 : Sg m (fun w => (nu w+nu (g true w))/2) = 1 := by
    have := Sg_add m nu fun w => nu (g true w)
    rw [Sg_g m true nu,nu_sum] at this
    have q := Sg_mul m (1/2) fun w => nu w+nu (g true w)
    rw [this] at q
    rw [← show (1/2:ℝ)*(1+1) = 1 by norm_num,← q]
    exact Sg_congr fun w _ => by ring
  have s2 : Sg m (fun w => (sg w+sg (g false w))/2) = 1 := by
    have := Sg_add m sg fun w => sg (g false w)
    rw [Sg_g m false sg,sg_sum] at this
    have q := Sg_mul m (1/2) fun w => sg w+sg (g false w)
    rw [this] at q
    rw [← show (1/2:ℝ)*(1+1) = 1 by norm_num,← q]
    exact Sg_congr fun w _ => by ring
  have h1 := He_scale m (2/3) s1
  have h2 := He_scale m (1/3) s2
  have e : He (m+1) nu = He m (fun w => 2/3*((nu w+nu (g true w))/2))+
      He m (fun w => 1/3*((sg w+sg (g false w))/2)) := by
    simp only [He,Sg,nu_true,nu_false]
    congr 1 <;> exact Sg_congr fun w _ => by ring_nf
  have a := J1_eq m
  have b := J2_eq m
  rw [js,He_g m false sg] at a
  rw [js,He_g m true nu] at b
  rw [e,h1,h2,h_third.1,a,b]; ring

/-- Δ = log 2-h(1/3). -/
noncomputable def Dl : ℝ := log 2-Real.binEntropy (1/3)
lemma Dl_eq : Dl = 5/3*log 2-log 3 := by rw [Dl,h_third.2]; ring
/-- B_m = (9/2)Δ-J_{1,m}-2J_{2,m}. -/
noncomputable def Bm (m : ℕ) : ℝ := 9/2*Dl-J1 m-2*J2 m
/-- D_m, the relative entropy of σ to the fair law on m letters. -/
noncomputable def Dm (m : ℕ) : ℝ := Sg m fun w => ll (sg w) ((1/2)^m)

lemma Dm_eq (m : ℕ) : Dm m = m*log 2-He m sg := by
  have e : (fun w => ll (sg w) ((1/2)^m)) = fun w => m*log 2*sg w+(-1)*negMulLog (sg w) := by
    funext w
    rw [ll,Real.log_div (sg_pos w).ne' (by positivity),Real.log_pow,one_div,Real.log_inv,
      Real.negMulLog]; ring
  rw [Dm,e,Sg_add,Sg_mul,Sg_mul,sg_sum,He]; ring

lemma He_diff (m : ℕ) : He (m+1) nu-He (m+1) sg = (J1 m+2*J2 m)/3 := by
  rw [He_sg,He_nu]; ring

/-- **Proposition 1(a)**, the identity: D_{m+1}-D_m = (2/9)B_{m-1} for m ≥ 1. -/
theorem proposition_one_a (m : ℕ) : Dm (m+2)-Dm (m+1) = 2/9*Bm m := by
  rw [Dm_eq,Dm_eq,He_sg (m+1),Bm,Dl]
  have := He_diff m
  push_cast; linarith

lemma Dm_step (m : ℕ) : Dm m < Dm (m+1) := by
  have h : ∀ w, ll (sg w) ((1/2)^m) ≤ ll (sg (w++[true])) ((1/2)^(m+1))+
      ll (sg (w++[false])) ((1/2)^(m+1)) := fun w => by
    have := log_sum (sg_pos (w++[true])) (sg_pos (w++[false])) (x := (1/2)^(m+1))
      (y := (1/2)^(m+1)) (by positivity) (by positivity)
    rwa [sg_snoc,show ((1/2:ℝ)^(m+1)+(1/2)^(m+1)) = (1/2)^m by ring] at this
  let F : List Bool → ℝ := fun w => ll (sg (w++[true])) ((1/2)^(m+1))+
      ll (sg (w++[false])) ((1/2)^(m+1))+(-1)*ll (sg w) ((1/2)^m)
  have e : Dm (m+1)-Dm m = Sg m F := by
    simp only [F]; rw [Sg_add m,Sg_mul,Dm,Dm,Sg_snoc]; ring
  have t := Sg_term (F := F) (fun w => by have := h w; simp only [F]; linarith) (replicate m false)
  rw [length_replicate] at t
  have q (n : ℕ) : sg (replicate n false) = 1/3^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [replicate_succ,sg_false,ih,pow_succ]; field_simp
  have s : 0 < F (replicate m false) := by
    have q1 : sg (replicate m false++[false]) = 1/3^(m+1) := by
      rw [← replicate_succ']; exact q _
    have q2 := sg_snoc (replicate m false)
    rw [q1,q m] at q2
    have q3 : sg (replicate m false++[true]) = 2/3^(m+1) := by
      rw [pow_succ] at q2 ⊢
      have : (1:ℝ)/3^m = 3/(3^m*3) := by field_simp
      rw [this,← eq_sub_iff_add_eq,← sub_div] at q2; rw [q2]; norm_num
    have := log_sum_lt (sg_pos (replicate m false++[true])) (sg_pos (replicate m false++[false]))
      (x := (1/2)^(m+1)) (y := (1/2)^(m+1)) (by positivity) (by positivity) (by
        rw [q1,q3]; intro h
        have := mul_right_cancel₀ (by positivity) h
        rw [div_left_inj₀ (by positivity)] at this; norm_num at this)
    rw [sg_snoc,show ((1/2:ℝ)^(m+1)+(1/2)^(m+1)) = (1/2)^m by ring] at this
    simp only [F]; linarith
  linarith

/-- **Proposition 1(a)**: the B_m are positive. -/
theorem Bm_pos (m : ℕ) : 0 < Bm m := by
  have := proposition_one_a m; have := Dm_step (m+1); linarith
/-- **Proposition 1(a)**: the B_m do not increase. -/
theorem Bm_anti : Antitone Bm := fun m n h => by
  have := J1_mono h; have := J2_mono h; rw [Bm,Bm]; linarith

/-- B_∞ = lim B_m. -/
noncomputable def Bi : ℝ := ⨅ m, Bm m
lemma Bm_bdd : BddBelow (Set.range Bm) := ⟨0,by rintro _ ⟨m,rfl⟩; exact (Bm_pos m).le⟩
lemma Bm_lim : Tendsto Bm atTop (𝓝 Bi) := tendsto_atTop_ciInf Bm_anti Bm_bdd
lemma Bi_nonneg : 0 ≤ Bi := le_ciInf fun m => (Bm_pos m).le
lemma Bi_le (m : ℕ) : Bi ≤ Bm m := ciInf_le Bm_bdd m
/-- The common entropy rate d of σ and ν. -/
noncomputable def de : ℝ := log 2-2/9*Bi

lemma Dm_sum (m : ℕ) : Dm (m+1) = Dm 1+2/9*∑ i ∈ Finset.range m, Bm i := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ]; have := proposition_one_a m; linarith
lemma Dm_rate : Tendsto (fun m : ℕ => Dm m/m) atTop (𝓝 (2/9*Bi)) := by
  have h : Tendsto (fun m => Dm (m+1)-Dm m) atTop (𝓝 (2/9*Bi)) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    exact (Bm_lim.const_mul (2/9)).congr fun m => (proposition_one_a m).symm
  have c := h.cesaro
  refine c.congr fun m => ?_
  have z : Dm 0 = 0 := by simp [Dm,Sg,ll]
  rw [Finset.sum_range_sub,z,sub_zero,inv_mul_eq_div]

/-- **Proposition 1(b)**: the entropies of σ and of ν on m letters, divided by m, have the same
limit d, lim B_m = (9/2)(log 2-d), and B_m → 0 if and only if d = log 2. -/
theorem proposition_one_b : Tendsto (fun m : ℕ => He m sg/m) atTop (𝓝 de) ∧
    Tendsto (fun m : ℕ => He m nu/m) atTop (𝓝 de) ∧
    Tendsto Bm atTop (𝓝 (9/2*(log 2-de))) ∧ (Tendsto Bm atTop (𝓝 0) ↔ de = log 2) := by
  have h1 : Tendsto (fun m : ℕ => He m sg/m) atTop (𝓝 de) := by
    refine (tendsto_const_nhds.sub Dm_rate).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have : (m:ℝ) ≠ 0 := by positivity
    rw [Dm_eq]; field_simp; ring
  have e : 9/2*(log 2-de) = Bi := by rw [de]; ring
  refine ⟨h1,?_,e ▸ Bm_lim,fun h => ?_,fun h => ?_⟩
  · have z : Tendsto (fun m : ℕ => (He m nu-He m sg)/m) atTop (𝓝 0) := by
      rw [← tendsto_add_atTop_iff_nat 1]
      refine squeeze_zero (g := fun m : ℕ => log 2/((m+1:ℕ):ℝ)) (fun m => ?_) (fun m => ?_)
        ((tendsto_add_atTop_iff_nat (f := fun m : ℕ => log 2/(m:ℝ)) 1).2
          (tendsto_const_div_atTop_nhds_zero_nat _))
      · rw [He_diff]; have := J1_nonneg m; have := J2_nonneg m; positivity
      · rw [He_diff]; have := J1_le m; have := J2_le m; gcongr; linarith
    simpa [sub_div] using z.add h1
  · have := tendsto_nhds_unique h Bm_lim
    rw [de,← this]; ring
  · have : Bi = 0 := by rw [← e,h]; ring
    exact this ▸ Bm_lim

/-- (2.4). -/
lemma J_tail (m n : ℕ) : J1 n-J1 m+2*(J2 n-J2 m) ≤ Bm m := by
  have := Bm_pos n; rw [Bm] at this ⊢; linarith
end Kol.Ca
