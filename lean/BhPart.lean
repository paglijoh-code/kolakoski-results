import BhMass
import Foundations.Dynamics.Ergodic.EmpiricalLimit

/-! balanced-hull, Theorem 1(b): a subshift with a continuous integer function of mean 1/d under every
law splits into d clopen sets of mass 1/d under every law. -/
namespace Kol.Bh
open List Set MeasureTheory Filter Topology Kol.TT Kol.TZ Kol.FG Kol.DZ
open Kol.OM (MinSub Lg wd_mem_Lg)

variable {H A Y : Sh BX} {f g w : (ℤ → Bool) → ℤ} {t : ℝ} {d : ℕ}

/-- **Change of law**: positive means under all laws on Y make long sums nonnegative at every point. -/
theorem late_sums (hf : Continuous f) (h : ∀ μ ∈ DZ.Law Y.1, 0 < ∫ x, (f x : ℝ) ∂μ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Y.1, 0 ≤ ∑ i ∈ Finset.range n, f ((zsh 1)^[i] x) := by
  by_contra! no
  choose n hn x hx neg using no
  obtain ⟨μ,U,hU,inv,lim⟩ := exists_invariant_limit (OM.continuous_zsh 1) x
    (tendsto_atTop_mono hn tendsto_id)
  have orb (k i : ℕ) : (zsh 1)^[i] (x k) ∈ Y.1 := by
    rw [zsh_one_iterate]; exact (OM.inv_all Y.2.inv _ _).2 (hx k)
  have law : (μ : Measure (ℤ → Bool)) ∈ DZ.Law Y.1 := by
    refine ⟨inferInstance,inv,?_⟩
    have sub : Y.1ᶜ ⊆ ⋃ (m : ℕ), {y | wd y (-m) (2*m) ∉ Lg Y.1} := fun y hy => by
      by_contra q
      simp only [mem_iUnion,Set.mem_ofPred_eq,not_exists,not_not] at q
      exact hy (mem_of_words Y.2.closed Y.2.inv q)
    refine measure_mono_null sub (measure_iUnion_null fun m => ?_)
    have cl : IsClopen {y : ℤ → Bool | wd y (-m) (2*m) ∉ Lg Y.1} :=
      (isClopen_discrete {w : Fin (2*m) → Bool | List.ofFn w ∉ Lg Y.1}).preimage
        (continuous_pi fun i => continuous_apply (-(m : ℤ)+(i : ℤ)))
    have l := lim _ (cl.continuous_indicator (continuous_one (M := ℝ)))
    rw [integral_indicator_one cl.isOpen.measurableSet] at l
    refine (measureReal_eq_zero_iff).1 (tendsto_nhds_unique l (tendsto_const_nhds.congr fun k => ?_))
    rw [birkhoffAverage,birkhoffSum,Finset.sum_eq_zero,smul_zero]
    intro i _
    exact indicator_of_notMem (show (zsh 1)^[i] (x k) ∉ {y : ℤ → Bool | wd y (-m) (2*m) ∉ Lg Y.1}
      from fun q => q (wd_mem_Lg (orb k i) _ _)) _
  have l := lim (fun x => (f x : ℝ)) (continuous_of_discreteTopology.comp hf)
  refine (h _ law).not_ge (le_of_tendsto' l fun k => ?_)
  rw [birkhoffAverage,birkhoffSum,smul_eq_mul]
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
  exact_mod_cast (neg k).le

/-- The least of the first n + 1 sums of f along the orbit. -/
def low (f : (ℤ → Bool) → ℤ) : ℕ → (ℤ → Bool) → ℤ
  | 0 => fun _ => 0
  | n+1 => fun x => min 0 (f x+low f n (zsh 1 x))

lemma low_cont (hf : Continuous f) (n : ℕ) : Continuous (low f n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact continuous_const.min (hf.add (ih.comp (OM.continuous_zsh 1)))

lemma low_le (n : ℕ) (x : ℤ → Bool) : low f n x ≤ 0 := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact min_le_left _ _

/-- The extra sum changes nothing when it is nonnegative. -/
lemma low_step (n : ℕ) : ∀ x, 0 ≤ ∑ i ∈ Finset.range (n+1), f ((zsh 1)^[i] x) →
    low f (n+1) x = low f n x := by
  have key (n : ℕ) : ∀ x, low f (n+1) x =
      min (low f n x) (∑ i ∈ Finset.range (n+1), f ((zsh 1)^[i] x)) := by
    induction n with
    | zero => intro x; simp [low]
    | succ n ih =>
      intro x
      rw [Finset.sum_range_succ']
      simp only [Function.iterate_succ_apply,Function.iterate_zero_apply]
      change min 0 (f x+low f (n+1) (zsh 1 x)) = min (min 0 (f x+low f n (zsh 1 x))) _
      rw [ih]; omega
  intro x h
  rw [key,min_eq_left ((low_le n x).trans h)]

/-- f moved to nonnegative values, with the same means. -/
def pos (f : (ℤ → Bool) → ℤ) (n : ℕ) (x : ℤ → Bool) : ℤ := max 0 (f x+low f n (zsh 1 x))

lemma pos_cont (hf : Continuous f) (n : ℕ) : Continuous (pos f n) :=
  continuous_const.max (hf.add ((low_cont hf n).comp (OM.continuous_zsh 1)))

theorem push (hf : Continuous f) (h : ∀ μ ∈ DZ.Law Y.1, 0 < ∫ x, (f x : ℝ) ∂μ) :
    ∃ n, ∀ μ ∈ DZ.Law Y.1, ∫ x, (pos f n x : ℝ) ∂μ = ∫ x, (f x : ℝ) ∂μ := by
  obtain ⟨N,hN⟩ := late_sums hf h
  refine ⟨N,fun μ hμ => ?_⟩
  have := hμ.1
  have cl := low_cont hf N
  have cs := cl.comp (OM.continuous_zsh 1)
  have ae : ∀ᵐ x ∂μ, (pos f N x : ℝ) =
      (f x : ℝ)+(((low f N ∘ zsh 1) x : ℤ) : ℝ)-(low f N x : ℝ) := by
    have a : ∀ᵐ x ∂μ, x ∈ Y.1 := by rw [ae_iff]; exact hμ.2.2
    filter_upwards [a] with x hx
    have e := low_step (f := f) N x (hN _ (Nat.le_succ N) x hx)
    change min 0 (f x+low f N (zsh 1 x)) = _ at e
    have : pos f N x = f x+low f N (zsh 1 x)-low f N x := by rw [pos]; omega
    rw [this]; push_cast; rfl
  have m : ∫ x, (((low f N ∘ zsh 1) x : ℤ) : ℝ) ∂μ = ∫ x, (low f N x : ℝ) ∂μ := by
    have := integral_map (μ := μ) (measurable_zsh 1).aemeasurable
      (f := fun x => (low f N x : ℝ)) (integrable cl _).aestronglyMeasurable
    rw [hμ.2.1.map_eq] at this
    exact this.symm
  have a : ∫ x, ((f x : ℝ)+(((low f N ∘ zsh 1) x : ℤ) : ℝ)) ∂μ =
      ∫ x, (f x : ℝ) ∂μ+∫ x, (((low f N ∘ zsh 1) x : ℤ) : ℝ) ∂μ :=
    integral_add (integrable hf μ) (integrable cs μ)
  have b : ∫ x, ((f x : ℝ)+(((low f N ∘ zsh 1) x : ℤ) : ℝ)-(low f N x : ℝ)) ∂μ =
      ∫ x, ((f x : ℝ)+(((low f N ∘ zsh 1) x : ℤ) : ℝ)) ∂μ-∫ x, (low f N x : ℝ) ∂μ :=
    integral_sub ((integrable hf μ).add (integrable cs μ)) (integrable cl μ)
  rw [integral_congr_ae ae,b,a,m]
  ring

/-- f moved between 0 and w. -/
theorem squeeze (hf : Continuous f) (hw : Continuous w) (w0 : ∀ x, 0 ≤ w x)
    (h : ∀ μ ∈ DZ.Law Y.1, 0 < ∫ x, (f x : ℝ) ∂μ)
    (k : ∀ μ ∈ DZ.Law Y.1, ∫ x, (f x : ℝ) ∂μ < ∫ x, (w x : ℝ) ∂μ) :
    ∃ g : (ℤ → Bool) → ℤ, Continuous g ∧ (∀ x, 0 ≤ g x ∧ g x ≤ w x) ∧
      ∀ μ ∈ DZ.Law Y.1, ∫ x, (g x : ℝ) ∂μ = ∫ x, (f x : ℝ) ∂μ := by
  obtain ⟨n,hn⟩ := push hf h
  have cp := pos_cont hf n
  have ch : Continuous fun x => w x-pos f n x := hw.sub cp
  have e (μ : Measure (ℤ → Bool)) (hμ : μ ∈ DZ.Law Y.1) :
      ∫ x, ((w x-pos f n x : ℤ) : ℝ) ∂μ = ∫ x, (w x : ℝ) ∂μ-∫ x, (f x : ℝ) ∂μ := by
    have := hμ.1
    push_cast
    rw [integral_sub (integrable hw μ) (integrable cp μ),hn μ hμ]
  obtain ⟨m,hm⟩ := push ch fun μ hμ => by rw [e μ hμ]; linarith [k μ hμ]
  have cq := pos_cont ch m
  refine ⟨fun x => w x-pos (fun x => w x-pos f n x) m x,hw.sub cq,fun x => ?_,fun μ hμ => ?_⟩
  · have a := low_le (f := fun x => w x-pos f n x) m (zsh 1 x)
    have b : 0 ≤ pos f n x := le_max_left _ _
    have c := w0 x
    change 0 ≤ w x-max 0 (w x-pos f n x+low (fun x => w x-pos f n x) m (zsh 1 x)) ∧
      w x-max 0 (w x-pos f n x+low (fun x => w x-pos f n x) m (zsh 1 x)) ≤ w x
    omega
  · have := hμ.1
    push_cast
    rw [integral_sub (integrable hw μ) (integrable cq μ),hm μ hμ,e μ hμ]
    ring

lemma int_fib {p : (ℤ → Bool) → ℕ} (hp : Continuous p) (k : ℕ) (μ : Measure (ℤ → Bool)) :
    ∫ x, (((if p x = k then 1 else 0 : ℤ)) : ℝ) ∂μ = μ.real {x | p x = k} := by
  have m : MeasurableSet {x | p x = k} := ((isOpen_discrete {k}).preimage hp).measurableSet
  rw [← integral_indicator_one m]
  congr 1 with x
  by_cases q : p x = k <;> simp [indicator,q]

theorem split (d2 : 2 ≤ d) (h : Mean Y (1/d)) (k : ℕ) (hk : k+1 ≤ d) :
    ∃ p : (ℤ → Bool) → ℕ, Continuous p ∧ (∀ x, p x ≤ k) ∧ ∀ μ ∈ DZ.Law Y.1,
      (∀ m < k, μ.real {x | p x = m} = 1/d) ∧ μ.real {x | p x = k} = 1-k/d := by
  have d0 : (0 : ℝ) < d := by positivity
  induction k with
  | zero =>
    refine ⟨fun _ => 0,continuous_const,fun _ => le_rfl,fun μ hμ => ⟨fun m q => by omega,?_⟩⟩
    have := hμ.1
    simp
  | succ k ih =>
    obtain ⟨p,cp,pk,hp⟩ := ih (by omega)
    obtain ⟨f,cf,hf⟩ := h
    have cw : Continuous fun x => (if p x = k then 1 else 0 : ℤ) :=
      (continuous_of_discreteTopology (f := fun n : ℕ => (if n = k then 1 else 0 : ℤ))).comp cp
    obtain ⟨g,cg,gb,hg⟩ := squeeze (Y := Y) cf cw (fun x => by split_ifs <;> norm_num)
      (fun μ hμ => by rw [hf μ hμ]; positivity) fun μ hμ => by
        rw [hf μ hμ,int_fib cp,(hp μ hμ).2]
        have : (k : ℝ)+2 ≤ d := by exact_mod_cast hk
        rw [lt_sub_iff_add_lt,← add_div,div_lt_one d0]; linarith
    let q (x : ℤ → Bool) : ℕ := if p x = k ∧ g x = 0 then k+1 else p x
    have cq : Continuous q := (continuous_of_discreteTopology
      (f := fun z : ℕ × ℤ => if z.1 = k ∧ z.2 = 0 then k+1 else z.1)).comp (cp.prodMk cg)
    have one (μ : Measure (ℤ → Bool)) (hμ : μ ∈ DZ.Law Y.1) : μ.real {x | q x = k} = 1/d := by
      rw [← int_fib cq,← hf μ hμ,← hg μ hμ]
      congr 1 with x
      have a := gb x
      have b := pk x
      congr 1
      change (if (if p x = k ∧ g x = 0 then k+1 else p x) = k then 1 else 0 : ℤ) = g x
      split_ifs at a ⊢ <;> omega
    have low (m : ℕ) (hm : m < k) : {x | q x = m} = {x | p x = m} := by
      ext x
      change (if p x = k ∧ g x = 0 then k+1 else p x) = m ↔ p x = m
      split_ifs <;> omega
    refine ⟨q,cq,fun x => ?_,fun μ hμ => ⟨fun m hm => ?_,?_⟩⟩
    · have := pk x
      change (if p x = k ∧ g x = 0 then k+1 else p x) ≤ k+1
      split_ifs <;> omega
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hm with l | rfl
      · rw [low m l]; exact (hp μ hμ).1 m l
      · exact one μ hμ
    · have := hμ.1
      have e : {x | p x = k} = {x | q x = k} ∪ {x | q x = k+1} := by
        ext x
        have := pk x
        change p x = k ↔ (if p x = k ∧ g x = 0 then k+1 else p x) = k ∨
          (if p x = k ∧ g x = 0 then k+1 else p x) = k+1
        split_ifs <;> omega
      have dj : _root_.Disjoint {x | q x = k} {x | q x = k+1} :=
        Set.disjoint_left.2 fun x (a : q x = k) (b : q x = k+1) => by omega
      have a := (hp μ hμ).2
      rw [e,measureReal_union dj ((isOpen_discrete {k+1}).preimage cq).measurableSet,one μ hμ] at a
      push_cast
      rw [add_div]; linarith

/-- A subshift with the common mean 1/d splits into d clopen pieces of equal mass. -/
theorem pieces (d1 : 1 ≤ d) (h : Mean Y (1/d)) : ∃ p : (ℤ → Bool) → Fin d, Continuous p ∧
    ∀ μ ∈ DZ.Law Y.1, ∀ m, μ.real {x | p x = m} = 1/d := by
  rcases Nat.lt_or_ge d 2 with l | l
  · obtain rfl : d = 1 := by omega
    refine ⟨fun _ => 0,continuous_const,fun μ hμ m => ?_⟩
    have := hμ.1
    have e : {_x : ℤ → Bool | (0 : Fin 1) = m} = univ := eq_univ_of_forall fun _ => Subsingleton.elim _ _
    rw [e]; simp
  obtain ⟨p,cp,pk,hp⟩ := split l h (d-1) (by omega)
  refine ⟨fun x => ⟨p x,by have := pk x; omega⟩,cp.subtype_mk _ |> fun c =>
    (continuous_of_discreteTopology (f := fun z : {n : ℕ // n < d} => (⟨z.1,z.2⟩ : Fin d))).comp
      (c : Continuous fun x => (⟨p x,by have := pk x; omega⟩ : {n : ℕ // n < d})),fun μ hμ m => ?_⟩
  have e : {x | (⟨p x,by have := pk x; omega⟩ : Fin d) = m} = {x | p x = m.1} := by
    ext x; exact Fin.ext_iff
  rw [e]
  rcases Nat.lt_or_ge m.1 (d-1) with q | q
  · exact (hp μ hμ).1 _ q
  · have : m.1 = d-1 := by omega
    rw [this,(hp μ hμ).2,Nat.cast_sub d1]
    have : (d : ℝ) ≠ 0 := by positivity
    field_simp; push_cast; ring

/-- **Theorem 1(b).** -/
theorem one_b (h : Bal H) (hA : MinSub A.1) (s : A.1 ⊆ H.1) (a b : ℕ) :
    ∃ p : (ℤ → Bool) → Fin (2^a*3^b), Continuous p ∧
      ∀ μ ∈ DZ.Law A.1, ∀ m, μ.real {x | p x = m} = 1/(2^a*3^b) := by
  have e : ((2^a*3^b : ℕ) : ℝ) = 2^a*3^b := by push_cast; rfl
  have := pieces (d := 2^a*3^b) (Nat.pos_of_ne_zero (by positivity)) (Y := A)
    (by rw [e]; exact unit_mean h a b A hA s)
  rwa [e] at this

end Kol.Bh
#print axioms Kol.Bh.one_b
