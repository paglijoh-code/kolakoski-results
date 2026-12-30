import RuleWalk

/-! rule-modulo-eight, Proposition 4: the rotation number has full support in the 2-adic integers
if T never follows T and no rotation is left in the Mackey groups. -/
namespace Kol.Ru
open Kol.TT Kol.TZ Kol.FG Kol.FL Kol.Eb Set MeasureTheory Filter Topology ProbabilityTheory
open Kol.OM (cpl cpl_cpl Dz_cpl cpl_zsh)
open BinaryTreeAut Kol.MC Kol.MJ DihedralGroup
variable {η ξ : Law}

/-- A rotation number of the row law η: measurable functions M n with values modulo 2^n that fit
together and satisfy M(Sy) = 2y₀ - M(y). -/
structure Fam (η : Law) (M : ∀ n : ℕ, (ℤ → Bool) → ZMod (2^n)) : Prop where
  meas : ∀ n, Measurable (M n)
  rule : ∀ n, Rl η (M n)
  fit : ∀ n, ∀ᵐ y ∂η, red n.le_succ (M (n+1) y) = M n y

lemma double_red {n : ℕ} {c : ZMod (2^(n+1))} (h : 2*c = 0) : red n.le_succ c = 0 := by
  rw [red_eq,ZMod.natCast_eq_zero_iff]
  have : ((2*c.val : ℕ) : ZMod (2^(n+1))) = 0 := by push_cast; rwa [ZMod.natCast_zmod_val]
  rw [ZMod.natCast_eq_zero_iff] at this
  exact Nat.dvd_of_mul_dvd_mul_left two_pos ((pow_succ' 2 n).symm.dvd.trans this)

/-- On a free law two solutions of the rule have the same image one level lower. -/
lemma rl_unique (g : Gd η) (hf : ¬ Cob η neg) {n : ℕ} {m m' : (ℤ → Bool) → ZMod (2^(n+1))}
    (h : Measurable m) (h' : Measurable m') (r : Rl η m) (r' : Rl η m') :
    ∀ᵐ y ∂η, red n.le_succ (m y) = red n.le_succ (m' y) := by
  obtain ⟨c,c0,e⟩ := anti_const g hf (r := fun y => m y-m' y)
    ((measurable_of_countable fun p : ZMod (2^(n+1)) × ZMod (2^(n+1)) => p.1-p.2).comp (h.prodMk h'))
    (by filter_upwards [r,r'] with y a b; rw [a,b]; ring)
  filter_upwards [e] with y a
  rw [← sub_eq_zero,← map_sub,a,double_red c0]

/-- The rotation number of a free law is unique. -/
theorem Fam.unique (g : Gd η) (hf : ¬ Cob η neg) {M M' : ∀ n : ℕ, (ℤ → Bool) → ZMod (2^n)}
    (h : Fam η M) (h' : Fam η M') : ∀ᵐ y ∂η, ∀ n, M n y = M' n y := by
  refine ae_all_iff.2 fun n => ?_
  filter_upwards [rl_unique g hf (h.meas (n+1)) (h'.meas (n+1)) (h.rule _) (h'.rule _),h.fit n,h'.fit n]
    with y a b c
  rw [← b,← c,a]

lemma rule_at (n : ℕ) {H : Subgroup Pin} {φ : (ℤ → Bool) → Pin} (k : Mackey gl η H φ)
    (f : ¬ Cob η neg) (d : ∀ n, Dv n H) :
    ∃ (G : (ℤ → Bool) → ZMod (2^n)) (c : ZMod (2^n)), Measurable G ∧
      ∀ᵐ y ∂η, G (zsh 1 y) = -G y-((val (y 0) : ℕ) : ZMod (2^n))+c := by
  have key (m : ℕ) (e : (m+1)/2 = n) : ∃ (G : (ℤ → Bool) → ZMod (2^n)) (c : ZMod (2^n)), Measurable G ∧
      ∀ᵐ y ∂η, G (zsh 1 y) = -G y-((val (y 0) : ℕ) : ZMod (2^n))+c := by
    subst e; exact k.rule m f (d _)
  exact key (2*n) (by omega)

/-- **Proposition 4, the common image.** If no element of H that keeps the first bit has a rotation
part, then the elements that move the first bit have one common image, at every level, for every
Mackey pair at once. -/
theorem common_image (g : Gd η) (f : ¬ Cob η neg) {H : Subgroup Pin} {φ : (ℤ → Bool) → Pin}
    (k : Mackey gl η H φ) (d : ∀ n, Dv n H) :
    ∃ M, Fam η M ∧ ∀ (H' : Subgroup Pin) (φ' : (ℤ → Bool) → Pin), Mackey gl η H' φ' →
      (∀ m, Dv (m+1) H') ∧
      ∀ᵐ y ∂η, ∀ m, ∀ h ∈ H', ∀ D, pd (m+1) (φ' y*h*(φ' y)⁻¹) = sr D → D = M ((m+1)/2) y := by
  choose G c mG hG using fun n => rule_at n k f d
  have rl (n) : Rl η fun y => c n-2*G n y := by
    filter_upwards [hG n] with y a; rw [a]; ring
  have mm (n) : Measurable fun y => c n-2*G n y :=
    (measurable_of_countable fun t : ZMod (2^n) => c n-2*t).comp (mG n)
  have form (n) (y) : red n.le_succ (c (n+1)-2*G (n+1) y) =
      red n.le_succ (c (n+1))-2*red n.le_succ (G (n+1) y) := by
    rw [map_sub,map_mul,map_ofNat]
  have low (n) : ∀ᵐ y ∂η, red n.le_succ (G (n+1) (zsh 1 y)) =
      -red n.le_succ (G (n+1) y)-((val (y 0) : ℕ) : ZMod (2^n))+red n.le_succ (c (n+1)) := by
    filter_upwards [hG (n+1)] with y a
    rw [a,map_add,map_sub,map_neg,map_natCast]
  have mlow (n) : Measurable fun y => red n.le_succ (c (n+1)-2*G (n+1) y) :=
    (measurable_of_countable (red n.le_succ)).comp (mm (n+1))
  have rlow (n) : Rl η fun y => red n.le_succ (c (n+1)-2*G (n+1) y) := by
    filter_upwards [rl (n+1)] with y a
    rw [a,map_sub,map_mul,map_ofNat,map_natCast]
  refine ⟨fun n y => red n.le_succ (c (n+1)-2*G (n+1) y),⟨mlow,rlow,fun n =>
    rl_unique g f (mlow (n+1)) (mm (n+1)) (rlow (n+1)) (rl (n+1))⟩,fun H' φ' k' => ?_⟩
  have q (m : ℕ) := k'.of_rule m g.1
    ((measurable_of_countable (red ((m+1)/2).le_succ)).comp (mG ((m+1)/2+1))) (low ((m+1)/2))
  refine ⟨fun m => (q m).1,ae_all_iff.2 fun m => ?_⟩
  filter_upwards [(q m).2] with y a h hh D hD
  rw [a h hh D hD,form]; rfl

/-! ### One generator -/

/-- The first bit of an element of a dihedral group. -/
def fb {n : ℕ} : DihedralGroup n → Bool
  | r _ => false
  | sr _ => true

lemma fb_mul {n : ℕ} (a b : DihedralGroup n) : fb (a*b) = (fb a ^^ fb b) := by
  cases a <;> cases b <;> rfl
lemma fb_inv {n : ℕ} (a : DihedralGroup n) : fb a⁻¹ = fb a := by cases a <;> rfl

/-- **Proposition 4, the parenthesis.** A Mackey group of a free law with one topological generator
has no rotation part on the elements that keep the first bit. -/
theorem one_generator (g : Gd η) (f : ¬ Cob η neg) {h : Pin} {φ : (ℤ → Bool) → Pin}
    (k : Mackey gl η (Subgroup.zpowers h).topologicalClosure φ) (n : ℕ) :
    Dv n (Subgroup.zpowers h).topologicalClosure := by
  have := MX.prob g.1
  have pow (n) (x : Pin) (hx : x ∈ (Subgroup.zpowers h).topologicalClosure) :
      ∃ j : ℤ, pd n x = pd n h^j := by
    have a : x ∈ closure ((Subgroup.zpowers h : Subgroup Pin) : Set Pin) := hx
    obtain ⟨y,hy,⟨j,rfl⟩⟩ := mem_closure_iff.1 a _ (pd_open n (pd n x)) rfl
    exact ⟨j,by rw [← map_zpow]; exact (show pd n _ = pd n x from hy).symm⟩
  have flip (n) (z : fb (pd n h) = true) : Dv n (Subgroup.zpowers h).topologicalClosure := by
    intro x hx t ht
    obtain ⟨j,hj⟩ := pow n x hx
    cases e : pd n h with
    | r i => rw [e] at z; simp [fb] at z
    | sr i =>
      have s : pd n h^(2:ℤ) = 1 := by
        rw [e,zpow_two,sr_mul_sr,sub_self]; rfl
      rcases Int.even_or_odd' j with ⟨i',rfl | rfl⟩
      · rw [ht,zpow_mul,s,one_zpow] at hj
        exact r.inj hj
      · rw [ht,zpow_add,zpow_mul,s,one_zpow,one_mul,zpow_one,e] at hj
        simp at hj
  rcases n with _ | m
  · intro x _ t _
    have : Subsingleton (ZMod (2^(0/2))) := by
      change Subsingleton (ZMod 1); infer_instance
    exact Subsingleton.elim _ _
  refine flip _ ?_
  by_contra z
  rw [Bool.not_eq_true] at z
  have all (x : Pin) (hx : x ∈ (Subgroup.zpowers h).topologicalClosure) : fb (pd (m+1) x) = false := by
    obtain ⟨j,hj⟩ := pow _ x hx
    rw [hj]
    cases e : pd (m+1) h with
    | r i =>
      have : ∀ j : ℤ, fb ((r i : DihedralGroup (2^((m+1)/2)))^j) = false := by
        intro j
        induction j with
        | zero => rfl
        | succ j ih => rw [zpow_add_one,fb_mul,ih]; rfl
        | pred j ih => rw [zpow_sub_one,fb_mul,ih]; rfl
      exact this j
    | sr i => rw [e] at z; simp [fb] at z
  obtain ⟨τ,μ,mτ,_,_,hτ,_⟩ := k.ext
  have mb : Measurable fun x : Pin => fb (pd (m+1) x) := by
    refine measurable_to_countable' fun b => IsOpen.measurableSet ?_
    have : (fun x : Pin => fb (pd (m+1) x)) ⁻¹' {b} = ⋃ d ∈ {d | fb d = b}, pd (m+1) ⁻¹' {d} := by
      ext x; simp
    rw [this]
    exact isOpen_biUnion fun d _ => pd_open _ d
  refine f ⟨fun y => fb (pd (m+1) (φ y)),mb.comp k.meas,?_⟩
  filter_upwards [hτ] with y e
  have a := all _ (τ y).2
  rw [e,map_mul,map_mul,fb_mul,fb_mul,map_inv,fb_inv,pd_gl,
    show ∀ i : ZMod (2^((m+1)/2)), fb (sr i) = true from fun _ => rfl] at a
  simp only [neg]
  revert a
  cases fb (pd (m+1) (φ (zsh 1 y))) <;> cases fb (pd (m+1) (φ y)) <;> simp

/-! ### The exchange of the letters and the three rows -/

/-- A property of almost every component holds for almost every exchanged component. -/
lemma kp_exch {p : Law → Prop} (h : ∀ᵐ ω ∂nu, p (Kp ω)) : ∀ᵐ ω ∂nu, p ((Kp ω).map cpl) := by
  have e : nu.bind ((cK nu).map cpl) = nu := by
    rw [← Measure.map_comp _ _ measurable_cpl',bind_cK,nu_cpl]
  have := Kernel.IsMarkovKernel.map (cK nu) measurable_cpl'
  have q := nu_mem.2.1.ae_of_ae_condExpKernel e
    (by filter_upwards [kp_good] with ω g
        rw [Kernel.map_apply _ measurable_cpl']; exact FL.cpl_ergodic g.2) h
  filter_upwards [q] with ω a
  rwa [Kernel.map_apply _ measurable_cpl'] at a

/-- m(Cy) = 3 - m(y). -/
lemma Fam.exch {M : ∀ n : ℕ, (ℤ → Bool) → ZMod (2^n)} (h : Fam η M) :
    Fam (η.map cpl) fun n y => 3-M n (cpl y) := by
  have back {p : (ℤ → Bool) → Prop} (q : ∀ᵐ y ∂η, p (cpl y)) : ∀ᵐ y ∂η.map cpl, p y := by
    have e : MeasurableEmbedding (cpl : (ℤ → Bool) → ℤ → Bool) :=
      MeasurableEquiv.measurableEmbedding ⟨⟨cpl,cpl,cpl_cpl,cpl_cpl⟩,measurable_cpl',measurable_cpl'⟩
    exact e.ae_map_iff.2 q
  refine ⟨fun n => (measurable_of_countable fun t : ZMod (2^n) => 3-t).comp
    ((h.meas n).comp measurable_cpl'),fun n => back ?_,fun n => back ?_⟩
  · filter_upwards [h.rule n] with y a
    rw [← cpl_zsh,cpl_cpl,cpl_cpl,a]
    cases e : y 0 <;> simp [cpl,e,val] <;> ring
  · filter_upwards [h.fit n] with y a
    rw [cpl_cpl,map_sub,map_ofNat,a]

/-- One of three rows is free unless T follows T. -/
lemma free_row (a : Arrow (Palm ξ) ξ) (b : Arrow (Palm (Palm ξ)) (Palm ξ))
    (t' : ¬ (TypeT (Palm (Palm ξ)) ∧ TypeT (Palm ξ))) :
    ∃ i ≤ 2, ¬ Cob (Palm^[i] ξ) neg := by
  by_contra! h
  have h0 : Cob ξ neg := h 0 (by omega)
  have h1 : Cob (Palm ξ) neg := h 1 (by omega)
  have h2 : Cob (Palm (Palm ξ)) neg := h 2 le_rfl
  rcases a with ⟨_,c | c⟩ | ⟨c,_⟩ | ⟨c,_⟩ | ⟨c,d⟩
  · exact c.1 h0
  · exact c.1 h0
  · exact c.1 h1
  · exact c.1 h1
  · rcases b with ⟨_,e | e⟩ | ⟨e,_⟩ | ⟨e,_⟩ | ⟨e,_⟩
    · exact e.1 h1
    · exact e.1 h1
    · exact e.1 h2
    · exact e.1 h2
    · exact t' ⟨e,c⟩

/-- **Proposition 4, full support.** Suppose that ν is not ergodic and that T is almost never
followed by T. Then no residue class modulo 2^n is avoided by the rotation numbers: it is false that
for almost every free component every rotation number M satisfies M n y ≠ t almost surely. (By
`Fam.unique` a free component has at most one rotation number.) -/
theorem full_support (hn : ¬ Ergodic (zsh 1) nu)
    (hT : ∀ᵐ ω ∂nu, ¬ (TypeT (Palm (Kp ω)) ∧ TypeT (Kp ω))) (n : ℕ) (t : ZMod (2^n))
    (ex : ∀ᵐ ω ∂nu, ¬ Cob (Kp ω) neg → ∃ M, Fam (Kp ω) M) :
    ¬ ∀ᵐ ω ∂nu, ¬ Cob (Kp ω) neg → ∀ M, Fam (Kp ω) M → ∀ᵐ y ∂Kp ω, M n y ≠ t := by
  intro h
  obtain ⟨L,a,hL⟩ := Dj_range (2^n)
  let p : Law → Prop := fun η => ¬ Cob η neg → η (Pf (2*L)) = 0
  have hp : ∀ᵐ ω ∂nu, p (Kp ω) := by
    filter_upwards [h,kp_exch (p := fun η => ¬ Cob η neg → ∀ M, Fam η M → ∀ᵐ y ∂η, M n y ≠ t) h,
      ex,kp_good] with ω a1 a2 a3 g f
    obtain ⟨M,hM⟩ := a3 f
    have f' : ¬ Cob ((Kp ω).map cpl) neg := fun c => f ((cob_cpl measurable_const).1 c)
    refine no_prefix g.1 hL (hM.rule n) t (a1 f M hM) ?_
    filter_upwards [ae_of_ae_map measurable_cpl'.aemeasurable (a2 f' _ hM.exch)] with y b e
    exact b (by rw [cpl_cpl,e]; ring)
  refine three_rows (2*L) ?_
  filter_upwards [kp_iter (p := p) hp 0,kp_iter (p := p) hp 1,kp_iter (p := p) hp 2,theorem_a hn,
    kp_iter (p := fun η => ¬ (TypeT (Palm η) ∧ TypeT η)) hT 1] with ω q0 q1 q2 b t1
  obtain ⟨i,hi,f⟩ := free_row (b 0) (b 1) t1
  refine ⟨i,hi,?_⟩
  interval_cases i
  · exact q0 f
  · exact q1 f
  · exact q2 f

/-- **Proposition 4.** Suppose that ν is not ergodic, that T is almost never followed by T, and that
almost every free component has a Mackey pair (H, φ) in which no element that keeps the first bit
has a rotation part. Then almost every free component has exactly one rotation number M; at almost
every row y and for every Mackey pair the elements of φ(y)Hφ(y)⁻¹ that move the first bit have the
image fρ^{M(y)}; and every residue class modulo every 2^n has positive mass: with positive
probability the component is free and {M n = t} has positive mass in it. -/
theorem prop_four (hn : ¬ Ergodic (zsh 1) nu)
    (hT : ∀ᵐ ω ∂nu, ¬ (TypeT (Palm (Kp ω)) ∧ TypeT (Kp ω)))
    (hD : ∀ᵐ ω ∂nu, ¬ Locked (Kp ω) → ∃ H φ, Mackey gl (Kp ω) H φ ∧ ∀ n, Dv n H) :
    (∀ᵐ ω ∂nu, ¬ Locked (Kp ω) → ∃ M, Fam (Kp ω) M ∧
      (∀ M', Fam (Kp ω) M' → ∀ᵐ y ∂Kp ω, ∀ n, M' n y = M n y) ∧
      ∀ H φ, Mackey gl (Kp ω) H φ → ∀ᵐ y ∂Kp ω, ∀ m, ∀ h ∈ H, ∀ D,
        pd (m+1) (φ y*h*(φ y)⁻¹) = sr D → D = M ((m+1)/2) y) ∧
    ∀ n (t : ZMod (2^n)), ∃ᵐ ω ∂nu, ¬ Locked (Kp ω) ∧ ∃ M, Fam (Kp ω) M ∧
      Kp ω {y | M n y = t} ≠ 0 := by
  have A : ∀ᵐ ω ∂nu, ¬ Locked (Kp ω) → ∃ M, Fam (Kp ω) M ∧
      (∀ M', Fam (Kp ω) M' → ∀ᵐ y ∂Kp ω, ∀ n, M' n y = M n y) ∧
      ∀ H φ, Mackey gl (Kp ω) H φ → ∀ᵐ y ∂Kp ω, ∀ m, ∀ h ∈ H, ∀ D,
        pd (m+1) (φ y*h*(φ y)⁻¹) = sr D → D = M ((m+1)/2) y := by
    filter_upwards [hD,kp_good] with ω a g f
    obtain ⟨H,φ,k,d⟩ := a f
    have f' : ¬ Cob (Kp ω) neg := fun c => f (locked_iff.2 c)
    obtain ⟨M,h1,h2⟩ := common_image g f' k d
    exact ⟨M,h1,fun M' h => h.unique g f' h1,fun H' φ' k' => (h2 H' φ' k').2⟩
  refine ⟨A,fun n t => ?_⟩
  have F := full_support hn hT n t (by
    filter_upwards [A] with ω a f
    obtain ⟨M,h,_⟩ := a fun l => f (locked_iff.1 l)
    exact ⟨M,h⟩)
  refine fun q => F ?_
  filter_upwards [q] with ω a f M h
  rw [ae_iff]
  by_contra z
  exact a ⟨fun l => f (locked_iff.1 l),M,h,by simpa using z⟩

end Kol.Ru
#print axioms Kol.Ru.prop_four
#print axioms Kol.Ru.one_generator
