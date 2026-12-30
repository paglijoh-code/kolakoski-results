import FxDense
import KolakoskiCore.GroupStructureBranch

/-!
# structure/fixed-columns, §4: Lemma 7 and Theorem B(c)

The group G of `KolakoskiCore.GroupStructure` (a quotient of the free group) acts on the columns:
`ac`. The commutator subgroup K₀ of ⟨x,y⟩ contains (k,1) and (1,k) for each of its elements k.
-/

namespace Kol.Fx
open List hiding cons
open Set MeasureTheory Filter Topology
open DZ.Ray (R tl cp Agr Cy fm cons)
open scoped Kol.Ca
open Kol.Ca (eg cy)
open GS (wk)
open BinaryTreeAut (fl C2 C2_cases)

/-- The digit that the position 1 (`1`) or 2 (`fl`) of a pair stands for. -/
def pos (a : Bool) : C2 := if a then fl else 1

/-- e has the sections (L,R) and the flip σ of a. -/
def Wa (a : RegularWreathProduct (Equiv.Perm R) C2) (e : Equiv.Perm R) : Prop :=
  ∃ b : Bool, a.right = pos b ∧ ∀ i u, e (cons i u) = cons (i ^^ b) (a.left (pos (i ^^ b)) u)

lemma Wa_wk {L M : Equiv.Perm R} {b : Bool} {e : Equiv.Perm R} :
    Wa (wk L M (pos b)) e ↔ ∀ i u, e (cons i u) = cons (i ^^ b) ((if i ^^ b then M else L) u) := by
  have n : (fl : C2) ≠ 1 := by decide
  have l : ∀ c, (wk L M (pos b)).left (pos c) = if c then M else L := fun c => by
    cases c
    · exact (ite_eq_left rfl : (if (1:C2) = 1 then L else M) = L)
    · exact (ite_eq_right n : (if (fl:C2) = 1 then L else M) = M)
  constructor
  · rintro ⟨c,h,k⟩ i u
    have : c = b := by
      have h : pos b = pos c := h
      cases b <;> cases c <;> first | rfl | exact absurd h n | exact absurd h.symm n
    rw [k,this,l]
  · intro h; exact ⟨b,rfl,fun i u => by rw [h,l]⟩

lemma wa_eta (a : RegularWreathProduct (Equiv.Perm R) C2) :
    ∃ L M b, a = wk L M (pos b) := by
  rcases C2_cases a.right with h | h
  · exact ⟨a.left 1,a.left fl,false,by rw [← GS.wk_eta a,h]; rfl⟩
  · exact ⟨a.left 1,a.left fl,true,by rw [← GS.wk_eta a,h]; rfl⟩

lemma Wa_mul {a a' : RegularWreathProduct (Equiv.Perm R) C2} {e e' : Equiv.Perm R}
    (h : Wa a e) (h' : Wa a' e') : Wa (a*a') (e*e') := by
  obtain ⟨L,M,b,rfl⟩ := wa_eta a
  obtain ⟨L',M',b',rfl⟩ := wa_eta a'
  rw [Wa_wk] at h h'
  have : wk L M (pos b)*wk L' M' (pos b') =
      wk (D := Equiv.Perm R) (L*if b then M' else L') (M*if b then L' else M') (pos (b ^^ b')) := by
    cases b
    · refine (GS.wk_mul_one L M L' M' (pos b')).trans ?_
      cases b' <;> rfl
    · refine (GS.wk_mul_fl L M L' M' (pos b')).trans ?_
      cases b'
      · rfl
      · rw [show (pos true : C2) = fl from rfl,GS.fl_mul_fl]; rfl
  rw [this,Wa_wk]
  intro i u
  show e (e' (cons i u)) = _
  rw [h',h]
  cases i <;> cases b <;> cases b' <;> rfl

lemma Wa_one : Wa 1 1 := by
  rw [GS.wk_one]
  exact (Wa_wk (b := false)).2 fun i u => by cases i <;> rfl

lemma Wa_inv {a : RegularWreathProduct (Equiv.Perm R) C2} {e : Equiv.Perm R} (h : Wa a e) :
    Wa a⁻¹ e⁻¹ := by
  obtain ⟨L,M,b,rfl⟩ := wa_eta a
  rw [Wa_wk] at h
  have : (wk L M (pos b))⁻¹ = wk (if b then M⁻¹ else L⁻¹) (if b then L⁻¹ else M⁻¹) (pos b) := by
    cases b
    · exact GS.wk_inv_one _ _
    · exact GS.wk_inv_fl _ _
  rw [this,Wa_wk]
  intro i u
  rw [Equiv.Perm.inv_eq_iff_eq,h]
  cases i <;> cases b <;>
    exact congrArg _ (Equiv.apply_symm_apply _ _).symm

/-- The free group on two letters acts on the columns. -/
def af : GS.F →* Equiv.Perm R := FreeGroup.lift eg

lemma af_of (c : Bool) : af (FreeGroup.of c) = eg c := FreeGroup.lift_apply_of

lemma af_wa (w : GS.F) : Wa (GS.wmap af (GS.psiW w)) (af w) := by
  induction w using FreeGroup.induction_on with
  | one => rw [map_one,map_one,map_one]; exact Wa_one
  | of c =>
    rw [af_of,show GS.psiW (FreeGroup.of c) = _ from FreeGroup.lift_apply_of,GS.wmap_wk,map_pow,
      map_pow,af_of,af_of]
    refine (Wa_wk (b := true)).2 fun i u => ?_
    rw [eg_cons]
    cases i <;> cases c <;> rfl
  | inv_of c h => rw [map_inv,map_inv,map_inv]; exact Wa_inv h
  | mul v w hv hw => rw [map_mul,map_mul,map_mul]; exact Wa_mul hv hw

lemma af_R (n : ℕ) : ∀ w ∈ GS.R, ∀ u, Agr n (af w u) u := by
  induction n with
  | zero => intro w _ u k hk; omega
  | succ n ih =>
    intro w hw u
    obtain ⟨h1,h2⟩ := GS.psiW_R hw
    obtain ⟨b,hb,h⟩ := af_wa w
    have b0 : b = false := by
      have h : (1 : C2) = pos b := h1.symm.trans hb
      cases b
      · rfl
      · exact absurd h (by decide)
    subst b0
    have := h (u 0) (tl u)
    rw [DZ.Ray.cons_tl,Bool.xor_false] at this
    rw [this]
    intro k hk
    cases k with
    | zero => rfl
    | succ k => exact ih _ (h2 (pos (u 0))) (tl u) k (by omega)

/-- G acts on the columns. -/
def ac : GS.G →* Equiv.Perm R := QuotientGroup.lift GS.R af fun w hw =>
  Equiv.ext fun u => DZ.Ray.eq_of_agr fun n => af_R n w hw u

lemma ac_mk (w : GS.F) : ac (w : GS.G) = af w := rfl
lemma ac_A : ac GS.gA = eg false := af_of _
lemma ac_B : ac GS.gB = eg true := af_of _

lemma ac_wa (g : GS.G) : Wa (GS.wmap ac (GS.secG g)) (ac g) := by
  obtain ⟨w,rfl⟩ := QuotientGroup.mk_surjective g
  exact af_wa w

lemma ac_GG (g : GS.G) : ac g ∈ GG := by
  obtain ⟨w,rfl⟩ := QuotientGroup.mk_surjective g
  show af w ∈ GG
  induction w using FreeGroup.induction_on with
  | one => rw [map_one]; exact one_mem _
  | of c => rw [af_of]; exact eg_GG c
  | inv_of c h => rw [map_inv]; exact inv_mem h
  | mul v w hv hw => rw [map_mul]; exact mul_mem hv hw

lemma ac_pair {g k k' : GS.G} (h : GS.secG g = wk k k' 1) (i : Bool) (u : R) :
    ac g (cons i u) = cons i (ac (if i then k' else k) u) := by
  have := ac_wa g
  rw [h,GS.wmap_wk] at this
  rw [(Wa_wk (b := false)).1 this,Bool.xor_false]
  cases i <;> rfl

lemma ac_x : ac GS.x = xK := by rw [GS.x,map_mul,map_inv,ac_A,ac_B,xK]
lemma ac_s : ac GS.s = sK := by rw [GS.s,map_mul,map_mul,map_inv,ac_A,ac_B,sK]
lemma ac_y : ac GS.y = yK := by rw [GS.y,map_mul,map_mul,ac_x,ac_s,y_eq]

/-- The signed word of x⁻¹y⁻¹xy. -/
def Sh : List (Bool×Bool) := [(false,false),(true,true)]++Sx++Sy'++[(false,true),(true,false)]

lemma sw_Sh : sw Sh = ac GS.fc := by
  have a : sw [(false,false),(true,true)] = yK := by show (1*lt _)*lt _ = _; rw [one_mul]; rfl
  have b : sw [(false,true),(true,false)] = xK⁻¹ := by
    show (1*lt _)*lt _ = _; rw [one_mul,xK,mul_inv_rev,inv_inv]; rfl
  rw [Sh,sw_app,sw_app,sw_app,a,b,sw_Sx,sw_Sy',GS.fc,map_mul,map_mul,map_mul,map_inv,map_inv,ac_x,
    ac_y]
  simp only [mul_assoc]

/-- The commutator of x and y moves every column (in one of the first four digits). -/
lemma h_moves (u : R) : ac GS.fc u ≠ u := by
  rw [← sw_Sh]
  refine test _ (fun _ => true) ?_ u rfl
  decide +kernel

/-- For every string v there is an element of K₀ which moves every column that begins with v and
fixes all others. -/
lemma local_h (m : ℕ) : ∀ v : R, ∃ g ∈ GS.K0, ∀ u, ac g u = u ↔ ¬ Agr m u v := by
  induction m with
  | zero => exact fun v => ⟨GS.fc,GS.fc_mem_K0,fun u => iff_of_false (h_moves u)
      fun q => q fun k hk => absurd hk (by omega)⟩
  | succ m ih =>
    intro v
    obtain ⟨k,hk,h⟩ := ih (tl v)
    obtain ⟨g,hg,e⟩ := GS.K0_prod (k := if v 0 then 1 else k) (k' := if v 0 then k else 1)
      (by split; exacts [one_mem _,hk]) (by split; exacts [hk,one_mem _])
    refine ⟨g,hg,fun u => ?_⟩
    rw [DZ.Ray.agr_succ]
    have p := ac_pair e (u 0) (tl u)
    rw [DZ.Ray.cons_tl] at p
    have q : ∀ w : R, cons (u 0) w = u ↔ w = tl u := fun w =>
      ⟨fun z => congrArg tl z,fun z => by rw [z,DZ.Ray.cons_tl]⟩
    rw [p,q]
    by_cases c : u 0 = v 0
    · have : (if u 0 then (if v 0 then k else 1) else if v 0 then 1 else k) = k := by
        rw [c]; cases v 0 <;> rfl
      rw [this,h]; simp [c]
    · have : (if u 0 then (if v 0 then k else 1) else if v 0 then 1 else k) = 1 := by
        cases a : u 0 <;> cases b : v 0 <;> first | rfl | exact absurd (a.trans b.symm) c
      rw [this,map_one]; simp [c]

/-- **Lemma 7**: every set of columns given by finitely many digits is Fix(g) for some g in G. -/
theorem lemma_seven (m : ℕ) (A : Set R) (h : ∀ u v, Agr m u v → (u ∈ A ↔ v ∈ A)) :
    ∃ g ∈ GG, Fz g = A := by
  classical
  -- one representative for every string of m digits
  let e : List Bool → R := fun t k => t.getD k false
  have ee : ∀ v : R, Agr m v (e (ρ m v)) := fun v k hk => by
    show v k = (ρ m v).getD k false
    rw [List.getD_eq_getElem _ _ (by rw [DZ.Ray.length_pre]; exact hk)]
    simp [DZ.Ray.pre]
  have main : ∀ l : List (List Bool), ∃ g ∈ GG, ∀ u, g u = u ↔
      ∀ t ∈ l, e t ∉ A → ¬ Agr m u (e t) := by
    intro l
    induction l with
    | nil => exact ⟨1,one_mem _,fun u => by simp⟩
    | cons t l ih =>
      obtain ⟨g,hg,k⟩ := ih
      by_cases q : e t ∈ A
      · exact ⟨g,hg,fun u => by rw [k]; simp [q]⟩
      · obtain ⟨b,-,hb⟩ := local_h m (e t)
        by_cases z : ∃ t' ∈ l, e t' ∉ A ∧ Agr m (e t) (e t')
        · obtain ⟨t',a1,a2,a3⟩ := z
          refine ⟨g,hg,fun u => ?_⟩
          rw [k,forall_mem_cons]
          exact ⟨fun w => ⟨fun _ r => w t' a1 a2 (r.trans a3),w⟩,fun w => w.2⟩
        · push Not at z
          refine ⟨g*ac b,mul_mem hg (ac_GG b),fun u => ?_⟩
          rw [forall_mem_cons,← k]
          show g (ac b u) = u ↔ _
          by_cases r : Agr m u (e t)
          · refine iff_of_false (fun w => ?_) (fun w => w.1 q r)
            have gA := GG_le hg
            have fu : g u = u := (k u).2 fun t' a1 a2 a3 => z t' a1 a2 (r.symm.trans a3)
            have : ac b u = u := g.injective (w.trans fu.symm)
            exact (hb u).1 this r
          · rw [(hb u).2 r]; exact ⟨fun w => ⟨fun _ => r,w⟩,fun w => w.2⟩
  obtain ⟨g,hg,k⟩ := main ((Finset.univ : Finset (Fin m → Bool)).toList.map ofFn)
  refine ⟨g,hg,Set.ext fun u => ?_⟩
  rw [mem_Fz,k]
  constructor
  · intro w
    by_contra q
    have a := ee u
    refine w (ρ m u) (mem_map.2 ⟨fun i => u i,Finset.mem_toList.2 (Finset.mem_univ _),rfl⟩) ?_ a
    exact fun z => q ((h _ _ a).2 z)
  · intro w t _ q r
    exact q ((h _ _ r).1 w)

/-! ### Theorem B(c) -/

/-- Every measurable set is close to one given by finitely many digits. -/
lemma digits {A : Set R} (hA : MeasurableSet A) {ε : ℝ} (e : 0 < ε) :
    ∃ (m : ℕ) (B : Set R), (∀ u v, Agr m u v → (u ∈ B ↔ v ∈ B)) ∧ fm.real (symmDiff A B) < ε := by
  obtain ⟨U,hU,-,k⟩ := hA.exists_isOpen_symmDiff_lt (μ := fm) (measure_ne_top _ _)
    (ENNReal.ofReal_pos.2 (half_pos e)).ne'
  obtain ⟨V,hV,mV,rfl⟩ := DZ.Ray.open_exhaust hU
  have t := tendsto_measure_iUnion_atTop (μ := fm) mV
  have t := (ENNReal.tendsto_toReal (measure_ne_top fm _)).comp t
  obtain ⟨m,hm⟩ := (t.eventually (lt_mem_nhds
    (show fm.real (⋃ m, V m)-ε/2 < (fm (⋃ m, V m)).toReal by rw [measureReal_def]; linarith))).exists
  have hm : fm.real (⋃ m, V m)-ε/2 < fm.real (V m) := hm
  refine ⟨m,V m,fun u v h => DZ.Ray.mem_Fil.1 (hV m) u v h,?_⟩
  have a := measureReal_symmDiff_le (μ := fm) (s := A) (t := ⋃ m, V m) (V m)
  have b : fm.real (symmDiff A (⋃ m, V m)) < ε/2 := by
    rw [symmDiff_comm]
    exact (ENNReal.toReal_lt_of_lt_ofReal k)
  have c : fm.real (symmDiff (⋃ m, V m) (V m)) = fm.real (⋃ m, V m)-fm.real (V m) := by
    have s : V m ⊆ ⋃ m, V m := subset_iUnion V m
    have : symmDiff (⋃ m, V m) (V m) = (⋃ m, V m) \ V m := by
      rw [Set.symmDiff_def,sdiff_eq_empty.2 s,union_empty]
    rw [this,measureReal_sdiff s (DZ.Ray.Fil.le _ _ (hV m))]
  linarith

/-- **Theorem B(c)**: if (E) fails, every measurable set of columns is, up to any ε > 0, the set of
columns that one word fixes. -/
theorem theorem_B_c (h : ¬ EE) {A : Set R} (hA : MeasurableSet A) {ε : ℝ} (e : 0 < ε) :
    ∃ V : List Bool, V ≠ [] ∧ fm.real (symmDiff (Fz (gw V)) A) < ε := by
  obtain ⟨m,B,hB,d⟩ := digits hA (half_pos e)
  obtain ⟨g,hg,rfl⟩ := lemma_seven m B hB
  obtain ⟨W,hW,k⟩ := lemma_six' h hg (half_pos e)
  refine ⟨W,hW,?_⟩
  have a : fm.real (symmDiff (Fz (gw W)) (Fz g)) ≤ dd (gw W) g := by
    refine measureReal_mono (h := ?_) (measure_ne_top _ _)
    rintro u (⟨p,q⟩ | ⟨p,q⟩)
    · exact fun z => q (z.symm.trans p)
    · exact fun z => q (z.trans p)
  have b := measureReal_symmDiff_le (μ := fm) (s := Fz (gw W)) (t := Fz g) A
  rw [symmDiff_comm (Fz g) A] at b
  linarith

/-- Every dyadic number in [0,1] is the measure of a measurable set. -/
lemma dyadic (n : ℕ) : ∀ j : ℕ, j ≤ 2^n → ∃ A : Set R, MeasurableSet A ∧ fm.real A = (j:ℝ)/2^n := by
  induction n with
  | zero =>
    intro j hj
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (by simpa using hj) with rfl | rfl
    · exact ⟨∅,MeasurableSet.empty,by simp⟩
    · exact ⟨univ,MeasurableSet.univ,by simp⟩
  | succ n ih =>
    intro j hj
    have mt : Measurable (tl : R → R) := Measurable.of_eval fun i => measurable_pi_apply (i+1)
    have m0 : MeasurableSet {u : R | u 0 = false} := measurable_pi_apply 0 (measurableSet_singleton _)
    rw [pow_succ] at hj
    by_cases c : j ≤ 2^n
    · obtain ⟨A,hA,k⟩ := ih j c
      have mB := m0.inter (mt hA)
      refine ⟨_,mB,?_⟩
      have a : cons false ⁻¹' ({u : R | u 0 = false} ∩ tl ⁻¹' A) = A :=
        Set.ext fun u => ⟨fun h => h.2,fun h => ⟨rfl,h⟩⟩
      have b : cons true ⁻¹' ({u : R | u 0 = false} ∩ tl ⁻¹' A) = ∅ :=
        eq_empty_of_forall_notMem fun u h => Bool.noConfusion (show true = false from h.1)
      rw [fm_real_half mB,a,b,k,measureReal_empty,pow_succ]; ring
    · obtain ⟨A,hA,k⟩ := ih (j-2^n) (by omega)
      have mB := m0.union (mt hA)
      refine ⟨_,mB,?_⟩
      have a : cons false ⁻¹' ({u : R | u 0 = false} ∪ tl ⁻¹' A) = univ :=
        eq_univ_of_forall fun u => Or.inl rfl
      have b : cons true ⁻¹' ({u : R | u 0 = false} ∪ tl ⁻¹' A) = A :=
        Set.ext fun u => ⟨fun h => h.resolve_left fun q =>
          Bool.noConfusion (show true = false from q),Or.inr⟩
      rw [fm_real_half mB,a,b,k,probReal_univ,Nat.cast_sub (by omega),pow_succ]
      push_cast
      field_simp
      ring

/-- **Theorem B(c)**: if (E) fails, the values f(V) are dense in [0,1]. -/
theorem values_dense (h : ¬ EE) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {ε : ℝ} (e : 0 < ε) :
    ∃ V : List Bool, V ≠ [] ∧ |ff V-p| < ε := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (half_pos e) (show (1/2:ℝ) < 1 by norm_num)
  have q : (0:ℝ) < 2^n := by positivity
  have a := Nat.floor_le (show 0 ≤ p*2^n by positivity)
  have b := Nat.lt_floor_add_one (p*2^n)
  obtain ⟨A,hA,k⟩ := dyadic n ⌊p*2^n⌋₊ (Nat.floor_le_of_le (by
    push_cast; exact mul_le_of_le_one_left q.le h1))
  obtain ⟨V,hV,d⟩ := theorem_B_c h hA (half_pos e)
  refine ⟨V,hV,?_⟩
  have c : |ff V-fm.real A| ≤ fm.real (symmDiff (Fz (gw V)) A) :=
    abs_measureReal_sub_le_measureReal_symmDiff (Fz_meas (gw_Au V)).nullMeasurableSet
      hA.nullMeasurableSet
  have x : fm.real A ≤ p := by rw [k,div_le_iff₀ q]; exact a
  have y : p-(1/2)^n < fm.real A := by
    rw [k,lt_div_iff₀ q,sub_mul,← mul_pow]; norm_num; linarith
  rw [abs_lt]; constructor <;> have := abs_le.1 c <;> linarith [this.1,this.2]
end Kol.Fx
#print axioms Kol.Fx.lemma_seven
#print axioms Kol.Fx.theorem_B_c
#print axioms Kol.Fx.values_dense
