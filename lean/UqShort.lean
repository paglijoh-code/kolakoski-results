import UqOne

/-!
# structure/unique-or-repeated, Theorem 5: short windows

A return is a pair of different sites with the same letter and the same column. Its window is the largest
interval of shifts around 0 on which the letters at the two sites agree; the return is short if the window has
at most two letters. `lift`: at an interior site of the window the parents form a return, at a smaller distance.
* `theorem_five_a`: for a row with law ν and an independent fair column, almost surely site 0 is in no return if
  and only if almost surely it is in no short return.
* `theorem_five_b`: in Case R, with positive Q-probability one of the seven sites at distance at most 3 is in a
  short return.
-/

namespace Kol.Uq
open MeasureTheory Set TT Dk FG Filter Topology
open TZ hiding lt
open DZ.Ray (R cons fm)
open scoped ENNReal

/-- Site 0 and site j form a return. -/
def Rtn (z : Z) (j : ℤ) : Prop := j ≠ 0 ∧ ty (mv j z) = ty z
/-- The window of the sites 0 and j. -/
def Win (z : Z) (j : ℤ) : Set ℤ := {k | ∀ l ∈ uIcc 0 k, z.1 l = z.1 (j+l)}
/-- Site 0 lies in a return. -/
def InR (z : Z) : Prop := ∃ j, Rtn z j
/-- Site 0 lies in a return whose window has at most two letters. -/
def InS (z : Z) : Prop := ∃ j, Rtn z j ∧ (Win z j).encard ≤ 2

lemma pair_le {a b : ℤ} : ({a,b} : Set ℤ).encard ≤ 2 :=
  (encard_insert_le _ _).trans (by rw [encard_singleton]; norm_num)

lemma vb (b : Bool) : 1 ≤ (val b : ℤ) ∧ (val b : ℤ) ≤ 2 := by cases b <;> decide
lemma vf {b : Bool} (h : (val b : ℤ) ≤ 1) : b = false := by
  cases b
  · rfl
  · exact absurd h (by decide)

lemma Rtn.zero {z : Z} {j : ℤ} (h : Rtn z j) : z.1 0 = z.1 j := by
  have := congrArg Prod.fst h.2
  simpa [ty,mv] using this.symm

/-- A window has at most two letters exactly if it contains no three consecutive shifts around 0. -/
lemma short_iff {z : Z} {j : ℤ} (h : Rtn z j) : (Win z j).encard ≤ 2 ↔
    ¬(z.1 (-1) = z.1 (j-1) ∧ z.1 1 = z.1 (j+1)) ∧ ¬(z.1 1 = z.1 (j+1) ∧ z.1 2 = z.1 (j+2)) ∧
      ¬(z.1 (-1) = z.1 (j-1) ∧ z.1 (-2) = z.1 (j-2)) := by
  have h0 := h.zero
  have three {a b c : ℤ} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (s : ({a,b,c} : Set ℤ) ⊆ Win z j) :
      ¬(Win z j).encard ≤ 2 := by
    intro q
    have := (encard_le_encard s).trans q
    rw [encard_eq_three.2 ⟨a,b,c,ab,ac,bc,rfl⟩] at this
    exact absurd this (by decide)
  constructor
  · intro q
    refine ⟨fun g => ?_,fun g => ?_,fun g => ?_⟩
    · refine three (a := -1) (b := 0) (c := 1) (by omega) (by omega) (by omega) ?_ q
      rintro k (rfl | rfl | rfl) l hl <;> rw [mem_uIcc] at hl
      · obtain rfl | rfl : l = 0 ∨ l = -1 := by omega
        · simpa using h0
        · exact g.1
      · obtain rfl : l = 0 := by omega
        simpa using h0
      · obtain rfl | rfl : l = 0 ∨ l = 1 := by omega
        · simpa using h0
        · exact g.2
    · refine three (a := 0) (b := 1) (c := 2) (by omega) (by omega) (by omega) ?_ q
      rintro k (rfl | rfl | rfl) l hl <;> rw [mem_uIcc] at hl <;>
        obtain rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 := by omega
      all_goals first | exact g.1 | exact g.2 | simpa using h0
    · refine three (a := 0) (b := -1) (c := -2) (by omega) (by omega) (by omega) ?_ q
      rintro k (rfl | rfl | rfl) l hl <;> rw [mem_uIcc] at hl <;>
        obtain rfl | rfl | rfl : l = 0 ∨ l = -1 ∨ l = -2 := by omega
      all_goals first | exact g.1 | exact g.2 | simpa using h0
  · rintro ⟨a,b,c⟩
    have p {k : ℤ} (hk : k ∈ Win z j) : -1 ≤ k ∧ k ≤ 1 := by
      constructor
      · by_contra q
        exact c ⟨hk (-1) (mem_uIcc.2 (by omega)),hk (-2) (mem_uIcc.2 (by omega))⟩
      · by_contra q
        exact b ⟨hk 1 (mem_uIcc.2 (by omega)),hk 2 (mem_uIcc.2 (by omega))⟩
    by_cases o : (1:ℤ) ∈ Win z j
    · have s : Win z j ⊆ {0,1} := fun k hk => by
        have := p hk
        rcases (by omega : k = -1 ∨ k = 0 ∨ k = 1) with rfl | rfl | rfl
        · exact absurd ⟨hk (-1) (mem_uIcc.2 (by omega)),o 1 (mem_uIcc.2 (by omega))⟩ a
        · simp
        · simp
      exact (encard_le_encard s).trans pair_le
    · have s : Win z j ⊆ {0,-1} := fun k hk => by
        have := p hk
        rcases (by omega : k = -1 ∨ k = 0 ∨ k = 1) with rfl | rfl | rfl
        · simp
        · simp
        · exact absurd hk o
      exact (encard_le_encard s).trans pair_le

/-! ### Lifting -/

lemma DD_rs {x : ℤ → Bool} (hx : NoTri x) (k : ℤ) : rs (hd x) (k+1) = rs (hd x) k+(val (DD x k):ℤ) :=
  rs_succ_eq (noTri_hd hx) (isRS_hd hx) k

/-- At an interior site of the window the parents form a return, at a smaller distance. -/
theorem lift {z : Z} (hz : z.1 ∈ Xs) {j : ℤ} (h : Rtn z j) (l : z.1 (-1) = z.1 (j-1)) (r : z.1 1 = z.1 (j+1)) :
    ∃ k, Rtn (up z) k ∧ k.natAbs < j.natAbs := by
  obtain ⟨x,s⟩ := z
  have hx : NoTri x := noTri_of_mem_Xs hz
  have h0 : x 0 = x j := h.zero
  have l : x (-1) = x (j-1) := l
  have r : x 1 = x (j+1) := r
  have dg : dig (zsh j x) = dig x := by
    have a : zsh j x (-1) = x (-1) := by rw [zsh_apply,l]; congr 1; ring
    have b : zsh j x 0 = x 0 := by rw [zsh_apply,h0,zero_add]
    have c : zsh j x 1 = x 1 := by rw [zsh_apply,r]; congr 1; ring
    simp only [dig,a,b,c]
  obtain ⟨k,hk⟩ := exists_inRun hx j
  have e := up_mv hx s hk
  have t : ty (mv k (up (x,s))) = ty (up (x,s)) := by
    rw [← e]; exact ty_up (hx.zsh j) hx h.2 dg
  have sj := hk.st_eq hx
  have ss : st (zsh j x) = st x := by
    have := (dig_eq_two_iff (x := zsh j x)).symm.trans ((by rw [dg] : dig (zsh j x) = 2 ↔ dig x = 2).trans dig_eq_two_iff)
    rcases st_cases x with a | a <;> rcases st_cases (zsh j x) with b | b <;> omega
  have jr : j = rs (hd x) k := by omega
  have k0 : k ≠ 0 := by rintro rfl; exact h.1 (by rw [jr,rs_zero])
  have ev : k.bodd = false := by
    have := hk.letter hx
    rw [← h0] at this
    revert this; cases x 0 <;> cases k.bodd <;> decide
  have hD : NoTri (DD x) := noTri_of_mem_Xs (DD_mem_Xs hz)
  have pk : DD x k = DD x 0 := (Rtn.zero (z := up (x,s)) ⟨k0,t⟩).symm
  have k1 : k ≠ 1 ∧ k ≠ -1 := ⟨by rintro rfl; exact absurd ev (by decide),by rintro rfl; exact absurd ev (by decide)⟩
  have mo := strictMono_rs (noTri_hd hx) (isRS_hd hx)
  have z0 := rs_zero (hd x)
  have up1 (n : ℕ) (a : ℤ) : (n:ℤ) ≤ rs (hd x) (a+n)-rs (hd x) a := by
    induction n with
    | zero => simp
    | succ n ih =>
      have := DD_rs hx (a+n)
      have v := vb (DD x (a+n))
      rw [show a+((n+1:ℕ):ℤ) = a+n+1 by push_cast; ring]; omega
  have no (b : ℤ) (a0 : DD x b = false) (a1 : DD x (b+1) = false) (a2 : DD x (b+2) = false) : False :=
    hD b ⟨a0.trans a1.symm,a1.trans a2.symm⟩
  refine ⟨k,⟨k0,t⟩,?_⟩
  by_contra q
  rcases lt_or_gt_of_ne k0 with g | g
  · have s1 := DD_rs hx (-1); have s2 := DD_rs hx (-2); have s3 := DD_rs hx (-3)
    rw [show (-1:ℤ)+1 = 0 by ring] at s1
    rw [show (-2:ℤ)+1 = -1 by ring] at s2
    rw [show (-3:ℤ)+1 = -2 by ring] at s3
    have v1 := vb (DD x (-1)); have v2 := vb (DD x (-2)); have v3 := vb (DD x (-3))
    rcases eq_or_ne k (-2) with rfl | g2
    · exact no (-2) (vf (by omega)) (by rw [show (-2:ℤ)+1 = -1 by ring]; exact vf (by omega))
        (by rw [show (-2:ℤ)+2 = 0 by ring,← pk]; exact vf (by omega))
    · have u := up1 (-3-k).toNat k
      rw [show k+((-3-k).toNat:ℤ) = -3 by omega] at u
      exact no (-3) (vf (by omega)) (by rw [show (-3:ℤ)+1 = -2 by ring]; exact vf (by omega))
        (by rw [show (-3:ℤ)+2 = -1 by ring]; exact vf (by omega))
  · have s1 := DD_rs hx 0; have s2 := DD_rs hx 1; have s3 := DD_rs hx 2
    rw [show (0:ℤ)+1 = 1 by ring] at s1
    rw [show (1:ℤ)+1 = 2 by ring] at s2
    rw [show (2:ℤ)+1 = 3 by ring] at s3
    have v1 := vb (DD x 0); have v2 := vb (DD x 1); have v3 := vb (DD x 2)
    rcases eq_or_ne k 2 with rfl | g2
    · exact no 0 (vf (by omega)) (by rw [show (0:ℤ)+1 = 1 by ring]; exact vf (by omega))
        (by rw [show (0:ℤ)+2 = 2 by ring,pk]; exact vf (by omega))
    · have u := up1 (k-3).toNat 3
      rw [show (3:ℤ)+((k-3).toNat:ℤ) = k by omega] at u
      exact no 0 (vf (by omega)) (by rw [show (0:ℤ)+1 = 1 by ring]; exact vf (by omega))
        (by rw [show (0:ℤ)+2 = 2 by ring]; exact vf (by omega))

/-- Inside the window a return stays a return. -/
lemma Rtn.mv {z : Z} {j : ℤ} (h : Rtn z j) {a : ℤ} (c : cr z.1 a = cr (zsh j z.1) a) (e : z.1 a = z.1 (j+a)) :
    Rtn (mv a z) j := by
  refine ⟨h.1,?_⟩
  have s : cr z.1 j z.2 = z.2 := congrArg Prod.snd h.2
  rw [mv_mv]
  refine Prod.ext ?_ ?_
  · show z.1 (0+(a+j)) = z.1 (0+a)
    rw [zero_add,zero_add,e,add_comm a j]
  · show cr z.1 (a+j) z.2 = cr z.1 a z.2
    rw [add_comm a j,cr_add,Equiv.Perm.mul_apply,s,c]

lemma cr_neg_one (x : ℤ → Bool) : cr x (-1) = (Ca.eg (x (-1)))⁻¹ := by
  have := cr_succ x (-1)
  rw [show (-1:ℤ)+1 = 0 by ring,cr_zero] at this
  exact eq_inv_of_mul_eq_one_right this.symm

lemma Rtn.right {z : Z} {j : ℤ} (h : Rtn z j) (e : z.1 1 = z.1 (j+1)) : Rtn (Uq.mv 1 z) j :=
  h.mv (by rw [cr_one,cr_one,zsh_apply,zero_add,h.zero]) e

lemma Rtn.left {z : Z} {j : ℤ} (h : Rtn z j) (e : z.1 (-1) = z.1 (j-1)) : Rtn (Uq.mv (-1) z) j :=
  h.mv (by rw [cr_neg_one,cr_neg_one,zsh_apply,e,show -1+j = j-1 by ring]) e

/-- One step: a return is short, or after a move by at most one place its parents form a return, at a
smaller distance. -/
lemma step_up {z : Z} (hz : z.1 ∈ Xs) {j : ℤ} (h : Rtn z j) :
    (Win z j).encard ≤ 2 ∨ ∃ a : ℤ, (a = 0 ∨ a = 1 ∨ a = -1) ∧ ∃ k, Rtn (up (Uq.mv a z)) k ∧ k.natAbs < j.natAbs := by
  rw [short_iff h]
  by_cases a : z.1 (-1) = z.1 (j-1) ∧ z.1 1 = z.1 (j+1)
  · right; exact ⟨0,Or.inl rfl,by rw [mv_zero]; exact lift hz h a.1 a.2⟩
  by_cases b : z.1 1 = z.1 (j+1) ∧ z.1 2 = z.1 (j+2)
  · right
    refine ⟨1,Or.inr (Or.inl rfl),lift (zsh_mem_Xs hz 1) (h.right b.1) ?_ ?_⟩
    · show z.1 (-1+1) = z.1 (j-1+1)
      rw [show (-1:ℤ)+1 = 0 by ring,sub_add_cancel]; exact h.zero
    · show z.1 (1+1) = z.1 (j+1+1)
      rw [show (1:ℤ)+1 = 2 by ring,show j+1+1 = j+2 by ring]; exact b.2
  by_cases c : z.1 (-1) = z.1 (j-1) ∧ z.1 (-2) = z.1 (j-2)
  · right
    refine ⟨-1,Or.inr (Or.inr rfl),lift (zsh_mem_Xs hz (-1)) (h.left c.1) ?_ ?_⟩
    · show z.1 (-1+(-1)) = z.1 (j-1+(-1))
      rw [show (-1:ℤ)+(-1) = -2 by ring,show j-1+(-1) = j-2 by ring]; exact c.2
    · show z.1 (1+(-1)) = z.1 (j+1+(-1))
      rw [show (1:ℤ)+(-1) = 0 by ring,add_neg_cancel_right]; exact h.zero
  · exact Or.inl ⟨a,b,c⟩

/-! ### Part (a) -/

/-- Sites from which m moves (none, left, right, up, up after a move) lead to a short return. -/
def Led : ℕ → Set Z
  | 0 => {z | InS z}
  | m+1 => Led m ∪ ⋃ a : ℤ, Uq.mv a ⁻¹' (up ⁻¹' Led m)

lemma led {z : Z} (hz : z.1 ∈ Xs) {j : ℤ} (h : Rtn z j) : ∃ m, z ∈ Led m := by
  induction hn : j.natAbs using Nat.strong_induction_on generalizing z j with
  | _ n ih =>
    rcases step_up hz h with s | ⟨a,-,k,r,l⟩
    · exact ⟨0,j,h,s⟩
    · obtain ⟨m,hm⟩ := ih k.natAbs (hn ▸ l) (up_X (zsh_mem_Xs hz a)) r rfl
      exact ⟨m+1,Or.inr (mem_iUnion.2 ⟨a,hm⟩)⟩

lemma cr_Au' (x : ℤ → Bool) : ∀ k : ℤ, cr x k ∈ Fx.Au
  | Int.ofNat _ => Fx.GG_le (Fx.gw_GG _)
  | Int.negSucc _ => inv_mem (Fx.GG_le (Fx.gw_GG _))

/-- Moving along the row preserves ν with an independent fair column. -/
lemma mv_mp (a : ℤ) : MeasurePreserving (Uq.mv a) (nu.prod fm) (nu.prod fm) :=
  (mp_zsh nu_mem a).skew_product (g := fun x s => cr x a s) (measurable_snd.comp (measurable_mv a))
    (.of_forall fun x => (Fx.Au_mp (cr_Au' x a)).map_eq)

lemma sp_ac (d : Fin 3) (b : Bool) : fm.map (sp d b) ≪ fm := by
  refine Measure.AbsolutelyContinuous.mk fun A hA h => ?_
  rw [Measure.map_apply (measurable_sp d b) hA]
  have e : sp d b ⁻¹' A = ((ad d b)⁻¹ : Equiv.Perm R) ⁻¹' (cons b ⁻¹' A) := rfl
  have mc := Ct.measurable_cons b hA
  rw [e,(Fx.Au_mp (inv_mem (ad_Au d b))).measure_preimage mc.nullMeasurableSet]
  have r := Fx.fm_real_half hA
  rw [(measureReal_eq_zero_iff (measure_ne_top _ _)).2 h] at r
  have p : 0 ≤ fm.real (cons false ⁻¹' A) := measureReal_nonneg
  have q : 0 ≤ fm.real (cons true ⁻¹' A) := measureReal_nonneg
  refine (measureReal_eq_zero_iff (measure_ne_top _ _)).1 ?_
  cases b <;> linarith

/-- Moving up: preimages of null sets are null. -/
lemma up_null {N : Set Z} (h : (nu.prod fm) N = 0) : (nu.prod fm) (up ⁻¹' N) = 0 := by
  set M := toMeasurable (nu.prod fm) N
  have hM : (nu.prod fm) M = 0 := (measure_toMeasurable N).trans h
  have mM : MeasurableSet M := measurableSet_toMeasurable _ _
  have s : up ⁻¹' N ⊆ ⋃ d : Fin 3, ⋃ b : Bool, Prod.map DD (sp d b) ⁻¹' M := by
    intro z hz
    have hz := subset_toMeasurable (nu.prod fm) N hz
    rw [up_eq] at hz
    exact mem_iUnion.2 ⟨_,mem_iUnion.2 ⟨_,hz⟩⟩
  refine measure_mono_null s (measure_iUnion_null fun d => measure_iUnion_null fun b => ?_)
  have ac : np ≪ nu := Measure.AbsolutelyContinuous.mk fun A hA q => (np_null hA).2 q
  rw [← Measure.map_apply (measurable_DD.prodMap (measurable_sp d b)) mM,
    ← Measure.map_prod_map nu fm measurable_DD (measurable_sp d b)]
  exact (ac.prod (sp_ac d b)) hM

/-- **Theorem 5(a).** -/
theorem theorem_five_a : (∀ᵐ z ∂nu.prod fm, ¬InR z) ↔ ∀ᵐ z ∂nu.prod fm, ¬InS z := by
  constructor
  · intro h; filter_upwards [h] with z a ⟨j,b,_⟩; exact a ⟨j,b⟩
  · intro h
    have nl (m : ℕ) : (nu.prod fm) (Led m) = 0 := by
      induction m with
      | zero => exact measure_eq_zero_iff_ae_notMem.2 h
      | succ m ih =>
        refine measure_union_null ih (measure_iUnion_null fun a => ?_)
        exact (mv_mp a).quasiMeasurePreserving.preimage_null (up_null ih)
    have x := Measure.quasiMeasurePreserving_fst (μ := nu) (ν := fm) |>.ae (ae_Xs nu_mem)
    filter_upwards [x,ae_all_iff.2 fun m => measure_eq_zero_iff_ae_notMem.1 (nl m)] with z hz a ⟨j,b⟩
    obtain ⟨m,hm⟩ := led hz b
    exact a m hm

/-! ### Part (b) -/

/-- Being in a short return is a measurable event. -/
lemma meas_InS : MeasurableSet {z : Z | InS z} := by
  have c (k : ℤ) : Measurable fun z : Z => z.1 k := (measurable_pi_apply k).comp measurable_fst
  have q (k l : ℤ) : MeasurableSet {z : Z | z.1 k = z.1 l} := measurableSet_eq_fun (c k) (c l)
  have e : {z : Z | InS z} = ⋃ j : ℤ, {z | Rtn z j} ∩
      (({z : Z | z.1 (-1) = z.1 (j-1)} ∩ {z | z.1 1 = z.1 (j+1)})ᶜ ∩
      (({z : Z | z.1 1 = z.1 (j+1)} ∩ {z | z.1 2 = z.1 (j+2)})ᶜ ∩
      ({z : Z | z.1 (-1) = z.1 (j-1)} ∩ {z | z.1 (-2) = z.1 (j-2)})ᶜ)) := by
    ext z
    simp only [mem_iUnion,mem_inter_iff,mem_compl_iff,Set.mem_ofPred_eq,InS]
    exact exists_congr fun j => and_congr_right fun h => short_iff h
  rw [e]
  refine .iUnion fun j => MeasurableSet.inter ?_ (((q _ _).inter (q _ _)).compl.inter
    (((q _ _).inter (q _ _)).compl.inter ((q _ _).inter (q _ _)).compl))
  exact (MeasurableSet.const (j ≠ 0)).inter (measurableSet_eq_fun (measurable_ty.comp (measurable_mv j)) measurable_ty)

/-- After a lift the distance to the ancestor of site 0 is again at most 3. -/
lemma near {x : ℤ → Bool} (hx : x ∈ Xs) {e i : ℤ} (h : InRun x e i) (e1 : -4 ≤ e) (e2 : e ≤ 4) : -3 ≤ i ∧ i ≤ 3 := by
  have nx := noTri_of_mem_Xs hx
  have hD : NoTri (DD x) := noTri_of_mem_Xs (DD_mem_Xs hx)
  have mo := (strictMono_rs (noTri_hd nx) (isRS_hd nx)).monotone
  have z0 := rs_zero (hd x)
  have no (b : ℤ) (a0 : DD x b = false) (a1 : DD x (b+1) = false) (a2 : DD x (b+2) = false) : False :=
    hD b ⟨a0.trans a1.symm,a1.trans a2.symm⟩
  obtain ⟨p,q⟩ := h
  constructor
  · by_contra g
    have m : rs (hd x) (i+1) ≤ rs (hd x) (-3) := mo (by omega)
    have s1 := DD_rs nx (-1); have s2 := DD_rs nx (-2); have s3 := DD_rs nx (-3)
    rw [show (-1:ℤ)+1 = 0 by ring] at s1
    rw [show (-2:ℤ)+1 = -1 by ring] at s2
    rw [show (-3:ℤ)+1 = -2 by ring] at s3
    have v1 := vb (DD x (-1)); have v2 := vb (DD x (-2)); have v3 := vb (DD x (-3))
    have st0 : st x ≤ 0 := by rcases st_cases x with a | a <;> omega
    exact no (-3) (vf (by omega)) (by rw [show (-3:ℤ)+1 = -2 by ring]; exact vf (by omega)) (by rw [show (-3:ℤ)+2 = -1 by ring]; exact vf (by omega))
  · by_contra g
    have m : rs (hd x) 4 ≤ rs (hd x) i := mo (by omega)
    have s0 := DD_rs nx 0; have s1 := DD_rs nx 1; have s2 := DD_rs nx 2; have s3 := DD_rs nx 3
    rw [show (0:ℤ)+1 = 1 by ring] at s0
    rw [show (1:ℤ)+1 = 2 by ring] at s1
    rw [show (2:ℤ)+1 = 3 by ring] at s2
    rw [show (3:ℤ)+1 = 4 by ring] at s3
    have v0 := vb (DD x 0); have v1 := vb (DD x 1); have v2 := vb (DD x 2); have v3 := vb (DD x 3)
    have f : st x = 0 ∨ st x = -1 ∧ DD x 0 = true := by
      rcases st_cases x with a | a
      · refine Or.inr ⟨a.1,?_⟩
        rw [DD_zero nx,dig_eq_two_iff.2 a.1]; decide
      · exact Or.inl a.1
    have w : 1 ≤ rs (hd x) 1+st x := by
      rcases f with f | ⟨f,g'⟩
      · omega
      · rw [g'] at s0; simp only [val_true] at s0; omega
    exact no 1 (vf (by omega)) (by rw [show (1:ℤ)+1 = 2 by ring]; exact vf (by omega)) (by rw [show (1:ℤ)+2 = 3 by ring]; exact vf (by omega))

/-- The process of the note started near site 0 ends at a short return near the ancestor of site 0. -/
lemma climb {z : Z} (hz : z.1 ∈ Xs) {e j : ℤ} (e1 : -3 ≤ e) (e2 : e ≤ 3) (h : Rtn (Uq.mv e z) j) :
    ∃ m : ℕ, ∃ e' : ℤ, -3 ≤ e' ∧ e' ≤ 3 ∧ InS (Uq.mv e' (up^[m] z)) := by
  induction hn : j.natAbs using Nat.strong_induction_on generalizing z e j with
  | _ n ih =>
    rcases step_up (zsh_mem_Xs hz e) h with s | ⟨a,ha,k,r,l⟩
    · exact ⟨0,e,e1,e2,j,h,s⟩
    · obtain ⟨x,s⟩ := z
      obtain ⟨i,hi⟩ := exists_inRun (noTri_of_mem_Xs hz) (e+a)
      rw [mv_mv,up_mv (noTri_of_mem_Xs hz) s hi] at r
      have b := near hz hi (by omega) (by omega)
      obtain ⟨m,e',c1,c2,c3⟩ := ih k.natAbs (hn ▸ l) (up_X hz) b.1 b.2 r rfl
      exact ⟨m+1,e',c1,c2,by rw [Function.iterate_succ_apply]; exact c3⟩

/-- **Theorem 5(b).** In Case R, with positive Q-probability at least one of the seven sites at distance at
most 3 from site 0 lies in a short return. -/
theorem theorem_five_b (r : CR) : 0 < Q {w | ∃ e : ℤ, -3 ≤ e ∧ e ≤ 3 ∧ InS (Uq.mv e (pt w))} := by
  refine pos_iff_ne_zero.2 fun h => ?_
  have a := ae_all_iff.2 fun m => (T_mp.iterate m).quasiMeasurePreserving.ae (measure_eq_zero_iff_ae_notMem.1 h)
  obtain ⟨w,a,b,c⟩ := (a.and (r.and ok_ae)).exists
  obtain ⟨j,p,q⟩ := (b 0).1
  have t : Rtn (Uq.mv 0 (pt w)) j := by rw [mv_zero]; exact ⟨by simp at p; omega,q⟩
  obtain ⟨m,e,e1,e2,s⟩ := climb (z := pt w) c.1 (by omega) (by omega) t
  exact a m ⟨e,e1,e2,by rw [c.pt]; exact s⟩

lemma meas_near : MeasurableSet {w | ∃ e : ℤ, -3 ≤ e ∧ e ≤ 3 ∧ InS (Uq.mv e (pt w))} := by
  have : {w | ∃ e : ℤ, -3 ≤ e ∧ e ≤ 3 ∧ InS (Uq.mv e (pt w))} =
      ⋃ e : ℤ, {w | -3 ≤ e ∧ e ≤ 3} ∩ (fun w => Uq.mv e (pt w)) ⁻¹' {z | InS z} := by
    ext w; simp only [mem_iUnion,mem_inter_iff,Set.mem_ofPred_eq,mem_preimage,and_assoc]
  rw [this]
  exact .iUnion fun e => (MeasurableSet.const _).inter (((measurable_mv e).comp measurable_pt) meas_InS)

end Kol.Uq
