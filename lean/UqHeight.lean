import UqExch
import KolakoskiCore.FGKey
import KolakoskiCore.FGRow
import AerFair

/-!
# structure/unique-or-repeated, Theorem 3: the heights of the first copies

* `lemma_three`: finitely many words fix no column beginning with a suitable string.
* `Jr r`: the r-cell of site 0 contains a second site of the type of site 0. `Br h w`: the word w lies in a
  tile of height h. `Bt h`: the next copy on the right exists, and the word from site 0 to it lies in a tile
  of height h.
* `step A r`: the probability that r is the first index with A r. `lam = step Jr`, `beta = step Bt`.
* `theorem_three_a`, `theorem_three_b`, and the remark `one_mismatch`.
-/

namespace Kol.Uq
open MeasureTheory Set TT Dk FG Filter Topology
open TZ hiding lt
open DZ.Ray (R Agr Cy cons agr_succ fm)
open Kol.Fx (gw no_cylinder)
open scoped Kol.Ca

/-! ### Lemma 3 -/

lemma gw_Au (V : List Bool) : gw V ∈ Fx.Au := Fx.GG_le (Fx.gw_GG V)

/-- **Lemma 3**, prolonging a given string. -/
theorem lemma_three (l : List (List Bool)) (h : ∀ V ∈ l, V ≠ []) (m : ℕ) (v : R) :
    ∃ n ≥ m, ∃ p : R, Agr m p v ∧ ∀ V ∈ l, ∀ s, Agr n s p → gw V s ≠ s := by
  induction l generalizing m v with
  | nil => exact ⟨m,le_rfl,v,DZ.Ray.Agr.rfl',by simp⟩
  | cons V l ih =>
    obtain ⟨s,a,b⟩ := not_subset.1 (no_cylinder (h V (by simp)) m v)
    have b : gw V s ≠ s := b
    obtain ⟨k,hk⟩ : ∃ k, gw V s k ≠ s k := by
      by_contra q; push Not at q; exact b (funext q)
    obtain ⟨n,hn,p,c,d⟩ := ih (fun W hW => h W (by simp [hW])) (max m (k+1)) s
    refine ⟨n,(le_max_left _ _).trans hn,p,(c.mono (le_max_left _ _)).trans (DZ.Ray.mem_Cy.1 a),?_⟩
    intro W hW t ht
    rcases List.mem_cons.1 hW with rfl | hW
    · intro e
      have ts : Agr (k+1) t s := (ht.mono ((le_max_right _ _).trans hn)).trans (c.mono (le_max_right _ _))
      have := (gw_Au W (k+1) t s).2 ts
      rw [e] at this
      exact hk ((this k (Nat.lt_succ_self k)).symm.trans (ts k (Nat.lt_succ_self k)))
    · exact d W hW t ht

/-! ### Words in tiles -/

/-- The word w lies in a tile of height h. -/
def Br (h : ℕ) (w : List Bool) : Prop := ∃ c ts, ts.length = h ∧ w <:+: W c ts

lemma E_infix {u w : List Bool} (h : u <:+: w) (b : Bool) : ∃ c, E b u <:+: E c w := by
  obtain ⟨p,q,rfl⟩ := h
  refine ⟨b ^^ p.length.bodd,?_⟩
  rw [List.append_assoc,E_append,E_append]
  have : ((b ^^ p.length.bodd) ^^ p.length.bodd) = b := by cases b <;> cases p.length.bodd <;> rfl
  rw [this]
  exact ⟨_,_,List.append_assoc _ _ _⟩

lemma Br.up {h : ℕ} {w : List Bool} (g : Br h w) (b : Bool) : Br (h+1) (E b w) := by
  obtain ⟨c,ts,l,i⟩ := g
  obtain ⟨d,k⟩ := E_infix i b
  exact ⟨c,ts++[d],by simp [l],by rw [W,Aer.W_snoc']; exact k⟩

lemma Br.sub {h : ℕ} {u w : List Bool} (g : Br h w) (i : u <:+: w) : Br h u := by
  obtain ⟨c,ts,l,k⟩ := g; exact ⟨c,ts,l,i.trans k⟩

lemma Br.succ {h : ℕ} {w : List Bool} (g : Br h w) : Br (h+1) w := by
  obtain ⟨c,ts,l,i⟩ := g
  exact ⟨false,c::ts,by simp [l],i⟩

lemma Br_cell (m : ℕ) {x : ℤ → Bool} (hx : x ∈ Xs) {a : ℤ} {n : ℕ} (h1 : tl m x ≤ a) (h2 : a+n ≤ th m x) :
    Br m (wd x a n) := by
  refine ⟨DD^[m] x 0,ps m x,length_ps m x,?_⟩
  have := wd_tile m hx
  rw [show W (DD^[m] x 0) (ps m x) = Wty (kz m x) from rfl,← this]
  exact wd_infix x h1 (by omega)

/-- The words in the tiles of height at most h, a finite list. -/
lemma Br_fin (h : ℕ) : ∃ l : List (List Bool), ∀ w, Br h w → w ∈ l := by
  refine ⟨(KS h).toList.flatMap fun k => (Wty k).tails.flatMap List.inits,?_⟩
  rintro w ⟨c,ts,l,i⟩
  obtain ⟨t,a,b⟩ := List.infix_iff_prefix_suffix.1 i
  exact List.mem_flatMap.2 ⟨c::ts,Finset.mem_toList.2 (mem_KS.2 (by simp [l])),
    List.mem_flatMap.2 ⟨t,(List.mem_tails _ _).2 b,(List.mem_inits _ _).2 a⟩⟩

/-- A column that is not fixed by a word that lies in a tile of height at most h: positive probability. -/
lemma not_full (h : ℕ) {A : Set Om} (hA : ∀ᵐ w ∂Q, w ∈ A → ∃ V, V ≠ [] ∧ Br h V ∧ gw V (co w.2) = co w.2) :
    ¬∀ᵐ w ∂Q, w ∈ A := by
  intro f
  obtain ⟨l,hl⟩ := Br_fin h
  obtain ⟨n,-,p,-,hp⟩ := lemma_three (l.filter (· ≠ [])) (fun V hV => by simpa using (List.mem_filter.1 hV).2)
    0 (fun _ => false)
  have z : Q.real (pt ⁻¹' (univ ×ˢ Cy n p)) = 0 := by
    rw [measureReal_eq_zero_iff (measure_ne_top _ _)]
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [f,hA] with w a b c
    obtain ⟨V,v0,v1,v2⟩ := b a
    exact hp V (List.mem_filter.2 ⟨hl V v1,by simpa using v0⟩) _ (DZ.Ray.mem_Cy.1 c.2) v2
  rw [Q_dens MeasurableSet.univ,Fintype.sum_bool] at z
  have s := split_letter univ
  rw [probReal_univ] at s
  have t (a : Bool) : (0:ℝ) < Fx.Le [a] p (n+1)/3^(n+1) := by
    have : 0 < Fx.Le [a] p (n+1) := List.length_pos_iff.2 (Fx.Wr_ne (List.cons_ne_nil _ _) p (n+1))
    positivity
  have p0 := measureReal_nonneg (μ := nu) (s := univ ∩ at0 false)
  have p1 := measureReal_nonneg (μ := nu) (s := univ ∩ at0 true)
  have a0 := mul_nonneg p0 (t false).le
  have a1 := mul_nonneg p1 (t true).le
  have z0 : nu.real (univ ∩ at0 false)*(Fx.Le [false] p (n+1)/3^(n+1)) = 0 := by linarith
  have z1 : nu.real (univ ∩ at0 true)*(Fx.Le [true] p (n+1)/3^(n+1)) = 0 := by linarith
  have := (mul_eq_zero.1 z0).resolve_right (t false).ne'
  have := (mul_eq_zero.1 z1).resolve_right (t true).ne'
  linarith

/-! ### First indices -/

/-- The probability that r is the least index with A r. -/
noncomputable def step (A : ℕ → Set Om) (r : ℕ) : ℝ := Q.real {w | w ∈ A r ∧ ∀ s < r, w ∉ A s}

lemma meas_step {A : ℕ → Set Om} (mA : ∀ r, MeasurableSet (A r)) (r : ℕ) :
    MeasurableSet {w | w ∈ A r ∧ ∀ s < r, w ∉ A s} := by
  have : {w | w ∈ A r ∧ ∀ s < r, w ∉ A s} = A r ∩ ⋂ s ∈ Finset.range r, (A s)ᶜ := by ext w; simp
  rw [this]; exact (mA r).inter (Finset.measurableSet_biInter _ fun s _ => (mA s).compl)

theorem step_sum {A : ℕ → Set Om} (mA : ∀ r, MeasurableSet (A r)) : HasSum (step A) (Q.real (⋃ r, A r)) := by
  classical
  have e : ⋃ r, A r = ⋃ r, {w | w ∈ A r ∧ ∀ s < r, w ∉ A s} := by
    ext w
    simp only [mem_iUnion]
    constructor
    · intro h; exact ⟨Nat.find h,Nat.find_spec h,fun s hs => Nat.find_min h hs⟩
    · rintro ⟨r,h,_⟩; exact ⟨r,h⟩
  have d : Pairwise (Function.onFun Disjoint fun r => {w | w ∈ A r ∧ ∀ s < r, w ∉ A s}) := by
    intro r s h
    refine Set.disjoint_left.2 fun w a b => ?_
    rcases lt_or_gt_of_ne h with g | g
    · exact b.2 r g a.1
    · exact a.2 s g b.1
  have m := measure_iUnion (μ := Q) d (meas_step mA)
  rw [Measure.real,e,m]
  exact (ENNReal.summable_toReal (by rw [← m]; exact measure_ne_top _ _)).hasSum_iff.2
    (ENNReal.tsum_toReal_eq fun r => measure_ne_top _ _).symm

/-- (7) and ergodicity: a value 0 is preceded by values 0. -/
theorem step_zero {A : ℕ → Set Om} (mA : ∀ r, MeasurableSet (A r)) (mo : ∀ r, ∀ᵐ w ∂Q, w ∈ A r → w ∈ A (r+1))
    (up : ∀ r, ∀ᵐ w ∂Q, T w ∈ A r → w ∈ A (r+1)) (nf : ∀ r, ¬∀ᵐ w ∂Q, w ∈ A r) {r : ℕ} (h : step A r = 0) :
    ∀ s ≤ r, Q (A s) = 0 := by
  have mm : ∀ᵐ w ∂Q, ∀ s r, s ≤ r → w ∈ A s → w ∈ A r := by
    filter_upwards [ae_all_iff.2 mo] with w a s r k
    induction k with
    | refl => exact id
    | step _ ih => exact fun q => a _ (ih q)
  have z : Q (A r) = 0 := by
    have h := measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff (measure_ne_top _ _)).1 h)
    cases r with
    | zero =>
      refine measure_eq_zero_iff_ae_notMem.2 (h.mono fun w a b => a ⟨b,fun s hs => by omega⟩)
    | succ r =>
      have back : ∀ᵐ w ∂Q, w ∈ A (r+1) → w ∈ A r := by
        filter_upwards [h,mm] with w a b c
        by_contra g
        exact a ⟨c,fun s hs k => g (b s r (by omega) k)⟩
      rcases T_ergodic.ae_empty_or_univ_of_preimage_ae_le (mA r).nullMeasurableSet (by
        filter_upwards [up r,back] with w a b c
        exact b (a c)) with g | g
      · refine measure_eq_zero_iff_ae_notMem.2 ?_
        filter_upwards [back,measure_eq_zero_iff_ae_notMem.1 (ae_eq_empty.1 g)] with w a b c
        exact b (a c)
      · exact absurd (eventuallyEqSet_univ.1 g) (nf r)
  intro s hs
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [mm,measure_eq_zero_iff_ae_notMem.1 z] with w a b c
  exact b (a s r hs c)

lemma step_null {A : ℕ → Set Om} {s : ℕ} (h : Q (A s) = 0) : step A s = 0 :=
  (measureReal_eq_zero_iff (measure_ne_top _ _)).2 (measure_mono_null (fun _ g => g.1) h)

/-! ### The two sequences -/

/-- The r-cell of site 0 contains a second site of the type of site 0. -/
def Jr (r : ℕ) : Set Om := {w | ∃ j : ℤ, j ≠ 0 ∧ tl r w.1 ≤ j ∧ j < th r w.1 ∧ w ∈ Cj j}
/-- The next copy on the right is j. -/
def Nxt (w : Om) (j : ℤ) : Prop := 0 < j ∧ w ∈ Cj j ∧ ∀ i, 0 < i → i < j → w ∉ Cj i
/-- The next copy on the right exists, and the word from site 0 to it, both ends included, lies in a tile
of height h. -/
def Bt (h : ℕ) : Set Om := {w | ∃ j : ℤ, Nxt w j ∧ Br h (wd w.1 0 (j.toNat+1))}

/-- λ_r: the r-cell of site 0 contains a second site of the type of site 0, but no lower cell does. -/
noncomputable def lam : ℕ → ℝ := step Jr
/-- β_h: the next copy on the right exists and the word from site 0 to it has birth height h. -/
noncomputable def beta : ℕ → ℝ := step Bt

lemma meas_Jr (r : ℕ) : MeasurableSet (Jr r) := by
  have : Jr r = ⋃ j : ℤ, ⋃ _ : j ≠ 0, ({w : Om | tl r w.1 ≤ j} ∩ ({w | j < th r w.1} ∩ Cj j)) := by
    ext w; simp only [Jr,mem_iUnion,mem_inter_iff,Set.mem_ofPred_eq,exists_prop]
  rw [this]
  exact .iUnion fun j => .iUnion fun _ => (measurableSet_le ((continuous_tl r).measurable.comp measurable_fst)
    measurable_const).inter ((measurableSet_lt measurable_const ((measurable_th r).comp measurable_fst)).inter (meas_Cj j))

lemma meas_wd (S : Set (List Bool)) (n : ℕ) : MeasurableSet {x : ℤ → Bool | wd x 0 n ∈ S} := by
  have e : {x : ℤ → Bool | wd x 0 n ∈ S} =
      (fun x : ℤ → Bool => fun i : Fin n => x i) ⁻¹' {v | List.ofFn v ∈ S} := by
    ext x
    show wd x 0 n ∈ S ↔ List.ofFn _ ∈ S
    have : wd x 0 n = List.ofFn fun i : Fin n => x i := by
      refine List.ext_getElem (by simp) fun i h1 h2 => ?_
      simp [wd]
    rw [this]
  rw [e]
  exact (measurable_pi_iff.2 fun i => measurable_pi_apply _) (Set.toFinite _).measurableSet

lemma meas_Bt (h : ℕ) : MeasurableSet (Bt h) := by
  have : Bt h = ⋃ j : ℤ, ⋃ _ : 0 < j, (Cj j ∩ ((⋂ i : ℤ, ⋂ _ : 0 < i, ⋂ _ : i < j, (Cj i)ᶜ) ∩
      {w : Om | wd w.1 0 (j.toNat+1) ∈ {v | Br h v}})) := by
    ext w; simp only [Bt,Nxt,mem_iUnion,mem_inter_iff,mem_iInter,mem_compl_iff,Set.mem_ofPred_eq,exists_prop,and_assoc]
  rw [this]
  exact .iUnion fun j => .iUnion fun _ => (meas_Cj j).inter
    ((MeasurableSet.iInter fun i => .iInter fun _ => .iInter fun _ => (meas_Cj i).compl).inter
      (measurable_fst (meas_wd {v | Br h v} (j.toNat+1))))

/-- The word between site 0 and a copy fixes the column. -/
lemma Cj_fix {w : Om} {j : ℤ} (hj : 0 < j) (h : w ∈ Cj j) : gw (wd w.1 0 j.toNat) (co w.2) = co w.2 := by
  have := congrArg Prod.snd h
  have e : cr w.1 j (co w.2) = co w.2 := this
  rwa [show j = ((j.toNat : ℕ) : ℤ) by omega,cr_nat] at e

lemma Cj_fix_neg {w : Om} {j : ℤ} (hj : j < 0) (h : w ∈ Cj j) :
    gw (wd w.1 j (-j).toNat) (co w.2) = co w.2 := by
  have e : cr w.1 j (co w.2) = co w.2 := congrArg Prod.snd h
  have a := cr_add w.1 j (-j)
  rw [add_neg_cancel,cr_zero,show -j = (((-j).toNat : ℕ) : ℤ) by omega,cr_nat,wd_zsh,zero_add] at a
  have := congrArg (fun g : Equiv.Perm R => g (co w.2)) a
  exact (this.trans (congrArg (gw (wd w.1 j (-j).toNat)) e)).symm

lemma lemma_first {w : Om} (h : ∃ j : ℤ, 0 < j ∧ w ∈ Cj j) : ∃ j, Nxt w j := by
  classical
  have h' : ∃ n : ℕ, 0 < n ∧ w ∈ Cj (n:ℤ) := by
    obtain ⟨j,a,b⟩ := h
    exact ⟨j.toNat,by omega,by rwa [Int.toNat_of_nonneg a.le]⟩
  refine ⟨Nat.find h',by exact_mod_cast (Nat.find_spec h').1,(Nat.find_spec h').2,fun i a b c => ?_⟩
  exact Nat.find_min h' (m := i.toNat) (by omega) ⟨by omega,by rwa [Int.toNat_of_nonneg a.le]⟩

/-- The sites from the run of site 0 to the run k are the expansion of the letters 0,…,k above. -/
lemma wd_up {x : ℤ → Bool} (hx : NoTri x) {j k : ℤ} (hj : 0 < j) (hk : 0 ≤ k) (h : InRun x j k) :
    ∃ b, wd x 0 (j.toNat+1) <:+: E b (wd (DD x) 0 (k.toNat+1)) := by
  have hh := noTri_hd hx
  have h0 := isRS_hd hx
  refine ⟨hd x 0,?_⟩
  have e := wd_rs hh h0 (k.toNat+1)
  rw [show DD x = Dz (hd x) from rfl,← e]
  have c : ((k.toNat+1 : ℕ):ℤ) = k+1 := by push_cast; omega
  rw [c,show wd (hd x) 0 (rs (hd x) (k+1)).toNat = wd x (st x) (rs (hd x) (k+1)).toNat by rw [hd,wd_zsh,zero_add]]
  have z := (inRun_zero hx).1
  rw [rs_zero] at z
  have := h.2
  exact wd_infix x (by omega) (by push_cast; omega)

lemma Jr_nf (r : ℕ) : ¬∀ᵐ w ∂Q, w ∈ Jr r := by
  refine not_full r ?_
  filter_upwards [ok_ae] with w o
  rintro ⟨j,j0,a,b,c⟩
  have t := tl_nonpos_th_pos r o.1
  rcases lt_or_gt_of_ne j0 with g | g
  · exact ⟨_,by intro q; have := congrArg List.length q; simp at this; omega,
      Br_cell r o.1 (a := j) (n := (-j).toNat) a (by omega),Cj_fix_neg g c⟩
  · exact ⟨_,by intro q; have := congrArg List.length q; simp at this; omega,
      Br_cell r o.1 (a := 0) (n := j.toNat) t.1 (by omega),Cj_fix g c⟩

lemma Bt_nf (r : ℕ) : ¬∀ᵐ w ∂Q, w ∈ Bt r := by
  refine not_full r (ae_of_all _ ?_)
  rintro w ⟨j,⟨a,c,_⟩,b⟩
  exact ⟨_,by intro q; have := congrArg List.length q; simp at this; omega,
    b.sub (wd_infix w.1 (a := 0) (n := j.toNat) le_rfl (by omega)),Cj_fix a c⟩

lemma Jr_up (r : ℕ) : ∀ᵐ w ∂Q, T w ∈ Jr r → w ∈ Jr (r+1) := by
  filter_upwards [ok_ae] with w o
  rintro ⟨k,k0,a,b,c⟩
  obtain ⟨j,h,_,d,e,f⟩ := lift_copy o c
  have := (idx_iff o.1 h).2 ⟨a,b⟩
  refine ⟨j,?_,this.1,this.2,d⟩
  rcases lt_or_gt_of_ne k0 with g | g
  · exact (f g).ne
  · exact (e g).ne'

lemma Bt_up (r : ℕ) : ∀ᵐ w ∂Q, T w ∈ Bt r → w ∈ Bt (r+1) := by
  filter_upwards [ok_ae] with w o
  rintro ⟨k,⟨k0,c,_⟩,b⟩
  obtain ⟨j,h,_,d,e,_⟩ := lift_copy o c
  have nt := noTri_of_mem_Xs o.1
  obtain ⟨i,hi⟩ := lemma_first ⟨j,e k0,d⟩
  have ij : i ≤ j := by by_contra g; exact hi.2.2 j (e k0) (by omega) d
  obtain ⟨a,q⟩ := wd_up nt (e k0) k0.le h
  exact ⟨i,hi,((Br.up b a).sub q).sub (wd_infix w.1 le_rfl (by omega))⟩

lemma Jr_mono (r : ℕ) : ∀ᵐ w ∂Q, w ∈ Jr r → w ∈ Jr (r+1) := by
  filter_upwards [ok_ae] with w o
  rintro ⟨j,j0,a,b,c⟩
  have := tile_mono r o.1
  exact ⟨j,j0,by omega,by omega,c⟩

/-- **Theorem 3(b).** -/
theorem theorem_three_b : (∀ r, lam r = 0 → ∀ s ≤ r, lam s = 0) ∧ ∀ r, beta r = 0 → ∀ s ≤ r, beta s = 0 :=
  ⟨fun _ h s hs => step_null (step_zero meas_Jr Jr_mono Jr_up Jr_nf h s hs),
   fun _ h s hs => step_null (step_zero meas_Bt (fun _ => ae_of_all _ fun _ ⟨j,a,b⟩ => ⟨j,a,b.succ⟩) Bt_up Bt_nf h s hs)⟩

lemma Jr_all : ∀ᵐ w ∂Q, w ∈ ⋃ r, Jr r ↔ ∃ j ≠ 0, w ∈ Cj j := by
  filter_upwards [ok_ae,ae_row (ae_exhaust nu_mem)] with w o ex
  rw [mem_iUnion]
  constructor
  · rintro ⟨r,j,a,_,_,b⟩; exact ⟨j,a,b⟩
  · rintro ⟨j,a,b⟩
    obtain ⟨m,h1,h2⟩ := ex (j.natAbs+1)
    exact ⟨m,j,a,by omega,by omega,b⟩

lemma Bt_all : ∀ᵐ w ∂Q, w ∈ ⋃ r, Bt r ↔ w ∈ Rt := by
  filter_upwards [ok_ae,ae_row (ae_exhaust nu_mem)] with w o ex
  rw [mem_iUnion,mem_Rt]
  constructor
  · rintro ⟨r,j,a,_⟩; exact ⟨j,a.1,a.2.1⟩
  · intro h
    obtain ⟨j,hj⟩ := lemma_first h
    obtain ⟨m,h1,h2⟩ := ex (j.natAbs+1)
    have := hj.1
    exact ⟨m,j,hj,Br_cell m o.1 (by omega) (by push_cast; omega)⟩

/-- **Theorem 3(a).** -/
theorem theorem_three_a : (CU → HasSum lam 0 ∧ HasSum beta 0) ∧ (CR → HasSum lam 1 ∧ HasSum beta 1) := by
  have a := step_sum meas_Jr
  have b := step_sum meas_Bt
  refine ⟨fun u => ?_,fun r => ?_⟩
  · have e : Q.real (⋃ r, Jr r) = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).2
      (measure_eq_zero_iff_ae_notMem.2 (by
        filter_upwards [Jr_all,u] with w h g k
        obtain ⟨j,p,q⟩ := h.1 k; exact g j p q))
    have f : Q.real (⋃ r, Bt r) = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).2
      (measure_eq_zero_iff_ae_notMem.2 (by
        filter_upwards [Bt_all,u] with w h g k
        obtain ⟨j,p,q⟩ := mem_Rt.1 (h.1 k); exact g j p.ne' q))
    rw [e] at a; rw [f] at b; exact ⟨a,b⟩
  · have one {A : Set Om} (h : ∀ᵐ w ∂Q, w ∈ A) : Q.real A = 1 := by
      have e : A =ᵐ[Q] univ := eventuallyEqSet_univ.2 h
      rw [measureReal_congr e,probReal_univ]
    have e := one (A := ⋃ r, Jr r) (by
      filter_upwards [Jr_all,r] with w h g
      obtain ⟨j,p,q⟩ := (g 0).1
      exact h.2 ⟨j,by rintro rfl; simp at p,q⟩)
    have f := one (A := ⋃ r, Bt r) (by
      filter_upwards [Bt_all,r] with w h g
      obtain ⟨j,p,q⟩ := (g 0).1
      exact h.2 (mem_Rt.2 ⟨j,by simpa using p,q⟩))
    rw [e] at a; rw [f] at b; exact ⟨a,b⟩

lemma eventually_pos {f : ℕ → ℝ} (n : ∀ r, 0 ≤ f r) (h : ∀ r, f r = 0 → ∀ s ≤ r, f s = 0) (s : HasSum f 1) :
    ∃ R, ∀ r ≥ R, 0 < f r := by
  by_contra q
  push Not at q
  have : f = fun _ => 0 := funext fun r => by
    obtain ⟨t,a,b⟩ := q r
    exact h t (le_antisymm b (n t)) r a
  rw [this] at s
  exact zero_ne_one (hasSum_zero.unique s)

/-- In Case R all λ_r and β_h are positive from some index on. -/
theorem theorem_three_b_pos (c : CR) : (∃ R, ∀ r ≥ R, 0 < lam r) ∧ ∃ H, ∀ h ≥ H, 0 < beta h :=
  ⟨eventually_pos (fun _ => measureReal_nonneg) theorem_three_b.1 (theorem_three_a.2 c).1,
   eventually_pos (fun _ => measureReal_nonneg) theorem_three_b.2 (theorem_three_a.2 c).2⟩

/-- **Remark (one mismatch).** Case U holds if and only if almost surely no other site of the type of site 0
has a digit other than that of site 0. -/
theorem one_mismatch : CU ↔ ∀ᵐ w ∂Q, ∀ j ≠ 0, w ∈ Cj j → dig (zsh j w.1) = dig w.1 := by
  refine ⟨fun u => u.mono fun w h j a b => absurd b (h j a),fun h => ?_⟩
  have all : ∀ᵐ w ∂Q, ∀ k, ∀ j ≠ 0, T^[k] w ∈ Cj j → dig (zsh j (T^[k] w).1) = dig (T^[k] w).1 :=
    ae_all_iff.2 fun k => (T_mp.iterate k).quasiMeasurePreserving.ae h
  have key (m : ℕ) : ∀ w : Om, Ok w → (∀ k, ∀ j ≠ 0, T^[k] w ∈ Cj j → dig (zsh j (T^[k] w).1) = dig (T^[k] w).1) →
      ∀ j, tl m w.1 ≤ j → j < th m w.1 → w ∈ Cj j → j = 0 := by
    induction m with
    | zero => intro w _ _ j a b _; simp only [tl,th] at a b; omega
    | succ m ih =>
      intro w o g j a b c
      by_contra j0
      have nt := noTri_of_mem_Xs o.1
      obtain ⟨k,hk⟩ := exists_inRun nt j
      have d : dig (zsh j w.1) = dig w.1 := g 0 j j0 c
      have i := (idx_iff o.1 hk).1 ⟨a,b⟩
      have up : T w ∈ Cj k := by
        show ty (mv k (pt (T w))) = ty (pt (T w))
        rw [pt_T (show w ∈ Gd from o.2 0),show up (pt w) = up (w.1,co w.2) from rfl,← up_mv nt _ hk,
          ty_us (nt.zsh j),ty_us nt]
        exact congrArg₂ us d c
      have := ih (T w) o.T (fun k => by
        have := g (k+1); simp only [Function.iterate_succ_apply] at this; exact this) k i.1 i.2 up
      subst this
      have e := hk.st_eq nt
      rw [rs_zero] at e
      have s : st (zsh j w.1) = st w.1 := by
        have p := dig_eq_two_iff (x := zsh j w.1)
        have q := dig_eq_two_iff (x := w.1)
        rw [d] at p
        rcases st_cases w.1 with ⟨u,_⟩ | ⟨u,_⟩ <;> rcases st_cases (zsh j w.1) with ⟨v,_⟩ | ⟨v,_⟩ <;> rw [u,v]
        · exact absurd (p.1 (q.2 u)) (by rw [v]; decide)
        · exact absurd (q.1 (p.2 v)) (by rw [u]; decide)
      omega
  filter_upwards [all,ok_ae,ae_row (ae_exhaust nu_mem)] with w g o ex j j0 c
  obtain ⟨m,h1,h2⟩ := ex (j.natAbs+1)
  exact j0 (key m w o g j (by omega) (by omega) c)

end Kol.Uq
