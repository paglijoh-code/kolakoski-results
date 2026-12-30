import UqRecent

/-!
# structure/unique-or-repeated, Theorem 6: the law ν, and the first height of any second site

* `RA R x S`: a second site of S lies in the R-cell of site 0.
* `RB R k x S`: the first height r at which that happens is at most R, and r − b ≥ 7 + k, where b is the birth
  height of the word between site 0 and the nearest site of S in the r-cell.
* `Nn n` is the law of the row Δⁿx with the first n labels, under ν.
* `theorem_six`: all claims.
-/

namespace Kol.Uq
open MeasureTheory Set TT Dk FG Filter Topology
open TZ hiding lt
open DZ.Ray (R Agr)

/-! ### Measurable statements -/

section
variable {α : Type*} [MeasurableSpace α]
lemma mex {ι : Type*} [Countable ι] {p : ι → α → Prop} (h : ∀ i, MeasurableSet {a | p i a}) :
    MeasurableSet {a | ∃ i, p i a} := by
  rw [show {a | ∃ i, p i a} = ⋃ i, {a | p i a} by ext; simp]; exact .iUnion h
lemma mall {ι : Type*} [Countable ι] {p : ι → α → Prop} (h : ∀ i, MeasurableSet {a | p i a}) :
    MeasurableSet {a | ∀ i, p i a} := by
  rw [show {a | ∀ i, p i a} = ⋂ i, {a | p i a} by ext; simp]; exact .iInter h
lemma mand {p q : α → Prop} (h : MeasurableSet {a | p a}) (g : MeasurableSet {a | q a}) :
    MeasurableSet {a | p a ∧ q a} := h.inter g
lemma mimp {p q : α → Prop} (h : MeasurableSet {a | p a}) (g : MeasurableSet {a | q a}) :
    MeasurableSet {a | p a → q a} := by
  rw [show {a | p a → q a} = {a | p a}ᶜ ∪ {a | q a} by ext; simp [imp_iff_not_or]]; exact h.compl.union g
end

lemma m_tl (r : ℕ) (j : ℤ) : MeasurableSet {z : Z | tl r z.1 ≤ j} :=
  measurableSet_le ((continuous_tl r).measurable.comp measurable_fst) measurable_const
lemma m_th (r : ℕ) (j : ℤ) : MeasurableSet {z : Z | j < th r z.1} :=
  measurableSet_lt measurable_const ((measurable_th r).comp measurable_fst)
lemma m_wd (P : List Bool → Prop) (a : ℤ) (n : ℕ) : MeasurableSet {z : Z | P (wd z.1 a n)} := by
  have := (measurable_zsh a) (meas_wd {w | P w} n)
  have e : {z : Z | P (wd z.1 a n)} = Prod.fst ⁻¹' (zsh a ⁻¹' {x | wd x 0 n ∈ {w | P w}}) := by
    ext z
    simp only [mem_preimage,Set.mem_ofPred_eq,wd_zsh,zero_add]
  rw [e]; exact measurable_fst this

lemma m_Rr (N : ℕ∞) (r : ℕ) : MeasurableSet {z : Z | Rr z.1 (Sw N z) r} :=
  mex fun j => mand (meas_Nr N j) (mand (m_tl r j) (m_th r j))
lemma m_least {p : ℕ → Z → Prop} (h : ∀ r, MeasurableSet {z | p r z}) (r : ℕ) :
    MeasurableSet {z | IsLeast {r | p r z} r} :=
  mand (h r) (mall fun s => mimp (h s) (.const _))
lemma m_RS (N : ℕ∞) (R : ℕ) : MeasurableSet {z : Z | RS R z.1 (Sw N z)} :=
  mex fun r => mand (.const _) (m_Rr N r)
lemma m_RD (N : ℕ∞) (R k : ℕ) : MeasurableSet {z : Z | RD R k z.1 (Sw N z)} :=
  mex fun r => mand (.const _) (mand (m_least (m_Rr N) r) (mex fun j => mand (meas_Nr N j)
    (mex fun b => mand (m_wd (Lb b) 0 (j+1)) (.const _))))

/-! ### Any second site -/

/-- The r-cell of site 0 contains a second site of S. -/
def Rs (x : ℤ → Bool) (S : Set ℤ) (r : ℕ) : Prop := ∃ j, j ≠ 0 ∧ j ∈ S ∧ tl r x ≤ j ∧ j < th r x
def RA (R : ℕ) (x : ℤ → Bool) (S : Set ℤ) : Prop := ∃ r ≤ R, Rs x S r
def RB (R k : ℕ) (x : ℤ → Bool) (S : Set ℤ) : Prop :=
  ∃ r ≤ R, IsLeast {r | Rs x S r} r ∧ ∃ j, j ≠ 0 ∧ j ∈ S ∧ tl r x ≤ j ∧ j < th r x ∧
    (∀ i, i ≠ 0 → i ∈ S → tl r x ≤ i → i < th r x → |j| ≤ |i|) ∧
    ∃ b, Lb b (wd x (min 0 j) (j.natAbs+1)) ∧ b+7+k ≤ r

lemma m_Rs (N : ℕ∞) (r : ℕ) : MeasurableSet {z : Z | Rs z.1 (Sw N z) r} :=
  mex fun j => mand (.const _) (mand (meas_Sw N j) (mand (m_tl r j) (m_th r j)))
lemma m_RA (N : ℕ∞) (R : ℕ) : MeasurableSet {z : Z | RA R z.1 (Sw N z)} :=
  mex fun r => mand (.const _) (m_Rs N r)
lemma m_RB (N : ℕ∞) (R k : ℕ) : MeasurableSet {z : Z | RB R k z.1 (Sw N z)} :=
  mex fun r => mand (.const _) (mand (m_least (m_Rs N) r) (mex fun j => mand (.const _) (mand (meas_Sw N j)
    (mand (m_tl r j) (mand (m_th r j) (mand
      (mall fun i => mimp (.const _) (mimp (meas_Sw N i) (mimp (m_tl r i) (mimp (m_th r i) (.const _)))))
      (mex fun b => mand (m_wd (Lb b) (min 0 j) (j.natAbs+1)) (.const _))))))))

lemma Sw_iff (N : ℕ∞) (z : Z) (j : ℤ) : j ∈ Sw N z ↔ ∀ n : ℕ, (n:ℕ∞) ≤ N → j ∈ Sm n z := by
  constructor
  · exact fun h n hn => ⟨h.1,fun m hm => h.2 m (lt_of_lt_of_le (by exact_mod_cast hm) hn)⟩
  · exact fun h => ⟨(h 0 (by simp)).1,fun m hm => (h (m+1) (by
      push_cast; exact Order.add_one_le_of_lt hm)).2 m (Nat.lt_succ_self m)⟩

/-- The copies seen from a copy. -/
lemma Sw_move (N : ℕ∞) {x : ℤ → Bool} {s : R} {j : ℤ} (h : j ∈ Sw N (x,s)) (m : ℤ) :
    m ∈ Sw N (zsh j x,s) ↔ j+m ∈ Sw N (x,s) := by
  rw [Sw_iff,Sw_iff]
  refine forall₂_congr fun n hn => ?_
  have a := (Sw_iff N _ j).1 h n hn
  have b := (cr_Au (zsh j x) m n _ _).2 a.2
  have e : cr x (j+m) s = cr (zsh j x) m (cr x j s) := by rw [cr_add]; rfl
  have p : zsh j x m = x (j+m) := by rw [zsh_apply,add_comm]
  have q : zsh j x 0 = x 0 := by rw [zsh_apply,zero_add]; exact a.1
  show (zsh j x m = zsh j x 0 ∧ Agr n (cr (zsh j x) m s) s) ↔ (x (j+m) = x 0 ∧ Agr n (cr x (j+m) s) s)
  rw [p,q,e]
  exact and_congr Iff.rfl ⟨fun g => b.trans g,fun g => b.symm.trans g⟩

lemma RS.any {R : ℕ} {x : ℤ → Bool} {S : Set ℤ} (h : RS R x S) : RA R x S := by
  obtain ⟨r,hr,j,a,b⟩ := h
  exact ⟨r,hr,j,a.1.ne',a.2.1,b⟩

/-- Either the nearest copy lies on the right, or site 0 is the next copy on the right of it. -/
lemma split_near {N : ℕ∞} {R' k : ℕ} {x : ℤ → Bool} {s : R} (hx : x ∈ Xs) (h : RB R' k x (Sw N (x,s))) :
    RD R' k x (Sw N (x,s)) ∨ ∃ i : ℕ, -(i:ℤ) ∈ Sw N (x,s) ∧ Nr (Sw N (zsh (-i) x,s)) i ∧
      RD R' k (zsh (-i) x) (Sw N (zsh (-i) x,s)) := by
  obtain ⟨r,hr,⟨-,lst⟩,j,j0,jS,a,b,near,h,lb,e⟩ := h
  have tz := tl_nonpos_th_pos r hx
  rcases lt_or_gt_of_ne j0 with neg | pos
  · right
    obtain ⟨i,hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -j by omega)
    obtain rfl : j = -(i:ℤ) := by omega
    have nx : Nr (Sw N (zsh (-i) x,s)) i := by
      refine ⟨by omega,(Sw_move N jS i).2 ?_,fun m m0 mi hm => ?_⟩
      · rw [neg_add_cancel]; exact ⟨rfl,fun _ _ => by rw [cr_zero]; rfl⟩
      · have := near _ (by omega) ((Sw_move N jS m).1 hm) (by omega) (by omega)
        rw [abs_of_neg (by omega),abs_of_neg (by omega)] at this; omega
    have cell (t : ℕ) : (tl t (zsh (-i) x) ≤ i ∧ (i:ℤ) < th t (zsh (-i) x)) ↔ (tl t x ≤ -i ∧ -(i:ℤ) < th t x) := by
      have back (y : ℤ → Bool) (hy : y ∈ Xs) (z : ℤ) (g : tl t y ≤ z ∧ z < th t y) :
          tl t (zsh z y) ≤ -z ∧ -z < th t (zsh z y) := by
        have := tile_zsh t hy g
        have := tl_nonpos_th_pos t hy
        omega
      constructor
      · intro g
        have := back _ (zsh_mem_Xs hx _) i g
        rwa [zsh_zsh,add_neg_cancel,show zsh 0 x = x from funext fun z => by rw [zsh_apply,add_zero]] at this
      · intro g; have := back x hx _ g; rwa [neg_neg] at this
    refine ⟨i,jS,nx,r,hr,⟨⟨i,nx,(cell r).2 ⟨a,b⟩⟩,?_⟩,i,nx,h,?_,e⟩
    · rintro t ⟨m,p,q⟩
      obtain rfl := nx.uniq p
      have := (cell t).1 q
      exact lst ⟨_,j0,jS,this⟩
    · rw [wd_zsh,zero_add]
      rwa [min_eq_right (by omega),Int.natAbs_neg,Int.natAbs_natCast] at lb
  · left
    obtain ⟨i,rfl⟩ := Int.eq_ofNat_of_zero_le pos.le
    have nx : Nr (Sw N (x,s)) i := by
      refine ⟨pos,jS,fun m m0 mi hm => ?_⟩
      have := near _ (by omega) hm (by omega) (by omega)
      rw [abs_of_pos pos,abs_of_pos m0] at this; omega
    refine ⟨r,hr,⟨⟨i,nx,a,b⟩,?_⟩,i,nx,h,?_,e⟩
    · rintro t ⟨m,p,q⟩
      obtain rfl := nx.uniq p
      exact lst ⟨_,j0,jS,q⟩
    · rwa [min_eq_left (by omega),Int.natAbs_natCast] at lb

lemma move_le (N : ℕ∞) (j : ℤ) {B : Set Z} (hB : MeasurableSet B) :
    Q {w | j ∈ Sw N (pt w) ∧ pt (mj j w) ∈ B} ≤ Q (pt ⁻¹' B) := by
  have p : MeasurePreserving (mj j) (nu.prod du) (nu.prod du) := (mp_zsh nu_mem j).prod (MeasurePreserving.id du)
  have m1 : MeasurableSet {w | j ∈ Sw N (pt w) ∧ pt (mj j w) ∈ B} :=
    (measurable_pt (meas_Sw N j)).inter ((measurable_pt.comp (measurable_mj j)) hB)
  have m2 := measurable_pt hB
  rw [Q,smul_apply,smul_apply,Measure.restrict_apply m1,Measure.restrict_apply m2]
  refine mul_le_mul_right ?_ _
  rw [← p.measure_preimage (m2.inter meas_Gd).nullMeasurableSet]
  refine measure_mono ?_
  rintro w ⟨⟨a,b⟩,g⟩
  refine ⟨b,?_⟩
  have g' : lt (w.2 0) = w.1 0 := g
  show lt (w.2 0) = zsh j w.1 0
  rw [zsh_apply,zero_add,g']; exact a.1.symm

/-- **Theorem 6**, last claim, for the law Q and 1 ≤ N ≤ ∞. -/
theorem theorem_six_b (N : ℕ∞) (R k : ℕ) :
    Q.real {w | RB R k w.1 (Sw N (pt w))} ≤ 2*thk k*Q.real {w | RA R w.1 (Sw N (pt w))} := by
  let D : Set Z := {z | RD R k z.1 (Sw N z)}
  let B : ℕ → Set Z := fun i => D ∩ {z | Nr (Sw N z) i}
  have mB (i : ℕ) : MeasurableSet (B i) := (m_RD N R k).inter (meas_Nr N i)
  have sub : {w | RB R k w.1 (Sw N (pt w))} ≤ᵐ[Q]
      (pt ⁻¹' D ∪ ⋃ i : ℕ, {w | -(i:ℤ) ∈ Sw N (pt w) ∧ pt (mj (-i) w) ∈ B i} : Set Om) := by
    filter_upwards [Q_Xs] with w hw h
    rcases split_near hw h with h | ⟨i,a,b,c⟩
    · exact .inl h
    · exact .inr (mem_iUnion.2 ⟨i,a,c,b⟩)
  have le : Q {w | RB R k w.1 (Sw N (pt w))} ≤ 2*Q (pt ⁻¹' D) := by
    refine (measure_mono_ae sub).trans ((measure_union_le _ _).trans ?_)
    rw [two_mul]
    refine add_le_add le_rfl ?_
    calc _ ≤ ∑' i : ℕ, Q (pt ⁻¹' B i) :=
          (measure_iUnion_le _).trans (tsum_le_tsum fun i => move_le N _ (mB i))
      _ = Q (⋃ i, pt ⁻¹' B i) := (measure_iUnion (fun i j ne => Set.disjoint_left.2 fun w a b =>
          ne (by exact_mod_cast a.2.uniq b.2)) fun i => measurable_pt (mB i)).symm
      _ ≤ _ := measure_mono (iUnion_subset fun i _ h => h.1)
  have r := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)) le
  rw [ENNReal.toReal_mul] at r
  have a := theorem_six_a N R k
  have b : Q.real {w | RS R w.1 (Sw N (pt w))} ≤ Q.real {w | RA R w.1 (Sw N (pt w))} :=
    measureReal_mono (fun w h => h.any) (measure_ne_top _ _)
  have t := (thk_bounds k).1
  calc _ ≤ 2*Q.real (pt ⁻¹' D) := r
    _ ≤ 2*(thk k*Q.real {w | RS R w.1 (Sw N (pt w))}) := by gcongr; exact a
    _ ≤ 2*(thk k*Q.real {w | RA R w.1 (Sw N (pt w))}) := by gcongr
    _ = _ := by ring

/-- **Theorem 6 (first repeats are recent).** -/
theorem theorem_six (R k : ℕ) :
    (∀ N : ℕ∞, 1 ≤ N →
      Q.real {w | RD R k w.1 (Sw N (pt w))} ≤ thk k*Q.real {w | RS R w.1 (Sw N (pt w))} ∧
      Q.real {w | RB R k w.1 (Sw N (pt w))} ≤ 2*thk k*Q.real {w | RA R w.1 (Sw N (pt w))}) ∧
    ∀ n : ℕ, 1 ≤ n →
      (Nn n).real {z | RD R k z.1 (Sw n z)} ≤ thk k*(Nn n).real {z | RS R z.1 (Sw n z)} ∧
      (Nn n).real {z | RB R k z.1 (Sw n z)} ≤ 2*thk k*(Nn n).real {z | RA R z.1 (Sw n z)} := by
  refine ⟨fun N _ => ⟨theorem_six_a N R k,theorem_six_b N R k⟩,fun n hn => ?_⟩
  have ex (P : (ℤ → Bool) → Set ℤ → Prop) (m : MeasurableSet {z : Z | P z.1 (Sw n z)}) :
      (Nn n).real {z | P z.1 (Sw n z)} = Q.real {w | P w.1 (Sw n (pt w))} := by
    have m' := m
    simp only [Sw_nat] at m' ⊢
    exact (exchange hn P m').symm
  rw [ex _ (m_RD n R k),ex _ (m_RS n R),ex _ (m_RB n R k),ex _ (m_RA n R)]
  exact ⟨theorem_six_a n R k,theorem_six_b n R k⟩

lemma thk_nine : thk 9 < 0.035 := by unfold thk; norm_num

end Kol.Uq
