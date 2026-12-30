import AerOne

/-! Theorem 2 of `results/measures/almost-every-row`: how the copies of the first `n` letters lie to
each other. -/
namespace Kol.Aer
open Kol.TT Kol.TZ Kol.FG Kol.DZ Kol.DZ.Ray Kol.Dk Set MeasureTheory Filter Topology List
open Kol.OM (cpl Dz_cpl cpl_cpl Lg Fr Fx Ret dv Directed)
variable {x y z : ℤ → Bool} {l : Bool × Bool → Bool} {v : List Bool}

/-- The sum of two label differences. -/
def xr (r s : Bool × Bool) : Bool × Bool := (r.1 ^^ s.1, r.2 ^^ s.2)

/-- The three nonzero linear functions. -/
def Lin (l : Bool × Bool → Bool) : Prop := l = al ∨ l = th ∨ l = la

lemma Lin.add (hl : Lin l) (r s : Bool × Bool) : l (xr r s) = (l r ^^ l s) := by
  obtain ⟨a, b⟩ := r
  obtain ⟨c, d⟩ := s
  rcases hl with rfl | rfl | rfl <;> simp only [al, th, la, xr]
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- A linear function vanishes at two different nonzero labels only if it is 0. -/
lemma Lin.kernel (hl : Lin l) {r s : Bool × Bool} (h1 : l r = false) (h2 : l s = false)
    (hr : r ≠ (false, false)) (hs : s ≠ (false, false)) : r = s := by
  obtain ⟨a, b⟩ := r
  obtain ⟨c, d⟩ := s
  rcases hl with rfl | rfl | rfl <;> simp only [al, th, la] at h1 h2 <;>
    revert h1 h2 hr hs <;> cases a <;> cases b <;> cases c <;> cases d <;> simp

/-- If no two different nonzero labels occur, one linear function vanishes at all of them. -/
lemma exists_lin {A : Set (Bool × Bool)}
    (h : ∀ r ∈ A, ∀ s ∈ A, r ≠ (false, false) → s ≠ (false, false) → r = s) :
    ∃ l, Lin l ∧ ∀ r ∈ A, l r = false := by
  by_cases h0 : ∀ r ∈ A, r = (false, false)
  · exact ⟨al, .inl rfl, fun r hr => by rw [h0 r hr]; rfl⟩
  · push Not at h0
    obtain ⟨s, hs, hs'⟩ := h0
    have e : ∃ l, Lin l ∧ l s = false := by
      obtain ⟨a, b⟩ := s
      cases a
      · exact ⟨al, .inl rfl, rfl⟩
      · cases b
        · exact ⟨th, .inr (.inl rfl), rfl⟩
        · exact ⟨la, .inr (.inr rfl), rfl⟩
    obtain ⟨l, hl, e⟩ := e
    refine ⟨l, hl, fun r hr => ?_⟩
    by_cases hr0 : r = (false, false)
    · rw [hr0]; rcases hl with rfl | rfl | rfl <;> rfl
    · rw [h r hr s hs hr0 hs', e]

lemma dv_app (u w : List Bool) : dv (u ++ w) = xr (dv u) (dv w) := by
  simp [dv, xr, count_append, Nat.bodd_add]

/-- The label difference between site 0 and site `a`. -/
def lb (x : ℤ → Bool) (a : ℤ) : Bool × Bool := dv (wd x (min 0 a) a.natAbs)

lemma lb_wd (x : ℤ → Bool) (i : ℤ) (n : ℕ) : dv (wd x i n) = xr (lb x i) (lb x (i + n)) := by
  have can (r s : Bool × Bool) : r = xr s (xr s r) ∧ r = xr (xr r s) s := by
    obtain ⟨a, b⟩ := r
    obtain ⟨c, d⟩ := s
    constructor <;> simp only [xr] <;> cases a <;> cases b <;> cases c <;> cases d <;> rfl
  rcases le_or_gt 0 i with hi | hi
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    have e : lb x (m + n) = xr (lb x m) (dv (wd x m n)) := by
      rw [lb, lb, min_eq_left (by omega), min_eq_left (by omega),
        show ((m : ℤ) + n).natAbs = m + n by omega, Int.natAbs_natCast, wd_add, dv_app, zero_add]
    rw [e]; exact (can _ _).1
  · rcases le_or_gt (i + n) 0 with h | h
    · have e : lb x i = xr (dv (wd x i n)) (lb x (i + n)) := by
        rw [lb, lb, min_eq_right hi.le, min_eq_right h,
          show i.natAbs = n + (i + n).natAbs by omega, wd_add, dv_app]
      rw [e]; exact (can _ _).2
    · rw [lb, lb, min_eq_right hi.le, min_eq_left h.le, ← dv_app]
      have := wd_add x i i.natAbs (i + n).natAbs
      rw [show i + (i.natAbs : ℤ) = 0 by omega, show i.natAbs + (i + n).natAbs = n by omega] at this
      rw [this]

/-! ### Markers of one point -/

/-- `v` is an `l`-marker of the point `x`. -/
def PM (l : Bool × Bool → Bool) (x : ℤ → Bool) (v : List Bool) : Prop :=
  Oc x v ∧ ∀ (a : ℤ) (n : ℕ), wd x a v.length = v → wd x (a + n) v.length = v →
    l (dv (wd x a n)) = false

/-- `x` has an `l`-marker. -/
def HM (l : Bool × Bool → Bool) (x : ℤ → Bool) : Prop := ∃ v, PM l x v

lemma pm_iff (hx : x ∈ Xs) : Mk l (Ob (B := BX) ⟨x, hx⟩).1 v ↔ PM l x v := by
  refine and_congr (oc_ob hx) ⟨fun h a n h1 h2 => ?_, ?_⟩
  · exact h _ ⟨x, self_mem_Ob _, a, n, h1, h2, rfl⟩
  · rintro h _ ⟨z, hz, a, n, h1, h2, rfl⟩
    obtain ⟨b, hb⟩ := hz a (n + v.length)
    have hb' := hb
    rw [wd_add, wd_add] at hb
    obtain ⟨e1, e2⟩ := append_inj hb (by simp)
    rw [add_comm n, wd_add, wd_add] at hb'
    obtain ⟨e3, -⟩ := append_inj hb' (by simp)
    rw [← e1]
    exact h b n (e3.trans h1) (e2.trans h2)

lemma hm_iff (hx : x ∈ Xs) : HasM l (Ob (B := BX) ⟨x, hx⟩).1 ↔ HM l x :=
  exists_congr fun _ => pm_iff hx

lemma hm_DD (hx : x ∈ Xs) : HasM l (T (Ob (B := BX) ⟨x, hx⟩)).1 ↔ HM l (DD x) := by
  rw [← Ob_DZ1]; exact hm_iff (DD_mem_Xs hx)

lemma PM.mono {u : List Bool} (hx : x ∈ Xs) (h : PM l x u) (hu : u <:+: v) (hv : Oc x v) :
    PM l x v :=
  (pm_iff hx).1 (((pm_iff hx).2 h).mono hu ((oc_ob hx).2 hv))

lemma meas_hm (l : Bool × Bool → Bool) : MeasurableSet {x | HM l x} := by
  have : {x | HM l x} = ⋃ v : List Bool, ({x | Oc x v} ∩ ⋂ a : ℤ, ⋂ n : ℕ,
      ({x | wd x a v.length = v}ᶜ ∪ ({x | wd x (a + n) v.length = v}ᶜ ∪
        {x | l (dv (wd x a n)) = false}))) := by
    ext x
    simp only [HM, PM, Set.mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter, mem_union,
      Set.mem_compl_iff, imp_iff_not_or]
  rw [this]
  exact .iUnion fun v => (meas_oc v).inter <| .iInter fun a => .iInter fun n =>
    (measurableSet_wd a _ (· = v)).compl.union ((measurableSet_wd _ _ (· = v)).compl.union
      (measurableSet_wd a n fun w => l (dv w) = false))

/-! ### The two events -/

/-- The first `n` letters have two further copies, and the three copies have pairwise different
label differences from site 0. -/
def Vn (n : ℕ) : Set (ℤ → Bool) := {x | ∃ a b : ℤ, wd x a n = wd x 0 n ∧ wd x b n = wd x 0 n ∧
  lb x a ≠ (false, false) ∧ lb x b ≠ (false, false) ∧ lb x a ≠ lb x b}

/-- The first `n` letters have a copy at an odd distance. -/
def On (n : ℕ) : Set (ℤ → Bool) := {x | ∃ a : ℤ, Odd a ∧ wd x a n = wd x 0 n}

lemma oc_pre (x : ℤ → Bool) (n : ℕ) : Oc x (wd x 0 n) := ⟨0, by rw [length_wd]⟩

lemma lin_V {n : ℕ} (h : x ∉ Vn n) : ∃ l, Lin l ∧ PM l x (wd x 0 n) := by
  obtain ⟨l, hl, h0⟩ := exists_lin (A := {r | ∃ a, wd x a n = wd x 0 n ∧ lb x a = r}) (by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h1 h2
    by_contra h3
    exact h ⟨a, b, ha, hb, h1, h2, h3⟩)
  refine ⟨l, hl, oc_pre x n, fun a k h1 h2 => ?_⟩
  rw [length_wd] at h1 h2
  rw [lb_wd, hl.add, h0 _ ⟨a, h1, rfl⟩, h0 _ ⟨_, h2, rfl⟩]; rfl

lemma PM.zero (hl : Lin l) {n : ℕ} (h : PM l x (wd x 0 n)) {a : ℤ} (ha : wd x a n = wd x 0 n) :
    l (lb x a) = false := by
  have z : lb x 0 = (false, false) := by simp [lb, wd, dv]
  have lz : l (false, false) = false := by rcases hl with rfl | rfl | rfl <;> rfl
  rcases le_total 0 a with h0 | h0
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have := h.2 0 m (by rw [length_wd]) (by rw [length_wd, zero_add]; exact ha)
    rwa [lb_wd, hl.add, z, lz, Bool.false_xor, zero_add] at this
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 h0)
    have := h.2 a m (by rw [length_wd]; exact ha) (by
      rw [length_wd, show a + (m : ℤ) = 0 by omega])
    rwa [lb_wd, hl.add, show a + (m : ℤ) = 0 by omega, z, lz, Bool.xor_false] at this

lemma not_V (hl : Lin l) {n : ℕ} (h : PM l x (wd x 0 n)) : x ∉ Vn n := by
  rintro ⟨a, b, h1, h2, h3, h4, h5⟩
  exact h5 (hl.kernel (h.zero hl h1) (h.zero hl h2) h3 h4)

lemma la_lb (x : ℤ → Bool) (a : ℤ) : la (lb x a) = a.bodd := by
  rw [lb, la_dv, length_wd]; cases a <;> simp [Int.bodd]

lemma O_iff {n : ℕ} : x ∈ On n ↔ ¬ PM la x (wd x 0 n) := by
  constructor
  · rintro ⟨a, h1, h2⟩ h
    have := h.zero (.inr (.inr rfl)) h2
    rw [la_lb] at this
    obtain ⟨t, rfl⟩ := h1
    have b2 : Int.bodd 2 = false := rfl
    simp [Int.bodd_add, Int.bodd_mul, b2] at this
  · intro h
    by_contra hO
    refine h ⟨oc_pre x n, fun a k h1 h2 => ?_⟩
    rw [length_wd] at h1 h2
    have key (b : ℤ) (hb : wd x b n = wd x 0 n) : b.bodd = false := by
      by_contra hc
      refine hO ⟨b, ?_, hb⟩
      rcases Int.even_or_odd b with ⟨t, rfl⟩ | h
      · simp [Int.bodd_add] at hc
      · exact h
    rw [lb_wd, Lin.add (l := la) (.inr (.inr rfl)), la_lb, la_lb, key _ h1, key _ h2]; rfl

lemma meas_V (n : ℕ) : MeasurableSet (Vn n) := by
  have : Vn n = ⋃ a : ℤ, ⋃ b : ℤ, ⋃ w : List Bool, (({x | wd x a n = w} ∩ {x | wd x b n = w} ∩
      {x | wd x 0 n = w}) ∩ ({x | lb x a ≠ (false, false)} ∩ {x | lb x b ≠ (false, false)} ∩
        ⋃ r : Bool × Bool, ({x | lb x a = r} ∩ {x | lb x b ≠ r}))) := by
    ext x
    simp only [Vn, Set.mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨a, b, h1, h2, h3, h4, h5⟩
      exact ⟨a, b, _, ⟨⟨h1, h2⟩, rfl⟩, ⟨h3, h4⟩, _, rfl, h5.symm⟩
    · rintro ⟨a, b, w, ⟨⟨h1, h2⟩, h0⟩, ⟨h3, h4⟩, r, h5, h6⟩
      exact ⟨a, b, h1.trans h0.symm, h2.trans h0.symm, h3, h4, by rw [h5]; exact h6.symm⟩
  rw [this]
  have m (a : ℤ) (P : Bool × Bool → Prop) : MeasurableSet {x : ℤ → Bool | P (lb x a)} :=
    measurableSet_wd _ _ fun w => P (dv w)
  exact .iUnion fun a => .iUnion fun b => .iUnion fun w =>
    (((measurableSet_wd _ _ (· = w)).inter (measurableSet_wd _ _ (· = w))).inter
      (measurableSet_wd _ _ (· = w))).inter (((m a (· ≠ _)).inter (m b (· ≠ _))).inter
        (.iUnion fun r => (m a (· = r)).inter (m b (· ≠ r))))

lemma meas_O (n : ℕ) : MeasurableSet (On n) := by
  have : On n = ⋃ a : ℤ, ⋃ _ : Odd a, ⋃ w : List Bool,
      ({x | wd x a n = w} ∩ {x | wd x 0 n = w}) := by
    ext x
    simp only [On, Set.mem_ofPred_eq, mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun ⟨a, h1, h2⟩ => ⟨a, h1, _, h2, rfl⟩, fun ⟨a, h1, _, h2, h3⟩ => ⟨a, h1, h2.trans h3.symm⟩⟩
  rw [this]
  exact .iUnion fun a => .iUnion fun _ => .iUnion fun w =>
    (measurableSet_wd _ _ (· = w)).inter (measurableSet_wd _ _ (· = w))

lemma copy_le {a : ℤ} {n : ℕ} (h : wd x a (n + 1) = wd x 0 (n + 1)) : wd x a n = wd x 0 n := by
  rw [wd_add, wd_add] at h; exact (append_inj h (by simp)).1

lemma anti_V : Antitone Vn := antitone_nat_of_succ_le fun _ _ ⟨a, b, h1, h2, h3⟩ =>
  ⟨a, b, copy_le h1, copy_le h2, h3⟩

lemma anti_O : Antitone On := antitone_nat_of_succ_le fun _ _ ⟨a, h1, h2⟩ => ⟨a, h1, copy_le h2⟩

/-- A marker of a row lies in a beginning of the row to the right of site 0. -/
lemma late (hx : x ∈ Xs) (hr : ∀ w, Oc x w → ∀ N : ℤ, ∃ b ≥ N, wd x b w.length = w) (h : HM l x) :
    ∃ n, PM l x (wd x 0 n) := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨b, hb, e⟩ := hr v hv.1 0
  refine ⟨b.toNat + v.length, hv.mono hx ?_ (oc_pre _ _)⟩
  conv_lhs => rw [← e]
  exact wd_infix x (by omega) (by push_cast; omega)

/-! ### The full case -/

/-- If some point contains all smooth words, the set of smooth words has no lock. -/
lemma type0_of_full (hx : x ∈ Xs) (h : Full x) : ∀ l, Lin l → ¬ HM l x := by
  have e : Ob (B := BX) ⟨x, hx⟩ = full BX := by
    refine Subtype.ext (subset_antisymm (Ob (B := BX) ⟨x, hx⟩).2.sub ?_)
    exact le_of_lang fun w hw => (oc_ob hx).2 (h w (mem_Lg_Xs.1 hw))
  have hD := directed_Ob (B := BX) ⟨x, hx⟩
  have hS : Sym (full BX).1 := fun y hy => cpl_mem_Xs hy
  have h1 : ¬ HasM la (full BX).1 := by
    have := (two_a (e ▸ hD)).1 hS
    rwa [T_full] at this
  have h2 := two_d h1
  rw [T_full] at h2
  rintro l hl hM
  have := (hm_iff hx).2 hM
  rw [e] at this
  rcases hl with rfl | rfl | rfl
  exacts [h2.1 this, h2.2 this, h1 this]

/-! ### The other case -/

lemma W_cons (c : Bool) (s : List Bool) : W false (c :: s) = W c s := by simp [W, Wf]

/-- The points that contain all tiles of height `h`. -/
def Al' (h : ℕ) : Set (ℤ → Bool) := {x | ∀ c (s : List Bool), s.length = h → Oc x (W c s)}

lemma meas_Al (h : ℕ) : MeasurableSet (Al' h) := by
  have : Al' h = ⋂ c, ⋂ s : List Bool, ⋂ _ : s.length = h, {x | Oc x (W c s)} := by
    ext; simp [Al']
  rw [this]
  exact .iInter fun _ => .iInter fun _ => .iInter fun _ => meas_oc _

lemma anti_Al : Antitone Al' := antitone_nat_of_succ_le fun n x hx c s hs => by
  rw [← W_cons]; exact hx _ _ (by simp [hs])

lemma iter_ob (hx : x ∈ Xs) (n : ℕ) : ∃ h : DD^[n] x ∈ Xs,
    T^[n] (Ob (B := BX) ⟨x, hx⟩) = Ob (B := BX) ⟨DD^[n] x, h⟩ := by
  induction n with
  | zero => exact ⟨hx, rfl⟩
  | succ n ih =>
    obtain ⟨h, e⟩ := ih
    refine ⟨by rw [Function.iterate_succ_apply']; exact DD_mem_Xs h, ?_⟩
    rw [Function.iterate_succ_apply', e, ← Ob_DZ1]
    congr 1
    exact Subtype.ext (Function.iterate_succ_apply' DD n x).symm

/-- The event of type 0. -/
def Z0 : Set (ℤ → Bool) := {x | ¬ HM al x ∧ ¬ HM th x ∧ ¬ HM la x}

lemma meas_Z0 : MeasurableSet Z0 :=
  (meas_hm al).compl.inter ((meas_hm th).compl.inter (meas_hm la).compl)

lemma al_of_Z0 (hx : x ∈ Xs) {n : ℕ} (h : DD^[n] x ∈ Z0) : x ∈ Al' n := by
  obtain ⟨h', e⟩ := iter_ob hx n
  have := one (Y := Ob (B := BX) ⟨x, hx⟩) (n := n) (directed_Ob _) (by
    rw [e]; exact ⟨mt (hm_iff h').1 h.1, mt (hm_iff h').1 h.2.1, mt (hm_iff h').1 h.2.2⟩)
  exact fun c s hs => (oc_ob hx).1 (this c s hs)

lemma full_of_al (hx : x ∈ Xs) (h : ∀ n, x ∈ Al' n) : Full x := by
  have e := eq_Xs_of_tiles (Y := Ob (B := BX) ⟨x, hx⟩) fun n =>
    ⟨n, le_rfl, fun c s hs => (oc_ob hx).2 (h n c s hs)⟩
  exact fun w hw => (oc_ob hx).1 (by rw [e]; exact mem_Lg_Xs.2 hw)

/-- If almost no point contains all smooth words, almost every point has a lock. -/
theorem ae_lock (h : ∀ᵐ x ∂nu, ¬ Full x) : ∀ᵐ x ∂nu, ∃ l, Lin l ∧ HM l x := by
  have hX : ∀ᵐ x ∂np, x ∈ Xs := (np_ae (p := (· ∈ Xs)) measurableSet_Xs).2 (ae_Xs nu_mem)
  have h' : ∀ᵐ x ∂np, ¬ Full x := (np_ae meas_full.compl).2 h
  have t := tendsto_measure_iInter_atTop (μ := np) (fun n => (meas_Al n).nullMeasurableSet)
    anti_Al ⟨0, measure_ne_top _ _⟩
  have z : np (⋂ n, Al' n) = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hX, h'] with x a b c
    exact b (full_of_al a (mem_iInter.1 c))
  rw [z] at t
  have le (n : ℕ) : np Z0 ≤ np (Al' n) := by
    rw [← (np_mp.iterate n).measure_preimage meas_Z0.nullMeasurableSet]
    refine measure_mono_ae ?_
    filter_upwards [hX] with x hx h
    exact al_of_Z0 hx h
  have z0 : np Z0 = 0 := le_antisymm (ge_of_tendsto' t le) zero_le
  rw [np_null meas_Z0] at z0
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 z0] with x hx
  by_contra hc
  push Not at hc
  exact hx ⟨hc _ (.inl rfl), hc _ (.inr (.inl rfl)), hc _ (.inr (.inr rfl))⟩

/-- The points without a parity marker: types A1 and A2 (and 0). -/
def G : Set (ℤ → Bool) := {x | ¬ HM la x}

lemma meas_G : MeasurableSet G := (meas_hm la).compl

lemma hm_cpl : HM la (cpl x) ↔ HM la x := by
  have key : ∀ y : ℤ → Bool, HM la y → HM la (cpl y) := by
    rintro y ⟨v, ⟨a, ha⟩, h⟩
    have inj : Function.Injective cw := List.map_injective_iff.2 fun a b h => by simpa using h
    have le : (cw v).length = v.length := by simp [cw]
    refine ⟨cw v, ⟨a, by rw [le, wd_cpl', ha]⟩, fun a n h1 h2 => ?_⟩
    rw [le, wd_cpl'] at h1 h2
    have := h a n (inj h1) (inj h2)
    rw [la_dv, length_wd] at this ⊢
    exact this
  exact ⟨fun h => by simpa [cpl_cpl] using key _ h, key x⟩

/-- An event that does not change under complement has the same probability under both laws. -/
lemma np_eq {E : Set (ℤ → Bool)} (hE : MeasurableSet E) (h : ∀ x, cpl x ∈ E ↔ x ∈ E) :
    np.real E = nu.real E := by
  have e : nu.real (E ∩ at0 false) = nu.real (E ∩ at0 true) := by
    have k : (nu.map cpl).real (E ∩ at0 true) = nu.real (E ∩ at0 true) :=
      congrArg (fun q : Measure (ℤ → Bool) => q.real (E ∩ at0 true)) nu_cpl
    rw [← k, map_measureReal_apply measurable_cpl' (hE.inter (meas_at0 _))]
    congr 1; ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, h, at0, Set.mem_ofPred_eq, cpl]
    cases x 0 <;> simp
  have s := measureReal_inter_add_sdiff (μ := nu) (s := E) (meas_at0 true)
  have d : E \ at0 true = E ∩ at0 false := by
    ext x; simp only [Set.mem_sdiff, Set.mem_inter_iff, at0, Set.mem_ofPred_eq]
    cases x 0 <;> simp
  rw [d, e] at s
  rw [np_apply hE]; linarith

lemma half (h : ∀ᵐ x ∂nu, ∃ l, Lin l ∧ HM l x) : nu.real G ≤ 1 / 2 := by
  have m : MeasurableSet {x | ∃ l, Lin l ∧ HM l x} := by
    have : {x | ∃ l, Lin l ∧ HM l x} = {x | HM al x} ∪ ({x | HM th x} ∪ {x | HM la x}) := by
      ext; simp [Lin, or_and_right, exists_or]
    rw [this]; exact (meas_hm _).union ((meas_hm _).union (meas_hm _))
  have hX : ∀ᵐ x ∂np, x ∈ Xs := (np_ae (p := (· ∈ Xs)) measurableSet_Xs).2 (ae_Xs nu_mem)
  have h' := np_mp.quasiMeasurePreserving.ae ((np_ae m).2 h)
  have le : np.real G ≤ np.real Gᶜ := by
    rw [← np_mp.measureReal_preimage meas_G.compl.nullMeasurableSet]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hX, h'] with x hx ⟨l, hl, hM⟩ hG
    have k := two_d (Y := Ob (B := BX) ⟨x, hx⟩) (mt (hm_iff hx).1 hG)
    rw [hm_DD hx, hm_DD hx] at k
    rcases hl with rfl | rfl | rfl
    exacts [(k.1 hM).elim, (k.2 hM).elim, not_not_intro hM]
  rw [probReal_compl_eq_one_sub meas_G, np_eq meas_G fun x => not_congr hm_cpl] at le
  linarith

/-! ### Theorem 2 -/

lemma real_one {E : Set (ℤ → Bool)} (hE : MeasurableSet E) (h : ∀ᵐ x ∂nu, x ∈ E) :
    nu.real E = 1 :=
  (congrArg ENNReal.toReal ((prob_compl_eq_zero_iff hE).1 (mem_ae_iff.1 h))).trans
    ENNReal.toReal_one

/-- **Theorem 2, first case.** If almost every point contains every smooth word, both events have
probability 1 for all `n`. -/
theorem two_full (h : ∀ᵐ x ∂nu, Full x) (n : ℕ) : nu.real (Vn n) = 1 ∧ nu.real (On n) = 1 := by
  have k : ∀ᵐ x ∂nu, ∀ l, Lin l → ¬ HM l x := by
    filter_upwards [h, ae_Xs nu_mem] with x a hx
    exact type0_of_full hx a
  constructor
  · refine real_one (meas_V n) ?_
    filter_upwards [k] with x hx
    by_contra hc
    obtain ⟨l, hl, hM⟩ := lin_V hc
    exact hx l hl ⟨_, hM⟩
  · refine real_one (meas_O n) ?_
    filter_upwards [k] with x hx
    exact O_iff.2 fun hM => hx la (.inr (.inr rfl)) ⟨_, hM⟩

/-- **Theorem 2, second case.** Otherwise the probability of `Vn` tends to 0, and the probability of
`On` tends to that of having no parity marker, which is at most 1/2. -/
theorem two_not (h : ∀ᵐ x ∂nu, ¬ Full x) :
    Tendsto (fun n => nu.real (Vn n)) atTop (𝓝 0) ∧
      Tendsto (fun n => nu.real (On n)) atTop (𝓝 (nu.real G)) ∧ nu.real G ≤ 1 / 2 := by
  have hl := ae_lock h
  refine ⟨?_, ?_, half hl⟩
  · have t := tendsto_measure_iInter_atTop (μ := nu) (fun n => (meas_V n).nullMeasurableSet)
      anti_V ⟨0, measure_ne_top _ _⟩
    have z : nu (⋂ n, Vn n) = 0 := by
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [hl, ae_row, ae_Xs nu_mem] with x ⟨l, hl, hM⟩ hr hx hc
      obtain ⟨n, hn⟩ := late hx hr hM
      exact not_V hl hn (mem_iInter.1 hc n)
    rw [z] at t
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp t
  · have t := tendsto_measure_iInter_atTop (μ := nu) (fun n => (meas_O n).nullMeasurableSet)
      anti_O ⟨0, measure_ne_top _ _⟩
    have e : nu (⋂ n, On n) = nu G := by
      refine measure_congr ?_
      filter_upwards [ae_row, ae_Xs nu_mem] with x hr hx
      refine ⟨fun hc hM => ?_, fun hG => mem_iInter.2 fun n => ?_⟩
      · obtain ⟨n, hn⟩ := late hx hr hM
        exact O_iff.1 (mem_iInter.1 hc n) hn
      · exact O_iff.2 fun hM => hG ⟨_, hM⟩
    rw [e] at t
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp t

end Kol.Aer
