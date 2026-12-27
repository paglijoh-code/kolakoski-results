/-
dekking-zero-one, §0.4: the compact space of subshifts, the derivative `T`, the functional `f`,
orbit closures and upward histories.
-/
import KolakoskiCore.DZHull
import Foundations.Dynamics.Ergodic.Birkhoff
import Foundations.Dynamics.Ergodic.EmpiricalLimit
import Foundations.Dynamics.Ergodic.Maximizer

/-!
`Base` is a closed shift-invariant nonempty set `Z ⊆ X` with `ΔZ = Z` (`BX` is `X` itself), and
`Sh B` is the space of subshifts of `Z`, with the topology in which "`w` occurs in `Y`" is clopen
for every word `w`. It is compact and metrizable; `T Y = ΔY` is continuous and surjective.
-/

namespace Kol
namespace DZ

open List TT TZ OM Set FG

variable {x y : ℤ → Bool}

/-! ### Closed invariant sets and their languages -/

lemma mem_of_words {Y : Set (ℤ → Bool)} (hc : IsClosed Y) (hi : ∀ x, zsh 1 x ∈ Y ↔ x ∈ Y)
    (h : ∀ (n : ℕ), wd x (-n) (2 * n) ∈ Lg Y) : x ∈ Y := by
  rw [← hc.closure_eq, mem_closure_iff_nhds]
  intro U hU
  obtain ⟨n, hn⟩ := exists_cylinder hU
  obtain ⟨y, hy, a, ha⟩ := h n
  rw [length_wd] at ha
  refine ⟨zsh (a + n) y, hn ?_, (inv_all hi _ _).2 hy⟩
  change wd (zsh (a + n) y) (-n) (2 * n) = _
  rw [wd_zsh, ← ha]; congr 1; ring

lemma mem_iff_words {Y : Set (ℤ → Bool)} (hc : IsClosed Y) (hi : ∀ x, zsh 1 x ∈ Y ↔ x ∈ Y) :
    x ∈ Y ↔ ∀ (a : ℤ) (n : ℕ), wd x a n ∈ Lg Y :=
  ⟨fun h a n => wd_mem_Lg h a n, fun h => mem_of_words hc hi fun _ => h _ _⟩

lemma Lg_infix {Y : Set (ℤ → Bool)} {u v : List Bool} (h : u <:+: v) (hv : v ∈ Lg Y) :
    u ∈ Lg Y := by
  obtain ⟨A, B, rfl⟩ := h
  obtain ⟨x, hx, a, ha⟩ := hv
  refine ⟨x, hx, a + A.length, ?_⟩
  rw [length_append, length_append, wd_add, wd_add] at ha
  exact (append_inj (append_inj ha (by simp)).1 (by simp)).2

lemma Lg_iff_zero {Y : Set (ℤ → Bool)} (hi : ∀ x, zsh 1 x ∈ Y ↔ x ∈ Y) {w : List Bool} :
    w ∈ Lg Y ↔ ∃ x ∈ Y, wd x 0 w.length = w := by
  constructor
  · rintro ⟨x, hx, a, ha⟩
    exact ⟨zsh a x, (inv_all hi _ _).2 hx, by rwa [wd_zsh, zero_add]⟩
  · rintro ⟨x, hx, h⟩; exact ⟨x, hx, 0, h⟩

lemma hd_of_isRS (h : IsRS x 0) : hd x = x := by
  have : ¬ x (-1) = x 0 := by simpa [IsRS] using h
  rw [hd, st, ite_eq_right this]; funext z; simp

lemma DD_of_isRS (h : IsRS x 0) : DD x = Dz x := by rw [DD, hd_of_isRS h]

/-- The words of the derivative, read from framed expansions. -/
lemma Lg_DD {Y : Set (ℤ → Bool)} (hN : ∀ x ∈ Y, NoTri x) (hi : ∀ x, zsh 1 x ∈ Y ↔ x ∈ Y)
    {v : List Bool} : v ∈ Lg (DD '' Y) ↔ ∃ c, Fr c v ∈ Lg Y := by
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, a, ha⟩
    have hx' : hd x ∈ Y := (inv_all hi _ _).2 hx
    have hNx := hN _ hx'
    have h0 := isRS_hd (hN x hx)
    set y := zsh (rs (hd x) a) (hd x)
    have hy : IsRS y 0 := isRS_zsh.2 (by simpa using isRS_rs hNx h0 a)
    refine ⟨y 0, y, (inv_all hi _ _).2 hx', -1, ?_⟩
    rw [wd_Fr_iff (hNx.zsh _)]
    refine ⟨by simpa using hy, by rw [neg_add_cancel], ?_⟩
    have : zsh (-1 + 1) y = y := by funext z; simp
    rw [this, Dz_shift hNx h0, wd_zsh, zero_add]; exact ha
  · rintro ⟨c, x, hx, a, ha⟩
    rw [wd_Fr_iff (hN x hx)] at ha
    refine ⟨_, ⟨zsh (a + 1) x, (inv_all hi _ _).2 hx, rfl⟩, 0, ?_⟩
    rw [DD_of_isRS ha.1]; exact ha.2.2

lemma DD_zsh_one (hx : NoTri x) : DD (zsh 1 x) = DD x ∨ DD (zsh 1 x) = zsh 1 (DD x) :=
  (shift_one hx).imp And.right And.right

lemma DD_inv {Y : Set (ℤ → Bool)} (hN : ∀ x ∈ Y, NoTri x) (hi : ∀ x, zsh 1 x ∈ Y ↔ x ∈ Y)
    (y : ℤ → Bool) : zsh 1 y ∈ DD '' Y ↔ y ∈ DD '' Y := by
  have e : DD '' Y = DA Y := by
    ext z; constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hd x, ⟨(inv_all hi _ _).2 hx, mem_Bs_iff.2 (isRS_hd (hN x hx))⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hB⟩, rfl⟩
      exact ⟨x, hx, DD_of_isRS (mem_Bs_iff.1 hB)⟩
  rw [e]; exact DA_iff hN (fun x hx m => (inv_all hi m x).2 hx) y

/-! ### The space of subshifts -/

/-- A closed invariant `Z ⊆ X` with `ΔZ = Z`. -/
structure Base where
  Z : Set (ℤ → Bool)
  ne : Z.Nonempty
  closed : IsClosed Z
  inv : ∀ x, zsh 1 x ∈ Z ↔ x ∈ Z
  sub : Z ⊆ Xs
  der : DD '' Z = Z

/-- `ΔX = X`. -/
lemma DD_Xs : DD '' Xs = Xs := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; exact DD_mem_Xs hx
  · intro hy
    have h := lf_mem hy true
    exact ⟨lf true y, h.1, by rw [DD_of_mem_Q h, Dz_lf hy]⟩

/-- The full hull. -/
def BX : Base := ⟨Xs, nonempty_Xs, isClosed_Xs, Xs_inv, subset_rfl, DD_Xs⟩

variable {B : Base}

/-- `Y` is a subshift of `Z`. -/
structure IsSub (B : Base) (Y : Set (ℤ → Bool)) : Prop where
  ne : Y.Nonempty
  closed : IsClosed Y
  inv : ∀ x, zsh 1 x ∈ Y ↔ x ∈ Y
  sub : Y ⊆ B.Z

/-- The space `𝒮_Z` of subshifts of `Z`. -/
def Sh (B : Base) : Type := {Y : Set (ℤ → Bool) // IsSub B Y}

lemma IsSub.noTri {Y : Set (ℤ → Bool)} (h : IsSub B Y) (x) (hx : x ∈ Y) : NoTri x :=
  noTri_of_mem_Xs (B.sub (h.sub hx))

open Classical in
/-- The language of a subshift, as a point of `{0,1}^{words}`. -/
noncomputable def lang (Y : Sh B) : List Bool → Bool := fun w => decide (w ∈ Lg Y.1)

lemma lang_iff {Y : Sh B} {w : List Bool} : lang Y w = true ↔ w ∈ Lg Y.1 := by simp [lang]

lemma le_of_lang {Y Y' : Sh B} (h : ∀ w ∈ Lg Y.1, w ∈ Lg Y'.1) : Y.1 ⊆ Y'.1 := fun _ hx =>
  mem_of_words Y'.2.closed Y'.2.inv fun _ => h _ (wd_mem_Lg hx _ _)

lemma lang_injective : Function.Injective (lang : Sh B → _) := fun _ _ h =>
  Subtype.ext <| subset_antisymm (le_of_lang fun _ hw => lang_iff.1 (h ▸ lang_iff.2 hw))
    (le_of_lang fun _ hw => lang_iff.1 (h ▸ lang_iff.2 hw))

noncomputable instance : TopologicalSpace (Sh B) := .induced lang inferInstance
noncomputable instance : MeasurableSpace (Sh B) := borel _
instance : BorelSpace (Sh B) := ⟨rfl⟩

/-- The languages of subshifts of `Z`. -/
structure IsLan (B : Base) (l : List Bool → Bool) : Prop where
  nil : l [] = true
  fac : ∀ u v, u <:+: v → l v = true → l u = true
  ext : ∀ v, l v = true → ∃ a b, l (a :: v ++ [b]) = true
  sub : ∀ v, l v = true → v ∈ Lg B.Z

lemma isLan_lang (Y : Sh B) : IsLan B (lang Y) := by
  refine ⟨?_, fun u v h hv => ?_, fun v hv => ?_, fun v hv => ?_⟩ <;> simp only [lang_iff] at *
  · obtain ⟨x, hx⟩ := Y.2.ne; exact ⟨x, hx, 0, by simp [wd]⟩
  · exact Lg_infix h hv
  · obtain ⟨x, hx, a, ha⟩ := hv
    refine ⟨x (a - 1), x (a + v.length), x, hx, a - 1, ?_⟩
    rw [show (x (a - 1) :: v ++ [x (a + v.length)]).length = 1 + v.length + 1 by simp; omega,
      wd_succ, wd_add, wd_one, Nat.cast_one, sub_add_cancel, ha,
      show a - 1 + ((1 + v.length : ℕ) : ℤ) = a + v.length by push_cast; ring]
    rfl
  · exact Lg_mono Y.2.sub hv

/-- Every word of an abstract language is read in a point with that language. -/
lemma IsLan.exists_point {l : List Bool → Bool} (h : IsLan B l) {w : List Bool}
    (hw : l w = true) : ∃ x ∈ B.Z, wd x 0 w.length = w ∧ ∀ a n, l (wd x a n) = true := by
  let K : ℕ → Set (ℤ → Bool) := fun n =>
    {x | l (wd x (-n) (n + w.length + n)) = true} ∩ {x | wd x 0 w.length = w}
  have hinf : ∀ (x : ℤ → Bool) (a : ℤ) (m : ℕ) (n : ℕ), -(n : ℤ) ≤ a → a + m ≤ n + w.length →
      wd x a m <:+: wd x (-n) (n + w.length + n) := by
    intro x a m n h1 h2
    obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ a + n)
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le (by omega : p + m ≤ n + w.length + n)
    refine ⟨wd x (-n) p, wd x (a + m) q, ?_⟩
    rw [hq, wd_add, wd_add, show -(n : ℤ) + p = a by omega,
      show -(n : ℤ) + ((p + m : ℕ) : ℤ) = a + m by push_cast; omega]
  have hne : ∀ n, (K n).Nonempty := by
    intro n
    have : ∃ u v : List Bool, u.length = n ∧ v.length = n ∧ l (u ++ w ++ v) = true := by
      induction n with
      | zero => exact ⟨[], [], rfl, rfl, by simpa using hw⟩
      | succ n ih =>
        obtain ⟨u, v, hu, hv, huv⟩ := ih
        obtain ⟨a, b, hab⟩ := h.ext _ huv
        exact ⟨a :: u, v ++ [b], by simp [hu], by simp [hv], by simpa using hab⟩
    obtain ⟨u, v, hu, hv, huv⟩ := this
    obtain ⟨x, hx, a, ha⟩ := h.sub _ huv
    have e : wd x a (n + w.length + n) = u ++ w ++ v := by
      rw [← ha]; congr 1; simp [hu, hv, add_assoc]
    refine ⟨zsh (a + n) x, ?_, ?_⟩
    · change l (wd (zsh (a + n) x) (-n) (n + w.length + n)) = true
      rw [wd_zsh, show -(n : ℤ) + (a + n) = a by ring, e, huv]
    · change wd (zsh (a + n) x) 0 w.length = w
      rw [wd_add, wd_add] at e
      rw [wd_zsh, zero_add]
      exact (append_inj (append_inj e (by simp [hu])).1 (by simp [hu])).2
  have hcl : ∀ n, IsClosed (K n) := fun n =>
    (isClosed_wd (-n) _ (fun v => l v = true)).1.inter (isClosed_wd 0 _ (· = w)).1
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
    (fun n x ⟨h1, h2⟩ => ⟨h.fac _ _ (by
      have := hinf x (-n) (n + w.length + n) (n + 1) (by push_cast; omega) (by push_cast; omega)
      exact_mod_cast this) h1, h2⟩) hne (hcl 0).isCompact hcl
  rw [mem_iInter] at hx
  have hall : ∀ a n, l (wd x a n) = true := fun a n =>
    h.fac _ _ (hinf x a n (a.natAbs + n) (by omega) (by omega)) (hx _).1
  exact ⟨x, mem_of_words B.closed B.inv fun n => h.sub _ (hall _ _), (hx 0).2, hall⟩

lemma range_lang : range (lang : Sh B → _) = {l | IsLan B l} := by
  ext l; constructor
  · rintro ⟨Y, rfl⟩; exact isLan_lang Y
  · intro h
    let Y : Set (ℤ → Bool) := B.Z ∩ {x | ∀ a n, l (wd x a n) = true}
    have hY : IsSub B Y := by
      refine ⟨?_, B.closed.inter ?_, fun x => ?_, inter_subset_left⟩
      · obtain ⟨x, hx, -, h2⟩ := h.exists_point h.nil; exact ⟨x, hx, h2⟩
      · have : {x : ℤ → Bool | ∀ a n, l (wd x a n) = true} =
            ⋂ a : ℤ, ⋂ n : ℕ, {x | l (wd x a n) = true} := by ext; simp
        rw [this]
        exact isClosed_iInter fun a => isClosed_iInter fun n =>
          (isClosed_wd a n (fun v => l v = true)).1
      · refine and_congr (B.inv x) ⟨fun h a n => ?_, fun h a n => ?_⟩
        · have := h (a - 1) n; rwa [wd_zsh, sub_add_cancel] at this
        · rw [wd_zsh]; exact h _ _
    refine ⟨⟨Y, hY⟩, funext fun w => Bool.eq_iff_iff.2 (lang_iff.trans ⟨?_, fun hw => ?_⟩)⟩
    · rintro ⟨x, hx, a, ha⟩; rw [← ha]; exact hx.2 _ _
    · obtain ⟨x, hx, h1, h2⟩ := h.exists_point hw
      exact ⟨x, ⟨hx, h2⟩, 0, h1⟩

lemma isClosed_isLan : IsClosed {l | IsLan B l} := by
  have hc : ∀ (w : List Bool), IsClopen {l : List Bool → Bool | l w = true} := fun w =>
    (isClopen_discrete {b : Bool | b = true}).preimage (continuous_apply w)
  have : {l | IsLan B l} = {l | l [] = true} ∩ (⋂ u, ⋂ v, ⋂ _ : u <:+: v,
      ({l | l v = true}ᶜ ∪ {l | l u = true})) ∩ (⋂ v, ({l | l v = true}ᶜ ∪
        ⋃ a : Bool, ⋃ b : Bool, {l | l (a :: v ++ [b]) = true})) ∩
      ⋂ v, ⋂ _ : v ∉ Lg B.Z, {l | l v = true}ᶜ := by
    ext l
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff,
      Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro h
      exact ⟨⟨⟨h.nil, fun u v huv => (Classical.em _).symm.imp_right (h.fac u v huv)⟩,
        fun v => (Classical.em _).symm.imp_right (h.ext v)⟩, fun v hv h' => hv (h.sub v h')⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨h1, fun u v huv hv => (h2 u v huv).resolve_left (not_not.2 hv),
        fun v hv => (h3 v).resolve_left (not_not.2 hv), fun v hv => by_contra fun h => h4 v h hv⟩
  rw [this]
  refine (((hc _).1.inter ?_).inter ?_).inter ?_
  · exact isClosed_iInter fun u => isClosed_iInter fun v => isClosed_iInter fun _ =>
      (hc v).compl.1.union (hc u).1
  · exact isClosed_iInter fun v => (hc v).compl.1.union
      (isClosed_iUnion_of_finite fun a => isClosed_iUnion_of_finite fun b => (hc _).1)
  · exact isClosed_iInter fun v => isClosed_iInter fun _ => (hc v).compl.1

lemma isClosedEmbedding_lang : Topology.IsClosedEmbedding (lang : Sh B → _) :=
  ⟨⟨⟨rfl⟩, lang_injective⟩, range_lang ▸ isClosed_isLan⟩

/-- `𝒮_Z` is compact. -/
instance : CompactSpace (Sh B) := isClosedEmbedding_lang.compactSpace
instance : TopologicalSpace.MetrizableSpace (Sh B) :=
  isClosedEmbedding_lang.isEmbedding.metrizableSpace
instance : SecondCountableTopology (Sh B) :=
  isClosedEmbedding_lang.isEmbedding.secondCountableTopology

/-- "`w` occurs in `Y`" is clopen in `Y`. -/
lemma isClopen_occ (w : List Bool) : IsClopen {Y : Sh B | w ∈ Lg Y.1} := by
  have : {Y : Sh B | w ∈ Lg Y.1} = lang ⁻¹' ((fun l : List Bool → Bool => l w) ⁻¹' {true}) := by
    ext Y; simp [lang_iff]
  rw [this]
  exact ((isClopen_discrete _).preimage (continuous_apply w)).preimage
    isClosedEmbedding_lang.continuous

lemma continuous_to_Sh {α : Type*} [TopologicalSpace α] {g : α → Sh B}
    (h : ∀ w, IsClopen {a | w ∈ Lg (g a).1}) : Continuous g := by
  rw [continuous_induced_rng]
  refine continuous_pi fun w => ?_
  have e : (fun a => lang (g a) w) = fun a => @decide (w ∈ Lg (g a).1) (Classical.dec _) := rfl
  refine continuous_discrete_rng.2 fun b => ?_
  cases b
  · convert (h w).compl.isOpen using 1; ext a; simp [lang]
  · convert (h w).isOpen using 1; ext a; simp [lang]

lemma measurable_to_Sh {α : Type*} [MeasurableSpace α] {g : α → Sh B}
    (h : ∀ w, MeasurableSet {a | w ∈ Lg (g a).1}) : Measurable g := by
  have h1 : Measurable (lang ∘ g) := measurable_pi_iff.2 fun w =>
    measurable_to_bool (by convert h w using 1; ext a; simp [lang])
  exact isClosedEmbedding_lang.measurableEmbedding.measurable_comp_iff.1 h1

/-- The finite intersections of the events "`w` occurs in `Y`". -/
def cyl (B : Base) (F : Finset (List Bool)) : Set (Sh B) := {Y | ∀ w ∈ F, w ∈ Lg Y.1}

lemma isClopen_cyl (F : Finset (List Bool)) : IsClopen (cyl B F) := by
  have : cyl B F = ⋂ w ∈ F, {Y : Sh B | w ∈ Lg Y.1} := by ext; simp [cyl]
  rw [this]; exact F.finite_toSet.isClopen_biInter fun w _ => isClopen_occ w

lemma generateFrom_cyl : (inferInstance : MeasurableSpace (Sh B)) =
    .generateFrom (range (cyl B)) := by
  apply le_antisymm
  · have : @Measurable _ _ (.generateFrom (range (cyl B))) (borel _) (id : Sh B → Sh B) := by
      refine @measurable_to_Sh B (Sh B) (.generateFrom (range (cyl B))) id fun w => ?_
      exact MeasurableSpace.measurableSet_generateFrom ⟨{w}, by ext; simp [cyl]⟩
    intro s hs; exact this hs
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨F, rfl⟩; exact (isClopen_cyl F).isOpen.measurableSet

open MeasureTheory in
/-- A law on `𝒮_Z` is determined by its values on the sets `cyl F`. -/
lemma ext_cyl {μ ν : Measure (Sh B)} [IsFiniteMeasure μ]
    (h : ∀ F, μ (cyl B F) = ν (cyl B F)) : μ = ν := by
  classical
  refine ext_of_generate_finite _ generateFrom_cyl ?_ ?_ ?_
  · rintro _ ⟨F, rfl⟩ _ ⟨G, rfl⟩ -
    exact ⟨F ∪ G, by ext Y; simp [cyl, or_imp, forall_and]⟩
  · rintro _ ⟨F, rfl⟩; exact h F
  · have := h ∅; simpa [cyl] using this

/-! ### The derivative -/

/-- `T Y = ΔY`. -/
def T (Y : Sh B) : Sh B := ⟨DD '' Y.1, Y.2.ne.image _,
  (Y.2.closed.isCompact.image continuous_DD).isClosed, DD_inv Y.2.noTri Y.2.inv,
  (image_mono Y.2.sub).trans B.der.subset⟩

lemma mem_Lg_T {Y : Sh B} {v : List Bool} : v ∈ Lg (T Y).1 ↔ ∃ c, Fr c v ∈ Lg Y.1 :=
  Lg_DD Y.2.noTri Y.2.inv

lemma continuous_T : Continuous (T : Sh B → Sh B) := continuous_to_Sh fun v => by
  have : {Y : Sh B | v ∈ Lg (T Y).1} = {Y | Fr false v ∈ Lg Y.1} ∪ {Y | Fr true v ∈ Lg Y.1} := by
    ext Y; simp [mem_Lg_T]
  rw [this]; exact (isClopen_occ _).union (isClopen_occ _)

/-- The lift `Δ⁻¹Y ∩ Z`. -/
def Up (Y : Sh B) : Sh B := ⟨B.Z ∩ DD ⁻¹' Y.1, by
  obtain ⟨y, hy⟩ := Y.2.ne
  obtain ⟨x, hx, rfl⟩ := B.der.symm.subset (Y.2.sub hy)
  exact ⟨x, hx, hy⟩, B.closed.inter (Y.2.closed.preimage continuous_DD), fun x => by
    refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
    · have hx := (B.inv x).1 h1
      refine ⟨hx, ?_⟩
      rcases DD_zsh_one (noTri_of_mem_Xs (B.sub hx)) with h | h
      · rwa [Set.mem_preimage, h] at h2
      · rw [Set.mem_preimage, h] at h2; exact (Y.2.inv _).1 h2
    · refine ⟨(B.inv x).2 h1, ?_⟩
      rcases DD_zsh_one (noTri_of_mem_Xs (B.sub h1)) with h | h
      · rwa [Set.mem_preimage, h]
      · rw [Set.mem_preimage, h]; exact (Y.2.inv _).2 h2, inter_subset_left⟩

lemma T_Up (Y : Sh B) : T (Up Y) = Y := Subtype.ext <| by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; exact hx.2
  · intro hy
    obtain ⟨x, hx, rfl⟩ := B.der.symm.subset (Y.2.sub hy)
    exact ⟨x, ⟨hx, hy⟩, rfl⟩

/-- `Z` itself. -/
def full (B : Base) : Sh B := ⟨B.Z, B.ne, B.closed, B.inv, subset_rfl⟩

instance : Nonempty (Sh B) := ⟨full B⟩

lemma T_full : T (full B) = full B := Subtype.ext B.der

lemma T_mono {Y Y' : Sh B} (h : Y.1 ⊆ Y'.1) : (T Y).1 ⊆ (T Y').1 := image_mono h

/-! ### The functional `f` -/

/-- `f Y = Σ 2^{-n}·1[the n-th word occurs in Y]`. -/
noncomputable def fS (Y : Sh B) : ℝ :=
  ∑' n : ℕ, (1 / 2 : ℝ) ^ n * ((Encodable.decode n : Option (List Bool)).elim 0
    fun w => {Y : Sh B | w ∈ Lg Y.1}.indicator 1 Y)

lemma fS_term (Y : Sh B) (n : ℕ) : 0 ≤ (1 / 2 : ℝ) ^ n * ((Encodable.decode n :
    Option (List Bool)).elim 0 fun w => {Y : Sh B | w ∈ Lg Y.1}.indicator 1 Y) ∧
    (1 / 2 : ℝ) ^ n * ((Encodable.decode n : Option (List Bool)).elim 0
      fun w => {Y : Sh B | w ∈ Lg Y.1}.indicator 1 Y) ≤ (1 / 2 : ℝ) ^ n := by
  have : ∀ o : Option (List Bool), 0 ≤ (o.elim 0 fun w =>
      {Y : Sh B | w ∈ Lg Y.1}.indicator (1 : Sh B → ℝ) Y) ∧ (o.elim 0 fun w =>
      {Y : Sh B | w ∈ Lg Y.1}.indicator (1 : Sh B → ℝ) Y) ≤ 1 := by
    rintro (_ | w)
    · simp
    · by_cases h : w ∈ Lg Y.1 <;> simp [Set.indicator, h]
  have h2 : (0 : ℝ) < (1 / 2) ^ n := by positivity
  exact ⟨mul_nonneg h2.le (this _).1, by nlinarith [this (Encodable.decode n)]⟩

lemma fS_summable (Y : Sh B) : Summable fun n : ℕ => (1 / 2 : ℝ) ^ n * ((Encodable.decode n :
    Option (List Bool)).elim 0 fun w => {Y : Sh B | w ∈ Lg Y.1}.indicator 1 Y) :=
  .of_nonneg_of_le (fun n => (fS_term Y n).1) (fun n => (fS_term Y n).2) summable_geometric_two

lemma continuous_fS : Continuous (fS : Sh B → ℝ) := by
  refine continuous_tsum (fun n => ?_) summable_geometric_two (fun n Y => ?_)
  · refine continuous_const.mul ?_
    rcases (Encodable.decode n : Option (List Bool)) with _ | w
    · exact continuous_const
    · exact (isClopen_occ w).continuous_indicator continuous_one
  · rw [Real.norm_eq_abs, abs_of_nonneg (fS_term Y n).1]; exact (fS_term Y n).2

lemma fS_mono {Y Y' : Sh B} (h : Y.1 ⊆ Y'.1) : fS Y ≤ fS Y' := by
  refine Summable.tsum_le_tsum (fun n => ?_) (fS_summable Y) (fS_summable Y')
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases (Encodable.decode n : Option (List Bool)) with _ | w
  · exact le_rfl
  · by_cases hw : w ∈ Lg Y.1
    · simp [Set.indicator, hw, Lg_mono h hw]
    · by_cases hw' : w ∈ Lg Y'.1 <;> simp [Set.indicator, hw, hw']

/-- `f` is strictly increasing under strict inclusion. -/
lemma fS_strict {Y Y' : Sh B} (h : Y.1 ⊆ Y'.1) (hne : Y ≠ Y') : fS Y < fS Y' := by
  obtain ⟨w, hw', hw⟩ : ∃ w ∈ Lg Y'.1, w ∉ Lg Y.1 := by
    by_contra hcon; push Not at hcon
    exact hne (Subtype.ext (subset_antisymm h (le_of_lang hcon)))
  refine Summable.tsum_lt_tsum (i := Encodable.encode w) (fun n => ?_) ?_ (fS_summable Y)
    (fS_summable Y')
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases (Encodable.decode n : Option (List Bool)) with _ | w
    · exact le_rfl
    · by_cases hw : w ∈ Lg Y.1
      · simp [Set.indicator, hw, Lg_mono h hw]
      · by_cases hw' : w ∈ Lg Y'.1 <;> simp [Set.indicator, hw, hw']
  · simp [Set.indicator, hw, hw']

/-! ### Orbit closures -/

/-- The orbit closure of a point of `Z`. -/
def Ob (x : B.Z) : Sh B := ⟨{y | ∀ (a : ℤ) (n : ℕ), ∃ b : ℤ, wd x.1 b n = wd y a n},
  ⟨x.1, fun a n => ⟨a, rfl⟩⟩, by
    have : {y : ℤ → Bool | ∀ (a : ℤ) (n : ℕ), ∃ b : ℤ, wd x.1 b n = wd y a n} =
        ⋂ a : ℤ, ⋂ n : ℕ, {y | (fun v => ∃ b : ℤ, wd x.1 b n = v) (wd y a n)} := by ext; simp
    rw [this]
    exact isClosed_iInter fun a => isClosed_iInter fun n =>
      (isClosed_wd a n fun v => ∃ b : ℤ, wd x.1 b n = v).1,
  fun y => ⟨fun h a n => by simpa [wd_zsh] using h (a - 1) n,
    fun h a n => by simpa [wd_zsh] using h (a + 1) n⟩,
  fun y hy => mem_of_words B.closed B.inv fun n => by
    obtain ⟨b, hb⟩ := hy (-n) (2 * n)
    rw [← hb]; exact wd_mem_Lg x.2 _ _⟩

lemma mem_Lg_Ob {x : B.Z} {w : List Bool} : w ∈ Lg (Ob x).1 ↔ ∃ a : ℤ, wd x.1 a w.length = w := by
  constructor
  · rintro ⟨y, hy, a, ha⟩
    obtain ⟨b, hb⟩ := hy a w.length
    exact ⟨b, hb.trans ha⟩
  · rintro ⟨a, ha⟩; exact ⟨x.1, fun a n => ⟨a, rfl⟩, a, ha⟩

lemma self_mem_Ob (x : B.Z) : x.1 ∈ (Ob x).1 := fun a _ => ⟨a, rfl⟩

lemma Ob_sub {Y : Sh B} {x : B.Z} (hx : x.1 ∈ Y.1) : (Ob x).1 ⊆ Y.1 :=
  le_of_lang (Y := Ob x) fun w hw => by
    obtain ⟨a, ha⟩ := mem_Lg_Ob.1 hw; exact ⟨x.1, hx, a, ha⟩

/-- `Δ` on `Z`. -/
def DZ1 (x : B.Z) : B.Z := ⟨DD x.1, B.der.subset ⟨x.1, x.2, rfl⟩⟩

lemma continuous_DZ1 : Continuous (DZ1 : B.Z → B.Z) :=
  (continuous_DD.comp continuous_subtype_val).subtype_mk _

/-- `O(Δx) = T O(x)`. -/
lemma Ob_DZ1 (x : B.Z) : Ob (DZ1 x) = T (Ob x) := by
  have hN : NoTri x.1 := noTri_of_mem_Xs (B.sub x.2)
  apply Subtype.ext
  refine subset_antisymm (Ob_sub ⟨x.1, self_mem_Ob x, rfl⟩) (le_of_lang fun w hw => ?_)
  obtain ⟨c, hc⟩ := mem_Lg_T.1 hw
  obtain ⟨a, ha⟩ := mem_Lg_Ob.1 hc
  rw [wd_Fr_iff hN] at ha
  obtain ⟨k, hk⟩ := exists_inRun hN (a + 1)
  refine mem_Lg_Ob.2 ⟨k, ?_⟩
  change wd (DD x.1) k w.length = w
  have := hk.DD_eq hN
  rw [DD_of_isRS ha.1] at this
  rw [← ha.2.2, this, wd_zsh, zero_add, length_wd]

lemma measurable_Ob : Measurable (Ob : B.Z → Sh B) := measurable_to_Sh fun w => by
  have : {x : B.Z | w ∈ Lg (Ob x).1} = ⋃ a : ℤ, Subtype.val ⁻¹' {x | wd x a w.length = w} := by
    ext x; simp [mem_Lg_Ob]
  rw [this]
  exact .iUnion fun a => ((isClosed_wd a _ (· = w)).isOpen.preimage
    continuous_subtype_val).measurableSet

end DZ
end Kol
