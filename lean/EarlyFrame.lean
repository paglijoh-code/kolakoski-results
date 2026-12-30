import EarlyChain

/-! early-atoms: limiting shares below a list of roots, and why an occurrence inside a narrow
cover is carried by at most two paths. -/
namespace Kol.Early
open Kol.Pairs Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Desc Filter Topology
variable {R : ℕ → ℕ → ℕ} {c : ℕ → ℕ → ℝ} {α γ : ℝ} {ω ω' : ℕ → ℕ} {n J s e : ℕ → ℕ} {H : ℕ}

lemma row_add (i y : ℕ) : Kol.u i+y ≤ Kol.u (i+y) := by
  induction y with
  | zero => exact le_rfl
  | succ y ih =>
    have q := row_iter (i+y) 1
    rw [Function.iterate_one] at q
    have r := u_ge (i+y)
    have w := spread 2 (Kol.u (i+y)-2)
    rw [show P 2 = 3 by decide,show 2+(Kol.u (i+y)-2) = Kol.u (i+y) by omega] at w
    change Kol.u i+(y+1) ≤ Kol.u (i+y+1)
    omega

/-! ### Extraction -/

/-- Countably many eventually bounded real sequences converge together along a subsequence. -/
theorem extract_real {ι : Type} [Countable ι] (f : ℕ → ι → ℝ) (B : ι → ℝ)
    (h : ∀ i, ∀ᶠ j in atTop, |f j i| ≤ B i) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c : ι → ℝ,
    ∀ i, Tendsto (fun j => f (φ j) i) atTop (𝓝 (c i)) := by
  let q : ℕ → ∀ i, Set.Icc (-|B i|) |B i| := fun j i =>
    ⟨max (-|B i|) (min |B i| (f j i)),le_max_left _ _,
      max_le (by have := abs_nonneg (B i); linarith) (min_le_left _ _)⟩
  obtain ⟨c,φ,hφ,g⟩ := CompactSpace.tendsto_subseq q
  refine ⟨φ,hφ,fun i => c i,fun i => ?_⟩
  refine ((continuous_subtype_val.tendsto _).comp ((tendsto_pi_nhds.mp g) i)).congr' ?_
  filter_upwards [hφ.tendsto_atTop.eventually (h i)] with j hj
  have a := abs_le.mp (hj.trans (le_abs_self _))
  change max (-|B i|) (min |B i| (f (φ j) i)) = _
  rw [min_eq_right a.2,max_eq_right a.1]

/-- Countably many bit sequences become constant together along a subsequence. -/
theorem extract_bool {ι : Type} [Countable ι] (f : ℕ → ι → Bool) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∃ c : ι → Bool, ∀ i, ∀ᶠ j in atTop, f (φ j) i = c i := by
  obtain ⟨c,φ,hφ,g⟩ := CompactSpace.tendsto_subseq f
  exact ⟨φ,hφ,c,fun i => ((tendsto_pi_nhds.mp g) i).eventually
    (IsOpen.mem_nhds (isOpen_discrete {c i}) rfl)⟩

/-! ### Systems of cells and their paths -/

/-- Cuts of a forest and their limiting positions: the site y+1 of level i has the children
R i y + 1, …, R i (y+1) at level i+1, and its cell is [c i y, c i (y+1)]. -/
structure Sys (R : ℕ → ℕ → ℕ) (c : ℕ → ℕ → ℝ) : Prop where
  root : ∀ i, R i 0 = 0
  step : ∀ i y, R i y < R i (y+1)
  zero : ∀ i, c i 0 = 0
  mono : ∀ i, Monotone (c i)
  next : ∀ i y, c (i+1) (R i y) = c i y

/-- A path chooses one child at each step. -/
def Walk (R : ℕ → ℕ → ℕ) (ω : ℕ → ℕ) : Prop :=
  ∀ i, R i (ω i) ≤ ω (i+1) ∧ ω (i+1) < R i (ω i+1)

/-- The length of the intersection of a cell with [α,γ]. -/
noncomputable def inter (c : ℕ → ℕ → ℝ) (α γ : ℝ) (i x : ℕ) : ℝ :=
  max 0 (min (c i (x+1)) γ-max (c i x) α)

/-- The intersection mass of a path. -/
noncomputable def interMass (c : ℕ → ℕ → ℝ) (α γ : ℝ) (ω : ℕ → ℕ) : ℝ := ⨅ i, inter c α γ i (ω i)

lemma inter_nonneg (i x : ℕ) : 0 ≤ inter c α γ i x := le_max_left _ _

lemma inter_pos {i x : ℕ} : 0 < inter c α γ i x ↔
    c i x < c i (x+1) ∧ c i x < γ ∧ α < c i (x+1) ∧ α < γ := by
  unfold inter
  rw [lt_max_iff]
  simp only [lt_self_iff_false,false_or,sub_pos,max_lt_iff,lt_min_iff]
  tauto

lemma walk_of (S : Sys R c) (p : ℝ → Prop) (down : ∀ a b, a ≤ b → p b → p a) (p0 : p 0)
    (big : ∃ W, ¬ p (c 0 W)) : ∃ ω, Walk R ω ∧ ∀ i, p (c i (ω i)) ∧ ¬ p (c i (ω i+1)) := by
  classical
  have all (i : ℕ) : ∃ W, ¬ p (c i W) := by
    induction i with
    | zero => exact big
    | succ i ih => obtain ⟨W,h⟩ := ih; exact ⟨R i W,by rwa [S.next]⟩
  have one (i : ℕ) : ∃ y, p (c i y) ∧ ¬ p (c i (y+1)) := by
    have h := Nat.find_spec (all i)
    rcases q : Nat.find (all i) with _ | y
    · rw [q,S.zero] at h; exact absurd p0 h
    · rw [q] at h
      exact ⟨y,not_not.mp (Nat.find_min (all i) (show y < Nat.find (all i) by omega)),h⟩
  choose ω h using one
  refine ⟨ω,fun i => ⟨?_,?_⟩,h⟩
  · by_contra! l
    refine (h (i+1)).2 (down _ _ (S.mono (i+1) l) ?_)
    rw [S.next]; exact (h i).1
  · by_contra! l
    refine (h i).2 (down _ _ (le_of_eq_of_le (S.next i _).symm (S.mono (i+1) l)) (h (i+1)).1)

lemma inter_step (S : Sys R c) (h : Walk R ω) (i : ℕ) :
    inter c α γ (i+1) (ω (i+1)) ≤ inter c α γ i (ω i) := by
  have a := S.mono (i+1) (h i).1
  have b := S.mono (i+1) (h i).2
  rw [S.next] at a b
  exact max_le_max le_rfl (sub_le_sub (min_le_min b le_rfl) (max_le_max a le_rfl))

lemma inter_anti (S : Sys R c) (h : Walk R ω) : Antitone fun i => inter c α γ i (ω i) :=
  antitone_nat_of_succ_le (inter_step S h)

lemma interMass_eq (S : Sys R c) (h : Walk R ω) {v : ℝ} (i₀ : ℕ)
    (e : ∀ i ≥ i₀, inter c α γ i (ω i) = v) : interMass c α γ ω = v := by
  have bdd : BddBelow (Set.range fun i => inter c α γ i (ω i)) :=
    ⟨0,by rintro _ ⟨i,rfl⟩; exact inter_nonneg _ _⟩
  apply le_antisymm
  · exact (ciInf_le bdd i₀).trans (e i₀ le_rfl).le
  · refine le_ciInf fun i => ?_
    rcases le_total i₀ i with l | l
    · exact (e i l).ge
    · exact (e i₀ le_rfl).ge.trans (inter_anti S h l)

/-- The mass of a path is at least its intersection mass. -/
lemma interMass_le (S : Sys R c) (ω : ℕ → ℕ) : interMass c α γ ω ≤ mass c ω := by
  refine le_ciInf fun i => ?_
  refine (ciInf_le ⟨0,by rintro _ ⟨i,rfl⟩; exact inter_nonneg _ _⟩ i).trans ?_
  have := S.mono i (Nat.le_succ (ω i))
  exact max_le (sub_nonneg.mpr this) (sub_le_sub (min_le_left _ _) (le_max_left _ _))

/-- Two paths, possibly equal, carry the whole interval [α,γ]. -/
structure Carried (R : ℕ → ℕ → ℕ) (c : ℕ → ℕ → ℝ) (α γ : ℝ) (ω ω' : ℕ → ℕ) : Prop where
  walk : Walk R ω
  walk' : Walk R ω'
  /-- At every level exactly the cells of the two paths have positive intersection. -/
  only : ∀ i x, 0 < inter c α γ i x ↔ x = ω i ∨ x = ω' i
  /-- The intersection masses add to the length of the interval. -/
  whole : (ω = ω' ∧ interMass c α γ ω = γ-α) ∨
    (ω ≠ ω' ∧ interMass c α γ ω+interMass c α γ ω' = γ-α)
  /-- One of the two is an atom of at least half the length. -/
  half : (γ-α)/2 ≤ mass c ω ∨ (γ-α)/2 ≤ mass c ω'

/-- **At most two paths.** If no cell lies strictly between two cells that meet the interval,
at most two paths carry it. -/
theorem two_paths (S : Sys R c) (a0 : 0 ≤ α) (ag : α < γ) (big : ∃ W, γ ≤ c 0 W)
    (thin : ∀ i x y, α < c i (x+1) → c i y < γ → y ≤ x+1) : ∃ ω ω', Carried R c α γ ω ω' := by
  obtain ⟨W,big⟩ := big
  obtain ⟨ω,w,h⟩ := walk_of S (fun v => v ≤ α) (fun _ _ l q => l.trans q) a0
    ⟨W,not_le.mpr (ag.trans_le big)⟩
  obtain ⟨ω',w',h'⟩ := walk_of S (fun v => v < γ) (fun _ _ l q => l.trans_lt q) (a0.trans_lt ag)
    ⟨W,not_lt.mpr big⟩
  have h (i) : c i (ω i) ≤ α ∧ α < c i (ω i+1) := ⟨(h i).1,not_le.mp (h i).2⟩
  have h' (i) : c i (ω' i) < γ ∧ γ ≤ c i (ω' i+1) := ⟨(h' i).1,not_lt.mp (h' i).2⟩
  have lt (i) {x y : ℕ} (l : c i x < c i y) : x < y := (S.mono i).reflect_lt l
  have near (i) : ω' i ≤ ω i+1 := thin i _ _ (h i).2 (h' i).1
  have ord (i) : ω i ≤ ω' i := Nat.lt_succ_iff.mp (lt i ((h i).1.trans_lt (ag.trans_le (h' i).2)))
  have only (i x) : 0 < inter c α γ i x ↔ x = ω i ∨ x = ω' i := by
    rw [inter_pos]
    constructor
    · rintro ⟨-,b,d,-⟩
      have a1 : ω i < x+1 := lt i ((h i).1.trans_lt d)
      have a2 : x < ω' i+1 := lt i (b.trans_le (h' i).2)
      have := near i
      omega
    · rintro (rfl | rfl)
      · exact ⟨(h i).1.trans_lt (h i).2,(h i).1.trans_lt ag,(h i).2,ag⟩
      · exact ⟨(h' i).1.trans_le (h' i).2,(h' i).1,ag.trans_le (h' i).2,ag⟩
  have whole : (ω = ω' ∧ interMass c α γ ω = γ-α) ∨
      (ω ≠ ω' ∧ interMass c α γ ω+interMass c α γ ω' = γ-α) := by
    by_cases eq : ω = ω'
    · refine Or.inl ⟨eq,interMass_eq S w 0 fun i _ => ?_⟩
      have b := (h' i).2
      rw [← eq] at b
      unfold inter
      rw [min_eq_right b,max_eq_right (h i).1,max_eq_right (sub_nonneg.mpr ag.le)]
    · obtain ⟨i₀,ne⟩ := Function.ne_iff.mp eq
      have split : ∀ i ≥ i₀, ω' i = ω i+1 ∧ c i (ω i+1) = c i₀ (ω i₀+1) := by
        intro i l
        induction i, l using Nat.le_induction with
        | base => exact ⟨by have := near i₀; have := ord i₀; omega,rfl⟩
        | succ i _ ih =>
          have a := (w i).2
          have b := (w' i).1
          rw [ih.1] at b
          have d := near (i+1)
          have e : ω' (i+1) = ω (i+1)+1 := by omega
          have f : ω (i+1)+1 = R i (ω i+1) := by omega
          exact ⟨e,by rw [f,S.next,ih.2]⟩
      have lo : α < c i₀ (ω i₀+1) := (h i₀).2
      have hi : c i₀ (ω i₀+1) < γ := by
        have := (h' i₀).1
        rwa [(split i₀ le_rfl).1] at this
      refine Or.inr ⟨eq,?_⟩
      rw [interMass_eq (v := c i₀ (ω i₀+1)-α) S w i₀ fun i l => ?_,
        interMass_eq (v := γ-c i₀ (ω i₀+1)) S w' i₀ fun i l => ?_]
      · ring
      · unfold inter
        rw [min_eq_right (h' i).2,(split i l).1,(split i l).2,max_eq_left lo.le,
          max_eq_right (sub_nonneg.mpr hi.le)]
      · unfold inter
        rw [(split i l).2,min_eq_left hi.le,max_eq_right (h i).1,
          max_eq_right (sub_nonneg.mpr lo.le)]
  refine ⟨ω,ω',w,w',only,whole,?_⟩
  have m := interMass_le (α := α) (γ := γ) S ω
  have m' := interMass_le (α := α) (γ := γ) S ω'
  rcases whole with ⟨-,q⟩ | ⟨-,q⟩
  · left; linarith
  · by_contra! g
    linarith [g.1,g.2]

/-! ### Limiting shares below roots -/

/-- The position at the final level J of the cut y after the first descendant of the root cut,
i levels below the roots. -/
def place (J s e : ℕ → ℕ) (i y j : ℕ) : ℕ := P^[J j-s j-i] (P^[i] (e j)+y)

/-- The normalized position at level J, measured from the root cut e of level s. -/
noncomputable def rel (n J s e : ℕ → ℕ) (x : ℕ → ℕ) (j : ℕ) : ℝ :=
  ((x j:ℝ)-P^[J j-s j] (e j))/n j

/-- Along the sequence the ordered trees below the roots after cut e of level s become constant,
and the positions at level J of all their cuts, divided by n, converge. -/
structure Frame (n J s e : ℕ → ℕ) (R : ℕ → ℕ → ℕ) (c : ℕ → ℕ → ℝ) : Prop where
  len : Tendsto n atTop atTop
  deep : Tendsto (fun j => J j-s j) atTop atTop
  tree : ∀ i y, ∀ᶠ j in atTop, P (P^[i] (e j)+y) = P^[i+1] (e j)+R i y
  lim : ∀ i y, Tendsto (rel n J s e (place J s e i y)) atTop (𝓝 (c i y))

lemma Frame.comp (h : Frame n J s e R c) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Frame (n ∘ φ) (J ∘ φ) (s ∘ φ) (e ∘ φ) R c :=
  ⟨h.len.comp hφ.tendsto_atTop,h.deep.comp hφ.tendsto_atTop,
    fun i y => hφ.tendsto_atTop.eventually (h.tree i y),
    fun i y => (h.lim i y).comp hφ.tendsto_atTop⟩

lemma rel_mono {x y : ℕ → ℕ} {j : ℕ} (l : x j ≤ y j) : rel n J s e x j ≤ rel n J s e y j :=
  div_le_div_of_nonneg_right (sub_le_sub_right (by exact_mod_cast l) _) (Nat.cast_nonneg _)

lemma rel_lt {x y : ℕ → ℕ} {j : ℕ} (l : rel n J s e x j < rel n J s e y j) : x j < y j := by
  by_contra! g
  exact absurd (rel_mono g) (not_le.mpr l)

lemma place_next {i y v j : ℕ} (h : P (P^[i] (e j)+y) = P^[i+1] (e j)+v) (l : i+1 ≤ J j-s j) :
    place J s e (i+1) v j = place J s e i y j := by
  unfold place
  rw [← h,← Function.iterate_succ_apply,show (J j-s j-(i+1)).succ = J j-s j-i by omega]

lemma Frame.sys (h : Frame n J s e R c) : Sys R c where
  root i := by
    obtain ⟨j,hj⟩ := (h.tree i 0).exists
    rw [Nat.add_zero,Function.iterate_succ_apply'] at hj
    omega
  step i y := by
    obtain ⟨j,a,b⟩ := ((h.tree i y).and (h.tree i (y+1))).exists
    have : P (P^[i] (e j)+y) < P (P^[i] (e j)+(y+1)) := P_lt_succ _
    omega
  zero i := by
    refine tendsto_nhds_unique (h.lim i 0) (tendsto_const_nhds.congr' ?_)
    filter_upwards [tendsto_atTop.mp h.deep i] with j hj
    unfold rel place
    rw [Nat.add_zero,← Function.iterate_add_apply,Nat.sub_add_cancel hj,sub_self,zero_div]
  mono i x y l := le_of_tendsto_of_tendsto' (h.lim i x) (h.lim i y) fun j =>
    rel_mono (iter_mono _ (Nat.add_le_add_left l _))
  next i y := by
    refine tendsto_nhds_unique (h.lim (i+1) _) ((h.lim i y).congr' ?_)
    filter_upwards [h.tree i y,tendsto_atTop.mp h.deep (i+1)] with j a b
    unfold rel
    rw [place_next a b]

/-- Shares are limits of the actual shares. -/
lemma Frame.share_lim (h : Frame n J s e R c) (i x : ℕ) :
    Tendsto (fun j => ((place J s e i (x+1) j:ℝ)-place J s e i x j)/n j) atTop
      (𝓝 (share c i x)) := by
  refine ((h.lim i (x+1)).sub (h.lim i x)).congr fun j => ?_
  unfold rel
  rw [← sub_div]
  congr 1
  ring

/-- `inter` is the limit of the actual lengths of intersection with (x,z]. -/
lemma Frame.inter_lim (h : Frame n J s e R c) {x z : ℕ → ℕ}
    (hx : Tendsto (rel n J s e x) atTop (𝓝 α)) (hz : Tendsto (rel n J s e z) atTop (𝓝 γ))
    (i y : ℕ) : Tendsto (fun j => ((Finset.Ioc (place J s e i y j) (place J s e i (y+1) j) ∩
      Finset.Ioc (x j) (z j)).card:ℝ)/n j) atTop (𝓝 (inter c α γ i y)) := by
  refine (tendsto_const_nhds.max (((h.lim i (y+1)).min hz).sub ((h.lim i y).max hx))).congr
    fun j => ?_
  rw [Finset.Ioc_inter_Ioc,Nat.card_Ioc]
  unfold rel
  rw [min_div_div_right (Nat.cast_nonneg _),max_div_div_right (Nat.cast_nonneg _),
    min_sub_sub_right,max_sub_sub_right,← sub_div,sub_sub_sub_cancel_right]
  rcases le_total (max (place J s e i y j) (x j)) (min (place J s e i (y+1) j) (z j)) with l | l
  · rw [Nat.cast_sub l,Nat.cast_min,Nat.cast_max,max_eq_right]
    refine div_nonneg (sub_nonneg.mpr ?_) (Nat.cast_nonneg _)
    exact_mod_cast l
  · rw [Nat.sub_eq_zero_of_le l,Nat.cast_zero,zero_div,max_eq_left]
    refine div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ?_) (Nat.cast_nonneg _)
    exact_mod_cast l

/-- **Existence of the limits.** -/
theorem exists_frame (hn : Tendsto n atTop atTop) (L : ∀ j, Least (n j) (J j))
    (hs : ∀ j, s j ≤ J j) (deep : Tendsto (fun j => J j-s j) atTop atTop)
    (he : ∀ j, e j ≤ Kol.u (s j+H)) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ R c,
      Frame (n ∘ φ) (J ∘ φ) (s ∘ φ) (e ∘ φ) R c := by
  obtain ⟨φ,hφ,l,hl⟩ := extract_bool fun j (p : ℕ × ℕ) => k (P^[p.1] (e j)+p.2)
  have bound (p : ℕ × ℕ) : ∀ᶠ j in atTop,
      |rel n J s e (place J s e p.1 p.2) j| ≤ 2^(H+p.2+1) := by
    filter_upwards [tendsto_atTop.mp deep p.1,tendsto_atTop.mp hn 1] with j d n1
    have np : (0:ℝ) < n j := by exact_mod_cast n1
    have lo : P^[J j-s j] (e j) ≤ place J s e p.1 p.2 j := by
      unfold place
      calc _ = P^[J j-s j-p.1] (P^[p.1] (e j)) := by
            rw [← Function.iterate_add_apply,Nat.sub_add_cancel d]
        _ ≤ _ := iter_mono _ (Nat.le_add_right _ _)
    have up : place J s e p.1 p.2 j ≤ 2^(H+p.2+1)*n j := by
      have a := iter_mono p.1 (he j)
      rw [row_iter] at a
      have := iter_mono (J j-s j-p.1) ((Nat.add_le_add_right a p.2).trans (row_add _ _))
      rw [row_iter] at this
      have hs := hs j
      rw [show s j+H+p.1+p.2+(J j-s j-p.1) = J j+(H+p.2) by omega] at this
      exact this.trans ((L j).up n1 _)
    unfold rel
    have lo' : (P^[J j-s j] (e j):ℝ) ≤ place J s e p.1 p.2 j := by exact_mod_cast lo
    have up' : (place J s e p.1 p.2 j:ℝ) ≤ 2^(H+p.2+1)*n j := by exact_mod_cast up
    rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr lo') np.le),div_le_iff₀ np]
    have : (0:ℝ) ≤ P^[J j-s j] (e j) := Nat.cast_nonneg _
    linarith
  obtain ⟨ψ,hψ,c,hc⟩ := extract_real (fun j (p : ℕ × ℕ) => rel n J s e (place J s e p.1 p.2) (φ j))
    (fun p => 2^(H+p.2+1)) (fun p => hφ.tendsto_atTop.eventually (bound p))
  have both := hφ.comp hψ
  refine ⟨φ ∘ ψ,both,fun i y => ∑ x ∈ Finset.range y, val (l (i,x)),fun i y => c (i,y),
    hn.comp both.tendsto_atTop,deep.comp both.tendsto_atTop,fun i y => ?_,fun i y => hc (i,y)⟩
  induction y with
  | zero =>
    refine Eventually.of_forall fun j => ?_
    rw [Function.iterate_succ_apply']
    simp
  | succ y ih =>
    filter_upwards [ih,hψ.tendsto_atTop.eventually (hl (i,y))] with j a b
    rw [Finset.sum_range_succ,← Nat.add_assoc,P_succ,a,← b]
    exact Nat.add_assoc _ _ _

/-- **A narrow cover traps no cell.** If the word (x,z] lies in the image of at most seven sites
at a level that goes to infinity below the roots, two cells meeting it are equal or adjacent. -/
theorem Frame.thin (h : Frame n J s e R c) (U : Unbounded) {x z p t : ℕ → ℕ}
    (cov : ∀ᶠ j in atTop, P^[t j] (p j-3) ≤ x j ∧ z j ≤ P^[t j] (p j+4))
    (far : Tendsto (fun j => J j-s j-t j) atTop atTop)
    (hx : Tendsto (rel n J s e x) atTop (𝓝 α)) (hz : Tendsto (rel n J s e z) atTop (𝓝 γ))
    (i u v : ℕ) (a : α < c i (u+1)) (b : c i v < γ) : v ≤ u+1 := by
  by_contra! l
  obtain ⟨g,grow⟩ := uniform_growth U 8
  obtain ⟨j,⟨cx,cz⟩,d,a,b⟩ := (cov.and ((tendsto_atTop.mp far (i+g+1)).and
    ((hx.eventually_lt (h.lim i (u+1)) a).and ((h.lim i v).eventually_lt hz b)))).exists
  have a := rel_lt a
  have b := rel_lt b
  have b : place J s e i (u+1+1) j < z j :=
    lt_of_le_of_lt (iter_mono _ (Nat.add_le_add_left l _)) b
  unfold place at a b
  rw [show J j-s j-i = t j+(J j-s j-t j-i) by omega,Function.iterate_add_apply] at a b
  have a := (iter_mono (t j)).reflect_lt (cx.trans_lt a)
  have b := (iter_mono (t j)).reflect_lt (b.trans_le cz)
  have := grow (J j-s j-t j-i) (by omega) (P^[i] (e j)+(u+1)) (by omega)
  rw [show P^[i] (e j)+(u+1)+1 = P^[i] (e j)+(u+1+1) from rfl] at this
  omega

#print axioms Kol.Early.two_paths
#print axioms Kol.Early.Frame.thin
#print axioms Kol.Early.exists_frame
#print axioms Kol.Early.Frame.inter_lim
end Kol.Early
