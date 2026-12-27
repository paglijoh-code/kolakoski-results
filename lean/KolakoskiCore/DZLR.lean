/-
dekking-zero-one, §9.7: linear recurrence and the finite condition (9.4); (iii) ⟹ (iv).
-/
import KolakoskiCore.DZSel

/-!
* `LRl`, `LR Y`: linear recurrence of a language / of a set of points (a point `x` is LR when
  `LR {x}`); `LR.minSub`, `LR.pc_le`, `LR.ne_Xs`.
* `Cy p V`: a cycle (9.4) of `p` nonempty graphs, on the disjoint union `V` of the vertex sets.
* `Cy.exists_LR`: a finite cycle gives a proper minimal LR subshift `Z` with `T^q Z = Z`.
-/

namespace Kol
namespace DZ

open List TT TZ OM Set FG MeasureTheory Filter Topology

/-! ### Linear recurrence -/

/-- A language is linearly recurrent: for some integer `C ≥ 1` and every `ℓ ≥ 1`, every word of
length `Cℓ` contains every word of length `ℓ`. -/
def LRl (L : Set (List Bool)) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ l : ℕ, 1 ≤ l → ∀ w ∈ L, w.length = C * l → ∀ u ∈ L, u.length = l → u <:+: w

/-- A subshift, or a single point `{x}`, is linearly recurrent. -/
def LR (Y : Set (ℤ → Bool)) : Prop := LRl (Lg Y)

lemma LR.anti {Y Y' : Set (ℤ → Bool)} (h : LR Y) (hs : Y' ⊆ Y) : LR Y' := by
  obtain ⟨C, hC, H⟩ := h
  exact ⟨C, hC, fun l hl w hw hwl u hu hul => H l hl w (Lg_mono hs hw) hwl u (Lg_mono hs hu) hul⟩

/-- An LR subshift is minimal. -/
lemma LR.minSub {Y : Set (ℤ → Bool)} (h : LR Y) (hne : Y.Nonempty) (hc : IsClosed Y)
    (hi : ∀ x, zsh 1 x ∈ Y ↔ x ∈ Y) : MinSub Y := by
  obtain ⟨C, hC, H⟩ := h
  refine ⟨hne, hc, hi, fun A hA ⟨y, hy⟩ hAc hAi => subset_antisymm hA fun x hx => ?_⟩
  refine mem_of_words hAc hAi fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨y, hy, 0, by simp [wd]⟩
  · exact Lg_infix (H (2 * n) (by omega) _ (wd_mem_Lg (hA hy) 0 (C * (2 * n))) (length_wd _ _ _) _
      (wd_mem_Lg hx _ _) (length_wd _ _ _)) (wd_mem_Lg hy _ _)

/-- An LR subshift has `p(s) ≤ (C + 1)s`. -/
lemma LR.pc_le {Y : Set (ℤ → Bool)} (h : LR Y) (hne : Y.Nonempty) :
    ∃ C : ℕ, ∀ s, 1 ≤ s → pc Y s ≤ C * s := by
  classical
  obtain ⟨C, hC, H⟩ := h
  obtain ⟨y, hy⟩ := hne
  refine ⟨C + 1, fun s hs => ?_⟩
  have h1 : Lw Y s ⊆ ((Finset.range ((C + 1) * s)).image fun i : ℕ => wd y i s : Finset _) := by
    rintro u ⟨hu, hul⟩
    obtain ⟨A, D, e⟩ := H s hs _ (wd_mem_Lg hy 0 (C * s)) (length_wd _ _ _) u hu hul
    have hl := congrArg List.length e
    simp only [length_append, length_wd, hul] at hl
    rw [Finset.coe_image]
    refine ⟨A.length, by simp only [Finset.coe_range, Set.mem_Iio]; nlinarith, ?_⟩
    have e1 := e
    rw [show C * s = A.length + (s + D.length) by omega, wd_add, wd_add, append_assoc] at e1
    have e2 := (List.append_inj e1 (by simp)).2
    have e3 := (List.append_inj e2 (by simp [hul])).1
    rw [e3]; simp
  refine (ncard_le_ncard h1 (Finset.finite_toSet _)).trans ?_
  rw [ncard_coe_finset]
  exact Finset.card_image_le.trans (by simp)

/-- Linear complexity is incompatible with `Y = X`. -/
lemma ne_Xs_of_linear {Y : Set (ℤ → Bool)} (h : ∃ C : ℕ, ∀ s, 1 ≤ s → pc Y s ≤ C * s) :
    Y ≠ Xs := by
  rintro rfl
  obtain ⟨C, hC⟩ := h
  obtain ⟨c, hc, H⟩ := theorem5a_pow
  set t := Real.log 2 / Real.log (79 / 50) with ht
  have ht0 : 0 < t := div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
  have h1 := (tendsto_rpow_atTop ht0).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨s, hs1, hs⟩ := ((h1.eventually_gt_atTop ((C : ℝ) / c)).and (eventually_ge_atTop 1)).exists
  have h2 := (H s hs).trans (Nat.cast_le.2 (hC s hs))
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  rw [Real.rpow_add hs0, Real.rpow_one] at h2
  push_cast at h2
  simp only [Function.comp_apply] at hs1
  rw [div_lt_iff₀ hc] at hs1
  nlinarith

/-! ### Two covering lemmas for concatenations -/

lemma infix_between {α : Type*} {A w D P m R : List α} (e : A ++ w ++ D = P ++ m ++ R)
    (h1 : A.length ≤ P.length) (h2 : P.length + m.length ≤ A.length + w.length) : m <:+: w := by
  rw [append_assoc, append_assoc] at e
  obtain ⟨P', rfl, e'⟩ | ⟨A', rfl, e'⟩ := List.append_eq_append_iff.1 e
  · rw [length_append] at h2
    rw [← append_assoc] at e'
    obtain ⟨w', e1, e2⟩ | ⟨w', e1, e2⟩ := List.append_eq_append_iff.1 e'
    · have : w' = [] := List.eq_nil_of_length_eq_zero (by
        have := congrArg List.length e1; simp only [length_append] at this; omega)
      subst this
      rw [append_nil] at e1; exact ⟨P', [], by simp [e1]⟩
    · exact ⟨P', w', e1.symm⟩
  · rw [length_append] at h1
    have : A' = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [nil_append] at e'
    obtain ⟨w', e1, e2⟩ | ⟨w', e1, e2⟩ := List.append_eq_append_iff.1 e'
    · exact ⟨[], w', by simp [e1]⟩
    · have : w' = [] := List.eq_nil_of_length_eq_zero (by
        have := congrArg List.length e1; simp only [length_append, append_nil] at this h2; omega)
      subst this
      exact ⟨[], [], by simpa using e1⟩

variable {V : Type}

/-- A short word lies in at most four consecutive blocks. -/
lemma cover_short {f : V → List Bool} {s : ℕ} {u : List Bool} (hu : u.length ≤ s) :
    ∀ {v : List V}, (∀ x y z, [x, y, z] <:+: v → s ≤ (f x).length + (f y).length + (f z).length) →
      u <:+: v.flatMap f → ∃ v', v' <:+: v ∧ v'.length ≤ 4 ∧ u <:+: v'.flatMap f := by
  intro v
  induction v with
  | nil => intro _ h; exact ⟨[], infix_rfl, by simp, h⟩
  | cons x v ih =>
    rintro H ⟨A, D, e⟩
    rw [flatMap_cons] at e
    by_cases hA : (f x).length ≤ A.length
    · obtain ⟨v', h1, h2, h3⟩ := ih (fun a b c h => H a b c (h.trans (suffix_cons _ _).isInfix)) (by
        rw [append_assoc] at e
        obtain ⟨P, e1, e2⟩ | ⟨P, rfl, e2⟩ := List.append_eq_append_iff.1 e
        · have : P = [] := List.eq_nil_of_length_eq_zero (by
            have := congrArg List.length e1; simp only [length_append] at this; omega)
          subst this; exact ⟨[], D, by simpa using e2⟩
        · exact ⟨P, D, by simpa using e2.symm⟩)
      exact ⟨v', h1.trans (suffix_cons _ _).isInfix, h2, h3⟩
    · match v, H, e with
      | [], _, e => exact ⟨[x], infix_rfl, by simp, A, D, by simpa using e⟩
      | [y], _, e => exact ⟨[x, y], infix_rfl, by simp, A, D, by simpa using e⟩
      | [y, z], _, e => exact ⟨[x, y, z], infix_rfl, by simp, A, D, by simpa using e⟩
      | y :: z :: t :: r, H, e =>
        refine ⟨[x, y, z, t], ⟨[], r, by simp⟩, by simp, ?_⟩
        have h1 := H y z t ⟨[x], r, by simp⟩
        refine infix_between (A := []) (D := r.flatMap f) (P := A) (R := D) ?_ (by simp) ?_
        · rw [e]; simp
        · simp only [flatMap_cons, flatMap_nil, length_append, length_nil]; omega

/-- A long word contains three consecutive blocks. -/
lemma cover_long {f : V → List Bool} {M : ℕ} (hM : 1 ≤ M) {w : List Bool} (hw : 4 * M ≤ w.length) :
    ∀ {v : List V}, (∀ x ∈ v, (f x).length ≤ M) → w <:+: v.flatMap f →
      ∃ x y z, [x, y, z] <:+: v ∧ [x, y, z].flatMap f <:+: w := by
  intro v
  induction v with
  | nil =>
    intro _ h
    have := h.length_le
    simp only [flatMap_nil, length_nil] at this; omega
  | cons x v ih =>
    rintro H ⟨A, D, e⟩
    rw [flatMap_cons] at e
    by_cases hA : (f x).length ≤ A.length
    · obtain ⟨a, b, c, h1, h2⟩ := ih (fun a h => H a (mem_cons_of_mem _ h)) (by
        rw [append_assoc] at e
        obtain ⟨P, e1, e2⟩ | ⟨P, rfl, e2⟩ := List.append_eq_append_iff.1 e
        · have : P = [] := List.eq_nil_of_length_eq_zero (by
            have := congrArg List.length e1; simp only [length_append] at this; omega)
          subst this; exact ⟨[], D, by simpa using e2⟩
        · exact ⟨P, D, by simpa using e2.symm⟩)
      exact ⟨a, b, c, h1.trans (suffix_cons _ _).isInfix, h2⟩
    · have hl := congrArg List.length e
      match v, H, e, hl with
      | [], H, _, hl =>
        have := H x (by simp)
        simp only [flatMap_nil, length_append, length_nil] at hl; omega
      | [y], H, _, hl =>
        have := H x (by simp); have := H y (by simp)
        simp only [flatMap_cons, flatMap_nil, length_append, length_nil] at hl; omega
      | [y, z], H, _, hl =>
        have := H x (by simp); have := H y (by simp); have := H z (by simp)
        simp only [flatMap_cons, flatMap_nil, length_append, length_nil] at hl; omega
      | y :: z :: t :: r, H, e, _ =>
        have h1 := H x (by simp); have h2 := H y (by simp); have h3 := H z (by simp)
        have h4 := H t (by simp)
        refine ⟨y, z, t, ⟨[x], r, by simp⟩, ?_⟩
        refine infix_between (P := f x) (R := r.flatMap f) (e.trans ?_) (by omega) ?_
        · simp
        · simp only [flatMap_cons, flatMap_nil, length_append, length_nil]; omega

/-! ### The finite condition (9.4) -/

/-- **Condition (9.4)**: a cycle of `p` nonempty directed graphs `G_0, …, G_{p-1}`, `G_p = G_0`.
`V` is the disjoint union of the vertex sets, `lev v` the index of the graph of `v`; letters and
bits are Booleans (`false = 1`, `true = 2` for letters; the letter `1 + e` is `e`). -/
structure Cy (p : ℕ) (V : Type) where
  /-- the index of the graph containing `v` -/
  lev : V → ZMod p
  /-- the edges -/
  adj : V → V → Prop
  /-- the label -/
  a : V → Bool
  /-- the bit -/
  e : V → Bool
  /-- the children -/
  ch : V → List V
  ne : ∀ i, ∃ v, lev v = i
  adj_lev : ∀ u v, adj u v → lev u = lev v
  path : ∀ v, ∃ π : ℤ → V, π 0 = v ∧ ∀ z, adj (π z) (π (z + 1))
  alt : ∀ u v, adj u v → e v = !e u
  ch_len : ∀ v, (ch v).length = val (a v)
  ch_lev : ∀ v, ∀ w ∈ ch v, lev w = lev v + 1
  ch_lab : ∀ v, ∀ w ∈ ch v, a w = e v
  ch_path : ∀ v, (ch v).IsChain adj
  ch_junc : ∀ u v, adj u v → ∀ w ∈ (ch u).getLast?, ∀ w' ∈ (ch v).head?, adj w w'

namespace Cy

variable {p : ℕ} (G : Cy p V)

/-- The substitution on paths of vertices. -/
def sb (π : List V) : List V := π.flatMap G.ch

/-- The labels along a path. -/
def lb (π : List V) : List Bool := π.map G.a

lemma sb_append (u v : List V) : G.sb (u ++ v) = G.sb u ++ G.sb v := flatMap_append

lemma it_append (n : ℕ) (u v : List V) : G.sb^[n] (u ++ v) = G.sb^[n] u ++ G.sb^[n] v := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, sb_append, ih]; rfl

lemma it_nil (n : ℕ) : G.sb^[n] [] = [] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

lemma it_flat (n : ℕ) (u : List V) : G.sb^[n] u = u.flatMap fun v => G.sb^[n] [v] := by
  induction u with
  | nil => exact G.it_nil n
  | cons x u ih => rw [← singleton_append, it_append, ih]; rfl

lemma lb_it (n : ℕ) (u : List V) :
    G.lb (G.sb^[n] u) = u.flatMap fun v => G.lb (G.sb^[n] [v]) := by
  conv_lhs => rw [it_flat, lb, map_flatMap]
  rfl

lemma ch_ne (v : V) : G.ch v ≠ [] := by
  intro h; have := G.ch_len v; rw [h] at this; cases h' : G.a v <;> simp [h', val] at this

lemma lb_ch (v : V) : G.lb (G.ch v) = replicate (val (G.a v)) (G.e v) := by
  rw [lb, List.eq_replicate_iff]
  refine ⟨by rw [length_map, G.ch_len], fun b hb => ?_⟩
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hb
  exact G.ch_lab _ _ hw

lemma lb_sb {v : V} {π : List V} (h : (v :: π).IsChain G.adj) :
    G.lb (G.sb (v :: π)) = E (G.e v) (G.lb (v :: π)) := by
  induction π generalizing v with
  | nil =>
    have := G.lb_ch v
    simpa [sb, lb, E] using this
  | cons w π ih =>
    rw [isChain_cons_cons] at h
    have h1 := ih h.2
    rw [G.alt _ _ h.1] at h1
    have h2 : G.lb (G.sb (v :: w :: π)) = G.lb (G.ch v) ++ G.lb (G.sb (w :: π)) := by
      simp [sb, lb]
    rw [h2, h1, lb_ch]; rfl

lemma chain_sb {π : List V} (h : π.IsChain G.adj) : (G.sb π).IsChain G.adj := by
  induction π with
  | nil => exact .nil
  | cons v π ih =>
    cases π with
    | nil => simpa [sb] using G.ch_path v
    | cons w π =>
      rw [isChain_cons_cons] at h
      change (G.ch v ++ G.sb (w :: π)).IsChain G.adj
      refine isChain_append.2 ⟨G.ch_path v, ih h.2, fun x hx y hy => ?_⟩
      refine G.ch_junc _ _ h.1 x hx y ?_
      change y ∈ (G.ch w ++ G.sb π).head? at hy
      rwa [head?_append_of_ne_nil _ (G.ch_ne w)] at hy

lemma chain_it (n : ℕ) {π : List V} (h : π.IsChain G.adj) : (G.sb^[n] π).IsChain G.adj := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact G.chain_sb ih

/-- The labels of the iterated images of a vertex form a tile word. -/
lemma lb_tile (n : ℕ) (v : V) : ∃ ts, ts.length = n ∧ G.lb (G.sb^[n] [v]) = W (G.a v) ts := by
  induction n with
  | zero => exact ⟨[], rfl, rfl⟩
  | succ n ih =>
    obtain ⟨ts, h1, h2⟩ := ih
    have h3 := G.chain_it n (isChain_singleton v)
    rw [Function.iterate_succ_apply']
    obtain ⟨w, π, e⟩ : ∃ w π, G.sb^[n] [v] = w :: π := by
      refine List.exists_cons_of_ne_nil fun h => ?_
      have := one_le_W (G.a v) ts
      rw [← h2, h] at this; simp [lb] at this
    rw [e] at h2 h3 ⊢
    refine ⟨ts ++ [G.e w], by simp [h1], ?_⟩
    rw [G.lb_sb h3, h2, W, W, Wf_snoc]

lemma smooth_it (n : ℕ) (v : V) : DB.Smooth (G.lb (G.sb^[n] [v])) := by
  obtain ⟨ts, -, h⟩ := G.lb_tile n v; rw [h]; exact smooth_W _ _

lemma length_lb (π : List V) : (G.lb π).length = π.length := length_map _

lemma one_le_it (n : ℕ) (v : V) : 1 ≤ (G.sb^[n] [v]).length := by
  obtain ⟨ts, -, h⟩ := G.lb_tile n v; rw [← length_lb, h]; exact one_le_W _ _

lemma it_ne {n : ℕ} {π : List V} (h : π ≠ []) : G.sb^[n] π ≠ [] := by
  obtain ⟨x, r, rfl⟩ := List.exists_cons_of_ne_nil h
  rw [← singleton_append, it_append]
  have := G.one_le_it n x
  intro h'; rw [append_eq_nil_iff] at h'; rw [h'.1] at this; simp at this

lemma length_sb_le (π : List V) : (G.sb π).length ≤ 2 * π.length := by
  induction π with
  | nil => simp [sb]
  | cons v π ih =>
    have h1 : G.sb (v :: π) = G.ch v ++ G.sb π := rfl
    have h2 : val (G.a v) ≤ 2 := by cases G.a v <;> simp [val]
    rw [h1, length_append, G.ch_len, length_cons]; omega

lemma length_it_le (n : ℕ) (π : List V) : (G.sb^[n] π).length ≤ 2 ^ n * π.length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine (G.length_sb_le _).trans ?_
    rw [pow_succ]; linarith

lemma it_infix (n : ℕ) {u v : List V} (h : u <:+: v) : G.sb^[n] u <:+: G.sb^[n] v := by
  obtain ⟨A, D, rfl⟩ := h
  exact ⟨G.sb^[n] A, G.sb^[n] D, by rw [it_append, it_append]⟩

lemma mem_infix {w : V} {π : List V} (h : w ∈ π) : [w] <:+: π := by
  obtain ⟨A, D, rfl⟩ := List.append_of_mem h; exact ⟨A, D, by simp⟩

/-! ### Growing vertices -/

/-- The images of `v` grow: a letter `2` appears at some step. -/
def Gr (v : V) : Prop := ∃ n, ∃ w ∈ G.sb^[n] [v], G.a w = true

lemma Gr.of_mem {G : Cy p V} {v w : V} {n : ℕ} (h : w ∈ G.sb^[n] [v]) (hw : G.Gr w) : G.Gr v := by
  obtain ⟨m, u, hu, h2⟩ := hw
  refine ⟨m + n, u, ?_, h2⟩
  rw [Function.iterate_add_apply]
  exact (G.it_infix m (mem_infix h)).subset hu

lemma exists_two {π : List V} (h : π.IsChain G.adj) (hl : 2 ≤ π.length) :
    ∃ v ∈ π, ∃ w ∈ G.ch v, G.a w = true := by
  match π, hl with
  | u :: v :: r, _ =>
    have h1 := G.alt _ _ (isChain_cons_cons.1 h).1
    have key : ∀ x, G.e x = true → ∃ w ∈ G.ch x, G.a w = true := fun x hx => by
      obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ (G.ch_ne x)
      exact ⟨w, hw, (G.ch_lab _ _ hw).trans hx⟩
    cases hu : G.e u
    · obtain h2 := key v (by rw [h1, hu]; rfl)
      exact ⟨v, by simp, h2⟩
    · exact ⟨u, by simp, key u hu⟩

lemma Gr.child {G : Cy p V} {v : V} (h : G.Gr v) : ∃ w ∈ G.sb [v], G.Gr w := by
  have key : ∀ n, ∀ w ∈ G.sb^[n + 1] [v], G.a w = true → ∃ w ∈ G.sb [v], G.Gr w := by
    intro n w hw hw2
    rw [Function.iterate_succ_apply, it_flat] at hw
    obtain ⟨u, hu, hw⟩ := List.mem_flatMap.1 hw
    exact ⟨u, hu, n, w, hw, hw2⟩
  obtain ⟨n, w, hw, h2⟩ := h
  cases n with
  | zero =>
    simp only [Function.iterate_zero, id, List.mem_singleton] at hw
    subst hw
    obtain ⟨u, hu, w', h3, h4⟩ := G.exists_two (π := G.sb [w])
      (G.chain_sb (isChain_singleton w)) (by simp [sb, G.ch_len, h2, val])
    exact key 1 w' (List.mem_flatMap.2 ⟨u, hu, h3⟩) h4
  | succ n => exact key n w hw h2

lemma Gr.desc {G : Cy p V} {v : V} (h : G.Gr v) (n : ℕ) : ∃ w ∈ G.sb^[n] [v], G.Gr w := by
  induction n with
  | zero => exact ⟨v, by simp, h⟩
  | succ n ih =>
    obtain ⟨w, h1, h2⟩ := ih
    obtain ⟨u, h3, h4⟩ := h2.child
    refine ⟨u, ?_, h4⟩
    rw [Function.iterate_succ_apply']
    exact (G.it_infix 1 (mem_infix h1)).subset h3

lemma Gr.tendsto {G : Cy p V} {v : V} (h : G.Gr v) :
    Tendsto (fun n => (G.sb^[n] [v]).length) atTop atTop := by
  obtain ⟨m, w, hw, h2⟩ := h
  refine (tendsto_add_atTop_iff_nat (m + 3)).1 (tendsto_atTop_mono (f := fun n => n) (fun n => ?_)
    tendsto_id)
  have h1 := (G.it_infix (n + 3) (mem_infix hw)).length_le
  rw [← Function.iterate_add_apply] at h1
  obtain ⟨ts, h3, h4⟩ := G.lb_tile (n + 3) w
  rw [← length_lb, h4, h2] at h1
  have h5 := tile_ge_self ts (by omega)
  rw [show n + (m + 3) = n + 3 + m by ring]; omega

lemma length_not_gr {v : V} (h : ¬ G.Gr v) (n : ℕ) : (G.sb^[n] [v]).length = 1 := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    have ha : G.a v = false := by
      by_contra hc; exact h ⟨0, v, by simp, by simpa using hc⟩
    have hl := G.ch_len v
    rw [ha] at hl
    obtain ⟨w, hw⟩ := List.length_eq_one_iff.1 hl
    have e : G.sb [v] = [w] := by simp [sb, hw]
    rw [Function.iterate_succ_apply, e]
    exact ih fun hg => h (Gr.of_mem (n := 1) (by change w ∈ G.sb [v]; rw [e]; simp) hg)

/-- Three consecutive vertices contain a growing one. -/
lemma three_gr {n : ℕ} {v x y z : V} (h : [x, y, z] <:+: G.sb^[n] [v]) :
    ∃ w ∈ [x, y, z], G.Gr w := by
  have h1 := two_mem (DB.smooth_infix (h.map G.a) (G.smooth_it n v)) (by simp)
  have h2 : true ∈ [x, y, z].map G.a := List.count_pos_iff.1 h1
  obtain ⟨w, hw, h3⟩ := List.mem_map.1 h2
  exact ⟨w, hw, 0, w, by simp, h3⟩

/-- Every graph of the cycle has a growing vertex. -/
lemma exists_gr (i : ZMod p) : ∃ v, G.lev v = i ∧ G.Gr v := by
  obtain ⟨v, hv⟩ := G.ne i
  obtain ⟨π, h0, h1⟩ := G.path v
  have hk : ∃ u, G.lev u = i ∧ ∃ w ∈ G.ch u, G.a w = true := by
    obtain ⟨u, hu, h2⟩ := G.exists_two (π := [π 0, π 1]) (by simpa using h1 0) (by simp)
    refine ⟨u, ?_, h2⟩
    have := G.adj_lev _ _ (h1 0)
    rw [zero_add, h0, hv] at this
    simp only [mem_cons, not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · rw [h0, hv]
    · exact this.symm
  obtain ⟨u, hu, w, hw, h2⟩ := hk
  exact ⟨u, hu, 1, w, by change w ∈ G.sb [u]; simpa [sb] using hw, h2⟩

lemma lev_it (n : ℕ) (v : V) : ∀ w ∈ G.sb^[n] [v], G.lev w = G.lev v + n := by
  induction n with
  | zero => intro w hw; simp at hw; simp [hw]
  | succ n ih =>
    intro w hw
    rw [Function.iterate_succ_apply'] at hw
    obtain ⟨u, hu, hw⟩ := List.mem_flatMap.1 hw
    rw [G.ch_lev _ _ hw, ih u hu]; push_cast; ring

/-! ### A primitive set of vertices -/

/-- The vertices of the `n`-th images of the elements of `S`. -/
def R (n : ℕ) (S : Set V) : Set V := {w | ∃ v ∈ S, w ∈ G.sb^[n] [v]}

lemma R_zero (S : Set V) : G.R 0 S = S := by ext; simp [R]

lemma R_mono (n : ℕ) {S T : Set V} (h : S ⊆ T) : G.R n S ⊆ G.R n T :=
  fun _ ⟨v, hv, h'⟩ => ⟨v, h hv, h'⟩

lemma mem_it {m : ℕ} {π : List V} {w : V} : w ∈ G.sb^[m] π ↔ ∃ v ∈ π, w ∈ G.sb^[m] [v] := by
  rw [it_flat, List.mem_flatMap]

lemma R_add (m n : ℕ) (S : Set V) : G.R (m + n) S = G.R m (G.R n S) := by
  ext w
  constructor
  · rintro ⟨v, hv, h⟩
    rw [Function.iterate_add_apply, mem_it] at h
    obtain ⟨u, hu, h⟩ := h
    exact ⟨u, ⟨v, hv, hu⟩, h⟩
  · rintro ⟨u, ⟨v, hv, hu⟩, h⟩
    exact ⟨v, hv, by rw [Function.iterate_add_apply, mem_it]; exact ⟨u, hu, h⟩⟩

lemma R_mul {n : ℕ} {S : Set V} (h : G.R n S = S) (k : ℕ) : G.R (n * k) S = S := by
  induction k with
  | zero => exact G.R_zero S
  | succ k ih => rw [mul_add, mul_one, add_comm, R_add, ih, h]

/-- The images of a growing vertex become periodic. -/
lemma exists_period [Finite V] (d : ℕ) (v : V) :
    ∃ k q : ℕ, 1 ≤ q ∧ G.R (d * q) (G.R (d * k) {v}) = G.R (d * k) {v} := by
  obtain ⟨k, k', hne, h⟩ := Finite.exists_ne_map_eq_of_infinite fun k : ℕ => G.R (d * k) {v}
  rcases lt_or_gt_of_ne hne with hk | hk
  · refine ⟨k, k' - k, by omega, ?_⟩
    rw [← R_add, ← mul_add, show k' - k + k = k' by omega, h]
  · refine ⟨k', k - k', by omega, ?_⟩
    rw [← R_add, ← mul_add, show k - k' + k' = k by omega, h]

/-- A periodic set of vertices with a growing one, in the graph `i`. -/
def Per (i : ZMod p) (S : Set V) : Prop :=
  (∃ q, 1 ≤ q ∧ G.R (p * q) S = S) ∧ (∃ v ∈ S, G.Gr v) ∧ ∀ v ∈ S, G.lev v = i

lemma lev_R {i : ZMod p} {S : Set V} (h : ∀ v ∈ S, G.lev v = i) (k : ℕ) :
    ∀ v ∈ G.R (p * k) S, G.lev v = i := by
  rintro w ⟨v, hv, hw⟩
  rw [G.lev_it _ _ w hw, h v hv]; simp

/-- **A primitive set**: `S` contains the growing vertex `a₀`, and all high `q`-step images of every
growing vertex of `S` consist of exactly the vertices of `S`. -/
lemma exists_prim [Finite V] (hp : 1 ≤ p) (i : ZMod p) : ∃ (a₀ : V) (q : ℕ) (S : Set V) (N : ℕ),
    1 ≤ q ∧ p ∣ q ∧ G.lev a₀ = i ∧ G.Gr a₀ ∧ a₀ ∈ S ∧
      ∀ a ∈ S, G.Gr a → ∀ k ≥ N, ∀ w, w ∈ G.sb^[q * k] [a] ↔ w ∈ S := by
  classical
  have hex : {S | G.Per i S}.Nonempty := by
    obtain ⟨v, h1, h2⟩ := G.exists_gr i
    obtain ⟨k, q, hq, h⟩ := G.exists_period p v
    refine ⟨G.R (p * k) {v}, ⟨q, hq, h⟩, ?_, G.lev_R (by simpa using h1) k⟩
    obtain ⟨w, h3, h4⟩ := h2.desc (p * k)
    exact ⟨w, ⟨v, rfl, h3⟩, h4⟩
  obtain ⟨S, hS⟩ := (Set.toFinite {S | G.Per i S}).exists_minimal hex
  obtain ⟨⟨q, hq, hper⟩, ⟨a₀, ha, hg⟩, hlev⟩ := hS.prop
  have key : ∀ a : V, ∃ N, a ∈ S → G.Gr a → ∀ k ≥ N, G.R (p * q * k) {a} = S := by
    intro a
    by_cases haS : a ∈ S ∧ G.Gr a
    · obtain ⟨k, r, hr, h⟩ := G.exists_period (p * q) a
      have hsub : G.R (p * q * k) {a} ⊆ S := by
        conv_rhs => rw [← G.R_mul hper k]
        exact G.R_mono _ (Set.singleton_subset_iff.2 haS.1)
      have hP : G.Per i (G.R (p * q * k) {a}) := by
        refine ⟨⟨q * r, Nat.mul_pos hq hr, by rwa [← mul_assoc]⟩, ?_, fun v hv => hlev v (hsub hv)⟩
        obtain ⟨w, h3, h4⟩ := haS.2.desc (p * q * k)
        exact ⟨w, ⟨a, rfl, h3⟩, h4⟩
      have e : G.R (p * q * k) {a} = S := subset_antisymm hsub (hS.le_of_le hP hsub)
      refine ⟨k, fun _ _ m hm => ?_⟩
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [mul_add, add_comm, R_add, e, G.R_mul hper]
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ haS⟩
  choose K hK using key
  obtain ⟨N, hN⟩ := Finite.exists_le K
  refine ⟨a₀, p * q, S, N, Nat.mul_pos hp hq, dvd_mul_right _ _, hlev _ ha, hg, ha,
    fun a h1 h2 k hk w => ?_⟩
  rw [← hK a h1 h2 k ((hN a).trans hk)]
  simp [R]

/-! ### The subshift of a primitive set -/

/-- Data of `exists_prim`. -/
structure Prim (a₀ : V) (q : ℕ) (S : Set V) (N : ℕ) : Prop where
  hq : 1 ≤ q
  gr : G.Gr a₀
  mem : a₀ ∈ S
  prim : ∀ a ∈ S, G.Gr a → ∀ k ≥ N, ∀ w, w ∈ G.sb^[q * k] [a] ↔ w ∈ S

/-- The labels of factors of `σ^{qk+j}(a₀)`, `k ≥ 0`. -/
def Lj (a₀ : V) (q j : ℕ) : Set (List Bool) := {w | ∃ k, w <:+: G.lb (G.sb^[q * k + j] [a₀])}

variable {G} {a₀ : V} {q N : ℕ} {S : Set V} (P : G.Prim a₀ q S N)

include P

lemma Prim.up {a b : V} (ha : a ∈ S) (hb : b ∈ S) (hg : G.Gr b) {k k' : ℕ} (hk : k + N ≤ k')
    (j : ℕ) : G.sb^[q * k + j] [a] <:+: G.sb^[q * k' + j] [b] := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have e : q * (k + N + d) + j = (q * k + j) + q * (N + d) := by ring
  rw [e, Function.iterate_add_apply (m := q * k + j)]
  exact G.it_infix _ (mem_infix ((P.prim b hb hg (N + d) (by omega) a).2 ha))

/-- An interior occurrence of a growing vertex of `S` in a high image of `a₀`. -/
lemma Prim.interior : ∃ K, ∀ k ≥ K, ∃ A a D, G.sb^[q * k] [a₀] = A ++ [a] ++ D ∧ A ≠ [] ∧ D ≠ [] ∧
    a ∈ S ∧ G.Gr a := by
  have h1 : Tendsto (fun k => (G.sb^[q * k] [a₀]).length) atTop atTop :=
    P.gr.tendsto.comp (tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left k P.hq) tendsto_id)
  obtain ⟨K, hK⟩ := eventually_atTop.1 (h1.eventually_ge_atTop 5)
  refine ⟨max K N, fun k hk => ?_⟩
  have h2 := hK k ((le_max_left _ _).trans hk)
  have hmem := P.prim a₀ P.mem P.gr k ((le_max_right _ _).trans hk)
  match hl : G.sb^[q * k] [a₀], h2 with
  | u :: x :: y :: z :: t :: r, _ =>
    rw [hl] at hmem
    obtain ⟨w, hw, hg⟩ := G.three_gr (n := q * k) (v := a₀) (x := x) (y := y) (z := z)
      (by rw [hl]; exact ⟨[u], t :: r, by simp⟩)
    simp only [mem_cons, not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact ⟨[u], w, y :: z :: t :: r, by simp, by simp, by simp, (hmem _).1 (by simp), hg⟩
    · exact ⟨[u, x], w, z :: t :: r, by simp, by simp, by simp, (hmem _).1 (by simp), hg⟩
    · exact ⟨[u, x, y], w, t :: r, by simp, by simp, by simp, (hmem _).1 (by simp), hg⟩

/-- Every word of `Lj j` occurs strictly inside a high image. -/
lemma Prim.interior_word {j : ℕ} {w : List Bool} (hw : w ∈ G.Lj a₀ q j) :
    ∃ k A u D, G.sb^[q * k + j] [a₀] = A ++ u ++ D ∧ A ≠ [] ∧ D ≠ [] ∧ G.lb u = w := by
  obtain ⟨k, hk⟩ := hw
  obtain ⟨K, hK⟩ := P.interior
  obtain ⟨A, a, D, e, hA, hD, haS, hag⟩ := hK K le_rfl
  have h1 := hk.trans ((P.up P.mem haS hag (le_refl (k + N)) j).map G.a)
  obtain ⟨u, ⟨A', D', e'⟩, hu⟩ := List.infix_map_iff.1 h1
  refine ⟨k + N + K, G.sb^[q * (k + N) + j] A ++ A', u, D' ++ G.sb^[q * (k + N) + j] D, ?_, ?_, ?_,
    hu.symm⟩
  · rw [show q * (k + N + K) + j = q * (k + N) + j + q * K by ring, Function.iterate_add_apply, e,
      it_append, it_append, ← e']
    simp
  · simp [G.it_ne hA]
  · simp [G.it_ne hD]

omit P in
lemma E_cons_head (b x : Bool) (w : List Bool) : ∃ r, E b (x :: w) = b :: r := by
  cases x <;> simp [E, val, List.replicate]

omit P in
lemma E_snoc_last (b x : Bool) (w : List Bool) : ∃ r, E b (w ++ [x]) = r ++ [b ^^ w.length.bodd] := by
  rw [E_append]
  cases x
  · exact ⟨E b w, by simp [E, val]⟩
  · exact ⟨E b w ++ [b ^^ w.length.bodd], by simp [E, val, List.replicate]⟩

/-- The derivative step: `Lj j` lies in the language of `T Y` if `Lj (j+1)` lies in that of `Y`. -/
lemma Prim.step {j : ℕ} {Y : Sh BX} (h : G.Lj a₀ q (j + 1) ⊆ Lg Y.1) : G.Lj a₀ q j ⊆ Lg (T Y).1 := by
  intro w hw
  obtain ⟨k, A, u, D, e, hA, hD, hu⟩ := P.interior_word hw
  obtain ⟨A, x, rfl⟩ := List.eq_nil_or_concat'  A |>.resolve_left hA
  obtain ⟨y, D, rfl⟩ := List.exists_cons_of_ne_nil hD
  have hc := G.chain_it (q * k + j) (isChain_singleton a₀)
  obtain ⟨v, π, e0⟩ := List.exists_cons_of_ne_nil (G.it_ne (n := q * k + j) (π := [a₀]) (by simp))
  have h1 : G.lb (G.sb^[q * k + (j + 1)] [a₀]) = E (G.e v) (G.lb (G.sb^[q * k + j] [a₀])) := by
    rw [← add_assoc, Function.iterate_succ_apply']
    rw [e0] at hc ⊢; exact G.lb_sb hc
  have h2 : G.lb (G.sb^[q * k + j] [a₀]) = (G.lb A ++ [G.a x]) ++ (w ++ (G.a y :: G.lb D)) := by
    rw [e, ← hu]; simp [lb]
  rw [h2, E_append, E_append _ w] at h1
  obtain ⟨r1, h3⟩ := E_snoc_last (G.e v) (G.a x) (G.lb A)
  obtain ⟨r2, h4⟩ := E_cons_head
    ((G.e v ^^ (G.lb A ++ [G.a x]).length.bodd) ^^ w.length.bodd) (G.a y) (G.lb D)
  rw [h3, h4] at h1
  refine mem_Lg_T.2 ⟨G.e v ^^ (G.lb A ++ [G.a x]).length.bodd, h ⟨k, r1, r2, ?_⟩⟩
  rw [h1, Fr, Fx]
  simp

lemma Prim.iter (j : ℕ) : ∀ {Y : Sh BX}, G.Lj a₀ q j ⊆ Lg Y.1 → G.Lj a₀ q 0 ⊆ Lg (T^[j] Y).1 := by
  induction j with
  | zero => exact fun h => h
  | succ j ih => intro Y h; rw [Function.iterate_succ_apply]; exact ih (P.step h)

/-- The language of the primitive set is linearly recurrent. -/
lemma Prim.lr [Finite V] : LRl (G.Lj a₀ q 0) := by
  classical
  -- lengths
  set g : ℕ → ℕ := fun n => (G.sb^[q * n] [a₀]).length with hg
  have hgt : Tendsto g atTop atTop :=
    P.gr.tendsto.comp (tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left k P.hq) tendsto_id)
  have hgs : ∀ n m, g (n + m) ≤ 2 ^ (q * m) * g n := fun n m => by
    have := G.length_it_le (q * m) (G.sb^[q * n] [a₀])
    rw [← Function.iterate_add_apply] at this
    simpa only [hg, show q * (n + m) = q * m + q * n by ring] using this
  have hlow : ∀ a ∈ S, G.Gr a → ∀ n, g n ≤ (G.sb^[q * (n + N)] [a]).length := fun a h1 h2 n =>
    (P.up P.mem h1 h2 (le_refl (n + N)) 0).length_le
  have hupp : ∀ a ∈ S, ∀ n, (G.sb^[q * n] [a]).length ≤ g (n + N) := fun a h1 n =>
    (P.up h1 P.mem P.gr (le_refl (n + N)) 0).length_le
  have hSm : ∀ k, N ≤ k → ∀ w ∈ G.sb^[q * k] [a₀], w ∈ S := fun k hk w =>
    (P.prim a₀ P.mem P.gr k hk w).1
  -- all short vertex words occur at one time
  have hfin : {v : List V | v.length ≤ 4 ∧ ∃ k, v <:+: G.sb^[q * k] [a₀]}.Finite :=
    (List.finite_length_le V 4).subset fun v h => h.1
  obtain ⟨t, ht⟩ : ∃ t, ∀ v ∈ {v : List V | v.length ≤ 4 ∧ ∃ k, v <:+: G.sb^[q * k] [a₀]},
      ∀ a ∈ S, G.Gr a → v <:+: G.sb^[q * t] [a] := by
    have h1 : ∀ v ∈ {v : List V | v.length ≤ 4 ∧ ∃ k, v <:+: G.sb^[q * k] [a₀]},
        ∀ᶠ t in atTop, ∀ a ∈ S, G.Gr a → v <:+: G.sb^[q * t] [a] := by
      rintro v ⟨-, k, hk⟩
      filter_upwards [eventually_ge_atTop (k + N)] with t ht a ha hga
      exact hk.trans (P.up P.mem ha hga ht 0)
    exact ((eventually_all_finite hfin).2 h1).exists
  set M : ℕ := 2 ^ (q * (t + N + N + 1)) with hM
  have hM1 : 1 ≤ M := Nat.one_le_two_pow
  refine ⟨4 * M, by omega, fun s hs w hw hwl u hu hul => ?_⟩
  -- the scale
  have hex : ∃ n, s ≤ g n := (hgt.eventually_ge_atTop s).exists
  set n := Nat.find hex with hn
  have hns : s ≤ g n := Nat.find_spec hex
  have hgn : g (n + N + t + N) ≤ M * s := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · have h1 := hgs 0 (N + t + N)
      have h2 : g 0 = 1 := by simp [hg]
      rw [h2] at h1
      rw [h0, show 0 + N + t + N = 0 + (N + t + N) by ring]
      refine h1.trans ?_
      have : 2 ^ (q * (N + t + N)) ≤ M :=
        Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left q (by omega))
      nlinarith
    · have h1 := Nat.find_min hex (m := n - 1) (by omega)
      have h2 := hgs (n - 1) (t + N + N + 1)
      rw [show n - 1 + (t + N + N + 1) = n + N + t + N by omega] at h2
      exact h2.trans (Nat.mul_le_mul_left _ (by omega))
  -- `u` lies in the image of a short vertex word
  obtain ⟨v', hv4, hvk, huv⟩ : ∃ v' : List V, v'.length ≤ 4 ∧ (∃ k, v' <:+: G.sb^[q * k] [a₀]) ∧
      u <:+: G.lb (G.sb^[q * (n + N)] v') := by
    obtain ⟨k, hk⟩ := hu
    have h1 := hk.trans ((P.up P.mem P.mem P.gr
      (show k + N ≤ (n + N) + (k + N) by omega) 0).map G.a)
    rw [add_zero, mul_add, Function.iterate_add_apply] at h1
    change u <:+: G.lb _ at h1
    rw [lb_it] at h1
    obtain ⟨v', h2, h3, h4⟩ := cover_short (s := s) hul.le (fun x y z hxyz => by
      obtain ⟨w, hw, hgw⟩ := G.three_gr hxyz
      have h5 := hlow w (hSm (k + N) (by omega) w (hxyz.subset hw)) hgw n
      simp only [length_lb]
      simp only [mem_cons, not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> omega) h1
    refine ⟨v', h3, ⟨k + N, h2⟩, ?_⟩
    rw [lb_it]; exact h4
  -- `w` contains the image of a growing vertex
  obtain ⟨k, hk⟩ := hw
  have h1 := hk.trans ((P.up P.mem P.mem P.gr
    (show k + N ≤ (n + N + t) + (k + N) by omega) 0).map G.a)
  rw [add_zero, mul_add, Function.iterate_add_apply] at h1
  change w <:+: G.lb _ at h1
  rw [lb_it] at h1
  obtain ⟨x, y, z, h2, h3⟩ := cover_long (M := M * s) (by nlinarith) (by rw [hwl]; nlinarith)
    (fun x hx => by
      rw [length_lb]
      exact (hupp x (hSm (k + N) (by omega) x hx) (n + N + t)).trans hgn) h1
  obtain ⟨b, hb, hgb⟩ := G.three_gr h2
  refine huv.trans (IsInfix.trans ?_ h3)
  rw [← lb_it]
  refine IsInfix.map _ (IsInfix.trans ?_ (G.it_infix _ (mem_infix hb)))
  rw [mul_add q (n + N) t, Function.iterate_add_apply]
  exact G.it_infix _ (ht v' ⟨hv4, hvk⟩ b (hSm (k + N) (by omega) b (h2.subset hb)) hgb)

omit P in
/-- **(9.4) ⟹ (iv).** For every graph `G_i` of a finite cycle there are a growing vertex `v` of
`G_i` and an LR, minimal, proper subshift `Z` of `X` with `T^q Z = Z`, `p ∣ q`, all of whose words
are labels of factors of the images `σ^n(v)`, `p ∣ n`. -/
theorem exists_LR [Finite V] (G : Cy p V) (hp : 1 ≤ p) (i : ZMod p) :
    ∃ (Z : Sh BX) (q : ℕ) (v : V), 1 ≤ q ∧ p ∣ q ∧ LR Z.1 ∧ MinSub Z.1 ∧ Z.1 ≠ Xs ∧ T^[q] Z = Z ∧
      G.lev v = i ∧ ∀ w ∈ Lg Z.1, ∃ n, p ∣ n ∧ w <:+: G.lb (G.sb^[n] [v]) := by
  classical
  obtain ⟨a₀, q, S, N, hq, hpq, hlev, hg, hmem, hprim⟩ := G.exists_prim hp i
  have P : G.Prim a₀ q S N := ⟨hq, hg, hmem, hprim⟩
  have hL : IsLan BX fun w => decide (w ∈ G.Lj a₀ q 0) := by
    refine ⟨?_, fun u v h hv => ?_, fun v hv => ?_, fun v hv => ?_⟩ <;>
      simp only [decide_eq_true_eq] at *
    · exact ⟨0, nil_infix⟩
    · obtain ⟨k, hk⟩ := hv; exact ⟨k, h.trans hk⟩
    · obtain ⟨k, A, u, D, e, hA, hD, rfl⟩ := P.interior_word hv
      obtain ⟨A, x, rfl⟩ := List.eq_nil_or_concat' A |>.resolve_left hA
      obtain ⟨y, D, rfl⟩ := List.exists_cons_of_ne_nil hD
      refine ⟨G.a x, G.a y, k, G.lb A, G.lb D, ?_⟩
      rw [e]; simp [lb]
    · obtain ⟨k, hk⟩ := hv
      exact mem_Lg_Xs.2 (DB.smooth_infix hk (G.smooth_it _ _))
  obtain ⟨Z, hZ⟩ : ∃ Z : Sh BX, lang Z = _ := by
    have : (fun w => decide (w ∈ G.Lj a₀ q 0)) ∈ range (lang : Sh BX → _) := by
      rw [range_lang]; exact hL
    exact this
  have hZL : Lg Z.1 = G.Lj a₀ q 0 := by
    ext w; rw [← lang_iff, hZ]; simp
  have hLR : LR Z.1 := by rw [LR, hZL]; exact P.lr
  have hmin := hLR.minSub Z.2.ne Z.2.closed Z.2.inv
  refine ⟨Z, q, a₀, hq, hpq, hLR, hmin, ne_Xs_of_linear (hLR.pc_le Z.2.ne), ?_, hlev, ?_⟩
  · have h1 : G.Lj a₀ q q ⊆ Lg Z.1 := by
      rw [hZL]; rintro w ⟨k, hk⟩; exact ⟨k + 1, by rwa [mul_add, mul_one, add_zero]⟩
    have h2 := P.iter q h1
    rw [← hZL] at h2
    have h3 := le_of_lang (Y := Z) (Y' := T^[q] Z) h2
    exact Subtype.ext ((minSub_iter hmin q).min _ h3 Z.2.ne Z.2.closed Z.2.inv).symm
  · intro w hw
    rw [hZL] at hw
    obtain ⟨k, hk⟩ := hw
    exact ⟨q * k, hpq.mul_right k, hk⟩

end Cy

end DZ
end Kol
