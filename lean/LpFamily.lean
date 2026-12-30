import StatFamily

/-! results/structure/lift-path-returns: returning to a compact family by bounded shifts.
Condition (F) and the decreasing sequence of finite-depth tests. -/
namespace Kol.Lp
open Filter Topology Function
open Kol.TT (zsh Xs wd IsRS Dz rs NoTri)
open Kol.FG (lf lf_mem)
open Kol.Band (XR)
open Kol.Stat
variable {c : Bool} {m n r s i j N b : ℕ} {y z : ℤ → Bool} {F T V : Set (ℤ → Bool)}

/-- Every legal lift of `y` can be reset by at most `b` sites to a member of `T`. -/
def Reset (b : ℕ) (T : Set (ℤ → Bool)) (y : ℤ → Bool) :=
  ∀ c, lf c y ∈ XR → ∃ d : ℤ, -(b:ℤ) ≤ d ∧ d ≤ b ∧ zsh d (lf c y) ∈ T

/-- The menu (the set of legal colours) is locally constant relative to `F`. -/
def MenuConst (F : Set (ℤ → Bool)) :=
  ∀ y ∈ F, ∃ U ∈ 𝓝 y, ∀ z ∈ U ∩ F, ∀ c, lf c z ∈ XR ↔ lf c y ∈ XR

/-- **Condition (F)** for the family `F` and the shift bound `b`. -/
structure CondF (F : Set (ℤ → Bool)) (b : ℕ) : Prop where
  ne : F.Nonempty
  cl : IsClosed F
  hull : F ⊆ XR
  menu : MenuConst F
  ret : ∀ y ∈ F, Reset b F y

theorem CondF.compact (h : CondF F b) : IsCompact F := h.cl.isCompact

lemma CondF.near (h : CondF F b) (hy : y ∈ F) :
    ∃ s : ℕ, ∀ z ∈ F, Agr (-(s:ℤ)) s y z → ∀ c, lf c z ∈ XR ↔ lf c y ∈ XR := by
  obtain ⟨U,hU,k⟩ := h.menu y hy
  obtain ⟨s,hs⟩ := OM.exists_cylinder hU
  exact ⟨s,fun z hz e => k z ⟨hs (agr_cen.mp e).symm,hz⟩⟩

/-- The expansion, in colour `c`, of the `r` letters on each side of the mark of `y`. -/
noncomputable def img (r : ℕ) (c : Bool) (y : ℤ → Bool) : List Bool :=
  wd (lf c y) (rs (lf c y) (-r)) (rs (lf c y) r-rs (lf c y) (-r)).toNat

lemma rs_le (hy : y ∈ Xs) (c) {i j : ℤ} (h : i ≤ j) : rs (lf c y) i ≤ rs (lf c y) j :=
  (TZ.strictMono_rs (lnt hy c) (l0 hy c)).monotone h

/-- It depends only on the window of radius `r`. -/
lemma img_eq (hy : y ∈ Xs) (hz : z ∈ Xs) (h : Agr (-(r:ℤ)) r y z) : img r c y = img r c z := by
  obtain ⟨h1,h2⟩ := grow hy hz (by omega) (by omega) h c
  have m := rs_le hy c (show -(r:ℤ) ≤ r by omega)
  unfold img
  rw [← h1 (-r) le_rfl (by omega),← h1 r (by omega) le_rfl]
  exact agr_iff.mp (h2.sub (by omega) (by omega))

lemma img_sub (hy : y ∈ Xs) (h : r ≤ s) : img r c y <:+: img s c y := by
  have a := rs_le hy c (show -(s:ℤ) ≤ -r by omega)
  have m := rs_le hy c (show -(r:ℤ) ≤ r by omega)
  have b := rs_le hy c (show (r:ℤ) ≤ s by omega)
  exact FG.wd_infix _ a (by omega)

lemma img_rec (h : lf c y ∈ XR) : Band.Rec (img r c y) := h _ _

/-- An illegal colour is excluded by the expansion of some finite window. -/
lemma img_absent (hy : y ∈ Xs) (h : lf c y ∉ XR) : ∃ r, ¬ Band.Rec (img r c y) := by
  by_contra! g
  refine h fun a n => ?_
  let s := a.natAbs+n
  have h1 := rs_nonpos hy c (show -(s:ℤ) ≤ 0 by omega)
  have h2 := rs_nonneg hy c (show 0 ≤ (s:ℤ) by omega)
  exact (g s).sub (FG.wd_infix _ (by omega) (by omega))

/-- The rows of the hull for which each colour is legal or its expansion of the radius-`r` window
is absent from the hull language. -/
def Q (r : ℕ) : Set (ℤ → Bool) := {y | y ∈ XR ∧ ∀ c, lf c y ∈ XR ∨ ¬ Band.Rec (img r c y)}

/-- Rows of `Q r` with the same window have the same menu. -/
theorem Q_menu (hy : y ∈ Q r) (hz : z ∈ Q r) (h : Agr (-(r:ℤ)) r y z) (c) :
    lf c z ∈ XR ↔ lf c y ∈ XR := by
  have e := img_eq (c := c) (sub_Xs hy.1) (sub_Xs hz.1) h
  constructor
  · exact fun g => (hy.2 c).resolve_right fun a => a (e ▸ img_rec g)
  · exact fun g => (hz.2 c).resolve_right fun a => a (e ▸ img_rec g)

theorem Q_closed (r) : IsClosed (Q r) := closed_of fun y h => by
  have hy : y ∈ XR := closed_mem XR_closed fun s => (h s).imp fun z g => ⟨g.1.1,g.2⟩
  refine ⟨hy,fun c => or_iff_not_imp_left.mpr fun n => ?_⟩
  obtain ⟨s,hs⟩ := forbid_near (sub_Xs hy) n
  obtain ⟨z,hz,e⟩ := h (r+s)
  have Xz := sub_Xs hz.1
  rw [img_eq (sub_Xs hy) Xz (e.sub (by omega) (by omega))]
  exact (hz.2 c).resolve_left (hs z Xz (e.sub (by omega) (by omega)))

/-- A family as in (F) lies in one `Q r`. -/
theorem CondF.uniform (h : CondF F b) : ∃ r, F ⊆ Q r := by
  have one (c : Bool) : ∃ r, ∀ y ∈ F, lf c y ∉ XR → ¬ Band.Rec (img r c y) := by
    by_contra! g
    choose f hf no re using g
    obtain ⟨y,hy,cl⟩ := cluster h.cl f hf
    obtain ⟨m,hm⟩ := h.near hy
    have Xy := sub_Xs (h.hull hy)
    obtain ⟨n0,_,e0⟩ := cl m 0
    have ny : lf c y ∉ XR := by rw [← hm _ (hf n0) e0]; exact no n0
    obtain ⟨r,hr⟩ := img_absent Xy ny
    obtain ⟨n,hn,e⟩ := cl r r
    have Xf := sub_Xs (h.hull (hf n))
    rw [img_eq Xy Xf e] at hr
    exact hr ((re n).sub (img_sub Xf hn))
  choose r hr using one
  refine ⟨r true+r false,fun y hy => ⟨h.hull hy,fun c => or_iff_not_imp_left.mpr fun n g => ?_⟩⟩
  exact hr c y hy n (g.sub (img_sub (sub_Xs (h.hull hy)) (by cases c <;> omega)))

/-- The decreasing sequence of tests. -/
def H (r b : ℕ) : ℕ → Set (ℤ → Bool)
  | 0 => Q r
  | s+1 => {y | y ∈ Q r ∧ Reset b (H r b s) y}

lemma H_sub (s) : H r b s ⊆ Q r := by
  cases s with
  | zero => exact Set.Subset.rfl
  | succ s => exact fun _ h => h.1

lemma Reset.mono {y} (h : Reset b T y) (g : T ⊆ V) : Reset b V y := fun c hc =>
  (h c hc).imp fun _ k => ⟨k.1,k.2.1,g k.2.2⟩

theorem H_anti (s) : H r b (s+1) ⊆ H r b s := by
  induction s with
  | zero => exact fun _ h => h.1
  | succ s ih => exact fun _ h => ⟨h.1,h.2.mono ih⟩

/-- One offset serves all stages. -/
lemma common {p : ℕ → ℤ → Prop} (h : ∀ s, ∃ d : ℤ, -(b:ℤ) ≤ d ∧ d ≤ b ∧ p s d)
    (a : ∀ s d, p (s+1) d → p s d) : ∃ d : ℤ, -(b:ℤ) ≤ d ∧ d ≤ b ∧ ∀ s, p s d := by
  by_contra! g
  have an {s t : ℕ} (l : s ≤ t) (d) : p t d → p s d := by
    induction t, l using Nat.le_induction with
    | base => exact id
    | succ t _ ih => exact fun k => ih (a t d k)
  have : ∀ d : ℤ, ∃ s, -(b:ℤ) ≤ d → d ≤ b → ¬ p s d := fun d => by
    by_cases k : -(b:ℤ) ≤ d ∧ d ≤ b
    · exact (g d k.1 k.2).imp fun s hs _ _ => hs
    · exact ⟨0,fun k1 k2 => absurd ⟨k1,k2⟩ k⟩
  choose f hf using this
  obtain ⟨d,d1,d2,k⟩ := h ((Finset.Icc (-(b:ℤ)) b).sup f)
  exact hf d d1 d2 (an (Finset.le_sup (Finset.mem_Icc.mpr ⟨d1,d2⟩)) d k)

lemma agr_zsh {d : ℤ} (h : Agr (-((s+b:ℕ):ℤ)) (s+b:ℕ) y z) (h1 : -(b:ℤ) ≤ d) (h2 : d ≤ b) :
    Agr (-(s:ℤ)) s (zsh d y) (zsh d z) := fun i i1 i2 => by
  rw [TT.zsh_apply,TT.zsh_apply]
  exact h _ (by push_cast; omega) (by push_cast; omega)

theorem H_closed (s) : IsClosed (H r b s) := by
  induction s with
  | zero => exact Q_closed r
  | succ s ih =>
    refine closed_of fun y h => ?_
    have hy : y ∈ Q r := closed_mem (Q_closed r) fun t => (h t).imp fun z g => ⟨g.1.1,g.2⟩
    refine ⟨hy,fun c hc => ?_⟩
    obtain ⟨d,d1,d2,k⟩ := common (b := b)
      (p := fun t d => ∃ z ∈ H r b s, Agr (-(t:ℤ)) t (zsh d (lf c y)) z) (fun t => by
        obtain ⟨z,hz,e⟩ := h (r+t+b)
        have lz := (Q_menu hy hz.1 (e.sub (by omega) (by omega)) c).mpr hc
        obtain ⟨d,d1,d2,k⟩ := hz.2 c lz
        exact ⟨d,d1,d2,_,k,agr_zsh (lf_near (sub_Xs hy.1) (sub_Xs hz.1.1)
          (e.sub (by omega) (by omega)) c) d1 d2⟩)
      fun t d => fun ⟨z,hz,e⟩ => ⟨z,hz,e.sub (by omega) (by omega)⟩
    exact ⟨d,d1,d2,closed_mem ih k⟩

/-- A family as in (F) survives every stage. -/
theorem CondF.survives (h : CondF F b) (hr : F ⊆ Q r) (s) : F ⊆ H r b s := by
  induction s with
  | zero => exact hr
  | succ s ih => exact fun y hy => ⟨hr hy,(h.ret y hy).mono ih⟩

/-- If no stage is empty, the intersection of the stages satisfies (F). -/
theorem condF_of_stages (h : ∀ s, (H r b s).Nonempty) : CondF (⋂ s, H r b s) b where
  ne := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _ H_anti h
    (H_closed 0).isCompact H_closed
  cl := isClosed_iInter H_closed
  hull := (Set.iInter_subset _ 0).trans fun _ h => h.1
  menu y hy := ⟨_,row_nhds y r,fun _ hz => Q_menu (Set.mem_iInter.mp hy 0)
    (Set.mem_iInter.mp hz.2 0) hz.1⟩
  ret y hy c hc := by
    obtain ⟨d,d1,d2,k⟩ := common (b := b) (p := fun s d => zsh d (lf c y) ∈ H r b s)
      (fun s => (Set.mem_iInter.mp hy (s+1)).2 c hc) fun s d k => H_anti s k
    exact ⟨d,d1,d2,Set.mem_iInter.mpr k⟩

/-- **The decreasing sequence test.** For each shift bound `b`, condition (F) holds for some
family exactly when for some `r` all the stages are nonempty. -/
theorem stages : (∃ F, CondF F b) ↔ ∃ r, ∀ s, (H r b s).Nonempty :=
  ⟨fun ⟨_,h⟩ => h.uniform.imp fun _ hr s => h.ne.mono (h.survives hr s),
    fun ⟨_,h⟩ => ⟨_,condF_of_stages h⟩⟩

end Kol.Lp
