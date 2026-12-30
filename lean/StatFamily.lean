import StatDecode
import HistCount

/-! stationary-lifts: the test with a compact family of rows
(results/returns/stationary-lifts). -/
namespace Kol.Stat
open Filter Topology Function
open Kol.TT (zsh Xs wd IsRS Dz rs NoTri)
open Kol.FG (lf lf_mem Dz_lf lf_Dz Kz)
open Kol.Band (XR)
open Kol.Hist (Col)
variable {a b : ℤ} {c d : Bool} {x x' m n p q r s t i j N B : ℕ} {y y' u z : ℤ → Bool}
  {g g' : ℕ → Bool} {Y V T : Set (ℤ → Bool)} {W : List Bool}

/-- A nonempty closed family of rows of the hull, invariant under all shifts and containing every
allowed lift of each of its rows. -/
structure Fam (V : Set (ℤ → Bool)) : Prop where
  ne : V.Nonempty
  cl : IsClosed V
  hull : V ⊆ XR
  shift : ∀ y ∈ V, ∀ m, zsh m y ∈ V
  lift : ∀ y ∈ V, ∀ c, lf c y ∈ XR → lf c y ∈ V

/-- Both bits are allowed at `y`. -/
def Both (y : ℤ → Bool) := ∀ c, lf c y ∈ XR

/-- The set of rows of `Y` with both bits allowed is relatively open. -/
def RelOpen (Y : Set (ℤ → Bool)) := ∃ U, IsOpen U ∧ ∀ y ∈ Y, Both y ↔ y ∈ U

/-! ### Compactness -/

lemma row_nhds (y : ℤ → Bool) (s : ℕ) : {w | Agr (-(s:ℤ)) s y w} ∈ 𝓝 y := by
  have h : ∀ j ∈ Finset.Ico (-(s:ℤ)) s, {w : ℤ → Bool | w j = y j} ∈ 𝓝 y := fun j _ =>
    (continuous_apply j).continuousAt.preimage_mem_nhds ((isOpen_discrete {y j}).mem_nhds rfl)
  refine mem_of_superset ((biInter_finset_mem _).mpr h) fun w hw j j1 j2 => ?_
  simp only [Set.mem_iInter] at hw
  exact (hw j (Finset.mem_Ico.mpr ⟨j1,j2⟩)).symm

lemma cluster (hV : IsClosed V) (f : ℕ → ℤ → Bool) (hf : ∀ n, f n ∈ V) :
    ∃ y ∈ V, ∀ s N : ℕ, ∃ n ≥ N, Agr (-(s:ℤ)) s y (f n) := by
  obtain ⟨y,hy⟩ := exists_clusterPt_of_compactSpace (map f atTop)
  have fr {s} (hs : s ∈ 𝓝 y) : ∃ᶠ n in atTop, f n ∈ s := MapClusterPt.frequently hy hs
  refine ⟨y,?_,fun s N => frequently_atTop.mp (fr (row_nhds y s)) N⟩
  rw [← hV.closure_eq,mem_closure_iff_nhds]
  intro t ht
  obtain ⟨n,hn⟩ := (fr ht).exists
  exact ⟨f n,hn,hf n⟩

lemma closed_of (h : ∀ y, (∀ s : ℕ, ∃ z ∈ V, Agr (-(s:ℤ)) s y z) → y ∈ V) : IsClosed V := by
  refine isClosed_of_closure_subset fun y hy => h y fun s => ?_
  obtain ⟨z,h1,h2⟩ := mem_closure_iff_nhds.mp hy _ (row_nhds y s)
  exact ⟨z,h2,h1⟩

lemma closed_mem (hV : IsClosed V) (h : ∀ s : ℕ, ∃ z ∈ V, Agr (-(s:ℤ)) s y z) : y ∈ V := by
  rw [← hV.closure_eq,mem_closure_iff_nhds]
  intro t ht
  obtain ⟨n,hn⟩ := OM.exists_cylinder ht
  obtain ⟨z,h1,h2⟩ := h n
  exact ⟨z,hn (agr_cen.mp h2).symm,h1⟩

/-- A forbidden bit stays forbidden nearby. -/
lemma forbid_near (hy : y ∈ Xs) (h : lf c y ∉ XR) :
    ∃ s : ℕ, ∀ z ∈ Xs, Agr (-(s:ℤ)) s y z → lf c z ∉ XR := by
  by_contra! g
  refine h (closed_mem XR_closed fun s => ?_)
  obtain ⟨z,h1,h2,h3⟩ := g s
  exact ⟨_,h3,lf_near hy h1 h2 c⟩

/-- The allowed bits are locally constant. -/
lemma allow_near (hY : Fam Y) (hO : RelOpen Y) (hy : y ∈ Y) :
    ∃ s : ℕ, ∀ z ∈ Y, Agr (-(s:ℤ)) s y z → ∀ c, lf c z ∈ XR ↔ lf c y ∈ XR := by
  have X {y} (h : y ∈ Y) := sub_Xs (hY.hull h)
  obtain ⟨U,oU,hU⟩ := hO
  by_cases bo : Both y
  · obtain ⟨s,hs⟩ := OM.exists_cylinder (oU.mem_nhds ((hU y hy).mp bo))
    exact ⟨s,fun z hz e c => iff_of_true ((hU z hz).mpr (hs (agr_cen.mp e).symm) c) (bo c)⟩
  · obtain ⟨c,hc⟩ := not_forall.mp bo
    obtain ⟨s,hs⟩ := forbid_near (X hy) hc
    refine ⟨s,fun z hz e d => ?_⟩
    have nz := hs z (X hz) e
    have other {w} (hw : w ∈ Y) (n : lf c w ∉ XR) : lf (!c) w ∈ XR := by
      obtain ⟨d,hd⟩ := lift_XR (hY.hull hw)
      rcases Bool.eq_or_eq_not d c with rfl | rfl
      · exact absurd hd n
      · exact hd
    rcases Bool.eq_or_eq_not d c with rfl | rfl
    · exact iff_of_false nz hc
    · exact iff_of_true (other hz nz) (other hy hc)

/-! ### A minimal subfamily -/

theorem exists_min (hY : Fam Y) : ∃ V ⊆ Y, Fam V ∧ ∀ T ⊆ V, Fam T → T = V := by
  obtain ⟨V,hV,h⟩ := zorn_superset_nonempty {V | Fam V} (fun c hc ch cn => by
    refine ⟨⋂₀ c,⟨?_,isClosed_sInter fun s hs => (hc hs).cl,?_,fun y hy m s hs => ?_,
      fun y hy d hd s hs => ?_⟩,fun s hs => Set.sInter_subset_of_mem hs⟩
    · have : Nonempty c := cn.to_subtype
      rw [Set.sInter_eq_iInter]
      refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _ ?_
        (fun s => (hc s.2).ne) (fun s => (hc s.2).cl.isCompact) fun s => (hc s.2).cl
      intro s t
      rcases ch.total s.2 t.2 with h | h
      · exact ⟨s,Set.Subset.rfl,h⟩
      · exact ⟨t,h,Set.Subset.rfl⟩
    · obtain ⟨s,hs⟩ := cn
      exact (Set.sInter_subset_of_mem hs).trans (hc hs).hull
    · exact (hc hs).shift y (hy s hs) m
    · exact (hc hs).lift y (hy s hs) d hd) Y hY
  exact ⟨V,hV,h.prop,fun T hT g => Set.Subset.antisymm hT (h.le_of_le g hT)⟩

/-- Rows of `V` from which the first `n` steps have only one choice. -/
def single (V : Set (ℤ → Bool)) : ℕ → Set (ℤ → Bool)
  | 0 => V
  | n+1 => {y | y ∈ V ∧ ¬ Both y ∧ ∀ c, lf c y ∈ XR → lf c y ∈ single V n}

lemma single_sub (n) : single V n ⊆ V := by
  cases n with
  | zero => exact Set.Subset.rfl
  | succ n => exact fun _ h => h.1

lemma single_anti (n) : single V (n+1) ⊆ single V n := by
  induction n with
  | zero => exact fun _ h => h.1
  | succ n ih => exact fun _ h => ⟨h.1,h.2.1,fun c hc => ih (h.2.2 c hc)⟩

lemma single_closed (hV : Fam V) (hO : RelOpen V) (n) : IsClosed (single V n) := by
  induction n with
  | zero => exact hV.cl
  | succ n ih =>
    refine closed_of fun y h => ?_
    have hy : y ∈ V := closed_mem hV.cl fun s => (h s).imp fun z hz => ⟨hz.1.1,hz.2⟩
    have Xy := sub_Xs (hV.hull hy)
    obtain ⟨m,hm⟩ := allow_near hV hO hy
    refine ⟨hy,?_,fun c hc => closed_mem ih fun s => ?_⟩
    · obtain ⟨z,hz,e⟩ := h m
      exact fun g => hz.2.1 fun c => (hm z hz.1 e c).mpr (g c)
    · obtain ⟨z,hz,e⟩ := h (m+s)
      have Xz := sub_Xs (hV.hull hz.1)
      exact ⟨_,hz.2.2 c ((hm z hz.1 (e.sub (by omega) (by omega)) c).mpr hc),
        lf_near Xy Xz (e.sub (by omega) (by omega)) c⟩

lemma both_shift (hy : y ∈ Xs) (m : ℤ) (h : Both (zsh m y)) : Both y := fun c =>
  (allow_shift hy c m).mp (h _)

lemma single_shift (hV : Fam V) (n) : ∀ y ∈ single V n, ∀ m, zsh m y ∈ single V n := by
  induction n with
  | zero => exact hV.shift
  | succ n ih =>
    intro y hy m
    have Xy := sub_Xs (hV.hull hy.1)
    refine ⟨hV.shift y hy.1 m,fun g => hy.2.1 (both_shift Xy m g),fun c hc => ?_⟩
    have e : c = ((c ^^ m.bodd) ^^ m.bodd) := by cases c <;> cases m.bodd <;> rfl
    rw [e] at hc ⊢
    rw [allow_shift Xy] at hc
    rw [lf_shift Xy]
    exact ih _ (hy.2.2 _ hc) _

/-- In a minimal family either no row has two choices, or two choices come within a bounded
number of steps. -/
theorem alternative (hV : Fam V) (hO : RelOpen V) (mn : ∀ T ⊆ V, Fam T → T = V) :
    (∀ y ∈ V, ¬ Both y) ∨ ∃ B ≥ 1, single V B = ∅ := by
  by_cases h : ∃ B, single V B = ∅
  · obtain ⟨B,hB⟩ := h
    refine Or.inr ⟨B,?_,hB⟩
    rcases Nat.eq_zero_or_pos B with rfl | b
    · exact absurd hB hV.ne.ne_empty
    · exact b
  · left
    have ne (n) : (single V n).Nonempty := Set.nonempty_iff_ne_empty.mpr fun e => h ⟨n,e⟩
    have F : Fam (⋂ n, single V n) := by
      refine ⟨?_,isClosed_iInter (single_closed hV hO),?_,fun y hy m => ?_,fun y hy c hc => ?_⟩
      · exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _ single_anti ne
          (single_closed hV hO 0).isCompact (single_closed hV hO)
      · exact (Set.iInter_subset _ 0).trans hV.hull
      · exact Set.mem_iInter.mpr fun n => single_shift hV n y (Set.mem_iInter.mp hy n) m
      · exact Set.mem_iInter.mpr fun n => (Set.mem_iInter.mp hy (n+1)).2.2 c hc
    have e := mn _ (Set.iInter_subset _ 0) F
    intro y hy
    rw [← e] at hy
    exact (Set.mem_iInter.mp hy 1).2.1

/-- Along every path in `V` a step with two choices comes within `B` steps. -/
lemma two_soon (hy : y ∈ V) (h : y ∉ single V B) (e : ∀ i, tower g y i ∈ V ∩ XR) :
    ∃ t < B, Both (tower g y t) := by
  induction B generalizing y g with
  | zero => exact absurd hy h
  | succ B ih =>
    by_cases b : Both y
    · exact ⟨0,by omega,b⟩
    have : ∃ c, lf c y ∈ XR ∧ lf c y ∉ single V B := by
      by_contra! w
      exact h ⟨hy,b,w⟩
    obtain ⟨c,h1,h2⟩ := this
    have cg : c = g 0 := by
      by_contra o
      refine b fun d => ?_
      rcases Bool.eq_or_eq_not d c with rfl | rfl
      · exact h1
      · rw [← Bool.eq_not_of_ne (Ne.symm o)]; exact (e 1).2
    subst cg
    have T (i) : tower (fun j => g (j+1)) (lf (g 0) y) i = tower g y (i+1) := by
      induction i with
      | zero => rfl
      | succ i ih => rw [tower,ih,tower.eq_2 g y (i+1)]
    obtain ⟨t,ht,k⟩ := ih (y := lf (g 0) y) (g := fun j => g (j+1)) (e 1).1 h2 fun i => by rw [T]; exact e (i+1)
    exact ⟨t+1,by omega,by rwa [T] at k⟩

/-! ### A finite window reads the actual bit -/

theorem window (hV : Fam V) (hO : RelOpen V) :
    ∃ R : ℕ, R ≥ 1 ∧ ∃ A : ℕ, A ≥ 3 ∧ ∀ y ∈ V, ∀ x ≥ A, Agr (-(R:ℤ)) R y (KR x) → lf x.bodd y ∈ XR := by
  by_contra! h
  choose f hf q hq e o using fun n => h (n+1) (by omega) (n+3) (by omega)
  obtain ⟨y,hy,cl⟩ := cluster hV.cl f hf
  have Xy := sub_Xs (hV.hull hy)
  obtain ⟨m,hm⟩ := allow_near hV hO hy
  have bad (c : Bool) : ∃ s N : ℕ, lf c y ∉ XR → ∀ x ≥ N, x.bodd = c → ¬ Agr (-s) s y (KR x) := by
    by_cases a : lf c y ∈ XR
    · exact ⟨0,0,fun g => absurd a g⟩
    · by_contra! g
      refine a (lf_XR Xy fun s N => ?_)
      exact (g s N).2
  choose s N g using bad
  obtain ⟨n,hn,k⟩ := cl (m+s true+s false) (m+s true+s false+N true+N false)
  have no : lf (q n).bodd y ∉ XR := by
    rw [← hm _ (hf n) (k.sub (by omega) (by omega))]
    exact o n
  have en := e n
  have qn := hq n
  have w (c) (hc : s c ≤ s true+s false) (hN : N c ≤ N true+N false) (hb : (q n).bodd = c) :
      False := by
    subst hb
    refine g _ no (q n) (by omega) rfl ?_
    exact (k.sub (by omega) (by omega)).trans (en.sub (by push_cast; omega) (by push_cast; omega))
  cases hb : (q n).bodd
  · exact w false (by omega) (by omega) hb
  · exact w true (by omega) (by omega) hb

/-! ### Following an actual occurrence -/

/-- The word `W` occurs in `K` from cut `x`. -/
def From (x : ℕ) (W : List Bool) := seg x (x+W.length) = W
/-- The word `W` occurs in some row of `V`. -/
def Word (V : Set (ℤ → Bool)) (W : List Bool) := ∃ y ∈ V, ∃ m, wd y m W.length = W

lemma from_iff (h : wd y 0 W.length = W) : From x W ↔ Agr 0 W.length y (KR x) := by
  rw [From,← KR_wd (x := x) (a := 0) (by omega)]
  have := agr_iff (a := 0) (n := W.length) (y := y) (z := KR x)
  rw [zero_add] at this
  rw [this,h]
  exact eq_comm

lemma word_zero (hV : Fam V) (h : Word V W) : ∃ y ∈ V, wd y 0 W.length = W := by
  obtain ⟨y,hy,m,e⟩ := h
  exact ⟨zsh m y,hV.shift y hy m,by rw [TT.wd_zsh,zero_add,e]⟩

/-- The actual bits of an occurrence give a path in `V`. -/
theorem actual (hV : Fam V) {R A : ℕ} (hA : 3 ≤ A)
    (w : ∀ y ∈ V, ∀ x ≥ A, Agr (-(R:ℤ)) R y (KR x) → lf x.bodd y ∈ XR)
    (hy : y ∈ V) (hx : A ≤ x) (hb : 2*(R:ℤ) ≤ b) (h : Agr 0 b y (KR x)) (i : ℕ) :
    tower (Col x) y i ∈ V ∧ 2*(R:ℤ) ≤ rend (Col x) y b i-lend (Col x) y 0 i ∧
      (A:ℤ) ≤ (P^[i] x:ℕ)+lend (Col x) y 0 i := by
  have Xy := sub_Xs (hV.hull hy)
  induction i with
  | zero =>
    refine ⟨hy,?_,?_⟩
    · rw [lend,rend]; omega
    · rw [lend,iterate_zero_apply]; omega
  | succ i ih =>
    obtain ⟨h1,h2,h3⟩ := ih
    have X1 := sub_Xs (hV.hull h1)
    have oc := tower_occ (i := i) (g := Col x) Xy le_rfl (by omega) h fun _ _ => rfl
    have l0 := lend_le (g := Col x) Xy (le_refl (0:ℤ)) i
    have r0 := rend_ge (g := Col x) Xy (b := b) (by omega) i
    have next : lf (Col x i) (tower (Col x) y i) ∈ XR := by
      let m : ℤ := lend (Col x) y 0 i+R
      have hc : (((P^[i] x:ℕ)+m).toNat:ℤ) = (P^[i] x:ℕ)+m := by omega
      have g := w (zsh m (tower (Col x) y i)) (hV.shift _ h1 m) ((P^[i] x:ℕ)+m).toNat (by omega)
        fun j j1 j2 => by
          rw [TT.zsh_apply,oc (j+m) (by omega) (by omega),KR,KR,TT.zsh_apply,TT.zsh_apply]
          congr 1
          omega
      have pb : ((P^[i] x:ℕ)+m).toNat.bodd = (Col x i ^^ m.bodd) := by
        have : (((P^[i] x:ℕ)+m).toNat:ℤ).bodd = ((P^[i] x:ℕ)+m).bodd := by rw [hc]
        rwa [Int.bodd_coe,Int.bodd_add,Int.bodd_coe] at this
      rw [pb] at g
      exact (allow_shift X1 _ _).mp g
    have e1 := (grow X1 (KR_mem (P^[i] x)) l0 r0 oc (Col x i)).1 _ le_rfl (by omega)
    refine ⟨hV.lift _ h1 _ next,?_,?_⟩
    · have := rs_nonpos X1 (Col x i) l0
      have := rs_nonneg X1 (Col x i) r0
      rw [lend,rend,tower]
      omega
    · have e2 : lf (Col x i) (KR (P^[i] x)) = KR (P (P^[i] x)) := lf_KR _
      rw [e2,rs_KR _ (t := ((P^[i] x:ℕ)+lend (Col x) y 0 i).toNat) (by omega)] at e1
      have big : ((P^[i] x:ℕ)+lend (Col x) y 0 i).toNat+1 ≤
          P ((P^[i] x:ℕ)+lend (Col x) y 0 i).toNat := DZ.Ray.le_P_two (by omega)
      rw [lend,tower,e1,iterate_succ_apply']
      omega

/-- Arbitrarily late exact copies of `W` at `x`: the same word and the same whole history. -/
def Exact (x : ℕ) (W : List Bool) := ∀ N, ∃ v ≥ N, From v W ∧ Col v = Col x
/-- Arbitrarily late copies of `W` splitting at `t`: the first `t` bits agree, the next differs. -/
def SplitAt (x : ℕ) (W : List Bool) (t : ℕ) :=
  ∀ N, ∃ v ≥ N, From v W ∧ (∀ j < t, Col v j = Col x j) ∧ Col v t ≠ Col x t

/-- **The compact family test.** -/
theorem family (hY : Fam Y) (hO : RelOpen Y) :
    ∃ V ⊆ Y, Fam V ∧ ∃ A ≥ 3, ∃ L ≥ 1,
      ((∀ W, Word V W → L ≤ W.length → ∀ x ≥ A, From x W → Exact x W) ∨
        ∃ B ≥ 1, ∀ W, Word V W → L ≤ W.length → ∀ x ≥ A, From x W →
          ∀ h, ∃ t, h ≤ t ∧ t < h+B ∧ SplitAt x W t) ∧
      (∀ W, Word V W → L ≤ W.length → ∀ x ≥ A, From x W →
        ∀ n N, ∃ v ≥ N, From v W ∧ ∀ j < n, Col v j = Col x j) ∧
      ∀ W, Word V W → ∀ N, ∃ x ≥ N, From x W := by
  obtain ⟨V,VY,hV,mn⟩ := exists_min hY
  have hO' : RelOpen V := by
    obtain ⟨U,oU,h⟩ := hO
    exact ⟨U,oU,fun y hy => h y (VY hy)⟩
  obtain ⟨R,hR,A,hA,w⟩ := window hV hO'
  have act {W : List Bool} {y} (hy : y ∈ V) (e : wd y 0 W.length = W) (hL : 2*R ≤ W.length) {x}
      (hx : x ≥ A) (o : From x W) (i : ℕ) : tower (Col x) y i ∈ V :=
    (actual hV hA w hy hx (by exact_mod_cast hL) ((from_iff e).mp o) i).1
  have late (W : List Bool) (hW : Word V W) (N : ℕ) : ∃ x ≥ N, From x W := by
    obtain ⟨y,hy,e⟩ := word_zero hV hW
    obtain ⟨q,hq,k⟩ := copy (hV.hull hy) 0 W.length N
    exact ⟨q,hq.le,(from_iff e).mpr k⟩
  refine ⟨V,VY,hV,A,hA,2*R,by omega,?_,fun W hW hL x hx o n N => ?_,late⟩
  · rcases alternative hV hO' mn with s | ⟨B,hB,s⟩
    · refine Or.inl fun W hW hL x hx o N => ?_
      obtain ⟨y,hy,e⟩ := word_zero hV hW
      obtain ⟨v,hv,o'⟩ := late W hW (N+A)
      refine ⟨v,by omega,o',?_⟩
      have a1 := act hy e hL hx o
      have a2 := act hy e hL (x := v) (by omega) o'
      have same (i : ℕ) (ei : tower (Col v) y i = tower (Col x) y i) : Col v i = Col x i := by
        by_contra ne
        refine s _ (a1 i) fun d => ?_
        rcases Bool.eq_or_eq_not d (Col x i) with rfl | rfl
        · exact hV.hull (a1 (i+1))
        · rw [← Bool.eq_not_of_ne ne,← ei]; exact hV.hull (a2 (i+1))
      have tw (i : ℕ) : tower (Col v) y i = tower (Col x) y i := by
        induction i with
        | zero => rfl
        | succ i ih => rw [tower,tower,ih,same i ih]
      exact funext fun i => same i (tw i)
    · refine Or.inr ⟨B,hB,fun W hW hL x hx o h => ?_⟩
      obtain ⟨y,hy,e⟩ := word_zero hV hW
      have a1 := act hy e hL hx o
      have T (i) : tower (fun j => Col x (h+j)) (tower (Col x) y h) i = tower (Col x) y (h+i) := by
        induction i with
        | zero => rfl
        | succ i ih => rw [tower,ih,← Nat.add_assoc,tower]
      obtain ⟨t,ht,b⟩ := two_soon (B := B) (g := fun j => Col x (h+j)) (a1 h)
        (by rw [s]; exact Set.notMem_empty _) fun i => by
          rw [T]; exact ⟨a1 _,hV.hull (a1 _)⟩
      rw [T] at b
      refine ⟨h+t,by omega,by omega,fun N => ?_⟩
      obtain ⟨v,v1,v2,v3,v4⟩ := copy_split (g := Col x) (sub_Xs (hV.hull hy)) le_rfl
        (Int.natCast_nonneg W.length) (b (!Col x (h+t))) N
      refine ⟨v,v1,(from_iff e).mpr v4,v2,?_⟩
      change (P^[h+t] v).bodd ≠ _
      rw [v3]
      exact Bool.not_ne_self _
  · obtain ⟨y,hy,e⟩ := word_zero hV hW
    obtain ⟨v,v1,v2,v3⟩ := copy_bits (g := Col x) (sub_Xs (hV.hull hy)) le_rfl
      (Int.natCast_nonneg W.length) (hV.hull (act hy e hL hx o n)) N
    exact ⟨v,v1,(from_iff e).mpr v3,v2⟩

end Kol.Stat
