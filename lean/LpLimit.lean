import LpGraph

/-! results/structure/lift-path-returns: a graph all of whose finite paths are realized
arbitrarily late gives a family satisfying (F). -/
namespace Kol.Lp
open Filter Topology Function
open Kol.TT (zsh Xs wd IsRS Dz rs NoTri)
open Kol.FG (lf lf_mem Dz_lf)
open Kol.Band (XR)
open Kol.Stat
variable {c i : Bool} {m n r s j N b R x x' v q q' : ℕ} {d : ℤ} {y z u : ℤ → Bool}
  {V : Set (List Bool)} {W l : List Bool} {δ : List Bool → Bool → ℤ}

/-- The endpoint of a path. -/
def dest (R : ℕ) (δ : List Bool → Bool → ℤ) : List Bool → List Bool → List Bool
  | W, [] => W
  | W, i :: l => dest R δ (nxt R δ W i) l

/-- The cut reached from the cut `x` along a path. -/
def fin (R : ℕ) (δ : List Bool → Bool → ℤ) : List Bool → List Bool → ℕ → ℕ
  | _, [], x => x
  | W, i :: l, x => fin R δ (nxt R δ W i) l ((P x:ℤ)+δ W i).toNat

lemma dest_snoc : dest R δ W (l++[i]) = nxt R δ (dest R δ W l) i := by
  induction l generalizing W with
  | nil => rfl
  | cons j l ih => exact ih

lemma dest_append (l') : dest R δ W (l++l') = dest R δ (dest R δ W l) l' := by
  induction l generalizing W with
  | nil => rfl
  | cons j l ih => exact ih

lemma fin_snoc : fin R δ W (l++[i]) x = ((P (fin R δ W l x):ℤ)+δ (dest R δ W l) i).toNat := by
  induction l generalizing W x with
  | nil => rfl
  | cons j l ih => exact ih

lemma valid_append (l') : Valid R δ W (l++l') ↔ Valid R δ W l ∧ Valid R δ (dest R δ W l) l' := by
  induction l generalizing W with
  | nil => exact ⟨fun h => ⟨trivial,h⟩,fun h => h.2⟩
  | cons j l ih =>
    change Par R W j ∧ Valid R δ _ (l++l') ↔ (Par R W j ∧ Valid R δ _ l) ∧ _
    rw [ih,and_assoc]
    rfl

lemma real_snoc : Real R δ W (l++[i]) x ↔ Real R δ W l x ∧ (fin R δ W l x).bodd = i ∧
    At R (fin R δ W (l++[i]) x) (dest R δ W (l++[i])) := by
  induction l generalizing W x with
  | nil => exact Iff.rfl
  | cons j l ih =>
    change _ ∧ _ ∧ Real R δ _ (l++[i]) _ ↔ (_ ∧ _ ∧ _) ∧ _
    rw [ih,and_assoc,and_assoc]
    rfl

lemma Real.fin_at (h : Real R δ W l x) : At R (fin R δ W l x) (dest R δ W l) := by
  induction l generalizing W x with
  | nil => exact h
  | cons j l ih => exact ih h.2.2

lemma Gr.dest_mem (G : Gr R b V δ) (hW : W ∈ V) (h : Valid R δ W l) : dest R δ W l ∈ V := by
  induction l generalizing W with
  | nil => exact hW
  | cons j l ih => exact ih (G.step W hW j h.1) h.2

lemma Gr.fin_ge (G : Gr R b V δ) (hW : W ∈ V) (h : Real R δ W l x) :
    x+l.length ≤ fin R δ W l x := by
  induction l generalizing W x with
  | nil => exact le_rfl
  | cons j l ih =>
    have p : Par R W j := ⟨x,h.1,h.2.1⟩
    have a := (step_at G.mar (G.lo W hW j p) (G.hi W hW j p) h.1).1
    have := ih (G.step W hW j p) h.2.2
    rw [List.length_cons]
    change _ ≤ fin R δ (nxt R δ W j) l _
    omega

/-- Rows of the hull reached by `n` legal reset lifts from rows whose window is a vertex. -/
def layer (R : ℕ) (V : Set (List Bool)) (δ : List Bool → Bool → ℤ) : ℕ → Set (ℤ → Bool)
  | 0 => {y | y ∈ XR ∧ patch R y ∈ V}
  | n+1 => {y | ∃ z ∈ layer R V δ n, ∃ i, Par R (patch R z) i ∧ lf i z ∈ XR ∧
      y = zsh (δ (patch R z) i) (lf i z)}

lemma Gr.layer_sub (G : Gr R b V δ) (n) : layer R V δ n ⊆ layer R V δ 0 := by
  induction n with
  | zero => exact Set.Subset.rfl
  | succ n ih =>
    rintro _ ⟨z,hz,i,p,h,rfl⟩
    obtain ⟨h1,h2⟩ := ih hz
    refine ⟨XR_shift h _,?_⟩
    rw [patch_image (sub_Xs h1) i G.mar (G.lo _ h2 i p) (G.hi _ h2 i p)]
    exact G.step _ h2 i p

lemma Gr.layer_anti (G : Gr R b V δ) (n) : layer R V δ (n+1) ⊆ layer R V δ n := by
  induction n with
  | zero => exact G.layer_sub 1
  | succ n ih => exact fun _ ⟨z,hz,k⟩ => ⟨z,ih hz,k⟩

lemma Gr.layer_closed (G : Gr R b V δ) (n) : IsClosed (layer R V δ n) := by
  induction n with
  | zero =>
    refine closed_of fun y h => ⟨closed_mem XR_closed fun s => (h s).imp fun z g => ⟨g.1.1,g.2⟩,?_⟩
    obtain ⟨z,hz,e⟩ := h R
    rw [show patch R y = patch R z from agr_cen.mp e]
    exact hz.2
  | succ n ih =>
    refine closed_of fun y h => ?_
    choose w hw e using h
    choose f hf i p a g using hw
    obtain ⟨z,hz,cl⟩ := cluster ih f hf
    have Xf (n) : f n ∈ Xs := sub_Xs (G.layer_sub _ (hf n)).1
    have Xz : z ∈ Xs := sub_Xs (G.layer_sub _ hz).1
    have : ∃ c, ∀ s N : ℕ, ∃ n ≥ N, i n = c ∧ Agr (-(s:ℤ)) s z (f n) := by
      by_contra! o
      choose s N o using o
      obtain ⟨n,hn,k⟩ := cl (s true+s false) (N true+N false)
      cases hi : i n
      · exact o false n (by omega) hi (k.sub (by omega) (by omega))
      · exact o true n (by omega) hi (k.sub (by omega) (by omega))
    obtain ⟨c,hc⟩ := this
    have pa {n} (k : Agr (-(R:ℤ)) R z (f n)) : patch R (f n) = patch R z := (agr_cen.mp k).symm
    refine ⟨z,hz,c,?_,closed_mem XR_closed fun s => ?_,funext fun j => ?_⟩
    · obtain ⟨n,-,rfl,k⟩ := hc R 0
      rw [← pa k]; exact p n
    · obtain ⟨n,-,rfl,k⟩ := hc s 0
      exact ⟨_,a n,lf_near Xz (Xf n) k _⟩
    · let d := δ (patch R z) c
      let t := j.natAbs+d.natAbs+1
      obtain ⟨n,hn,rfl,k⟩ := hc (R+t) t
      have k' := lf_near Xz (Xf n) k (i n) (j+d) (by omega) (by omega)
      rw [e n j (by omega) (by omega),g n,pa (k.sub (by omega) (by omega)),TT.zsh_apply]
      exact k'.symm

/-- A legal colour is a parity occurring at the window. -/
lemma par_of_legal (hy : y ∈ Xs) (h : lf i y ∈ XR) : Par R (patch R y) i := by
  obtain ⟨v,h1,h2,h3⟩ := legal_late hy h R R
  exact ⟨v,at_row h1 h3,h2⟩

lemma Gr.layer_ne (G : Gr R b V δ) (A : AllLate R V δ) (n) : (layer R V δ n).Nonempty := by
  induction n with
  | zero =>
    obtain ⟨W,hW⟩ := G.ne
    choose f hf a using A W hW [] trivial
    obtain ⟨y,-,cl⟩ := cluster isClosed_univ (fun n => KR (f n)) fun _ => Set.mem_univ _
    obtain ⟨n,-,e⟩ := cl R 0
    refine ⟨y,XR_iff.mpr fun s N => ?_,?_⟩
    · obtain ⟨n,hn,e⟩ := cl s N
      have := hf n
      exact ⟨f n,by omega,e⟩
    · rw [show patch R y = _ from agr_cen.mp e]
      have := (at_iff (a n).1).mp (a n)
      rw [patch] at this
      rwa [this]
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih
    have h := (G.layer_sub n hz).1
    obtain ⟨i,hi⟩ := lift_XR h
    exact ⟨_,z,hz,i,par_of_legal (sub_Xs h) hi,hi,rfl⟩

/-- A row of the `n`-th layer is determined, on `R+n` sites at each side, by a path of length
`n` ending at its window. -/
lemma Gr.track (G : Gr R b V δ) (n) : ∀ z ∈ layer R V δ n, ∃ W ∈ V, ∃ l, l.length = n ∧
    Valid R δ W l ∧ dest R δ W l = patch R z ∧
    ∀ x, Real R δ W l x → Agr (-((R+n:ℕ):ℤ)) (R+n:ℕ) z (KR (fin R δ W l x)) := by
  induction n with
  | zero =>
    exact fun z hz => ⟨_,hz.2,[],rfl,trivial,rfl,fun x h =>
      agr_cen.mpr ((at_iff (Real.at h).1).mp h).symm⟩
  | succ n ih =>
    rintro _ ⟨z,hz,i,p,h,rfl⟩
    obtain ⟨W,hW,l,ln,vl,de,k⟩ := ih z hz
    obtain ⟨h1,h2⟩ := G.layer_sub n hz
    have lo := G.lo _ h2 i p
    have hi := G.hi _ h2 i p
    have mar := G.mar
    refine ⟨W,hW,l++[i],by rw [List.length_append,ln]; rfl,?_,?_,fun x hx => ?_⟩
    · rw [valid_append,de]; exact ⟨vl,p,trivial⟩
    · rw [dest_snoc,de,patch_image (sub_Xs h1) i mar lo hi]; rfl
    · obtain ⟨r1,r2,-⟩ := real_snoc.mp hx
      have g := grow_cen (sub_Xs h1) (KR_mem _) (k x r1) i
      have a := r1.fin_at
      rw [← r2,lf_KR,r2] at g
      rw [de] at a
      have st := (step_at mar lo hi a).2.1
      rw [fin_snoc,de,← KR_shift (by omega)]
      exact agr_zsh (b := b) (g.sub (by omega) (by omega)) lo hi

/-- **Such a graph gives (F).** -/
theorem Gr.condF (G : Gr R b V δ) (A : AllLate R V δ) : CondF (⋂ n, layer R V δ n) b := by
  have X {z} (hz : z ∈ ⋂ n, layer R V δ n) := G.layer_sub 0 (Set.mem_iInter.mp hz 0)
  have menu {z} (hz : z ∈ ⋂ n, layer R V δ n) (c) : lf c z ∈ XR ↔ Par R (patch R z) c := by
    refine ⟨par_of_legal (sub_Xs (X hz).1),fun p => lf_XR (sub_Xs (X hz).1) fun s N => ?_⟩
    obtain ⟨W,hW,l,ln,vl,de,k⟩ := G.track s z (Set.mem_iInter.mp hz s)
    obtain ⟨x,hx,re⟩ := A W hW (l++[c]) (by rw [valid_append,de]; exact ⟨vl,p,trivial⟩) N
    obtain ⟨r1,r2,-⟩ := real_snoc.mp re
    have := G.fin_ge hW r1
    exact ⟨_,by omega,r2,(k x r1).sub (by omega) (by omega)⟩
  refine ⟨?_,isClosed_iInter G.layer_closed,fun z hz => (X hz).1,fun y hy => ?_,
    fun y hy c hc => ?_⟩
  · exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _ G.layer_anti
      (G.layer_ne A) (G.layer_closed 0).isCompact G.layer_closed
  · refine ⟨_,row_nhds y R,fun z hz c => ?_⟩
    rw [menu hy,menu hz.2,show patch R y = patch R z from agr_cen.mp hz.1]
  · have p := (menu hy c).mp hc
    refine ⟨δ (patch R y) c,G.lo _ (X hy).2 c p,G.hi _ (X hy).2 c p,Set.mem_iInter.mpr fun n => ?_⟩
    exact G.layer_anti n ⟨y,Set.mem_iInter.mp hy n,c,p,hc,rfl⟩

/-- **Conditions 1 and 2 are equivalent.** The radius may be taken as large as desired. -/
theorem condF_iff_graph : (∃ F b, CondF F b) ↔ ∃ R b V δ, Gr R b V δ ∧ AllLate R V δ := by
  constructor
  · rintro ⟨F,b,h⟩
    obtain ⟨R₀,t⟩ := h.tested
    obtain ⟨δ,G,A⟩ := h.graph (t (R₀+3*b+3) (by omega)) (by omega)
    exact ⟨_,_,_,δ,G,A⟩
  · rintro ⟨R,b,V,δ,G,A⟩
    exact ⟨_,b,G.condF A⟩

end Kol.Lp
