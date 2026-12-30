import BandShift
import FinSub
import FinFreq
import Mathlib.Topology.Baire.LocallyCompactRegular

/-! Counting full orbit closures of the two-sided subshift of words occurring
arbitrarily late (results/returns/occupied-ages, first part). -/
namespace Kol.Band
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.TT (zsh Xs)
open Kol.OM (Lg Fr Fx inv_all wd_mem_Lg)
open Kol.FS (Pt)
open Filter Topology
variable {a b d c g i j l m n p q r s t v D N : ℕ} {W V Z : List Bool} {x y : ℤ → Bool}

/-- `W` occurs arbitrarily late in `K`. -/
def Rec (W : List Bool) := ∀ N, ∃ p ≥ N, seg p (p+W.length) = W

/-- `W` occurs inside band `j`. -/
def In (a d j : ℕ) (W : List Bool) :=
  ∃ c, L a j ≤ c ∧ c+W.length ≤ R a d j ∧ seg c (c+W.length) = W

/-- The two-sided subshift of the words occurring arbitrarily late. -/
def XR : Set (ℤ → Bool) := Pt Rec

/-- The subshift of the bands of one residue class. -/
def Y (a d g r : ℕ) : Set (ℤ → Bool) := Pt (Lang a d g r)

/-- The closure of the orbit under all integer shifts. -/
def Orb (x : ℤ → Bool) : Set (ℤ → Bool) := closure (Set.range fun m : ℤ => zsh m x)

lemma lang_in : Lang a d g r W ↔ ∃ j, j ≡ r [MOD g] ∧ In a d j W := by
  constructor
  · rintro ⟨j,x,z,e,h,rfl⟩
    have := h.le
    have := h.hi
    exact ⟨j,e,x,h.lo,by rw [length_seg]; omega,by rw [length_seg,Nat.add_sub_of_le h.le]⟩
  · rintro ⟨j,e,c,l,r,w⟩
    exact ⟨j,c,c+W.length,e,⟨l,by omega,r⟩,w⟩

lemma sub_at (h : seg c (c+W.length) = W) (f : V <:+: W) :
    ∃ e, c ≤ e ∧ e+V.length ≤ c+W.length ∧ seg e (e+V.length) = V := by
  obtain ⟨s,t,rfl⟩ := f
  have e : c+(s++V++t).length = c+s.length+V.length+t.length := by
    rw [List.length_append,List.length_append]; omega
  rw [e] at h
  refine ⟨c+s.length,by omega,by omega,?_⟩
  rw [← seg_append (show c ≤ c+s.length+V.length by omega) (by omega),
    ← seg_append (show c ≤ c+s.length by omega) (by omega)] at h
  exact (List.append_inj (List.append_inj h (by simp [length_seg])).1
    (by simp [length_seg])).2

lemma In.sub (h : In a d j W) (f : V <:+: W) : In a d j V := by
  obtain ⟨c,l,r,w⟩ := h
  obtain ⟨e,h1,h2,h3⟩ := sub_at w f
  exact ⟨e,by omega,by omega,h3⟩

lemma In.fit (h : In a d i W) (f : Fit a d q i n D) : In a d n W := by
  obtain ⟨c,l,r,w⟩ := h
  have h1 := f.lo
  have h2 := f.hi
  refine ⟨c+D,by omega,by omega,?_⟩
  have := (f.sh.inner l (by omega) r).word
  rw [w] at this
  rw [show c+D+W.length = c+W.length+D by omega]
  exact this.symm

lemma In.infix (h : In a d i W) : W <:+: wd a d i := by
  obtain ⟨c,l,r,w⟩ := h
  have := FS.seg_infix l (show c ≤ c+W.length by omega) r
  rwa [w] at this

lemma self_in (a d i : ℕ) : In a d i (wd a d i) := by
  have := LR a d i
  exact ⟨L a i,le_rfl,by rw [wd,length_seg]; omega,by
    rw [wd,length_seg,Nat.add_sub_of_le this]⟩

lemma Lang.sub (h : Lang a d g r W) (f : V <:+: W) : Lang a d g r V := by
  obtain ⟨j,e,i⟩ := lang_in.mp h
  exact lang_in.mpr ⟨j,e,i.sub f⟩

lemma Rec.sub (h : Rec W) (f : V <:+: W) : Rec V := fun N => by
  obtain ⟨p,hp,w⟩ := h N
  obtain ⟨e,h1,_,h3⟩ := sub_at w f
  exact ⟨e,by omega,h3⟩

/-- Words of the bands recur, with any margins inside later bands. -/
lemma Chain.margin (C : Chain a d) (h : In a d i W) (N : ℕ) : ∃ c ≥ N, ∃ j D, Fit a d 0 i j D ∧
    L a j+N ≤ c ∧ c+W.length+N ≤ R a d j ∧ seg c (c+W.length) = W := by
  have ha : 3 ≤ a := by have := C.lo; omega
  have o := LR a d i
  obtain ⟨M,hM⟩ := cover ha C.grow (R a d i-L a i+2*N)
  obtain ⟨n,hn,A⟩ := C.far (0+i) (M+N)
  obtain ⟨D,f⟩ := A.fit ha
  have h1 := f.lo
  have h2 := LL ha (i+n)
  obtain ⟨j,l,r⟩ := hM (L a i+D-N) (by omega)
  have w := f.sh.word
  obtain ⟨_,E,e,f'⟩ := occ (d := d) (i := i) (j := j) (c := L a i+D) ha (by omega) (by omega) (by
    rw [show L a i+D+(R a d i-L a i) = R a d i+D by omega]; exact w.symm)
  obtain ⟨c,k1,k2,k3⟩ := h
  have k4 := (f.sh.inner k1 (by omega) k2).word
  rw [k3] at k4
  exact ⟨c+D,by omega,j,E,f',by omega,by omega,by
    rw [show c+D+W.length = c+W.length+D by omega]; exact k4.symm⟩

lemma rec_in (C : Chain a d) : Rec W ↔ ∃ i, In a d i W := by
  have ha : 3 ≤ a := by have := C.lo; omega
  constructor
  · intro h
    obtain ⟨M,hM⟩ := cover ha C.grow W.length
    obtain ⟨p,hp,w⟩ := h M
    obtain ⟨i,l,r⟩ := hM p hp
    exact ⟨i,p,l,r,w⟩
  · rintro ⟨i,h⟩ N
    obtain ⟨c,hc,_,_,_,_,_,w⟩ := C.margin h N
    exact ⟨c,hc,w⟩

lemma lang_rec (C : Chain a d) (h : Lang a d g r W) : Rec W := by
  obtain ⟨j,_,i⟩ := lang_in.mp h
  exact (rec_in C).mpr ⟨j,i⟩

/-- `K` read around site `c+1`, continued by a constant. -/
def view (c : ℕ) : ℤ → Bool := fun z => k ((c:ℤ)+z).toNat

lemma view_wd (h : (p:ℤ) = c+m') (n : ℕ) : TT.wd (view c) m' n = seg p (p+n) := by
  rw [← TT.ofFn_k,TT.wd]
  congr 1
  funext i
  change k _ = k _
  congr 1
  omega

lemma agree {n : ℕ} (h : TT.wd x (-n) (2*n) = TT.wd y (-n) (2*n)) {m : ℤ} {l : ℕ}
    (h1 : -(n:ℤ) ≤ m) (h2 : m+l ≤ n) : TT.wd x m l = TT.wd y m l := by
  apply DZ.wd_ext
  intro z z1 z2
  have := congrFun (List.ofFn_inj.mp h) ⟨(z+n).toNat,by omega⟩
  dsimp only at this
  rwa [show -(n:ℤ)+((z+n).toNat:ℤ) = z by omega] at this

/-- A word with arbitrary margins lies on a point. -/
lemma point (Q : List Bool → Prop) (h : ∀ N, ∃ c ≥ N, seg c (c+W.length) = W ∧
    ∀ m n, c ≤ m+N → m+n ≤ c+W.length+N → Q (seg m (m+n))) :
    ∃ x ∈ Pt Q, TT.wd x 0 W.length = W := by
  choose f f0 f1 f2 using h
  obtain ⟨x,hx⟩ := exists_clusterPt_of_compactSpace (map (fun N => view (f N)) atTop)
  have near (n N : ℕ) : ∃ M ≥ N, TT.wd (view (f M)) (-n) (2*n) = TT.wd x (-n) (2*n) := by
    have o : {y : ℤ → Bool | TT.wd y (-n) (2*n) = TT.wd x (-n) (2*n)} ∈ 𝓝 x :=
      (FG.isClopen_wd _ _ fun w => w = TT.wd x (-n) (2*n)).isOpen.mem_nhds rfl
    exact (frequently_atTop.mp (MapClusterPt.frequently hx o)) N
  refine ⟨x,fun m n => ?_,?_⟩
  · obtain ⟨M,hM,e⟩ := near (m.natAbs+n) (m.natAbs+n)
    rw [← agree e (by omega) (by omega)]
    have := f0 M
    rw [view_wd (p := ((f M:ℤ)+m).toNat) (by omega)]
    exact f2 M _ _ (by omega) (by omega)
  · obtain ⟨M,_,e⟩ := near W.length 0
    rw [← agree e (by omega) (by omega),view_wd (p := f M) (by omega)]
    exact f1 M

theorem rec_point (C : Chain a d) (h : Rec W) : ∃ x ∈ XR, TT.wd x 0 W.length = W := by
  obtain ⟨i,h⟩ := (rec_in C).mp h
  refine point Rec fun N => ?_
  obtain ⟨c,hc,j,_,_,l,r,w⟩ := C.margin h N
  exact ⟨c,hc,w,fun m n h1 h2 => (rec_in C).mpr ⟨j,m,by omega,by
    rw [length_seg]; omega,by rw [length_seg,Nat.add_sub_cancel_left]⟩⟩

lemma marks (H : Cls a d g) (ha : 3 ≤ a) : ∃ p₀, ∀ i ≥ p₀, ∀ n,
    In a d n (wd a d i) → n ≡ i [MOD g] := by
  obtain ⟨p₀,h⟩ := H.marker ha
  refine ⟨p₀,fun i hi n ⟨c,l,r,w⟩ => ?_⟩
  rw [wd,length_seg] at r w
  obtain ⟨_,D,_,f⟩ := occ ha l r w
  exact h i hi n D f

theorem lang_point (C : Chain a d) (H : Cls a d g) (h : Lang a d g r W) :
    ∃ x ∈ Y a d g r, TT.wd x 0 W.length = W := by
  have ha : 3 ≤ a := by have := C.lo; omega
  obtain ⟨p₀,mk⟩ := H.marker ha
  obtain ⟨i,ir,h⟩ := lang_in.mp h
  obtain ⟨n,hn,nr,f⟩ := H.list C 0 p₀ r [i] (by simpa using ir)
  obtain ⟨D,f⟩ := f i (by simp)
  refine point _ fun N => ?_
  obtain ⟨c,hc,j,E,f',l,r',w⟩ := C.margin (h.fit f) N
  refine ⟨c,hc,w,fun m n' h1 h2 => lang_in.mpr ⟨j,(mk n hn j E f').trans nr,m,by omega,by
    rw [length_seg]; omega,by rw [length_seg,Nat.add_sub_cancel_left]⟩⟩

/-- The language of the subshift of a class is the set of words of its bands. -/
theorem lang_Y (C : Chain a d) (H : Cls a d g) : W ∈ Lg (Y a d g r) ↔ Lang a d g r W := by
  refine ⟨FS.pt_word,fun h => ?_⟩
  obtain ⟨x,hx,w⟩ := lang_point C H h
  exact ⟨x,hx,0,w⟩

/-- The recurrent language is the language of `XR`. -/
theorem lang_XR (C : Chain a d) : W ∈ Lg XR ↔ Rec W := by
  refine ⟨FS.pt_word,fun h => ?_⟩
  obtain ⟨x,hx,w⟩ := rec_point C h
  exact ⟨x,hx,0,w⟩

lemma Y_sub (C : Chain a d) : Y a d g r ⊆ XR := fun _ hx m n => lang_rec C (hx m n)

lemma XR_sub : XR ⊆ Xs := fun x hx => OM.Yh_sub_Xs fun m n => by
  obtain ⟨p,_,h⟩ := hx m n 0
  rw [TT.length_wd] at h
  exact ⟨p,h.symm⟩

lemma lang_ne (ha : 3 ≤ a) (H : Cls a d g) (C : Chain a d) : Lang a d g r (wd a d r) :=
  have _ := ha; have _ := H; have _ := C; lang_in.mpr ⟨r,rfl,self_in a d r⟩

/-- The subshift of a class as a point of the space of subshifts. -/
def Ys (C : Chain a d) (H : Cls a d g) (r : ℕ) : DZ.Sh DZ.BX := ⟨Y a d g r,
  (lang_point C H (lang_in.mpr ⟨r,rfl,self_in a d r⟩)).imp fun _ h => h.1,FS.closed_pt _,
  FS.pt_inv _,(Y_sub C).trans XR_sub⟩

/-- The class subshifts cover. -/
theorem cover_XR (C : Chain a d) (H : Cls a d g) : XR = ⋃ r < g, Y a d g r := by
  classical
  apply Set.Subset.antisymm
  · intro x hx
    have ch (n : ℕ) := (rec_in C).mp (hx (-n) (2*n))
    choose j hj using ch
    have pig : ∃ r < g, ∀ N, ∃ n ≥ N, j n%g = r := by
      by_contra! c
      choose! f hf using c
      let M := (Finset.range g).sup f
      have lt := Nat.mod_lt (j M) H.pos
      exact hf _ lt M (Finset.le_sup (f := f) (Finset.mem_range.mpr lt)) rfl
    obtain ⟨r,rg,h⟩ := pig
    simp only [Set.mem_iUnion]
    refine ⟨r,rg,fun m l => ?_⟩
    obtain ⟨n,hn,e⟩ := h (m.natAbs+l)
    refine lang_in.mpr ⟨j n,?_,(hj n).sub (FG.wd_infix x (by omega) (by omega))⟩
    rw [Nat.ModEq,e,Nat.mod_eq_of_lt rg]
  · intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨r,_,h⟩ := hx
    exact Y_sub C h

/-- No class subshift contains another. -/
theorem Y_inj (C : Chain a d) (H : Cls a d g) (h : Y a d g r ⊆ Y a d g s) :
    r ≡ s [MOD g] := by
  have ha : 3 ≤ a := by have := C.lo; omega
  obtain ⟨p₀,mk⟩ := marks H ha
  obtain ⟨i,hi,e⟩ := high H.pos r p₀
  obtain ⟨x,hx,m,w⟩ := (lang_Y C H).mpr (lang_in.mpr ⟨i,e.symm,self_in a d i⟩)
  obtain ⟨n,ns,k⟩ := lang_in.mp ((lang_Y C H).mp ⟨x,h hx,m,w⟩)
  exact (e.trans (mk i hi n k).symm).trans ns

lemma orb_iff : y ∈ Orb x ↔ ∀ (m : ℤ) (n : ℕ), ∃ b, TT.wd x b n = TT.wd y m n := by
  constructor
  · intro h m n
    have o : {z : ℤ → Bool | TT.wd z m n = TT.wd y m n} ∈ 𝓝 y :=
      (FG.isClopen_wd _ _ fun w => w = TT.wd y m n).isOpen.mem_nhds rfl
    obtain ⟨_,e,b,rfl⟩ := mem_closure_iff_nhds.mp h _ o
    exact ⟨m+b,by rw [← TT.wd_zsh]; exact e⟩
  · intro h
    refine mem_closure_iff_nhds.mpr fun U hU => ?_
    obtain ⟨n,hn⟩ := OM.exists_cylinder hU
    obtain ⟨b,hb⟩ := h (-n) (2*n)
    refine ⟨zsh (b+n) x,hn ?_,b+n,rfl⟩
    change TT.wd (zsh (b+n) x) (-n) (2*n) = _
    rw [TT.wd_zsh,← hb]
    congr 1
    ring

lemma orb_sub (C : Chain a d) (H : Cls a d g) (h : x ∈ Y a d g r) : Orb x ⊆ Y a d g r := by
  have _ := C
  have _ := H
  intro y hy m n
  obtain ⟨b,e⟩ := orb_iff.mp hy m n
  rw [← e]
  exact h b n

/-- Two words of one class occur together in a word of that class. -/
theorem together (C : Chain a d) (H : Cls a d g) (h : Lang a d g r V) (h' : Lang a d g r W) :
    ∃ Z, Lang a d g r Z ∧ V <:+: Z ∧ W <:+: Z := by
  obtain ⟨i,ir,h⟩ := lang_in.mp h
  obtain ⟨j,jr,h'⟩ := lang_in.mp h'
  obtain ⟨n,_,nr,f⟩ := H.list C 0 0 r [i,j] (by simpa using ⟨ir,jr⟩)
  obtain ⟨D,f1⟩ := f i (by simp)
  obtain ⟨E,f2⟩ := f j (by simp)
  exact ⟨wd a d n,lang_in.mpr ⟨n,nr,self_in a d n⟩,(h.fit f1).infix,(h'.fit f2).infix⟩

/-- Each class subshift is the closure of one full orbit. -/
theorem dense_orbit (C : Chain a d) (H : Cls a d g) (r : ℕ) :
    ∃ x ∈ Y a d g r, Orb x = Y a d g r := by
  have cp : CompactSpace (Y a d g r) :=
    isCompact_iff_compactSpace.mp (Ys C H r).2.closed.isCompact
  have ne : Nonempty (Y a d g r) := (Ys C H r).2.ne.to_subtype
  let U (W : List Bool) : Set (Y a d g r) :=
    {x | Lang a d g r W → ∃ b, TT.wd x.1 b W.length = W}
  have op (W : List Bool) : IsOpen (U W) := by
    by_cases h : Lang a d g r W
    · have : U W = ⋃ b : ℤ, (↑) ⁻¹' {x : ℤ → Bool | TT.wd x b W.length = W} := by
        ext x
        simp only [U,Set.mem_iUnion]
        exact ⟨fun f => f h,fun f _ => f⟩
      rw [this]
      exact isOpen_iUnion fun b =>
        (FG.isClopen_wd b _ fun w => w = W).isOpen.preimage continuous_subtype_val
    · have : U W = Set.univ := Set.eq_univ_of_forall fun x f => (h f).elim
      rw [this]
      exact isOpen_univ
  have dn (W : List Bool) : Dense (U W) := by
    intro x
    refine mem_closure_iff_nhds.mpr fun S hS => ?_
    by_cases h : Lang a d g r W
    · obtain ⟨S',hS',sub⟩ := mem_nhds_subtype _ _ _ |>.mp hS
      obtain ⟨n,hn⟩ := OM.exists_cylinder hS'
      obtain ⟨Z,hZ,⟨s,t,e⟩,wZ⟩ := together C H (x.2 (-n) (2*n)) h
      obtain ⟨y,hy,w⟩ := lang_point C H hZ
      have e' : TT.wd y (0+s.length) (2*n) = TT.wd x.1 (-n) (2*n) := by
        rw [← e] at w
        rw [List.length_append,List.length_append,TT.length_wd,TT.wd_add,TT.wd_add] at w
        have h1 := (List.append_inj w (by simp)).1
        exact (List.append_inj h1 (by simp)).2
      have my : zsh (s.length+n) y ∈ Y a d g r := (inv_all (Ys C H r).2.inv _ _).mpr hy
      refine ⟨⟨_,my⟩,sub (hn ?_),fun _ => ?_⟩
      · change TT.wd (zsh (s.length+n) y) (-n) (2*n) = _
        rw [TT.wd_zsh,← e']
        congr 1
        ring
      · obtain ⟨s',t',e2⟩ := wZ
        refine ⟨s'.length-(s.length+n),?_⟩
        change TT.wd (zsh (s.length+n) y) _ _ = _
        rw [TT.wd_zsh]
        rw [← e2] at w
        rw [List.length_append,List.length_append,TT.wd_add,TT.wd_add] at w
        have h1 := (List.append_inj w (by simp)).1
        have h2 := (List.append_inj h1 (by simp)).2
        rw [← h2]
        congr 1
        · ring
        · simp
    · exact ⟨x,mem_of_mem_nhds hS,fun f => (h f).elim⟩
  obtain ⟨x,hx⟩ := (dense_iInter_of_isOpen op dn).nonempty
  refine ⟨x.1,x.2,(orb_sub C H x.2).antisymm fun y hy => orb_iff.mpr fun m n => ?_⟩
  obtain ⟨b,e⟩ := Set.mem_iInter.mp hx (TT.wd y m n) (hy m n)
  exact ⟨b,by rwa [TT.length_wd] at e⟩

/-- A union of orbit closures that is dense meets every recurrent word. -/
lemma meets (C : Chain a d) {S : Set (ℤ → Bool)} (h : XR ⊆ closure (⋃ x ∈ S, Orb x))
    (w : Rec W) : ∃ x ∈ S, ∃ b, TT.wd x b W.length = W := by
  obtain ⟨y,hy,e⟩ := rec_point C w
  have o : {z : ℤ → Bool | TT.wd z 0 W.length = W} ∈ 𝓝 y :=
    (FG.isClopen_wd _ _ fun w => w = W).isOpen.mem_nhds e
  obtain ⟨z,e1,hz⟩ := mem_closure_iff_nhds.mp (h hy) _ o
  simp only [Set.mem_iUnion] at hz
  obtain ⟨x,hx,hz⟩ := hz
  obtain ⟨b,hb⟩ := orb_iff.mp hz 0 W.length
  exact ⟨x,hx,b,hb.trans e1⟩

/-- Two words of one point lie in one band. -/
lemma share (C : Chain a d) (hx : x ∈ XR) {u v : ℤ} (h : TT.wd x u V.length = V)
    (h' : TT.wd x v W.length = W) : ∃ n, In a d n V ∧ In a d n W := by
  let M := u.natAbs+v.natAbs+V.length+W.length
  obtain ⟨n,hn⟩ := (rec_in C).mp (hx (-M) (2*M))
  refine ⟨n,hn.sub ?_,hn.sub ?_⟩
  · rw [← h]; exact FG.wd_infix x (by omega) (by omega)
  · rw [← h']; exact FG.wd_infix x (by omega) (by omega)

/-- Fewer than `g` orbit closures never have a dense union. -/
theorem at_least (C : Chain a d) (H : Cls a d g) {S : Set (ℤ → Bool)} (sub : S ⊆ XR)
    (h : XR ⊆ closure (⋃ x ∈ S, Orb x)) : (g : ℕ∞) ≤ S.encard := by
  classical
  have ha : 3 ≤ a := by have := C.lo; omega
  obtain ⟨p₀,mk⟩ := marks H ha
  have ch (r : Fin g) : ∃ x ∈ S, ∃ i ≥ p₀, (r:ℕ) ≡ i [MOD g] ∧
      ∃ b, TT.wd x b (wd a d i).length = wd a d i := by
    obtain ⟨i,hi,e⟩ := high H.pos r p₀
    obtain ⟨x,hx,b⟩ := meets C h ((rec_in C).mpr ⟨i,self_in a d i⟩)
    exact ⟨x,hx,i,hi,e,b⟩
  choose f hf i hi e b hb using ch
  have inj : Function.Injective f := fun r s rs => by
    have h2 := hb s
    rw [← rs] at h2
    obtain ⟨n,n1,n2⟩ := share C (sub (hf r)) (hb r) h2
    have := (((e r).trans (mk _ (hi r) n n1).symm).trans (mk _ (hi s) n n2)).trans (e s).symm
    exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt this r.2 s.2)
  calc (g : ℕ∞) = (Set.range f).encard := by
        rw [← Set.image_univ,inj.injOn.encard_image,Set.encard_univ]
        simp
    _ ≤ S.encard := Set.encard_le_encard (by rintro _ ⟨r,rfl⟩; exact hf r)

/-- Without a persistent difference the count is countably infinite. -/
theorem infinite_count (C : Chain a d) (no : ∀ D, ¬ Pers a d D) :
    (∃ S ⊆ XR, S.Countable ∧ XR ⊆ closure (⋃ x ∈ S, Orb x)) ∧
    ∀ S ⊆ XR, XR ⊆ closure (⋃ x ∈ S, Orb x) → S.Infinite := by
  classical
  have ha : 3 ≤ a := by have := C.lo; omega
  constructor
  · obtain ⟨s,cs,ds⟩ := TopologicalSpace.exists_countable_dense XR
    refine ⟨(↑) '' s,by rintro _ ⟨x,_,rfl⟩; exact x.2,cs.image _,?_⟩
    refine (Subtype.dense_iff.mp ds).trans (closure_mono fun x hx => ?_)
    simp only [Set.mem_iUnion]
    exact ⟨x,hx,subset_closure ⟨0,TT.zsh_zero x⟩⟩
  · intro S sub h fin
    let m := S.ncard
    obtain ⟨p,ap⟩ := apart ha no m
    have ch (s : Fin (m+1)) : ∃ x ∈ S, ∃ b,
        TT.wd x b (wd a d (p+s)).length = wd a d (p+s) :=
      meets C h ((rec_in C).mpr ⟨p+s,self_in a d _⟩)
    choose f hf b hb using ch
    have inj : Function.Injective f := fun s t st => by
      have h2 := hb t
      rw [← st] at h2
      obtain ⟨n,⟨c,c1,c2,c3⟩,⟨e,e1,e2,e3⟩⟩ := share C (sub (hf s)) (hb s) h2
      rw [wd,length_seg] at c2 c3 e2 e3
      obtain ⟨_,D,_,k1⟩ := occ ha c1 c2 c3
      obtain ⟨_,E,_,k2⟩ := occ ha e1 e2 e3
      exact Fin.ext (ap s (by have := s.2; omega) t (by have := t.2; omega) n D E k1 k2)
    have := Set.ncard_le_ncard (s := Set.range f) (t := S)
      (by rintro _ ⟨r,rfl⟩; exact hf r) fin
    rw [← Set.image_univ,Set.ncard_image_of_injective _ inj,Set.ncard_univ] at this
    simp only [Nat.card_eq_fintype_card,Fintype.card_fin] at this
    omega

lemma at_cons {y : Bool} {w : List Bool} : seg p (p+(y::w).length) = y::w ↔
    k p = y ∧ seg (p+1) (p+1+w.length) = w := by
  rw [List.length_cons,seg_cons (by omega),List.cons.injEq,
    show p+(w.length+1) = p+1+w.length by omega]

lemma at_append {u w : List Bool} : seg p (p+(u++w).length) = u++w ↔
    seg p (p+u.length) = u ∧ seg (p+u.length) (p+u.length+w.length) = w := by
  rw [List.length_append,← Nat.add_assoc,
    ← seg_append (show p ≤ p+u.length by omega) (by omega)]
  constructor
  · intro h
    exact List.append_inj h (by simp [length_seg])
  · rintro ⟨h1,h2⟩
    rw [h1,h2]

lemma Fx_head (c : Bool) (v : List Bool) : ∃ t, Fx c v = c::t := by
  cases v with
  | nil => exact ⟨[],by simp [Fx,E_nil]⟩
  | cons x v => cases x <;> exact ⟨_,by rw [OM.Fx_cons]; rfl⟩

/-- An occurrence of an expansion and one more letter at a run start is read back. -/
lemma read (v : List Bool) : ∀ (x : ℕ) (c : Bool), x.bodd = c →
    seg (P x) (P x+(Fx c v).length) = Fx c v →
    seg x (x+v.length) = v ∧ P (x+v.length)+1 = P x+(Fx c v).length := by
  induction v with
  | nil => intro x c _ _; simp [Fx,E_nil,seg_self]
  | cons b v ih =>
    intro x c hc h
    obtain ⟨t,ht⟩ := Fx_head (!c) v
    have k0 := k_P (x+1)
    have k1 : k (P (x+1)-1) = !(x+1).bodd := SQ.k_pred_P (by omega)
    have ps := P_succ x
    rw [Nat.bodd_succ,hc] at k0 k1
    have kx : k x = b := by
      rw [OM.Fx_cons,ht] at h
      cases b
      · have h' := (at_cons.mp (at_cons.mp h).2).1
        cases e : k x with
        | false => rfl
        | true =>
          rw [ps,e] at k1
          change k (P x+1) = _ at k1
          rw [h'] at k1
          cases c <;> simp at k1
      · have h' := (at_cons.mp (at_cons.mp h).2).1
        cases e : k x with
        | true => rfl
        | false =>
          rw [ps,e] at k0
          change k (P x+1) = _ at k0
          rw [h'] at k0
          cases c <;> simp at k0
    have ex : P (x+1) = P x+(List.replicate (val b) c).length := by
      rw [ps,kx,List.length_replicate]
    rw [OM.Fx_cons] at h
    have h2 := (at_append.mp h).2
    rw [← ex] at h2
    obtain ⟨h3,h4⟩ := ih (x+1) (!c) (by rw [Nat.bodd_succ,hc]) h2
    refine ⟨at_cons.mpr ⟨kx,h3⟩,?_⟩
    rw [OM.Fx_cons,List.length_append,List.length_cons,
      show x+(v.length+1) = x+1+v.length by omega]
    omega

/-- Reading run lengths maps the words of band `i+1` onto those of band `i`. -/
theorem read_band (ha : 3 ≤ a) (v : List Bool) :
    (∃ c, In a d (i+1) (Fr c v)) ↔ In a d i v := by
  have e1 : L a (i+1) = P (L a i)-1 := Function.iterate_succ_apply' left i a
  have e2 : R a d (i+1) = P (R a d i)+1 := Function.iterate_succ_apply' right i (a+d)
  have l0 := LL ha i
  have l1 := le_P (L a i)
  constructor
  · rintro ⟨c,m,l,r,w⟩
    obtain ⟨t,ht⟩ := Fx_head c v
    obtain ⟨w0,w1⟩ := at_cons.mp w
    have w2 := w1
    rw [ht] at w2
    have w3 := (at_cons.mp w2).1
    obtain ⟨x,hx⟩ : RO.bd (m+1) := (RO.bd_iff (by omega)).mpr (by
      rw [Nat.add_sub_cancel,w0,w3]; cases c <;> decide)
    have xc : x.bodd = c := by rw [← k_P,hx,w3]
    rw [← hx] at w1
    obtain ⟨h1,h2⟩ := read v x c xc w1
    have len : (Fr c v).length = (Fx c v).length+1 := rfl
    exact ⟨x,FC.P_le_iff.mp (by omega),FC.P_le_iff.mp (by omega),h1⟩
  · rintro ⟨x,l,r,w⟩
    have x1 : 1 ≤ x := by omega
    have pl := P_mono l
    have pr := P_mono r
    have px := le_P x
    have E1 := E_seg (show x ≤ x+v.length by omega)
    rw [w] at E1
    have pp := P_mono (show x ≤ x+v.length by omega)
    have El : P x+(E x.bodd v).length = P (x+v.length) := by rw [E1,length_seg]; omega
    have w1 : seg (P x) (P x+(Fx x.bodd v).length) = Fx x.bodd v := by
      refine at_append.mpr ⟨by rw [El,E1],?_⟩
      rw [El]
      refine (seg_single _).trans ?_
      rw [k_P,Nat.bodd_add]
    have len : (Fx x.bodd v).length = (E x.bodd v).length+1 := by simp [Fx]
    refine ⟨x.bodd,P x-1,by omega,?_,?_⟩
    · change P x-1+((Fx x.bodd v).length+1) ≤ _
      omega
    · refine at_cons.mpr ⟨SQ.k_pred_P x1,?_⟩
      rw [Nat.sub_add_cancel (by omega)]
      exact w1

/-- Reading run lengths maps each class subshift onto the one below it. -/
theorem reads (C : Chain a d) (H : Cls a d g) (r : ℕ) :
    OM.DA (Y a d g (r+1)) = Y a d g r := by
  have ha : 3 ≤ a := by have := C.lo; omega
  have e : OM.DA (Y a d g (r+1)) = (DZ.T (Ys C H (r+1))).1 :=
    (FS.image_eq_DA (Ys C H (r+1)).2.noTri (Ys C H (r+1)).2.inv).symm
  have key (v : List Bool) : v ∈ Lg (DZ.T (Ys C H (r+1))).1 ↔ v ∈ Lg (Ys C H r).1 := by
    rw [DZ.mem_Lg_T]
    refine Iff.trans ?_ (lang_Y C H).symm
    constructor
    · rintro ⟨c,h⟩
      obtain ⟨j,jr,h⟩ := lang_in.mp ((lang_Y C H).mp h)
      obtain ⟨n,hn,nr,f⟩ := H.list C 0 1 (r+1) [j] (by simpa using jr)
      obtain ⟨D,f⟩ := f j (by simp)
      obtain ⟨i,rfl⟩ : ∃ i, n = i+1 := ⟨n-1,by omega⟩
      exact lang_in.mpr ⟨i,Nat.ModEq.add_right_cancel' 1 nr,
        (read_band ha v).mp ⟨c,h.fit f⟩⟩
    · intro h
      obtain ⟨i,ir,h⟩ := lang_in.mp h
      obtain ⟨c,h⟩ := (read_band ha v).mpr h
      exact ⟨c,(lang_Y C H).mpr (lang_in.mpr ⟨i+1,ir.add_right 1,h⟩)⟩
  rw [e]
  exact (DZ.le_of_lang fun v => (key v).mp).antisymm (DZ.le_of_lang fun v => (key v).mpr)

/-- The full-orbit theorem with a persistent difference `D`. -/
theorem full_orbits (C : Chain a d) (h : Pers a d D) : ∃ g > 0, g ∣ D ∧
    (∃ p₀, ∀ p ≥ p₀, ∀ r, (∃ i, Age a d p i ∧ i ≡ r [MOD D]) ↔ g ∣ r) ∧
    (∃ f : ℕ → ℤ → Bool, (∀ r, f r ∈ XR ∧ Orb (f r) = Y a d g r) ∧
      XR = ⋃ r < g, Orb (f r)) ∧
    (∀ S ⊆ XR, XR ⊆ closure (⋃ x ∈ S, Orb x) → (g : ℕ∞) ≤ S.encard) ∧
    (∀ x ∈ XR, ∃ r < g, Orb x ⊆ Y a d g r) ∧
    (∀ r s, Y a d g r ⊆ Y a d g s ↔ r ≡ s [MOD g]) ∧
    ∀ r, OM.DA (Y a d g (r+1)) = Y a d g r := by
  have ha : 3 ≤ a := by have := C.lo; omega
  obtain ⟨g,gD,H,res⟩ := classes ha h
  choose f f1 f2 using dense_orbit C H
  refine ⟨g,H.pos,gD,res,⟨f,fun r => ⟨Y_sub C (f1 r),f2 r⟩,?_⟩,
    fun S sub => at_least C H sub,fun x hx => ?_,fun r s => ⟨Y_inj C H,fun e x hx m n => ?_⟩,
    reads C H⟩
  · simp only [f2]
    exact cover_XR C H
  · rw [cover_XR C H] at hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨r,rg,h⟩ := hx
    exact ⟨r,rg,orb_sub C H h⟩
  · obtain ⟨j,jr,h⟩ := lang_in.mp (hx m n)
    exact lang_in.mpr ⟨j,jr.trans e,h⟩

#print axioms infinite_count
#print axioms full_orbits
end Kol.Band
