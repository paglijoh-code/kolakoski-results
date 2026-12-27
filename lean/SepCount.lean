import SepWindow

/-! separating-copies: words whose occurrences move apart, and their number. -/
namespace Kol.Pairs
open List Function Filter
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR
variable {a b c d e x y z r q n N M B i j u v L T K s t R C : ℕ} {W w m : List Bool}

/-- The word occurs just after cut x. -/
def Oc (w : List Bool) (x : ℕ) : Prop := seg x (x+w.length) = w
/-- The word recurs and its consecutive occurrence distances tend to infinity. -/
def Lone (w : List Bool) : Prop := (∀ N, ∃ x ≥ N, Oc w x) ∧
  ∀ D, ∃ N, ∀ x y, N ≤ x → x < y → Oc w x → Oc w y → x+D ≤ y
/-- The number of such words of length n. -/
noncomputable def lone (n : ℕ) : ℕ := {w : List Bool | w.length = n ∧ Lone w}.ncard

lemma lone_finite (n : ℕ) : {w : List Bool | w.length = n ∧ Lone w}.Finite :=
  (List.finite_length_eq Bool n).subset fun _ h => h.1

/-- A window which recurs, at late cuts only at centres of gaps 1221. -/
def Mark (M R : ℕ) (W : List Bool) : Prop := (∀ N, ∃ x ≥ N, win R x = W) ∧
  ∃ Y, ∀ x ≥ Y, win R x = W → ∃ e, V M e ∧ IsD e ∧ x = e+2

lemma mark_of (h : Mk M R 0 W m) : Mark M R W := by
  obtain ⟨r,Y,hY⟩ := h
  obtain ⟨x0,_,_,e0⟩ := r 0
  refine ⟨fun N => ?_,Y,fun x l w => hY x l w (by rw [← e0]; rfl)⟩
  obtain ⟨x,l,w,_⟩ := r N
  exact ⟨x,l,w⟩

lemma win_le (R x : ℕ) : (win R x).length ≤ 2*R := by unfold win; rw [length_seg]; omega
lemma win_fin (R : ℕ) : (Set.range (win R)).Finite :=
  (List.finite_length_le Bool (2*R)).subset (by rintro _ ⟨x,rfl⟩; exact win_le R x)
lemma marks_finite (M R : ℕ) : {W | Mark M R W}.Finite := (win_fin R).subset fun W h => by
  obtain ⟨x,_,e⟩ := h.1 0
  exact ⟨x,e⟩

lemma win_sub (h : R ≤ T) (hx : T ≤ x) (hy : T ≤ y) (w : win T y = win T x) :
    win R y = win R x := by
  unfold win at *
  have a := congrArg (List.drop (T-R)) w
  rw [PL.seg_drop,PL.seg_drop] at a
  have b := congrArg (List.take (2*R)) a
  rw [PL.seg_take (by omega),PL.seg_take (by omega)] at b
  rwa [show y-T+(T-R)+2*R = y+R by omega,show x-T+(T-R)+2*R = x+R by omega,
    show y-T+(T-R) = y-R by omega,show x-T+(T-R) = x-R by omega] at b

/-- Any wider recurrent window around marks is a mark. -/
lemma mark_wide (hW : Mark M R W) (h : R ≤ T) {W' : List Bool}
    (r : ∀ N, ∃ x ≥ N, win R x = W ∧ win T x = W') : Mark M T W' := by
  obtain ⟨_,Y,hY⟩ := hW
  obtain ⟨x0,l0,w0,e0⟩ := r T
  refine ⟨fun N => ?_,max Y T,fun x l e => hY x (by omega) ?_⟩
  · obtain ⟨x,l,_,e⟩ := r N; exact ⟨x,l,e⟩
  · exact (win_sub h l0 (by omega) (e.trans e0.symm)).trans w0

lemma exists_wide (hW : Mark M R W) (h : R ≤ T) :
    ∃ W', Mark M T W' ∧ ∀ N, ∃ x ≥ N, win R x = W ∧ win T x = W' := by
  obtain ⟨W',r⟩ := pigeon (win T) (win_fin T) hW.1
  exact ⟨W',mark_wide hW h r,r⟩

section
variable (G : Good Strong M) (A : ¬ Supply 3 3)
include G A

omit G in
/-- M marks of radius R give M(n−2R+1) words of length n. -/
theorem lone_ge (Q : Rows Strong B) (n : ℕ) (hn : 2*R ≤ n) :
    {W | Mark M R W}.ncard*(n-2*R+1) ≤ lone n := by
  classical
  let S := (marks_finite M R).toFinset
  have memS : ∀ W, W ∈ S ↔ Mark M R W := fun W => (marks_finite M R).mem_toFinset
  have ex : ∀ p : List Bool × ℕ, ∃ v : List Bool, p.1 ∈ S → p.2 < n-2*R+1 →
      ∀ N, ∃ x ≥ N, win R x = p.1 ∧ seg (x-(R+p.2)) (x-(R+p.2)+n) = v := by
    intro p
    by_cases h : p.1 ∈ S
    · obtain ⟨v,hv⟩ := pigeon (fun x => seg (x-(R+p.2)) (x-(R+p.2)+n))
        ((List.finite_length_eq Bool n).subset (by
          rintro _ ⟨x,rfl⟩
          show (seg _ _).length = n
          rw [length_seg]; omega)) ((memS _).1 h).1
      exact ⟨v,fun _ _ => hv⟩
    · exact ⟨[],fun g => absurd g h⟩
  choose f hf using ex
  have len : ∀ p : List Bool × ℕ, p.1 ∈ S → p.2 < n-2*R+1 → (f p).length = n := by
    intro p h1 h2
    obtain ⟨x,_,_,e⟩ := hf p h1 h2 0
    rw [← e,length_seg]; omega
  -- a late occurrence of the word has its mark in place
  have place : ∀ p : List Bool × ℕ, p.1 ∈ S → p.2 < n-2*R+1 → ∀ x, Oc (f p) x →
      win R (x+(R+p.2)) = p.1 := by
    intro p h1 h2 x o
    obtain ⟨y,l,w,e⟩ := hf p h1 h2 (R+p.2)
    unfold Oc at o
    rw [len p h1 h2] at o
    have a := congrArg (fun l => List.take (2*R) (List.drop p.2 l)) (o.trans e.symm)
    rw [PL.seg_drop,PL.seg_drop,PL.seg_take (by omega),PL.seg_take (by omega)] at a
    rw [← w]
    unfold win
    rw [show x+(R+p.2)-R = x+p.2 by omega,show x+(R+p.2)+R = x+p.2+2*R by omega,a]
    congr 1 <;> omega
  have occ : ∀ p : List Bool × ℕ, p.1 ∈ S → p.2 < n-2*R+1 → ∀ N, ∃ x ≥ N, Oc (f p) x := by
    intro p h1 h2 N
    obtain ⟨x,l,_,e⟩ := hf p h1 h2 (N+(R+p.2))
    exact ⟨x-(R+p.2),by omega,by unfold Oc; rw [len p h1 h2]; exact e⟩
  have cen : ∀ p : List Bool × ℕ, p.1 ∈ S → p.2 < n-2*R+1 → ∃ Y, ∀ x ≥ Y, Oc (f p) x →
      ∃ e, V M e ∧ x+(R+p.2) = e+2 := by
    intro p h1 h2
    obtain ⟨_,Y,hY⟩ := (memS _).1 h1
    exact ⟨Y,fun x l o => by
      obtain ⟨e,v,_,q⟩ := hY (x+(R+p.2)) (by omega) (place p h1 h2 x o)
      exact ⟨e,v,q⟩⟩
  have card : (S ×ˢ Finset.range (n-2*R+1)).card = {W | Mark M R W}.ncard*(n-2*R+1) := by
    rw [Finset.card_product,Finset.card_range,Set.ncard_eq_toFinset_card _ (marks_finite M R)]
  rw [← card]
  have inj : Set.InjOn f (S ×ˢ Finset.range (n-2*R+1) : Finset (List Bool × ℕ)) := by
    intro p hp q hq e
    obtain ⟨p1,p2⟩ := Finset.mem_product.1 (Finset.mem_coe.1 hp)
    obtain ⟨q1,q2⟩ := Finset.mem_product.1 (Finset.mem_coe.1 hq)
    have p2 := Finset.mem_range.1 p2
    have q2 := Finset.mem_range.1 q2
    obtain ⟨Y,hY⟩ := cen p p1 p2
    obtain ⟨Y',hY'⟩ := cen q q1 q2
    obtain ⟨Z,hZ⟩ := V.apart A Q (n+1)
    obtain ⟨x,l,o⟩ := occ p p1 p2 (Y+Y'+Z+2)
    have o' : Oc (f q) x := by rw [← e]; exact o
    obtain ⟨a,va,ea⟩ := hY x (by omega) o
    obtain ⟨b,vb,eb⟩ := hY' x (by omega) o'
    have same : p.2 = q.2 := by
      rcases Nat.lt_trichotomy a b with g | g | g
      · have := hZ a b (by omega) g va vb; omega
      · omega
      · have := hZ b a (by omega) g vb va; omega
    refine Prod.ext ?_ same
    rw [← place p p1 p2 x o,← place q q1 q2 x o',same]
  rw [← Finset.card_image_of_injOn inj,← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun v hv => ?_) (lone_finite n)
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
  obtain ⟨p1,p2⟩ := Finset.mem_product.1 hp
  have p2 := Finset.mem_range.1 p2
  refine ⟨len p p1 p2,occ p p1 p2,fun D => ?_⟩
  obtain ⟨Y,hY⟩ := cen p p1 p2
  obtain ⟨Z,hZ⟩ := V.apart A Q D
  refine ⟨Y+Z+2,fun x y l xy ox oy => ?_⟩
  obtain ⟨a,va,ea⟩ := hY x (by omega) ox
  obtain ⟨b,vb,eb⟩ := hY y (by omega) oy
  have := hZ a b (by omega) (by omega) va vb
  omega

omit G in
/-- Under a finite lower growth rate the numbers of marks are bounded. -/
theorem marks_le (Q : Rows Strong B) (hC : ∃ᶠ n in atTop, lone n ≤ C*n) (R : ℕ) :
    {W | Mark M R W}.ncard ≤ C := by
  by_contra! g
  obtain ⟨n,l,h⟩ := frequently_atTop.1 hC (2*R+(C+1)*(2*R)+1)
  have a := lone_ge (M := M) A (R := R) Q n (by omega)
  have b : (C+1)*(n-2*R+1) ≤ {W | Mark M R W}.ncard*(n-2*R+1) := Nat.mul_le_mul_right _ g
  have c : (C+1)*(n-2*R+1)+(C+1)*(2*R) = C*n+n+(C+1) := by
    rw [← Nat.mul_add,show n-2*R+1+2*R = n+1 by omega]; ring
  omega
end

/-- Bounded numbers of marks: past some radius every mark has one wider mark, and every wider mark
restricts to a mark. -/
theorem stable (hC : ∀ R, {W | Mark M R W}.ncard ≤ C) (R1 : ℕ) : ∃ R ≥ R1, ∀ T ≥ R,
    (∀ W, Mark M R W → ∃ Y, ∀ x y, Y ≤ x → Y ≤ y → win R x = W → win R y = W →
      win T x = win T y) ∧
    ∀ W, Mark M T W → ∃ U, Mark M R U ∧ ∃ Y, ∀ x ≥ Y, win T x = W → win R x = U := by
  classical
  let g : ℕ → ℕ := fun R => {W | Mark M R W}.ncard
  -- choose a radius with the largest count
  obtain ⟨R,R1R,top⟩ : ∃ R ≥ R1, ∀ T ≥ R1, g T ≤ g R := by
    have ne : ∃ v, ∃ R ≥ R1, g R = v := ⟨_,R1,le_rfl,rfl⟩
    have bd : ∀ v, (∃ R ≥ R1, g R = v) → v ≤ C := by rintro _ ⟨R,_,rfl⟩; exact hC R
    obtain ⟨R,l,e⟩ := Nat.findGreatest_spec (P := fun v => ∃ R ≥ R1, g R = v)
      (bd _ ne.choose_spec) ne.choose_spec
    refine ⟨R,l,fun T hT => ?_⟩
    rw [e]
    exact Nat.le_findGreatest (hC T) ⟨T,hT,rfl⟩
  refine ⟨R,R1R,fun T RT => ?_⟩
  -- the relation "seen together infinitely often"
  let J : List Bool → List Bool → Prop := fun W W' => ∀ N, ∃ x ≥ N, win R x = W ∧ win T x = W'
  have left_unique : ∀ {U W W'}, J U W' → J W W' → U = W := by
    intro U W W' h h'
    obtain ⟨x,l,a,b⟩ := h T
    obtain ⟨y,l',a',b'⟩ := h' T
    rw [← a,← a']
    exact win_sub RT l' l (b.trans b'.symm)
  let f : List Bool → List Bool := fun W => if h : Mark M R W then (exists_wide h RT).choose else []
  have hf : ∀ W, Mark M R W → Mark M T (f W) ∧ J W (f W) := by
    intro W h
    simp only [f,dite_eq_left h]
    exact (exists_wide h RT).choose_spec
  have inj : Set.InjOn f {W | Mark M R W} := fun W h U h' e =>
    left_unique (hf W h).2 (by rw [e]; exact (hf U h').2)
  have onto : f '' {W | Mark M R W} = {W | Mark M T W} := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (marks_finite M T)
    · rintro _ ⟨W,h,rfl⟩; exact (hf W h).1
    · rw [inj.ncard_image]; exact top T (by omega)
  have all : ∀ W W', Mark M R W → J W W' → W' = f W := by
    intro W W' h j
    have m : W' ∈ {W | Mark M T W} := mark_wide h RT j
    rw [← onto] at m
    obtain ⟨U,hU,e⟩ := m
    have : U = W := left_unique (by rw [← e]; exact (hf U hU).2) j
    rw [← e,this]
  refine ⟨fun W h => ?_,fun W h => ?_⟩
  · -- otherwise some other wide window recurs
    have : ∃ Y, ∀ x ≥ Y, win R x = W → win T x = f W := by
      by_contra! no
      obtain ⟨W',hW'⟩ := pigeon (Φ := fun x => win R x = W ∧ win T x ≠ f W) (win T) (win_fin T)
        fun Z => by obtain ⟨x,l,a,b⟩ := no Z; exact ⟨x,l,a,b⟩
      obtain ⟨x,_,⟨_,n⟩,e⟩ := hW' 0
      exact n (e.trans (all W W' h fun N => by
        obtain ⟨x,l,⟨a,_⟩,b⟩ := hW' N; exact ⟨x,l,a,b⟩))
    obtain ⟨Y,hY⟩ := this
    exact ⟨Y,fun x y lx ly wx wy => (hY x lx wx).trans (hY y ly wy).symm⟩
  · have m : W ∈ {W | Mark M T W} := h
    rw [← onto] at m
    obtain ⟨U,hU,rfl⟩ := m
    obtain ⟨x0,l0,a,b⟩ := (hf U hU).2 T
    exact ⟨U,hU,T,fun x l e => (win_sub RT l0 l (e.trans b.symm)).trans a⟩

#print axioms lone_ge
#print axioms marks_le
#print axioms stable
end Kol.Pairs
