import SlRec
import LpMin

/-! structure/split-lifts, "At half activity every minimal system meets infinitely many
distinct-lift levels". -/
namespace Kol.Sl
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.Band
open Kol.FS (Ms)
open Kol.OM (Lg Fr)
open Kol.TT (Xs)
variable {a d g r i j L H : ℕ} {W : List Bool}

/-- Omission gives a smooth word that is not a factor of K. -/
lemma omits (o : FC.Yh ≠ Xs) : ∃ w, DB.Smooth w ∧ ¬ ∃ a, seg a (a+w.length) = w := by
  have : ¬ Xs ⊆ FC.Yh := fun h => o (OM.Yh_sub_Xs.antisymm h)
  obtain ⟨x,hx,h⟩ := Set.not_subset.1 this
  change ¬ ∀ (a : ℤ) (n : ℕ), ∃ p : ℕ, TT.wd x a n = seg p (p+n) at h
  push Not at h
  obtain ⟨b,n,h⟩ := h
  refine ⟨TT.wd x b n,DZ.mem_Lg_Xs.1 (OM.wd_mem_Lg hx b n),?_⟩
  rintro ⟨p,hp⟩
  rw [TT.length_wd] at hp
  exact h p hp.symm

/-- The classes of a period are aligned at large ages. -/
theorem clsOf (ha : 3 ≤ a) (H : Period a d g) : Cls a d g := by
  refine ⟨H.pos,H.divis,fun q i j e => ?_⟩
  obtain ⟨M,hM⟩ := H.avail (q+i)
  obtain ⟨N,hN⟩ := H.avail (q+j)
  let n := i+g*(M+N+j)
  have g1 := H.pos
  have big : M+N+j ≤ g*(M+N+j) := Nat.le_mul_of_pos_left _ g1
  have jn : j ≤ n := by omega
  have dj : g ∣ n-j := (Nat.modEq_iff_dvd' jn).1 (by
    refine e.symm.trans ?_
    change i%g = (i+g*(M+N+j))%g
    rw [Nat.add_mul_mod_self_left])
  obtain ⟨y,hy⟩ := hM (g*(M+N+j)) (by omega) (Dvd.intro _ rfl)
  obtain ⟨z,hz⟩ := hN (n-j) (by omega) dj
  obtain ⟨D,s,-,l,r⟩ := place ha hy
  obtain ⟨F,s',-,l',r'⟩ := place ha hz
  rw [show j+(n-j) = n by omega] at l' r'
  exact ⟨n,D,F,⟨s,l,r⟩,⟨s',l',r'⟩⟩

lemma lang_congr (e : r ≡ i [MOD g]) (h : Lang a d g r W) : Lang a d g i W := by
  obtain ⟨j,x,z,ej,h⟩ := h
  exact ⟨j,x,z,ej.trans e,h⟩

lemma lang_fac (h : Lang a d g r W) : ∃ p, seg p (p+W.length) = W := by
  obtain ⟨j,-,h⟩ := lang_in.1 h; exact In.fac h

lemma flip_cw (W : List Bool) : Seeds.flip W = DZ.cw W := rfl

/-- The residue read by the `i`th derivative of a system in class `r`. -/
def rho (g r i : ℕ) := r+(g-1)*i

lemma rho_succ (g0 : 0 < g) : rho g r i ≡ rho g r (i+1)+1 [MOD g] := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero g0.ne'
  have : rho (m+1) r (i+1)+1 = rho (m+1) r i+(m+1) := by
    simp only [rho,Nat.add_sub_cancel]; ring
  change _%_ = _%_
  rw [Nat.succ_eq_add_one,this,Nat.add_mod_right]

/-- Every minimal system lies in one class, and its derivatives in the classes below. -/
theorem in_class (C : Chain a d) (H : Period a d g) (A : Ms FC.Yh) :
    ∃ r, ∀ i, ∀ w ∈ Lg (D^[i] A).1, Lang a d g (rho g r i) w := by
  have ha : 3 ≤ a := by have := C.lo; omega
  have K := clsOf ha H
  obtain ⟨x,hx⟩ := A.2.2.ne
  have hX : x ∈ XR := by rw [Lp.hull_eq]; exact A.2.1 hx
  rw [cover_XR C K,Set.mem_iUnion₂] at hX
  obtain ⟨r,-,hr⟩ := hX
  have m := A.2.2.min (A.1 ∩ Band.Y a d g r) Set.inter_subset_left ⟨x,hx,hr⟩
    (A.2.2.closed.inter (Ys C K r).2.closed) (fun y => by
      rw [Set.mem_inter_iff,Set.mem_inter_iff,A.2.2.inv]
      exact and_congr_right fun _ => (Ys C K r).2.inv y)
  refine ⟨r,descend (fun i => Lang a d g (rho g r i)) (fun i c v h => ?_) A fun w hw => ?_⟩
  · have h1 := (lang_Y C K).2 (lang_congr (rho_succ (i := i) K.pos) h)
    let Z := Ys C K (rho g r (i+1)+1)
    have h2 := (DZ.Lg_DD Z.2.noTri Z.2.inv).2 ⟨c,h1⟩
    rw [FS.image_eq_DA Z.2.noTri Z.2.inv] at h2
    change v ∈ Lg (OM.DA (Band.Y a d g _)) at h2
    rw [reads C K] at h2
    exact (lang_Y C K).1 h2
  · refine lang_congr (r := r) (by simp [rho,Nat.ModEq]) ((lang_Y C K).1 (OM.Lg_mono ?_ hw))
    rw [← m]; exact Set.inter_subset_right

/-- Residues without adjacent pairs that fill half of the period alternate. -/
theorem alternates (g0 : 0 < g) (B : ℕ → Prop) (per : ∀ r s, r ≡ s [MOD g] → B r → B s)
    (no : ∀ r, ¬ (B r ∧ B (r+1))) (half : ∃ S : Finset ℕ, (∀ r ∈ S, r < g ∧ B r) ∧ g ≤ 2*S.card)
    (r : ℕ) : B r ∨ B (r+1) := by
  classical
  obtain ⟨S,hS,c⟩ := half
  let T := S.image fun r => (r+1)%g
  have inj : Set.InjOn (fun r => (r+1)%g) S := by
    intro x hx y hy e
    have : x ≡ y [MOD g] := Nat.ModEq.add_right_cancel' 1 e
    exact this.eq_of_lt_of_lt (hS x hx).1 (hS y hy).1
  have cT : T.card = S.card := Finset.card_image_of_injOn inj
  have bT (y : ℕ) (hy : y ∈ T) : y < g ∧ ¬ B y := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.1 hy
    refine ⟨Nat.mod_lt _ g0,fun h => no x ⟨(hS x hx).2,per _ _ (Nat.mod_modEq _ _) h⟩⟩
  have dis : Disjoint S T := Finset.disjoint_left.2 fun x hx hy => (bT x hy).2 (hS x hx).2
  have all : S ∪ T = Finset.range g := Finset.eq_of_subset_of_card_le
    (fun x hx => Finset.mem_range.2 ((Finset.mem_union.1 hx).elim (fun h => (hS x h).1)
      fun h => (bT x h).1))
    (by rw [Finset.card_union_of_disjoint dis,Finset.card_range,cT]; omega)
  have m : r%g ∈ S ∪ T := by rw [all]; exact Finset.mem_range.2 (Nat.mod_lt _ g0)
  rcases Finset.mem_union.1 m with h | h
  · exact .inl (per _ _ (Nat.mod_modEq _ _) (hS _ h).2)
  · by_contra c'
    push Not at c'
    have m' : (r+1)%g ∈ S ∪ T := by rw [all]; exact Finset.mem_range.2 (Nat.mod_lt _ g0)
    rcases Finset.mem_union.1 m' with h' | h'
    · exact c'.2 (per _ _ (Nat.mod_modEq _ _) (hS _ h').2)
    · obtain ⟨x,hx,e⟩ := Finset.mem_image.1 h'
      have : x ≡ r [MOD g] := Nat.ModEq.add_right_cancel' 1 e
      exact c'.1 (per _ _ this (hS x hx).2)

/-- The active residues occupy half of the period. -/
def Half (a d g : ℕ) := ∃ S : Finset ℕ, (∀ r ∈ S, r < g ∧ Hi a d g r) ∧ g ≤ 2*S.card

lemma hi_congr (r s : ℕ) (e : r ≡ s [MOD g]) (h : Hi a d g r) : Hi a d g s := fun N => by
  obtain ⟨t,l,et,h⟩ := h N; exact ⟨t,l,et.trans e,h⟩

/-- Period two with unbounded splits is half active. -/
theorem half_two (unb : ∀ N, ∃ t ≥ N, Ht a d t) : Half a d 2 := by
  have : Hi a d 2 0 ∨ Hi a d 2 1 := by
    by_contra c
    simp only [Hi] at c
    push Not at c
    obtain ⟨⟨M,hM⟩,N,hN⟩ := c
    obtain ⟨t,l,h⟩ := unb (M+N)
    rcases Nat.mod_two_eq_zero_or_one t with e | e
    · exact hM t (by omega) e h
    · exact hN t (by omega) e h
  rcases this with h | h
  · exact ⟨{0},by simpa using h,by simp⟩
  · exact ⟨{1},by simpa using h,by simp⟩

/-- One parity of the derivatives of any minimal system has its exchange in X_K. -/
theorem one_parity (o : FC.Yh ≠ Xs) (C : Chain a d) (H : Period a d g) (h : Half a d g)
    (A : Ms FC.Yh) : ∃ e < 2, ∀ i, i%2 = e → FS.flip (D^[i] A).1 ⊆ FC.Yh := by
  have g0 := H.pos
  obtain ⟨w,sm,om⟩ := omits o
  obtain ⟨r,hr⟩ := in_class C H A
  let B (i : ℕ) := Hi a d g (rho g r (i+1))
  have no := noAdjacent C H sm om
  have alt := alternates g0 (Hi a d g) hi_congr no h
  have st (i : ℕ) : B i ↔ ¬ B (i+1) := by
    have e := rho_succ (r := r) (i := i+1) g0
    constructor
    · exact fun x y => no _ ⟨y,hi_congr _ _ e x⟩
    · intro x
      exact hi_congr _ _ e.symm ((alt _).resolve_left x)
  have sub (i : ℕ) (hi : B i) : FS.flip (D^[i] A).1 ⊆ FC.Yh := flip_sub _ fun w hw => by
    have := closed_of C H hi w (lang_congr (rho_succ g0) (hr i w hw))
    have := lang_fac this
    rwa [flip_cw,show (DZ.cw w).length = w.length by simp [DZ.cw]] at this
  have two (i : ℕ) : (B 0 → B (2*i)) ∧ (B 1 → B (2*i+1)) := by
    induction i with
    | zero => exact ⟨id,id⟩
    | succ i ih =>
      have a1 := st (2*i)
      have a2 := st (2*i+1)
      have a3 := st (2*i+2)
      rw [show 2*(i+1) = 2*i+2 by ring]
      tauto
  by_cases z : B 0
  · exact ⟨0,by omega,fun i e => sub i (by
      rw [show i = 2*(i/2) by omega]; exact (two _).1 z)⟩
  · have z1 : B 1 := by have := st 0; tauto
    exact ⟨1,by omega,fun i e => sub i (by
      rw [show i = 2*(i/2)+1 by omega]; exact (two _).2 z1)⟩

/-- **Half activity.** For any minimal subsystem of X_K, one parity `e` of the derivatives:
the exchange is in X_K at each index of that parity, and differs infinitely often; with the
finite bound for unequal neighbours and the statement for equal neighbours. -/
theorem half_activity (o : FC.Yh ≠ Xs) (C : Chain a d) (H : Period a d g) (h : Half a d g)
    (A : Ms FC.Yh) : ∃ e < 2, (∀ i, i%2 = e → FS.flip (D^[i] A).1 ⊆ FC.Yh) ∧
      (∀ N, ∃ i ≥ N, i%2 = e ∧ Dist (D^[i] A)) ∧
      (∀ j L M, (∀ i, i%2 = e → j ≤ i → i ≤ j+L → ¬ Dist (D^[i] A)) →
        (∀ w ∈ Lg (D^[j] A).1, w ∈ Lg (D^[j+1] A).1 → w.length ≤ M) → 5*4^L ≤ (M+4)*3^L) ∧
      ∀ j, D^[j+1] A = D^[j] A → ∀ i ≥ j, i%2 = e → Dist (D^[i] A) := by
  obtain ⟨e,e2,sub⟩ := one_parity o C H h A
  have adj (i : ℕ) : i ∈ {i | i%2 = e} ∨ i+1 ∈ {i | i%2 = e} := by
    change i%2 = e ∨ (i+1)%2 = e; omega
  refine ⟨e,e2,sub,fun N => ?_,fun j L M no hH => set_bound A _ adj sub no hH,
    fun j ej i l hi => set_equal o {i | i%2 = e} sub ej l hi⟩
  obtain ⟨i,a,b,c⟩ := infinite_dist o A _ adj sub N
  exact ⟨i,a,b,c⟩

/-- No minimal system has unique lifts along a tail. -/
theorem half_not_uniq (o : FC.Yh ≠ Xs) (C : Chain a d) (H : Period a d g) (h : Half a d g)
    (A : Ms FC.Yh) : ¬ Uniq A := fun u => by
  obtain ⟨N,hN⟩ := u.no
  obtain ⟨_,-,-,inf,-⟩ := half_activity o C H h A
  obtain ⟨i,l,-,c⟩ := inf N
  exact hN i l c

/-- With a uniform bound on common words the gaps are bounded: `L` indices suffice. -/
theorem half_gaps (o : FC.Yh ≠ Xs) (C : Chain a d) (H : Period a d g) (h : Half a d g)
    (A : Ms FC.Yh) (M L : ℕ) (big : (M+4)*3^L < 5*4^L)
    (hM : ∀ j, D^[j+1] A ≠ D^[j] A →
      ∀ w ∈ Lg (D^[j] A).1, w ∈ Lg (D^[j+1] A).1 → w.length ≤ M) (j : ℕ) :
    ∃ i, j ≤ i ∧ i ≤ j+L+1 ∧ Dist (D^[i] A) := by
  obtain ⟨e,e2,-,-,b,c⟩ := half_activity o C H h A
  by_cases q : D^[j+1] A = D^[j] A
  · by_cases p : j%2 = e
    · exact ⟨j,le_rfl,by omega,c j q j le_rfl p⟩
    · exact ⟨j+1,by omega,by omega,c j q (j+1) (by omega) (by omega)⟩
  · by_contra no
    push Not at no
    exact absurd (b j L M (fun i _ l u => no i l (by omega)) (hM j q)) (by omega)

end Kol.Sl
