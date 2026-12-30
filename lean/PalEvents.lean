import PalSingle
import Mathlib.Order.SuccPred.LinearLocallyFinite

/-! parity-palindromes, §1: rows of X with equal parity records of the 2s. -/
namespace Kol.PP
open TT Set Forced

/-- p lists the sites of the letter 2 in x, in order. -/
structure Ev (x : ℤ → Bool) (p : ℤ → ℤ) : Prop where
  mono : StrictMono p
  mem : ∀ i, x (p i) = true
  all : ∀ j, x j = true → ∃ i, p i = j

variable {x y : ℤ → Bool} {p q : ℤ → ℤ} {i j k e : ℤ} {m n : ℕ}

lemma Ev.lt (h : Ev x p) (i : ℤ) : p i < p (i+1) := h.mono (by omega)

lemma Ev.no (h : Ev x p) (h1 : p i < j) (h2 : j < p (i+1)) : x j = false := by
  by_contra c
  obtain ⟨m,rfl⟩ := h.all j (by simpa using c)
  have := h.mono.lt_iff_lt.1 h1; have := h.mono.lt_iff_lt.1 h2; omega

lemma Ev.gap (h : Ev x p) (hx : NoTri x) (i : ℤ) : p (i+1) ≤ p i+3 := by
  by_contra c
  have := h.lt i
  apply hx (p i+1)
  rw [h.no (i := i) (j := p i+1) (by omega) (by omega),h.no (i := i) (j := p i+1+1) (by omega) (by omega),
    h.no (i := i) (j := p i+1+2) (by omega) (by omega)]
  simp

lemma Ev.shift (h : Ev x p) (D : ℤ) : Ev (zsh (-D) x) (fun i => p i+D) where
  mono i j l := by have := h.mono l; dsimp only; omega
  mem i := by simp [h.mem]
  all j hj := by
    obtain ⟨i,e⟩ := h.all _ hj
    exact ⟨i,by omega⟩

lemma Ev.move (h : Ev x p) (n : ℤ) : Ev x (fun i => p (i+n)) where
  mono i j l := h.mono (by omega)
  mem i := h.mem _
  all j hj := by
    obtain ⟨i,e⟩ := h.all _ hj
    exact ⟨i-n,by rw [sub_add_cancel]; exact e⟩

lemma Ev.floor (h : Ev x p) (j : ℤ) : ∃ i, p i ≤ j ∧ j < p (i+1) := by
  have g (i : ℤ) (n : ℕ) : p i+n ≤ p (i+n) := by
    induction n with
    | zero => simp
    | succ n ih => have := h.lt (i+n); rw [show i+((n+1:ℕ):ℤ) = i+n+1 by push_cast; ring]; push_cast; omega
  have b : ∀ i, p i ≤ j → i ≤ |j-p 0| := by
    intro i hi
    by_contra c
    have := g 0 i.toNat
    have := abs_nonneg (j-p 0)
    rw [Int.toNat_of_nonneg (by omega),zero_add] at *
    have := le_abs_self (j-p 0); omega
  have w : p (-|j-p 0|) ≤ j := by
    have := g (-|j-p 0|) (|j-p 0|).toNat
    rw [Int.toNat_of_nonneg (abs_nonneg _),neg_add_cancel] at this
    have := neg_abs_le (j-p 0); omega
  obtain ⟨i,h1,h2⟩ := Int.exists_greatest_of_bdd (P := fun i => p i ≤ j) ⟨_,b⟩ ⟨_,w⟩
  exact ⟨i,h1,by by_contra c; have := h2 (i+1) (by omega); omega⟩

theorem exists_ev (hx : NoTri x) (h0 : x 0 = true) : ∃ p, Ev x p ∧ p 0 = 0 := by
  classical
  let T := {j : ℤ // x j = true}
  have up (j : ℤ) : ∃ i, j < i ∧ x i = true := by
    by_contra c
    push Not at c
    apply hx (j+1)
    have a := c (j+1) (by omega); have b := c (j+1+1) (by omega); have d := c (j+1+2) (by omega)
    simp only [ne_eq, Bool.not_eq_true] at a b d
    rw [a,b,d]; simp
  have dn (j : ℤ) : ∃ i, i < j ∧ x i = true := by
    by_contra c
    push Not at c
    apply hx (j-3)
    have a := c (j-3) (by omega); have b := c (j-3+1) (by omega); have d := c (j-3+2) (by omega)
    simp only [ne_eq, Bool.not_eq_true] at a b d
    rw [a,b,d]; simp
  let _ : LocallyFiniteOrder T := inferInstanceAs (LocallyFiniteOrder {j : ℤ // x j = true})
  let _ : SuccOrder T := LinearLocallyFiniteOrder.succOrder T
  let _ : PredOrder T := LinearLocallyFiniteOrder.predOrder T
  have : NoMaxOrder T := ⟨fun a => by obtain ⟨i,h1,h2⟩ := up a.1; exact ⟨⟨i,h2⟩,h1⟩⟩
  have : NoMinOrder T := ⟨fun a => by obtain ⟨i,h1,h2⟩ := dn a.1; exact ⟨⟨i,h2⟩,h1⟩⟩
  have : Nonempty T := ⟨⟨0,h0⟩⟩
  let f : T ≃o ℤ := orderIsoIntOfLinearSuccPredArch
  have E : Ev x (fun i => (f.symm i).1) :=
    ⟨fun i j l => f.symm.strictMono l,fun i => (f.symm i).2,fun j hj => ⟨f ⟨j,hj⟩,by simp⟩⟩
  exact ⟨_,E.move (f ⟨0,h0⟩),by simp⟩

/-- The gap after event number i. -/
def gp (p : ℤ → ℤ) (i : ℤ) : ℕ := (p (i+1)-p i).toNat

lemma Ev.gp_eq (h : Ev x p) (i : ℤ) : (gp p i : ℤ) = p (i+1)-p i := by
  have := h.lt i; unfold gp; omega

lemma Ev.gp_mem (h : Ev x p) (hx : NoTri x) (i : ℤ) : gp p i = 1 ∨ gp p i = 2 ∨ gp p i = 3 := by
  have := h.lt i; have := h.gap hx i; have := h.gp_eq i; omega

/-- The list c i, …, c (i+m-1). -/
def G {α : Type} (c : ℤ → α) (i : ℤ) (m : ℕ) : List α := (List.range m).map fun j : ℕ => c (i+j)

lemma G_add {α : Type} (c : ℤ → α) (i : ℤ) (m n : ℕ) : G c i (m+n) = G c i m++G c (i+m) n := by
  simp [G,List.range_add,add_assoc]

lemma G_one {α : Type} (c : ℤ → α) (i : ℤ) : G c i 1 = [c i] := by simp [G,List.range_succ]

lemma G_succ {α : Type} (c : ℤ → α) (i : ℤ) (m : ℕ) : G c i (m+1) = c i :: G c (i+1) m := by
  rw [add_comm m,G_add,G_one]; simp

lemma G_map {α β : Type} (f : α → β) (c : ℤ → α) (i : ℤ) (m : ℕ) :
    (G c i m).map f = G (fun j => f (c j)) i m := by simp [G]

lemma Ev.step (h : Ev x p) (hx : NoTri x) (i : ℤ) : wd x (p i+1) (gp p i) = gw (gp p i) := by
  have e := h.gp_eq i
  have t := h.mem (i+1)
  rcases h.gp_mem hx i with g | g | g <;> rw [g] at e ⊢
  · rw [show p (i+1) = p i+1 by push_cast at e; omega] at t
    simp [wd,gw,List.ofFn_succ,t]
  · rw [show p (i+1) = p i+1+1 by push_cast at e; omega] at t
    have a := h.no (i := i) (j := p i+1) (by omega) (by push_cast at e; omega)
    simp [wd,gw,List.ofFn_succ,t,a]
  · rw [show p (i+1) = p i+1+2 by push_cast at e; omega] at t
    have a := h.no (i := i) (j := p i+1) (by omega) (by push_cast at e; omega)
    have b := h.no (i := i) (j := p i+1+1) (by omega) (by push_cast at e; omega)
    simp [wd,gw,List.ofFn_succ,t,a,b]

lemma Ev.words (h : Ev x p) (hx : NoTri x) (i : ℤ) (m : ℕ) :
    wd x (p i) (1+(p (i+m)-p i).toNat) = true :: (G (gp p) i m).flatMap gw := by
  induction m with
  | zero => simp [G,wd,h.mem]
  | succ m ih =>
    have l := h.mono.monotone (show i ≤ i+m by omega)
    have e := h.gp_eq (i+m)
    rw [show i+((m+1:ℕ):ℤ) = i+m+1 by push_cast; ring,
      show 1+(p (i+m+1)-p i).toNat = 1+(p (i+m)-p i).toNat+gp p (i+m) by omega,wd_add,ih,G_add,G_one,
      show p i+((1+(p (i+m)-p i).toNat:ℕ):ℤ) = p (i+m)+1 by push_cast; omega,h.step hx]
    simp

/-- The pair of gaps. -/
def cc (p q : ℤ → ℤ) (i : ℤ) : Gp := (gp p i,gp q i)

lemma fits_true (h : Ev x p) (h' : Ev y q) (hx : x ∈ Xs) (hy : y ∈ Xs) (k : ℤ) (a b : ℕ) :
    fits (cc p q k) (G (cc p q) (k-a) a) (G (cc p q) (k+1) b).reverse = true := by
  have N (z : ℤ → Bool) (r : ℤ → ℤ) (hz : z ∈ Xs) (v : Ev z r) :
      ok 8 (rowL (G (gp r) (k-a) a) (G (gp r) (k+1) b).reverse (gp r k)) = true := by
    have w := v.words (noTri_of_mem_Xs hz) (k-a) (a+(b+1))
    rw [rowL,List.reverse_reverse,← G_succ,show G (gp r) k (b+1) = G (gp r) (k-a+a) (b+1) by
      rw [sub_add_cancel],← G_add,← w]
    exact ok_of 8 (hz _ _)
  rw [fits,List.map_reverse,List.map_reverse,G_map,G_map,G_map,G_map,Bool.and_eq_true]
  exact ⟨N x p hx h,N y q hy h'⟩

lemma srch_spec (h : Ev x p) (h' : Ev y q) (hx : x ∈ Xs) (hy : y ∈ Xs)
    (C : ∀ i, cc p q i ∈ chs) (k : ℤ) : ∀ (n a : ℕ),
      srch (cc p q k) n (G (cc p q) (k-a) a) (G (cc p q) (k+1) a).reverse = true →
        endsOk (cc p q k) (G (cc p q) (k-(a+n:ℕ)) (a+n)) (G (cc p q) (k+1) (a+n)).reverse = true
  | 0,a,H => by simpa [srch] using H
  | n+1,a,H => by
    have r : cc p q (k+1+a) :: (G (cc p q) (k+1) a).reverse = (G (cc p q) (k+1) (a+1)).reverse := by
      rw [G_add,G_one]; simp
    have l : cc p q (k-(a+1:ℕ)) :: G (cc p q) (k-a) a = G (cc p q) (k-(a+1:ℕ)) (a+1) := by
      rw [G_succ,show k-((a+1:ℕ):ℤ)+1 = k-a by push_cast; ring]
    rw [srch,List.all_eq_true] at H
    have H := H _ (C (k+1+a))
    rw [r,fits_true h h' hx hy,Bool.not_true,Bool.false_or,List.all_eq_true] at H
    have H := H _ (C (k-(a+1:ℕ)))
    rw [l,fits_true h h' hx hy] at H
    simp only [Bool.not_true, Bool.false_or] at H
    have := srch_spec h h' hx hy C k n (a+1) H
    rwa [show a+1+n = a+(n+1) by omega] at this

/-- Gaps e and e+m differ by opposite amounts; every other gap within 19 of them is equal. -/
structure Blk (c : ℤ → Gp) (e : ℤ) (m : ℕ) : Prop where
  m12 : m = 1 ∨ m = 2
  fst : c e = (1,3) ∨ c e = (3,1)
  lst : c (e+m) = ((c e).2,(c e).1)
  mid : m = 2 → c (e+1) = (2,2) ∨ c (e+1) = (3,3)
  far : ∀ i, e-19 ≤ i → i ≤ e+m+19 → i ≠ e → i ≠ e+m → (c i).1 = (c i).2

lemma G_eqs {c : ℤ → Gp} {a : ℤ} {n : ℕ} (h : eqs (G c a n) = true) (h1 : a ≤ i) (h2 : i < a+n) :
    (c i).1 = (c i).2 := by
  rw [eqs,List.all_eq_true] at h
  have := h (c i) (List.mem_map.2 ⟨(i-a).toNat,by simp; omega,by congr 1; omega⟩)
  simpa using this

lemma eqs_rev {l : List Gp} : eqs l.reverse = eqs l := by simp [eqs]

/-- Reading outwards to the left. -/
lemma G_rev (c : ℤ → Gp) (k : ℤ) (n : ℕ) :
    (G c (k-n) n).reverse = G (fun i => c (-i)) (1-k) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [G_succ,show k-((n+1:ℕ):ℤ)+1 = k-n by push_cast; ring,List.reverse_cons,ih,G_add,G_one,
      show -(1-k+(n:ℤ)) = k-((n+1:ℕ):ℤ) by push_cast; ring]

lemma one_spec {c : ℤ → Gp} {t : Gp} {a : ℤ} (h : one t (G c a 21) = true) :
    ∃ m : ℕ, (m = 1 ∨ m = 2) ∧ c (a+m-1) = t ∧ (m = 2 → c a = (2,2) ∨ c a = (3,3)) ∧
      ∀ i, a ≤ i → i < a+21 → i ≠ a+m-1 → (c i).1 = (c i).2 := by
  rw [show 21 = 19+1+1 by rfl,G_succ,G_succ,one] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨h1,h2⟩ | ⟨⟨h1,h2⟩,h3⟩
  · refine ⟨1,.inl rfl,by simpa using h1,by simp,fun i i1 i2 i3 => ?_⟩
    rw [← G_succ] at h2
    exact G_eqs h2 (by push_cast at i3; omega) (by push_cast; omega)
  · refine ⟨2,.inr rfl,by rw [← h2]; congr 1; push_cast; ring,fun _ => h1,fun i i1 i2 i3 => ?_⟩
    push_cast at i3
    by_cases z : i = a
    · rw [z]; rcases h1 with h1 | h1 <;> rw [h1]
    · exact G_eqs h3 (by omega) (by push_cast; omega)

/-- Equal parity records. -/
structure Rec (x y : ℤ → Bool) (p q : ℤ → ℤ) : Prop where
  ex : Ev x p
  ey : Ev y q
  mx : x ∈ Xs
  my : y ∈ Xs
  par : ∀ i, p i % 2 = q i % 2

lemma Rec.symm (h : Rec x y p q) : Rec y x q p := ⟨h.ey,h.ex,h.my,h.mx,fun i => (h.par i).symm⟩

lemma Rec.mem (h : Rec x y p q) (i : ℤ) : cc p q i ∈ chs := by
  have a := h.ex.gp_mem (noTri_of_mem_Xs h.mx) i
  have b := h.ey.gp_mem (noTri_of_mem_Xs h.my) i
  have a' := h.ex.gp_eq i; have b' := h.ey.gp_eq i
  have := h.par i; have := h.par (i+1)
  rw [cc,chs]
  rcases a with a | a | a <;> rcases b with b | b | b <;> rw [a] at a' <;> rw [b] at b' <;>
    rw [a,b] <;> first | decide | (exfalso; push_cast at a' b'; omega)

lemma Rec.blk₁ (h : Rec x y p q) (hk : cc p q k = (1,3)) :
    ∃ e m, Blk (cc p q) e m ∧ (k = e ∨ k = e+m) := by
  have H := srch_spec h.ex h.ey h.mx h.my h.mem k 21 0 (by rw [hk]; exact srch_true)
  rw [hk,endsOk,List.reverse_reverse,zero_add,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    eqs_rev,G_rev] at H
  rcases H with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · obtain ⟨m,m1,m2,m3,m4⟩ := one_spec h1
    refine ⟨k,m,⟨m1,.inl hk,?_,m3,fun i i1 i2 i3 i4 => ?_⟩,.inl rfl⟩
    · rw [hk,← m2]; congr 1; ring
    · rcases lt_or_gt_of_ne i3 with z | z
      · exact G_eqs h2 (by push_cast; omega) (by push_cast; omega)
      · exact m4 i (by omega) (by omega) (by omega)
  · obtain ⟨m,m1,m2,m3,m4⟩ := one_spec h1
    have e1 : cc p q (k-m) = (3,1) := by rw [← m2]; congr 1; ring
    refine ⟨k-m,m,⟨m1,.inr e1,?_,fun z => ?_,fun i i1 i2 i3 i4 => ?_⟩,.inr (by ring)⟩
    · rw [e1,sub_add_cancel,hk]
    · have := m3 z
      rwa [show -(1-k) = k-m+1 by rw [z]; push_cast; ring] at this
    · rcases lt_or_gt_of_ne (show i ≠ k by omega) with z | z
      · have := m4 (-i) (by omega) (by omega) (by omega)
        rwa [neg_neg] at this
      · exact G_eqs h2 (by omega) (by push_cast; omega)

lemma Rec.blk (h : Rec x y p q) (hk : gp p k ≠ gp q k) :
    ∃ e m, Blk (cc p q) e m ∧ (k = e ∨ k = e+m) := by
  have c := h.mem k
  have : cc p q k = (1,3) ∨ cc q p k = (1,3) := by
    revert c hk
    simp only [cc, chs]
    generalize gp p k = a, gp q k = b
    intro ne c
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at c ⊢
    omega
  rcases this with c | c
  · exact h.blk₁ c
  · obtain ⟨e,m,B,E⟩ := h.symm.blk₁ c
    have sw (i : ℤ) : cc p q i = ((cc q p i).2,(cc q p i).1) := rfl
    refine ⟨e,m,⟨B.m12,?_,?_,?_,fun i a b c d => (B.far i a b c d).symm⟩,E⟩
    · rcases B.fst with z | z <;> rw [sw,z] <;> simp
    · rw [sw,B.lst]; rfl
    · intro z; rcases B.mid z with z | z <;> rw [sw,z] <;> simp

#print axioms Rec.blk
end Kol.PP
