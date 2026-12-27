import MixSpace
import MixForceDef

/-! mixed-alphabets, Theorems 4(a) and 5: the search for good states is sound, and one class
of letters b modulo a power of 2 settles all larger letters of the class. -/
namespace Kol.MF
open Function

/-! The tables. -/

lemma at_tab {n x : ℕ} (f : ℕ → ℕ) (h : x < n) : at' (tab n f) x = f x := by
  unfold at' tab
  rw [Array.getD_eq_getD_getElem?,Array.getElem?_ofFn]
  simp [h]

lemma is_tab {n x : ℕ} (f : ℕ → Bool) (h : x < n) : is' (tab n f) x = f x := by
  unfold is' tab
  rw [Array.getD_eq_getD_getElem?,Array.getElem?_ofFn]
  simp [h]

lemma pw_spec {n : ℕ} (s : ℕ) : ∀ {T : Array ℕ} {f : ℕ → ℕ} {m : ℕ}, (∀ x < n, at' T x = f x) →
    (∀ x < n, f x < n) → m < 2^s → ∀ x < n, at' (pw n s T m) x = f^[m] x := by
  induction s with
  | zero =>
    intro T f m _ _ hm x hx
    obtain rfl : m = 0 := by simpa using hm
    unfold pw; rw [at_tab _ hx]; rfl
  | succ s ih =>
    intro T f m h k hm x hx
    have sq (x : ℕ) (hx : x < n) : at' (tab n fun x => at' T (at' T x)) x = (f^[2]) x := by
      rw [at_tab _ hx,h x hx,h _ (k x hx)]; rfl
    have I := ih (m := m/2) sq (fun x hx => k _ (k x hx)) (by rw [pow_succ] at hm; omega)
    have e (x : ℕ) : (f^[2])^[m/2] x = f^[2*(m/2)] x := by rw [iterate_mul]
    unfold pw
    dsimp only
    split
    · rw [I x hx,e]; congr 1; omega
    · rw [at_tab _ hx,h x hx,I _ (k x hx),e,← iterate_succ_apply]; congr 1; omega

lemma orr_spec {n : ℕ} (s : ℕ) : ∀ {T : Array ℕ} {f : ℕ → ℕ} {A : Array Bool} {P : ℕ → Prop}
    {m : ℕ}, (∀ x < n, at' T x = f x) → (∀ x < n, f x < n) → (∀ x < n, is' A x = true ↔ P x) →
    m < 2^s → ∀ x < n, is' (orr n s T A m) x = true ↔ ∃ j < m, P (f^[j] x) := by
  induction s with
  | zero =>
    intro T f A P m _ _ _ hm x hx
    obtain rfl : m = 0 := by simpa using hm
    unfold orr; rw [is_tab _ hx]
    exact ⟨fun h => absurd h Bool.false_ne_true,fun ⟨j,hj,_⟩ => absurd hj (Nat.not_lt_zero j)⟩
  | succ s ih =>
    intro T f A P m h k a hm x hx
    have sq (x : ℕ) (hx : x < n) : at' (tab n fun x => at' T (at' T x)) x = (f^[2]) x := by
      rw [at_tab _ hx,h x hx,h _ (k x hx)]; rfl
    have or2 (x : ℕ) (hx : x < n) : is' (tab n fun x => is' A x || is' A (at' T x)) x = true ↔
        (P x ∨ P (f x)) := by
      rw [is_tab _ hx,Bool.or_eq_true,h x hx,a x hx,a _ (k x hx)]
    have I := ih (m := m/2) sq (fun x hx => k _ (k x hx)) or2 (by rw [pow_succ] at hm; omega)
    have e (x : ℕ) : (∃ j < m/2, P ((f^[2])^[j] x) ∨ P (f ((f^[2])^[j] x))) ↔
        ∃ j < 2*(m/2), P (f^[j] x) := by
      constructor
      · rintro ⟨j,hj,h | h⟩
        · exact ⟨2*j,by omega,by rw [iterate_mul]; exact h⟩
        · exact ⟨2*j+1,by omega,by rw [iterate_succ_apply',iterate_mul]; exact h⟩
      · rintro ⟨j,hj,h⟩
        refine ⟨j/2,by omega,?_⟩
        rw [← iterate_mul,← iterate_succ_apply' f (2*(j/2)) x]
        rcases Nat.mod_two_eq_zero_or_one j with w | w
        · left; rwa [show 2*(j/2) = j by omega]
        · right; rwa [show (2*(j/2)).succ = j by omega]
    unfold orr
    dsimp only
    split
    · rw [I x hx,e]
      constructor
      · rintro ⟨j,hj,h⟩; exact ⟨j,by omega,h⟩
      · rintro ⟨j,hj,h⟩; exact ⟨j,by omega,h⟩
    · rw [is_tab _ hx,Bool.or_eq_true,h x hx,a x hx,I _ (k x hx),e]
      constructor
      · rintro (h | ⟨j,hj,h⟩)
        · exact ⟨0,by omega,h⟩
        · exact ⟨j+1,by omega,h⟩
      · rintro ⟨j,hj,h⟩
        cases j with
        | zero => exact Or.inl h
        | succ j => exact Or.inr ⟨j,by omega,h⟩

/-! The maps and the good states without tables. -/

/-- The number of the letter: the letter b for true, the letter 1 for false. -/
def vl (b : ℕ) (c : Bool) : ℕ := if c then b else 1

/-- The map g_c on phases of l letters. -/
def gm (b : ℕ) : ℕ → Bool → ℕ → ℕ
  | 0, _, _ => 0
  | l+1, c, x =>
    if x%2 = 0 then 1+2*(gm b l false)^[vl b c] (x/2) else 2*(gm b l true)^[vl b c] (x/2)

/-- The good states of height l for the depth D. -/
def Good (b D : ℕ) : ℕ → Bool → ℕ → Prop
  | 0, _, _ => D = 0
  | l+1, c, x => if l+1 ≤ D then x = 2^(l+1)-1 ∧ l+1 = D else
    (∃ j < vl b c, Good b D l (decide (x%2 = 1)) ((gm b l (decide (x%2 = 1)))^[j] (x/2))) ∨
      Good b D l (!decide (x%2 = 1)) ((gm b l (decide (x%2 = 1)))^[vl b c] (x/2))

lemma gm_lt (b l : ℕ) (c : Bool) {x : ℕ} (h : x < 2^l) : gm b l c x < 2^l := by
  induction l generalizing c x with
  | zero => exact Nat.one_pos
  | succ l ih =>
    have it (c : Bool) (m : ℕ) (x : ℕ) (hx : x < 2^l) : (gm b l c)^[m] x < 2^l := by
      induction m generalizing x with
      | zero => exact hx
      | succ m im => rw [iterate_succ_apply]; exact im _ (ih c hx)
    unfold gm
    have p := pow_succ 2 l
    have a := it false (vl b c) (x/2) (by omega)
    have a' := it true (vl b c) (x/2) (by omega)
    split <;> omega

lemma it_lt (b l : ℕ) (c : Bool) (m : ℕ) {x : ℕ} (h : x < 2^l) : (gm b l c)^[m] x < 2^l := by
  induction m generalizing x with
  | zero => exact h
  | succ m im => rw [iterate_succ_apply]; exact im (gm_lt b l c h)

/-- What the tables of one height mean. The table of good states below the depth D is not used. -/
structure Spec (b D l : ℕ) (S : St) : Prop where
  g0 : ∀ x < 2^l, at' S.g0 x = gm b l false x
  g1 : ∀ x < 2^l, at' S.g1 x = gm b l true x
  a0 : D ≤ l → ∀ x < 2^l, is' S.a0 x = true ↔ Good b D l false x
  a1 : D ≤ l → ∀ x < 2^l, is' S.a1 x = true ↔ Good b D l true x

lemma dec0 {x : ℕ} (h : x%2 = 0) : decide (x%2 = 1) = false := by rw [h]; rfl
lemma dec1 {x : ℕ} (h : ¬ x%2 = 0) : decide (x%2 = 1) = true := by
  rw [Nat.mod_two_ne_zero.mp h]; rfl

lemma one_spec {b s D l : ℕ} {S : St} (h : Spec b D l S) (hl : D ≤ l) :
    ∀ x < 2^(l+1), one (mid b s (2^l) S) x = true ↔ Good b D (l+1) false x := by
  intro x hx
  have k : x/2 < 2^l := by rw [pow_succ] at hx; omega
  unfold one mid Good
  rw [ite_eq_right (by omega : ¬ l+1 ≤ D)]
  dsimp only
  have triv (P : ℕ → Prop) : (∃ j < vl b false, P j) ↔ P 0 :=
    ⟨fun ⟨j,hj,h⟩ => by
      have : j = 0 := Nat.lt_one_iff.mp hj
      rwa [this] at h,fun h => ⟨0,Nat.one_pos,h⟩⟩
  split
  · rename_i w
    rw [dec0 w,triv,Bool.or_eq_true,h.a0 hl _ k,h.g0 _ k,h.a1 hl _ (gm_lt b l _ k)]; rfl
  · rename_i w
    rw [dec1 w,triv,Bool.or_eq_true,h.a1 hl _ k,h.g1 _ k,h.a0 hl _ (gm_lt b l _ k)]; rfl

lemma two_spec {b s D l : ℕ} {S : St} (h : Spec b D l S) (hb : b < 2^s) (hl : D ≤ l) :
    ∀ x < 2^(l+1), two (mid b s (2^l) S) x = true ↔ Good b D (l+1) true x := by
  intro x hx
  have k : x/2 < 2^l := by rw [pow_succ] at hx; omega
  unfold two mid Good
  rw [ite_eq_right (by omega : ¬ l+1 ≤ D)]
  dsimp only
  split
  · rename_i w
    rw [dec0 w,Bool.or_eq_true,orr_spec s h.g0 (fun _ => gm_lt b l _) (h.a0 hl) hb _ k,
      pw_spec s h.g0 (fun _ => gm_lt b l _) hb _ k,h.a1 hl _ (it_lt b l _ _ k)]; rfl
  · rename_i w
    rw [dec1 w,Bool.or_eq_true,orr_spec s h.g1 (fun _ => gm_lt b l _) (h.a1 hl) hb _ k,
      pw_spec s h.g1 (fun _ => gm_lt b l _) hb _ k,h.a0 hl _ (it_lt b l _ _ k)]; rfl

lemma run_spec {b s : ℕ} (D : ℕ) (hb : b < 2^s) (l : ℕ) : Spec b D l (run b s D l) := by
  induction l with
  | zero =>
    have z {x : ℕ} (h : x < 2^0) : x < 1 := h
    refine ⟨fun x h => ?_,fun x h => ?_,fun d x h => ?_,fun d x h => ?_⟩ <;> unfold run <;> dsimp only
    · rw [at_tab _ (z h)]; rfl
    · rw [at_tab _ (z h)]; rfl
    · rw [is_tab _ (z h)]; exact ⟨fun _ => Nat.le_zero.mp d,fun _ => rfl⟩
    · rw [is_tab _ (z h)]; exact ⟨fun _ => Nat.le_zero.mp d,fun _ => rfl⟩
  | succ l ih =>
    have u0 (x : ℕ) (hx : x < 2^(l+1)) :
        up (run b s D l).g0 (run b s D l).g1 x = gm b (l+1) false x := by
      have k : x/2 < 2^l := by rw [pow_succ] at hx; omega
      unfold up gm; rw [ih.g0 _ k,ih.g1 _ k]; rfl
    have u1 (x : ℕ) (hx : x < 2^(l+1)) : up (pw (2^l) s (run b s D l).g0 b)
        (pw (2^l) s (run b s D l).g1 b) x = gm b (l+1) true x := by
      have k : x/2 < 2^l := by rw [pow_succ] at hx; omega
      unfold up gm
      rw [pw_spec s ih.g0 (fun _ => gm_lt b l _) hb _ k,
        pw_spec s ih.g1 (fun _ => gm_lt b l _) hb _ k]; rfl
    unfold run
    dsimp only
    split
    · rename_i w
      have top (d : D ≤ l+1) (c : Bool) (x : ℕ) :
          (x == 2^(l+1)-1) = true ↔ Good b D (l+1) c x := by
        unfold Good
        rw [ite_eq_left w,beq_iff_eq]
        exact ⟨fun h => ⟨h,le_antisymm w d⟩,fun h => h.1⟩
      exact ⟨fun x h => (at_tab _ h).trans (u0 x h),fun x h => (at_tab _ h).trans (u1 x h),
        fun d x h => by rw [is_tab _ h]; exact top d _ x,
        fun d x h => by rw [is_tab _ h]; exact top d _ x⟩
    · rename_i w
      exact ⟨fun x h => (at_tab _ h).trans (u0 x h),fun x h => (at_tab _ h).trans (u1 x h),
        fun _ x h => by rw [is_tab _ h]; exact one_spec ih (by omega) x h,
        fun _ x h => by rw [is_tab _ h]; exact two_spec ih hb (by omega) x h⟩

lemma below_spec (f : ℕ → Bool) (n : ℕ) : below f n = true ↔ ∀ x < n, f x = true := by
  induction n with
  | zero => exact ⟨fun _ x h => absurd h (Nat.not_lt_zero x),fun _ => rfl⟩
  | succ n ih =>
    unfold below
    rw [Bool.and_eq_true,ih]
    constructor
    · rintro ⟨a,h⟩ x hx
      rcases Nat.lt_succ_iff_lt_or_eq.mp hx with w | rfl
      · exact h x w
      · exact a
    · exact fun h => ⟨h n (Nat.lt_succ_self n),fun x hx => h x (hx.trans (Nat.lt_succ_self n))⟩

/-- All states of height l are good for the depth D. -/
def All (b D l : ℕ) : Prop := ∀ c, ∀ x < 2^l, Good b D l c x

theorem force_spec {b s D l : ℕ} (hb : b < 2^s) (hl : D ≤ l) :
    force b s D l = true ↔ All b D (l+1) := by
  have R := run_spec D hb l
  unfold force
  dsimp only
  rw [Bool.and_eq_true,below_spec,decide_eq_true_iff]
  constructor
  · rintro ⟨-,h⟩ c x hx
    have := h x hx
    rw [Bool.and_eq_true,one_spec R hl x hx,two_spec R hb hl x hx] at this
    cases c
    · exact this.1
    · exact this.2
  · intro h
    refine ⟨hl,fun x hx => ?_⟩
    rw [Bool.and_eq_true,one_spec R hl x hx,two_spec R hb hl x hx]
    exact ⟨h _ x hx,h _ x hx⟩

/-- If all states of a height are good, then all states of every greater height are. -/
lemma All.up {b D l : ℕ} (h : All b D l) (hl : D ≤ l) (hb : 0 < b) : All b D (l+1) := by
  intro c x hx
  have k : x/2 < 2^l := by rw [pow_succ] at hx; omega
  unfold Good
  rw [ite_eq_right (by omega : ¬ l+1 ≤ D)]
  exact Or.inl ⟨0,by unfold vl; split <;> omega,h _ _ k⟩

/-! Large letters b. -/

/-- The bijections of the note: the first m letters of the image depend on the first m letters. -/
def Tr : ℕ → (ℕ → ℕ) → Prop
  | 0, f => ∀ x < 2^0, f x = x
  | l+1, f => ∃ e : ℕ, ∃ g : ℕ → ℕ → ℕ, (∀ i, Tr l (g i)) ∧
    ∀ x < 2^(l+1), f x = (x+e)%2+2*g (x%2) (x/2)

lemma Tr.lt {l : ℕ} : ∀ {f : ℕ → ℕ}, Tr l f → ∀ x < 2^l, f x < 2^l := by
  induction l with
  | zero => intro f h x hx; rw [h x hx]; exact hx
  | succ l ih =>
    rintro f ⟨e,g,h,E⟩ x hx
    rw [E x hx]
    rw [pow_succ] at hx ⊢
    have := ih (h (x%2)) (x/2) (by omega)
    omega

lemma Tr.id (l : ℕ) : Tr l fun x => x := by
  induction l with
  | zero => exact fun _ _ => rfl
  | succ l ih => exact ⟨0,fun _ x => x,fun _ => ih,fun x _ => by
    show x = (x+0)%2+2*(x/2); omega⟩

lemma Tr.comp {l : ℕ} : ∀ {f g : ℕ → ℕ}, Tr l f → Tr l g → Tr l fun x => f (g x) := by
  induction l with
  | zero => intro f g h k x hx; dsimp only; rw [k x hx,h x hx]
  | succ l ih =>
    rintro f g h k
    have K := k.lt
    obtain ⟨e,u,hu,E⟩ := h
    obtain ⟨d,v,hv,F⟩ := k
    refine ⟨e+d,fun i x => u ((i+d)%2) (v i x),fun i => ih (hu _) (hv i),fun x hx => ?_⟩
    dsimp only
    rw [E _ (K x hx),F x hx]
    have a : ((x+d)%2+2*v (x%2) (x/2))%2 = (x%2+d)%2 := by omega
    have b : ((x+d)%2+2*v (x%2) (x/2))/2 = v (x%2) (x/2) := by omega
    rw [a,b]
    omega

lemma Tr.iter {l : ℕ} {f : ℕ → ℕ} (h : Tr l f) (n : ℕ) : Tr l (f^[n]) := by
  induction n with
  | zero => exact Tr.id l
  | succ n ih => exact ih.comp h

lemma Tr.congr {l : ℕ} {f g : ℕ → ℕ} (h : Tr l f) (e : ∀ x < 2^l, g x = f x) : Tr l g := by
  cases l with
  | zero => exact fun x hx => (e x hx).trans (h x hx)
  | succ l =>
    obtain ⟨d,u,hu,E⟩ := h
    exact ⟨d,u,hu,fun x hx => (e x hx).trans (E x hx)⟩

lemma tr_gm (b l : ℕ) (c : Bool) : Tr l (gm b l c) := by
  induction l generalizing c with
  | zero => intro x hx; exact (Nat.lt_one_iff.mp hx).symm
  | succ l ih =>
    refine ⟨1,fun i => (gm b l (decide (i = 1)))^[vl b c],fun i => (ih _).iter _,fun x _ => ?_⟩
    unfold gm
    dsimp only
    split
    · rename_i w; rw [dec0 w]; omega
    · rename_i w; rw [dec1 w]; omega

/-- The 2^l-th power is the identity. -/
lemma Tr.period {l : ℕ} : ∀ {f : ℕ → ℕ}, Tr l f → ∀ x < 2^l, f^[2^l] x = x := by
  induction l with
  | zero => intro f h x hx; exact h x hx
  | succ l ih =>
    intro f h x hx
    obtain ⟨e,g,hg,E⟩ := h.comp h
    obtain ⟨d,u,-,F⟩ := _root_.id h
    have K := h.lt
    have par (x : ℕ) (hx : x < 2^(l+1)) : f (f x) = x%2+2*g (x%2) (x/2) := by
      have a := E x hx
      have b := F _ (K x hx)
      have c := F x hx
      have q : f (f x)%2 = x%2 := by
        have c1 : f x%2 = (x+d)%2 := by omega
        have b1 : f (f x)%2 = (f x+d)%2 := by omega
        have b2 : (f x+d)%2 = x%2 := by rw [Nat.add_mod,c1]; omega
        exact b1.trans b2
      have a : f (f x) = (x+e)%2+2*g (x%2) (x/2) := a
      have q' : (x+e)%2 = x%2 := by rw [← q]; omega
      rw [a,q']
    have it (n : ℕ) : ∀ x < 2^(l+1), (f^[2])^[n] x = x%2+2*(g (x%2))^[n] (x/2) := by
      induction n with
      | zero => intro x _; show x = _; rw [iterate_zero_apply]; omega
      | succ n im =>
        intro x hx
        rw [iterate_succ_apply]
        change (f^[2])^[n] (f (f x)) = _
        rw [im _ (K _ (K x hx)),par x hx,iterate_succ_apply]
        have a : (x%2+2*g (x%2) (x/2))%2 = x%2 := by omega
        have b : (x%2+2*g (x%2) (x/2))/2 = g (x%2) (x/2) := by omega
        rw [a,b]
    rw [show 2^(l+1) = 2*2^l by rw [pow_succ,Nat.mul_comm],iterate_mul,it _ x hx,
      ih (hg _) _ (by rw [pow_succ] at hx; omega)]
    omega

lemma iter_mod {l : ℕ} {f : ℕ → ℕ} (h : Tr l f) {m n : ℕ} (e : m ≡ n [MOD 2^l]) :
    ∀ x < 2^l, f^[m] x = f^[n] x := by
  have red (m x : ℕ) (hx : x < 2^l) : f^[m] x = f^[m%2^l] x := by
    have id (k : ℕ) : (f^[2^l])^[k] x = x := by
      induction k with
      | zero => rfl
      | succ k ih => rw [iterate_succ_apply,h.period x hx,ih]
    conv_lhs => rw [← Nat.mod_add_div m (2^l)]
    rw [iterate_add_apply,iterate_mul,id]
  intro x hx
  rw [red m x hx,red n x hx,e]

lemma iter_congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ x < n, f x = g x) (k : ∀ x < n, f x < n) (m : ℕ) :
    ∀ x < n, f^[m] x = g^[m] x := by
  induction m with
  | zero => exact fun _ _ => rfl
  | succ m ih => intro x hx; rw [iterate_succ_apply,iterate_succ_apply,ih _ (k x hx),h x hx]

lemma vl_mod {a b l : ℕ} (e : a ≡ b [MOD 2^l]) (c : Bool) : vl a c ≡ vl b c [MOD 2^l] := by
  cases c
  · exact Nat.ModEq.refl _
  · exact e

lemma gm_mod {a b l : ℕ} (c : Bool) : a ≡ b [MOD 2^(l-1)] →
    ∀ x < 2^l, gm a l c x = gm b l c x := by
  induction l generalizing c with
  | zero => exact fun _ _ _ => rfl
  | succ l ih =>
    intro e x hx
    rw [Nat.add_sub_cancel] at e
    have k : x/2 < 2^l := by rw [pow_succ] at hx; omega
    have E := e.of_dvd (pow_dvd_pow 2 (Nat.sub_le l 1))
    have s (d : Bool) : (gm a l d)^[vl a c] (x/2) = (gm b l d)^[vl b c] (x/2) :=
      (iter_mod (tr_gm a l d) (vl_mod e c) _ k).trans
        (iter_congr (ih d E) (fun _ => gm_lt a l d) _ _ k)
    unfold gm
    rw [s,s]

lemma good_mod {a b D L : ℕ} (e : a ≡ b [MOD 2^L]) (ha : 2^L ≤ a) (hb : 2^L ≤ b) (l : ℕ)
    (hl : l ≤ L+1) : ∀ c, ∀ x < 2^l, Good a D l c x ↔ Good b D l c x := by
  induction l with
  | zero => exact fun _ _ _ => Iff.rfl
  | succ l ih =>
    intro c x hx
    have k : x/2 < 2^l := by rw [pow_succ] at hx; omega
    have lL : 2^l ≤ 2^L := Nat.pow_le_pow_right (by omega) (by omega)
    have E : a ≡ b [MOD 2^l] := e.of_dvd (pow_dvd_pow 2 (by omega))
    have E' : a ≡ b [MOD 2^(l-1)] := e.of_dvd (pow_dvd_pow 2 (by omega))
    have I := ih (by omega)
    have st (d : Bool) (j : ℕ) : (gm a l d)^[j] (x/2) = (gm b l d)^[j] (x/2) :=
      iter_congr (gm_mod d E') (fun _ => gm_lt a l d) _ _ k
    have big (u : ℕ) (hu : 2^L ≤ u) (d : Bool) (P : ℕ → Prop) :
        (∃ j < u, P ((gm b l d)^[j] (x/2))) ↔ ∃ j, P ((gm b l d)^[j] (x/2)) := by
      refine ⟨fun ⟨j,_,h⟩ => ⟨j,h⟩,fun ⟨j,h⟩ => ⟨j%2^l,?_,?_⟩⟩
      · exact (Nat.mod_lt _ (by positivity)).trans_le (lL.trans hu)
      · rwa [iter_mod (tr_gm b l d) (Nat.mod_modEq j (2^l)) _ k]
    unfold Good
    split
    · exact Iff.rfl
    generalize decide (x%2 = 1) = d
    refine or_congr ?_ ?_
    · have g (j : ℕ) : Good a D l d ((gm a l d)^[j] (x/2)) ↔ Good b D l d ((gm b l d)^[j] (x/2)) := by
        rw [st]; exact I _ _ (it_lt b l d j k)
      simp only [g]
      cases c
      · exact Iff.rfl
      · exact (big a ha d _).trans (big b hb d _).symm
    · rw [st,iter_mod (tr_gm b l d) (vl_mod E c) _ k]
      exact I _ _ (it_lt b l d _ k)

theorem all_mod {a b D L : ℕ} (e : a ≡ b [MOD 2^L]) (ha : 2^L ≤ a) (hb : 2^L ≤ b) {l : ℕ}
    (hl : l ≤ L+1) : All a D l ↔ All b D l :=
  forall_congr' fun c => forall_congr' fun x => forall_congr' fun h => good_mod e ha hb l hl c x h

#print axioms force_spec
#print axioms all_mod
end Kol.MF
