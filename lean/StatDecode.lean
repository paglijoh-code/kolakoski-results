import StatRow

/-! stationary-lifts: padding and decoding of a marked word through several lifts
(results/returns/stationary-lifts). -/
namespace Kol.Stat
open Filter Topology Function
open Kol.TT (zsh Xs wd IsRS Dz rs NoTri)
open Kol.FG (lf lf_mem Dz_lf lf_Dz Kz)
open Kol.Band (XR)
variable {a b e f : ℤ} {c d : Bool} {x x' m n p q r s t i j N : ℕ} {y y' u z : ℤ → Bool}
  {g g' : ℕ → Bool}

/-- The rows obtained from `y` by successive lifts with first colours `g`. -/
noncomputable def tower (g : ℕ → Bool) (y : ℤ → Bool) : ℕ → ℤ → Bool
  | 0 => y
  | i+1 => lf (g i) (tower g y i)

lemma tower_Xs (hy : y ∈ Xs) (i) : tower g y i ∈ Xs := by
  induction i with
  | zero => exact hy
  | succ i ih => exact (lf_mem ih _).1

/-- The left end after `i` paddings. -/
noncomputable def lend (g : ℕ → Bool) (y : ℤ → Bool) (a : ℤ) : ℕ → ℤ
  | 0 => a
  | i+1 => rs (tower g y (i+1)) (lend g y a i)-1
/-- The right end after `i` paddings. -/
noncomputable def rend (g : ℕ → Bool) (y : ℤ → Bool) (b : ℤ) : ℕ → ℤ
  | 0 => b
  | i+1 => rs (tower g y (i+1)) (rend g y b i)+1

lemma lend_le (hy : y ∈ Xs) (ha : a ≤ 0) (i) : lend g y a i ≤ 0 := by
  induction i with
  | zero => exact ha
  | succ i ih =>
    have := rs_nonpos (tower_Xs (g := g) hy i) (g i) ih
    rw [lend,tower]; omega
lemma rend_ge (hy : y ∈ Xs) (hb : 0 ≤ b) (i) : 0 ≤ rend g y b i := by
  induction i with
  | zero => exact hb
  | succ i ih =>
    have := rs_nonneg (tower_Xs (g := g) hy i) (g i) ih
    rw [rend,tower]; omega

/-- The actual occurrence of the padded words. -/
lemma tower_occ (hy : y ∈ Xs) (ha : a ≤ 0) (hb : 0 ≤ b) (h : Agr a b y (KR x))
    (e : ∀ j < i, g j = (P^[j] x).bodd) :
    Agr (lend g y a i) (rend g y b i) (tower g y i) (KR (P^[i] x)) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    have := growK (tower_Xs hy i) (lend_le hy ha i) (rend_ge hy hb i) (ih fun j hj => e j (by omega))
    rw [← e i (by omega)] at this
    rw [iterate_succ_apply']
    exact this

/-- A late copy of the padded word at height `t` decodes to a copy of the original word whose
first `t` bits are the chosen ones. -/
theorem decode_all (hy : y ∈ Xs) (ha : a ≤ 0) (hb : 0 ≤ b) (hq : P^[t] N < q)
    (h : Agr (lend g y a t) (rend g y b t) (tower g y t) (KR q)) :
    ∃ v > N, P^[t] v = q ∧ (∀ j < t, (P^[j] v).bodd = g j) ∧ Agr a b y (KR v) := by
  induction t generalizing q with
  | zero => exact ⟨q,hq,rfl,fun j hj => absurd hj (by omega),h⟩
  | succ t ih =>
    obtain ⟨w,rfl,hw,h'⟩ := decodeK (tower_Xs hy t) (lend_le hy ha t) (rend_ge hy hb t) (by omega) h
    rw [iterate_succ_apply'] at hq
    have lt : P^[t] N < w := by
      by_contra o
      have := P_mono (not_lt.mp o)
      omega
    obtain ⟨v,h1,h2,h3,h4⟩ := ih lt h'
    refine ⟨v,h1,by rw [iterate_succ_apply',h2],fun j hj => ?_,h4⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with o | rfl
    · exact h3 j o
    · rw [h2,hw]

/-- Rows of the hull have copies on every window, arbitrarily late. -/
lemma copy (h : y ∈ XR) (a b : ℤ) (N : ℕ) : ∃ q > N, Agr a b y (KR q) := by
  obtain ⟨q,hq,e⟩ := XR_iff.mp h (a.natAbs+b.natAbs) (N+1)
  exact ⟨q,by omega,e.sub (by omega) (by omega)⟩

/-- Copies with the first `t` bits prescribed. -/
theorem copy_bits (hy : y ∈ Xs) (ha : a ≤ 0) (hb : 0 ≤ b) (h : tower g y t ∈ XR) (N : ℕ) :
    ∃ v ≥ N, (∀ j < t, (P^[j] v).bodd = g j) ∧ Agr a b y (KR v) := by
  obtain ⟨q,hq,e⟩ := copy h (lend g y a t) (rend g y b t) (P^[t] N)
  obtain ⟨v,h1,_,h2,h3⟩ := decode_all hy ha hb hq e
  exact ⟨v,h1.le,h2,h3⟩

/-- Copies with the first `t` bits prescribed and the next one exchanged. -/
theorem copy_split (hy : y ∈ Xs) (ha : a ≤ 0) (hb : 0 ≤ b) (h : lf (!g t) (tower g y t) ∈ XR)
    (N : ℕ) : ∃ v ≥ N, (∀ j < t, (P^[j] v).bodd = g j) ∧ (P^[t] v).bodd = !g t ∧
      Agr a b y (KR v) := by
  let g' : ℕ → Bool := fun j => if j < t then g j else !g t
  have T : ∀ i ≤ t, tower g' y i = tower g y i := fun i => by
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro hi
      rw [tower,tower,ih (by omega)]
      congr 1
      exact ite_eq_left (by omega)
  have gt : g' t = !g t := ite_eq_right (by omega)
  have h' : tower g' y (t+1) ∈ XR := by rw [tower,T t le_rfl,gt]; exact h
  obtain ⟨v,h1,h2,h3⟩ := copy_bits hy ha hb h' N
  exact ⟨v,h1,fun j hj => (h2 j (by omega)).trans (ite_eq_left hj),
    (h2 t (by omega)).trans gt,h3⟩

/-! ### Continuity and shifts of lifts -/

lemma lf_near (hy : y ∈ Xs) (hz : z ∈ Xs) (h : Agr (-(s:ℤ)) s y z) (c) :
    Agr (-(s:ℤ)) s (lf c y) (lf c z) := by
  have n1 := rs_nonpos hy c (a := -s) (by omega)
  have n2 := rs_nonneg hy c (b := s) (by omega)
  exact (grow hy hz (by omega) (by omega) h c).2.sub (by omega) (by omega)

/-- Lifts of translates are translates of lifts. -/
lemma lf_shift (hy : y ∈ Xs) (c) (m : ℤ) :
    lf (c ^^ m.bodd) (zsh m y) = zsh (rs (lf c y) m) (lf c y) := by
  have hN := lnt hy c
  have h0 := l0 hy c
  have h : zsh (rs (lf c y) m) (lf c y) ∈ FG.Q (c ^^ m.bodd) :=
    ⟨TT.zsh_mem_Xs (lf_mem hy c).1 _,by
      rw [TT.isRS_zsh,zero_add]; exact TT.isRS_rs hN h0 m,by
      rw [TT.zsh_apply,zero_add,TZ.letter_rsZ hN h0,lc hy]⟩
  have e := lf_Dz h
  rwa [TT.Dz_shift hN h0,Dz_lf hy] at e

lemma allow_shift (hy : y ∈ Xs) (c) (m : ℤ) :
    lf (c ^^ m.bodd) (zsh m y) ∈ XR ↔ lf c y ∈ XR := by
  rw [lf_shift hy]
  refine ⟨fun h => ?_,fun h => XR_shift h _⟩
  have := XR_shift h (-(rs (lf c y) m))
  have e : zsh (-(rs (lf c y) m)) (zsh (rs (lf c y) m) (lf c y)) = lf c y := by
    funext i
    rw [TT.zsh_apply,TT.zsh_apply,neg_add_cancel_right]
  rwa [e] at this

/-- The run starts of the row of `K` marked at `P x`. -/
lemma rs_KR (x : ℕ) {i : ℤ} {t : ℕ} (h : (t:ℤ) = x+i) :
    rs (KR (P x)) i = P t-P x := by
  rw [KR,← (FG.rs_Dz_nat x).1,TT.rs_shift FG.noTri_Kz FG.isRS_Kz,← h,(FG.rs_Dz_nat t).1]

end Kol.Stat
