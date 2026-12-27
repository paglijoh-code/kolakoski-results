import KolakoskiCore.BlockDiscK
import KolakoskiCore.Squares
import KolakoskiCore.PrefixReturns

/-! Second-start, the finite separation test, simultaneous descent and first claim. -/
namespace Kol.SecondStart
open Kol.PR Kol.FC Kol.RO List

def orbit (c : ℕ) := (range 8).map fun j => P^[j] c

def counts : List ℕ :=
  let cuts := (range 41).map fun c => phs 8 c
  let hits := cuts.zipIdx.flatMap fun pair => (cuts.drop (pair.2 + 1)).map fun y =>
    (pair.1.zip y).findIdx fun z => z.1 != z.2
  (range 8).map fun j => hits.count j

theorem orbit40 : orbit 40 = [40,60,90,136,204,306,459,690] := by native_decide

theorem p7 : P^[7] 40 = 690 := by
  have h := congrArg (fun xs : List ℕ => xs[7]?) orbit40
  unfold orbit at h
  simp only [getElem?_map] at h
  exact Option.some.inj h

theorem separation :
    ∀ a c : Fin 41, a < c → ∃ i : Fin 8,
      (P^[i.val] a.val).bodd ≠ (P^[i.val] c.val).bodd := by native_decide

theorem histogram : counts = [420,201,102,54,27,12,3,1] := by native_decide

theorem total : counts.sum = 820 ∧ 41 * 40 / 2 = 820 := by rw [histogram]; decide

/-- The comparison used in “Keeping both parents”. -/
theorem later_cut {a c t y : ℕ} (h : a < c)
    (agree : ∀ i < t, (P^[i] a).bodd = (P^[i] c).bodd)
    (hy : y ≤ P^[t] c) (large : 690 < y) : 41 ≤ c := by
  by_contra! hc
  obtain ⟨i, hi⟩ := separation ⟨a, by omega⟩ ⟨c, hc⟩ h
  have ht : t ≤ 7 := by
    by_contra! bad
    exact hi (agree i.val (by omega))
  have mono : Monotone (fun j => P^[j] 40) := by
    apply monotone_nat_of_le_succ
    intro j
    rw [iter_succ]
    exact le_P _
  have bound : P^[t] c ≤ P^[7] 40 := (iter_mono t (show c ≤ 40 by omega)).trans (mono ht)
  rw [p7] at bound
  omega

/-- Overlap gives squares with root lengths d and 2d. Only d = 1
passes both tests, and that would give three identical letters. -/
theorem nonoverlap {x y n : ℕ} (order : x < y) (long : 81 ≤ n)
    (same : seg x (x+n) = seg y (y+n)) : x+n ≤ y := by
  by_contra! overlap
  set d := y - x with hd
  have shift : ∀ i < n, k (x+i) = k (x+d+i) := by
    intro i hi
    rw [show x+d = y by omega]
    exact MR.letters_eq same hi
  have sq : d ∈ [1,2,3,9,27] := by
    apply SQ.square_length (a := x) (by omega)
    rw [SQ.seg_eq_map, SQ.seg_eq_map]
    apply List.map_congr_left
    intro i hi
    have := List.mem_range.mp hi
    exact shift i (by omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at sq
  have sq' : 2*d ∈ [1,2,3,9,27] := by
    apply SQ.square_length (a := x) (by omega)
    rw [SQ.seg_eq_map, SQ.seg_eq_map]
    apply List.map_congr_left
    intro i hi
    have := List.mem_range.mp hi
    have e := shift (d+i) (by omega)
    rw [show x+(d+i) = x+d+i by omega, show x+d+(d+i) = x+2*d+i by omega] at e
    exact (shift i (by omega)).trans e
  simp only [List.mem_cons, List.not_mem_nil, or_false] at sq'
  have one : d = 1 := by omega
  have a := shift 0 (by omega)
  have b := shift 1 (by omega)
  rw [one] at a b
  simp only [Nat.add_zero] at a
  have h := no_111 x
  have h' := no_222 x
  rw [← b, ← a] at h h'
  simp only [or_self] at h h'
  exact Bool.noConfusion (h.symm.trans h')

#print axioms nonoverlap

/-- The two outer cuts at each expansion may move out by one site. -/
def Pads (x z : ℕ → ℕ) (t : ℕ) : Prop :=
  ∀ i < t, P (x i) ≤ x (i+1) + 1 ∧ x (i+1) ≤ P (x i) ∧
    P (z i) ≤ z (i+1) ∧ z (i+1) ≤ P (z i) + 1

/-- A three-site reserve survives any number of one-site pads. -/
theorem margins {x z : ℕ → ℕ} {t : ℕ} (h : Pads x z t) :
    x t ≤ P^[t] (x 0) ∧ z t + 3 ≤ P^[t] (z 0 + 3) ∧
    ∀ a, a + 3 ≤ x 0 → P^[t] a + 3 ≤ x t := by
  induction t with
  | zero => exact ⟨le_rfl, le_rfl, fun _ ha => ha⟩
  | succ t ih =>
    obtain ⟨h₁,h₂,_,h₄⟩ := h t (by omega)
    obtain ⟨u,v,w⟩ := ih (fun i hi => h i (by omega))
    refine ⟨?_, ?_, ?_⟩
    · rw [iter_succ]
      exact h₂.trans (P_mono u)
    · rw [iter_succ]
      have := P_mono v
      have := P_add3 (z t)
      omega
    · intro a ha
      rw [iter_succ]
      have := P_mono (w a ha)
      have := P_add3 (P^[t] a)
      omega

/-- The later copy starts after the depth-t expansion of cut 38. -/
theorem later_margin {y w : ℕ → ℕ} {t a : ℕ} (h : Pads y w t)
    (order : a < y 0)
    (agree : ∀ i < t, (P^[i] a).bodd = (P^[i] (y 0)).bodd)
    (large : 690 < y t) : P^[t] 38 + 3 ≤ y t := by
  obtain ⟨hy,_,hl⟩ := margins h
  exact hl 38 (later_cut order agree hy large)

/-- In the large-seed case a six-site gap survives inward padding. -/
theorem six_gap {x z : ℕ → ℕ} {t : ℕ} (h : Pads x z t)
    (big : 15 ≤ x 0) (width : z 0 ≤ x 0 + 1) : z t + 7 ≤ P (x t) := by
  induction t with
  | zero =>
    have start : 15 + 8 ≤ P 15 := by decide +kernel
    have grow : ∀ j, 15 ≤ j → j + 8 ≤ P j := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact start
      | succ j _ ih =>
        have := Kol.RO.P_lt_iff.mpr (show j < j+1 by omega)
        omega
    have := grow _ big
    omega
  | succ t ih =>
    have prev := ih (fun i hi => h i (by omega))
    obtain ⟨hx,_,_,hz⟩ := h t (by omega)
    have := P_mono (show z t + 3 + 3 ≤ x (t+1) by omega)
    have := P_add3 (z t)
    have := P_add3 (z t + 3)
    omega

/-- All three comparisons in the second-start argument, before applying
the prefix density estimate. The descent and parity agreement are explicit. -/
theorem comparisons {x z y w : ℕ → ℕ} {t : ℕ}
    (hx : Pads x z t) (hy : Pads y w t)
    (order : x 0 < y 0) (width : z 0 ≤ x 0 + 1)
    (agree : ∀ i < t, (P^[i] (x 0)).bodd = (P^[i] (y 0)).bodd)
    (large : 690 < y t) :
    P (P (z t)) ≤ y t ∨ (z t ≤ P (P (x t)) ∧ P (z t) ≤ y t) ∨
    z t + 7 ≤ P (x t) := by
  have l := later_margin hy order agree large
  obtain ⟨_,r,s⟩ := margins hx
  have comm (a : ℕ) : P^[t] (P a) = P (P^[t] a) :=
    (Function.iterate_succ_apply P t a).symm.trans (iter_succ t a)
  by_cases small : x 0 ≤ 10
  · left
    have hz : z t ≤ P^[t] 14 :=
      le_trans (by omega : z t ≤ P^[t] (z 0 + 3)) (iter_mono t (by omega))
    have bound := iter_mono t (show P (P 14) ≤ 38 by decide +kernel)
    rw [comm, comm] at bound
    exact (P_mono (P_mono hz)).trans (bound.trans (by omega))
  by_cases mid : x 0 ≤ 14
  · right
    left
    have hz : z t ≤ P^[t] 18 :=
      le_trans (by omega : z t ≤ P^[t] (z 0 + 3)) (iter_mono t (by omega))
    have lower : P^[t] 8 ≤ x t := by have := s 8 (by omega); omega
    have b₁ := iter_mono t (show 18 ≤ P (P 8) by decide +kernel)
    have b₂ := iter_mono t (show P 18 ≤ 38 by decide +kernel)
    rw [comm, comm] at b₁
    rw [comm] at b₂
    exact ⟨hz.trans (b₁.trans (P_mono (P_mono lower))), (P_mono hz).trans (b₂.trans (by omega))⟩
  exact Or.inr (Or.inr (six_gap hx (by omega) width))

/-- A uniform threshold suffices for the two claims, given nonoverlap,
the three comparisons and the weakened prefix estimate. -/
theorem rates {x n y B : ℕ}
    (hpref : ∀ j, 149*j ≤ 100*P j + B ∧ 100*P j ≤ 151*j + B)
    (scale : 100*B ≤ y) (apart : x + n ≤ y)
    (cases : P (P (x+n)) ≤ y ∨ (x+n ≤ P (P x) ∧ P (x+n) ≤ y) ∨
        x+n+7 ≤ P x) :
    100*n ≤ 46*y ∧ 100*(y+n) + 2*y ≤ 100*P y := by
  have h := (hpref y).1
  have h₁ := (hpref (x+n)).1
  have h₂ := (hpref (P (x+n))).1
  have h₃ := (hpref x).2
  have h₄ := (hpref (P x)).2
  rcases cases with u | u | u <;> omega

/-- The two numerical conclusions of the first claim. It remains to
construct the descent witnesses and supply the uniform prefix estimate. -/
theorem claim_of_descent {x z y w : ℕ → ℕ} {t B n : ℕ}
    (hx : Pads x z t) (hy : Pads y w t)
    (order : x 0 < y 0) (width : z 0 ≤ x 0 + 1)
    (agree : ∀ i < t, (P^[i] (x 0)).bodd = (P^[i] (y 0)).bodd)
    (endpt : z t = x t + n) (cuts : x t < y t)
    (same : seg (x t) (x t + n) = seg (y t) (y t + n))
    (hpref : ∀ j, 149*j ≤ 100*P j + B ∧ 100*P j ≤ 151*j + B)
    (scale : 100*B ≤ y t) (large : 690 < y t) :
    100*n ≤ 46*y t ∧ 100*(y t+n) + 2*y t ≤ 100*P (y t) := by
  by_cases long : 81 ≤ n
  · have branches := comparisons hx hy order width agree large
    rw [endpt] at branches
    exact rates hpref scale (nonoverlap cuts long same) branches
  have := (hpref (y t)).1
  omega

/-- The prefix estimate used here follows from the older density search
via Theorem B. No depth-26 live-search assumption occurs. -/
theorem prefix_estimate {B₁ B₂ : ℤ} (h₁ : DB.ThmA 1 B₁) (h₂ : DB.ThmA (-1) B₂) :
    ∃ B : ℕ, ∀ j, 149*j ≤ 100*P j + B ∧ 100*P j ≤ 151*j + B := by
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1
    (DB.density_bound h₁ h₂ (show (0 : ℝ) < 1/2000 by norm_num))
  refine ⟨200*(N+1), fun j => ?_⟩
  by_cases small : j ≤ N
  · have := P_le_two j
    omega
  have hj : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  obtain ⟨l,u⟩ := hN j (by omega)
  unfold DB.q at l u
  rw [le_div_iff₀ (by positivity)] at l
  rw [div_le_iff₀ (by positivity)] at u
  have eq := BDK.P_h j
  unfold BDK.h at eq
  have lo : 149*j ≤ 100*P j := by
    exact_mod_cast (show 149*(j : ℝ) ≤ 100*P j by linarith)
  have hi : 100*P j ≤ 151*j := by
    exact_mod_cast (show 100*(P j : ℝ) ≤ 151*j by linarith)
  omega

#print axioms prefix_estimate
open Kol.MR

/-- Finite-column version of MR.decode_step. -/
lemma decode_finite {J x y f : ℕ} (hf : 2 ≤ f) (hw : seg x (x + f) = seg y (y + f))
    (hc : MR.col J x = MR.col J y) : ∃ c c' d tL tR : ℕ, tL ≤ 1 ∧ tR ≤ 1 ∧ P c = x + tL ∧ P c' = x + f - tR ∧
      P d = y + tL ∧ P (d + (c' - c)) = y + f - tR ∧ c ≤ c' ∧
      seg c c' = seg d (d + (c' - c)) ∧ MR.col (J+1) c = MR.col (J+1) d ∧ c' - c < f := by
  set tL := if k x = k (x + 1) then 0 else 1 with htL
  set tR := if k (x + f - 2) = k (x + f - 1) then 0 else 1 with htR
  have tL1 : tL ≤ 1 := by rw [htL]; split_ifs <;> omega
  have tR1 : tR ≤ 1 := by rw [htR]; split_ifs <;> omega
  have l0 := letters_eq hw (show 0 < f by omega)
  have l1 := letters_eq hw (show 1 < f by omega)
  have r2 := letters_eq hw (show f - 2 < f by omega)
  have r1 := letters_eq hw (show f - 1 < f by omega)
  have tL' : tL = if k y = k (y + 1) then 0 else 1 := by
    rw [htL, ← l1]; simp only [Nat.add_zero] at l0; rw [← l0]
  have tR' : tR = if k (y + f - 2) = k (y + f - 1) then 0 else 1 := by
    rw [htR, show y + f - 2 = y + (f - 2) by omega,
      show y + f - 1 = y + (f - 1) by omega, ← r2, ← r1,
      show x + (f - 2) = x + f - 2 by omega, show x + (f - 1) = x + f - 1 by omega]
  obtain ⟨c, hc1⟩ := bd_left x
  obtain ⟨c', hc2⟩ := bd_right x f hf
  obtain ⟨d, hd1⟩ := bd_left y
  obtain ⟨d', hd2⟩ := bd_right y f hf
  rw [← htL] at hc1; rw [← htR] at hc2; rw [← tL'] at hd1; rw [← tR'] at hd2
  have hcc : c ≤ c' := P_le_iff.mp (by omega)
  have hdd : d ≤ d' := P_le_iff.mp (by omega)
  have hseg : seg (x + tL) (x + f - tR) = seg (y + tL) (y + f - tR) := by
    have := seg_sub hw (show x ≤ x + tL by omega)
      (show x + tL + (x + f - tR - (x + tL)) ≤ x + f by omega)
    rwa [show x + tL + (x + f - tR - (x + tL)) = x + f - tR by omega,
      show x + tL - x + y = y + tL by omega,
      show y + tL + (x + f - tR - (x + tL)) = y + f - tR by omega] at this
  have hcol : c.bodd = d.bodd := by
    rw [← k_P, ← k_P, hc1, hd1]
    exact letters_eq hw (show tL < f by omega)
  have hE : seg c c' = seg d d' := by
    apply E_inj c.bodd
    rw [E_seg hcc, hcol, E_seg hdd, hc1, hc2, hd1, hd2, hseg]
  have hlen : c' - c = d' - d := by
    have := congrArg List.length hE; rwa [length_seg, length_seg] at this
  have hc' : MR.col (J+1) c = MR.col (J+1) d := by
    unfold MR.col
    rw [phs_succ, phs_succ, hcol]
    congr 1
    rw [hc1, hd1]
    exact transport hw hc (show tL ≤ f by omega)
  have g1 := run_grow c (c' - c)
  rw [show c + (c' - c) = c' by omega] at g1
  have hlt : c' - c < f := by
    by_contra hge
    have hw2' : f = 2 ∧ tL = 0 ∧ tR = 0 := by omega
    obtain ⟨rfl, htl0, htr0⟩ := hw2'
    have e : k x = k (x + 1) := by
      by_contra hne; rw [htL, ite_eq_right hne] at htl0; omega
    have q1 := P_lt_succ c
    have q2 := P_lt_succ (c + 1)
    have hc'' : c' = c + 2 := by omega
    rw [hc''] at hc2
    have : P (c + 1) = x + 1 := by
      rw [show c + 1 + 1 = c + 2 by omega] at q2; omega
    have := (bd_iff (show 1 ≤ x + 1 by omega)).mp ⟨c + 1, this⟩
    exact this (by simpa using e)
  refine ⟨c, c', d, tL, tR, tL1, tR1, hc1, hc2, hd1, ?_, hcc, ?_, hc', hlt⟩
  · rw [hlen, Nat.add_sub_cancel' hdd, hd2]
  · rw [hlen, Nat.add_sub_cancel' hdd, hE]

private def extend (v : ℕ → ℕ) (t e i : ℕ) := if i ≤ t then v i else e

private lemma append_pads {x z : ℕ → ℕ} {t a b : ℕ} (h : Pads x z t)
    (hl : P (x t) ≤ a+1 ∧ a ≤ P (x t))
    (hr : P (z t) ≤ b ∧ b ≤ P (z t)+1) :
    Pads (extend x t a) (extend z t b) (t+1) := by
  intro i hi
  rcases Nat.eq_or_lt_of_le (show i ≤ t by omega) with rfl | lt
  · simpa [extend] using And.intro hl.1 (And.intro hl.2 hr)
  · simpa [extend, lt.le, show i+1 ≤ t by omega] using h i lt

/-- Repeated factors yield a common descent with one new parity bit per step. -/
theorem descent (n : ℕ) {a c J : ℕ} (order : a < c)
    (same : seg a (a+n) = seg c (c+n)) (bits : MR.col J a = MR.col J c) :
    ∃ (t : ℕ) (x z y w : ℕ → ℕ), Pads x z t ∧ Pads y w t ∧
      x 0 < y 0 ∧ z 0 ≤ x 0 + 1 ∧ w 0 ≤ y 0 + 1 ∧ MR.col (J+t) (x 0) = MR.col (J+t) (y 0) ∧
      x t = a ∧ z t = a+n ∧ y t = c ∧ w t = c+n := by
  induction n using Nat.strong_induction_on generalizing a c J with
  | ind n ih =>
    by_cases hn : 2 ≤ n
    · obtain ⟨u,v,r,l,s,hl,hs,hu,hv,hr,hr',huv,eq,bit,lt⟩ := decode_finite hn same bits
      have ur : u < r := P_lt_iff.mp (by omega)
      rw [show v = u + (v-u) by omega] at eq
      simp only [Nat.add_sub_cancel_left] at eq
      obtain ⟨t,x,z,y,w,hx,hy,h0,hw,hw₂,hb,ex,ez,ey,ew⟩ := ih (v-u) lt ur eq bit
      refine ⟨t+1,extend x t a,extend z t (a+n),extend y t c,extend w t (c+n),
        append_pads hx ?_ ?_,append_pads hy ?_ ?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      · rw [ex]; omega
      · rw [ez, show u+(v-u) = v by omega]; omega
      · rw [ey]; omega
      · rw [ew]; omega
      · simpa [extend] using h0
      · simpa [extend] using hw
      · simpa [extend] using hw₂
      · simpa [extend, show J+(t+1) = J+1+t by omega] using hb
      all_goals simp [extend]
    · exact ⟨0,fun _ => a,fun _ => a+n,fun _ => c,fun _ => c+n,
        fun i hi => by omega,fun i hi => by omega,order,by dsimp; omega,by dsimp; omega,bits,rfl,rfl,rfl,rfl⟩

/-- The simultaneous descent input to the first-start-deficits corollary.
This use of the eight-bit test requires no density or square theorem. -/
theorem descent41 {a c n : ℕ} (order : a < c) (large : 690 < c)
    (same : seg a (a+n) = seg c (c+n)) :
    ∃ (t : ℕ) (x z y w : ℕ → ℕ), Pads x z t ∧ Pads y w t ∧
      x 0 < y 0 ∧ 41 ≤ y 0 ∧ z 0 ≤ x 0 + 1 ∧ w 0 ≤ y 0 + 1 ∧ MR.col t (x 0) = MR.col t (y 0) ∧
      x t = a ∧ z t = a+n ∧ y t = c ∧ w t = c+n := by
  obtain ⟨t,x,z,y,w,hx,hy,h0,hw,hw₂,hb,ex,ez,ey,ew⟩ :=
    descent n order same (J := 0) (by simp [MR.col, phs])
  rw [Nat.zero_add] at hb
  exact ⟨t,x,z,y,w,hx,hy,h0,later_cut h0 ((col_eq_iff _ _ _).mp hb) (margins hy).1
    (by omega),hw,hw₂,hb,ex,ez,ey,ew⟩

#print axioms descent41

/-- Second-start, first claim. Only the existing two signs of the
depth-28 density search remain as explicit mathematical inputs. -/
theorem second_start {B₁ B₂ : ℤ} (h₁ : DB.ThmA 1 B₁) (h₂ : DB.ThmA (-1) B₂) :
    ∃ Y : ℕ, ∀ x y n : ℕ, Y ≤ y → x < y → seg x (x+n) = seg y (y+n) →
      100*n ≤ 46*y ∧ 100*(y+n) + 2*y ≤ 100*P y := by
  obtain ⟨B,hB⟩ := prefix_estimate h₁ h₂
  refine ⟨691+100*B, fun a c n large order same => ?_⟩
  obtain ⟨t,x,z,y,w,hx,hy,h0,hw,hw₂,hb,ex,ez,ey,_⟩ :=
    descent n order same (J := 0) (by simp [MR.col, phs])
  rw [Nat.zero_add, col_eq_iff] at hb
  have H := claim_of_descent hx hy h0 hw hb (n := n)
    (by rw [ez,ex]) (by omega) (by rw [ex,ey]; exact same) hB (by omega) (by omega)
  rwa [ey] at H

#print axioms second_start
#print axioms descent

#print axioms claim_of_descent
#print axioms rates
#print axioms comparisons
#print axioms margins
#print axioms later_margin
#print axioms six_gap
#print axioms later_cut
#print axioms total
end Kol.SecondStart
