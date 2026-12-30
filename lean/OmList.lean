import OmOne
import RmFlat

/-! structure/one-mean, Section 8.1: the words of the tiles of height k around the sites, and the two
cases for a split 11: a gap of size (8.3), or a light child (8.1).

* `mt k i v y`: the list which has, at each site below the row v of height k+i, the word and the letter
  of the tile of height k that contains the site. `ms` is the list of the biases of these words. -/
namespace Kol.Om
open List Kol.Lc Kol.Lc.Schr Kol.Lc.Cut Kol.Rm
open Kol.FS (Ex)
variable {k n i j a m l : ℕ} {u v w : List Bool} {x y z : Ray} {c : Bool} {ε B δ : ℝ}

local notation "η" => Lc.Cut.eta

/-- The word and the letter of the tile of height k at each site below the row w of height k. -/
def tw (k : ℕ) : List Bool → Ray → List (List Bool × Bool)
  | [],_ => []
  | c::w,y => replicate (Ex k [c] y).length (Ex k [c] y,c)++tw k w (Lc.g c y)

lemma tw_append (k : ℕ) (u v : List Bool) (y : Ray) : tw k (u++v) y = tw k u y++tw k v (cr u y) := by
  induction u generalizing y with
  | nil => rfl
  | cons c u ih => rw [cons_append,tw,tw,ih,append_assoc]; rfl

/-- Read a word backwards. -/
def rv (p : List Bool × Bool) : List Bool × Bool := (p.1.reverse,p.2)

lemma tw_rev (k : ℕ) (w : List Bool) (y : Ray) :
    tw k w.reverse (C (cr w y)) = ((tw k w y).map rv).reverse := by
  induction w generalizing y with
  | nil => rfl
  | cons c w ih =>
    have e : cr w.reverse (C (cr w (Lc.g c y))) = C (Lc.g c y) := by
      clear ih
      generalize Lc.g c y = z
      induction w generalizing z with
      | nil => rfl
      | cons b w ih => rw [reverse_cons,cr_append,show cr (b::w) z = cr w (Lc.g b z) from rfl,ih]; exact g_C_g b z
    have r : Ex k [c] (C (Lc.g c y)) = (Ex k [c] y).reverse := Ex_rev k [c] y
    rw [reverse_cons,tw_append,cr,ih,e,tw,tw,tw,append_nil,map_append,reverse_append,r,length_reverse,
      map_replicate,reverse_replicate]
    rfl

lemma tw_be (k : ℕ) (w : List Bool) (y : Ray) : (tw k w y).map (fun p => be p.1) = bl k w y := by
  induction w generalizing y with
  | nil => rfl
  | cons c w ih => rw [tw,bl,map_append,map_replicate,ih]

/-- The words and letters at height k below the row v of height k+i. -/
def mt (k i : ℕ) (v : List Bool) (y : Ray) : List (List Bool × Bool) := tw k (Ex i v y) (sh i y)

lemma mt_append (k i : ℕ) (u v : List Bool) (y : Ray) : mt k i (u++v) y = mt k i u y++mt k i v (cr u y) := by
  rw [mt,Ex_append,tw_append,mt,mt,sh_cr]
lemma mt_co (k i : ℕ) (v : List Bool) (b : Bool) (z : Ray) : mt k (i+1) v (co b z) = mt k i (E b v) z := by
  unfold mt; rw [sh_succ]; rfl
lemma mt_zero (k : ℕ) (c : Bool) (y : Ray) : mt k 0 [c] y = replicate (Ex k [c] y).length (Ex k [c] y,c) := by
  have h : sh 0 y = y := by funext i; exact congrArg y (Nat.zero_add i)
  unfold mt; rw [h]; exact append_nil _
lemma mt_be (k i : ℕ) (v : List Bool) (y : Ray) : (mt k i v y).map (fun p => be p.1) = ms k i v y := tw_be _ _ _
lemma mt_length (k i : ℕ) (v : List Bool) (y : Ray) : (mt k i v y).length = (Ex (k+i) v y).length := by
  rw [← ms_length,← mt_be,length_map]
lemma mt_rev (k i : ℕ) (v : List Bool) (y : Ray) :
    mt k i v.reverse (C (cr v y)) = ((mt k i v y).map rv).reverse := by
  unfold mt
  rw [Ex_rev,show sh i (C (cr v y)) = C (sh i (cr v y)) from rfl,sh_cr,tw_rev]

/-- A tile whose letter at height k is a 1. -/
lemma mt_false (h : Ex i [false] x = [false]) : ∀ q ∈ mt k i [false] x, q.2 = false := by
  intro q hq
  rw [mt,h,tw,tw,append_nil] at hq
  rw [eq_of_mem_replicate hq]

/-! ### (8.3) -/

lemma Dw_five (d0 : 0 ≤ δ) (hd : ∀ h, a ≤ h → η h ≤ δ) (u : Ray) (i : ℕ) (h : i = 0 ∨ Mw a u i ≤ Lw a u) :
    Dw a u i ≤ 5*δ := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    have z := Dw_zero a u
    have e0 := hd a le_rfl
    have e1 := hd (a+1) (by omega)
    match i with
    | 0 => linarith
    | 1 =>
      have t : Dw a u 1 ≤ _ := Dw_step' a u 0
      have := hd (a+1+0) (by omega)
      linarith
    | 2 =>
      have t : Dw a u 1 ≤ _ := Dw_step' a u 0
      have t' : Dw a u 2 ≤ _ := Dw_step' a u 1
      have := hd (a+1+0) (by omega)
      have := hd (a+1+1) (by omega)
      linarith
    | 3 =>
      have t : Dw a u 1 ≤ _ := Dw_step' a u 0
      have t' : Dw a u 2 ≤ _ := Dw_step' a u 1
      have t'' : Dw a u 3 ≤ _ := Dw_step' a u 2
      have := hd (a+1+0) (by omega)
      have := hd (a+1+1) (by omega)
      have := hd (a+1+2) (by omega)
      linarith
    | i+4 =>
      have hm : Mw a u i ≤ Lw a u := by
        rcases h with h | h
        · omega
        · exact (Mw_mono a u (by omega)).trans h
      have t := ih i (by omega) (.inr hm)
      have s := two_three a u i hm
      have := hd (a+1+(i+4)) (by omega)
      have := hd (a+1+(i+2)) (by omega)
      linarith

/-- **(8.3)**, with 1/p = (w+M)/w. -/
theorem eight_three (d0 : 0 ≤ δ) (hd : ∀ h, a ≤ h → η h ≤ δ) (u : Ray) (m : ℕ) :
    Dw a u m ≤ δ*(6+Real.log ((Lw a u+Mw a u m)/Lw a u)) := by
  obtain ⟨q,hq,h1,h2⟩ := last_small a u m
  have w0 := Lw_pos a u
  have key : ∀ i, q ≤ i → i ≤ m → Dw a u i ≤ 5*δ+(if i = q then 0 else δ+δ*Real.log (Mw a u i/Lw a u)) := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => intro _; rw [ite_eq_left rfl,add_zero]; exact Dw_five d0 hd u q h1
    | succ i hi ih =>
      intro him
      have t := ih (by omega)
      have b := h2 (i+1) (by omega) him
      have m1 := Mw_pos a u i
      have m2 := Mw_pos a u (i+1)
      have n0 := nw_pos a u i
      have s := Mw_succ a u i
      have e := hd (a+1+i) (by omega)
      have st := Dw_step a u i
      have q0 : 0 ≤ nw a u i/Mw a u (i+1) := (div_pos n0 m2).le
      have st' := mul_le_mul_of_nonneg_left e q0
      rw [ite_eq_right (by omega)]
      split_ifs at t with hiq
      · have q1 : nw a u i/Mw a u (i+1) ≤ 1 := by rw [div_le_one m2]; linarith
        have l : 0 ≤ Real.log (Mw a u (i+1)/Lw a u) := Real.log_nonneg (by rw [le_div_iff₀ w0]; linarith)
        have := mul_nonneg d0 l
        have := mul_le_mul_of_nonneg_right q1 d0
        linarith
      · have l := Real.log_le_sub_one_of_pos (div_pos m1 m2)
        have e1 : Real.log (Mw a u (i+1)/Lw a u) = Real.log (Mw a u i/Lw a u)-Real.log (Mw a u i/Mw a u (i+1)) := by
          rw [Real.log_div m2.ne' w0.ne',Real.log_div m1.ne' w0.ne',Real.log_div m1.ne' m2.ne']; ring
        have e2 : nw a u i/Mw a u (i+1) = 1-Mw a u i/Mw a u (i+1) := by field_simp; linarith
        have : nw a u i/Mw a u (i+1)*δ ≤ (Real.log (Mw a u (i+1)/Lw a u)-Real.log (Mw a u i/Lw a u))*δ :=
          mul_le_mul_of_nonneg_right (by linarith) d0
        linarith
  refine (key m hq le_rfl).trans ?_
  have m0 := Mw_pos a u m
  have l0 : 0 ≤ Real.log ((Lw a u+Mw a u m)/Lw a u) := Real.log_nonneg (by rw [le_div_iff₀ w0]; linarith)
  have l1 : Real.log (Mw a u m/Lw a u) ≤ Real.log ((Lw a u+Mw a u m)/Lw a u) :=
    Real.log_le_log (div_pos m0 w0) (by gcongr; linarith)
  have := mul_nonneg d0 l0
  have := mul_le_mul_of_nonneg_left l1 d0
  split_ifs <;> linarith

/-! ### (8.1) -/

lemma Ex_len_mono (v : List Bool) (y : Ray) : Monotone fun n => (Ex n v y).length :=
  monotone_nat_of_le_succ fun n => by rw [Ex_snoc,length_E]; exact length_le_valsum _

lemma one_letter : Kol.k 1 = true := by decide +kernel
lemma P_one' : P 1 = 1 := by decide +kernel
lemma it_one' (n : ℕ) : P^[n] 1 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply,P_one',ih]
open Kol.Hist (Col) in
lemma col_one : Col 1 = fun _ => true := by funext n; change (P^[n] 1).bodd = true; rw [it_one']; rfl
lemma ct_ag (m : ℕ) (z : Ray) : ∀ i < m, ct m z i = true := by
  induction m with
  | zero => intro i h; omega
  | succ m ih =>
    intro i h
    rw [ct_succ]
    cases i with
    | zero => rfl
    | succ i => exact ih i (by omega)

/-- The 2-tile with the column 22…2 is the word K_2…K_{N_m}. -/
lemma ones_len (m : ℕ) (z : Ray) : ((ex m (ct m z)).length:ℝ)+1 = Tr.N m := by
  have e : ex m (ct m z) = ex m (Kol.Hist.Col 1) := Ex_congr m _ fun i hi => by rw [ct_ag m z i hi,col_one]
  rw [e,tileK one_letter,it_one']
  have : 1 ≤ Tr.N m := by have := Tr.N_big m; omega
  change ((seg 1 (Tr.N m)).length:ℝ)+1 = _
  rw [length_seg,Nat.cast_sub this]; push_cast; ring

/-- λ_j, the bound for the share of a light child. -/
noncomputable def lam (ε : ℝ) (j : ℕ) : ℝ := 4*(4:ℝ)^(ε*j)/Tr.N j

lemma N_pos' (j : ℕ) : (0:ℝ) < Tr.N j := by
  have := Tr.N_big j; exact_mod_cast (by omega : 0 < Tr.N j)
lemma lam_nonneg (ε : ℝ) (j : ℕ) : 0 ≤ lam ε j := by have := N_pos' j; unfold lam; positivity

lemma N_two (i j : ℕ) : (Tr.N (i+j):ℝ) ≤ 2^i*Tr.N j := by
  have := Fr.iter_two i (Tr.N j)
  rw [show P^[i] (Tr.N j) = Tr.N (i+j) by unfold Tr.N; rw [Function.iterate_add_apply]] at this
  exact_mod_cast this

/-- **(8.1)**, first case. -/
lemma share (u : Ray) (m : ℕ) : Lw a u*Tr.N (a+2+m) ≤ 4*4^a*(Lw a u+Mw a u m) := by
  have w1 : (1:ℝ) ≤ Lw a u := by have := Lw_pos a u; unfold Lw at *; exact_mod_cast this
  have w2 : Lw a u ≤ 2^a := by unfold Lw; exact_mod_cast ex_le a u
  have n1 := N_two (a+2) m
  have m1 : (Tr.N m:ℝ) ≤ Mw a u m+1 := by
    rw [← ones_len m (co false (Lc.g true u))]
    have : (ex m (ct m (co false (Lc.g true u)))).length ≤ (ex (a+1+m) (ct m (co false (Lc.g true u)))).length :=
      Ex_len_mono _ _ (by omega)
    have : ((ex m (ct m (co false (Lc.g true u)))).length:ℝ) ≤ Mw a u m := by unfold Mw Rw; exact_mod_cast this
    linarith
  have m0 := Mw_pos a u m
  rw [show (4:ℝ)^a = 2^a*2^a by rw [← mul_pow]; norm_num]
  rw [show (2:ℝ)^(a+2) = 4*2^a by rw [pow_add]; ring] at n1
  generalize (2:ℝ)^a = X at *
  have x1 : 1 ≤ X := w1.trans w2
  have a1 : (Tr.N (a+2+m):ℝ) ≤ 4*X*(Mw a u m+1) := n1.trans (mul_le_mul_of_nonneg_left m1 (by positivity))
  have a2 := mul_le_mul_of_nonneg_left a1 (Lw_pos a u).le
  have a3 : Lw a u*(Mw a u m+1) ≤ X*(Lw a u+Mw a u m) := by nlinarith
  have := mul_le_mul_of_nonneg_left a3 (show 0 ≤ 4*X by positivity)
  linarith

/-! ### The two cases -/

/-- (8.3) for the two words of a split. -/
def Nr (δ : ℝ) (A B : List Bool) : Prop := ∃ p : ℝ, 0 < p ∧ p < 1 ∧
  (p*(A.length+B.length) = A.length ∨ p*(A.length+B.length) = B.length) ∧ |be A-be B| ≤ δ*(6+Real.log (1/p))

/-- A light child with the word A in a tile with S sites. M is the list `mt` of the child. -/
def Li (ε : ℝ) (k j : ℕ) (A : List Bool) (S : ℝ) (M : List (List Bool × Bool)) : Prop :=
  A.length ≤ lam ε j*S ∧ (ε*j ≤ k → ∀ q ∈ M, q.2 = false)

lemma Nr.symm {A B : List Bool} (h : Nr δ A B) : Nr δ B A := by
  obtain ⟨p,p0,p1,e,h⟩ := h
  exact ⟨p,p0,p1,by rw [add_comm]; exact e.symm,by rwa [abs_sub_comm]⟩

lemma Nr_of {A B : List Bool} (hA : 0 < A.length) (hB : 0 < B.length)
    (h : |be A-be B| ≤ δ*(6+Real.log (((A.length:ℝ)+B.length)/A.length))) : Nr δ A B := by
  have a0 : (0:ℝ) < A.length := by exact_mod_cast hA
  have b0 : (0:ℝ) < B.length := by exact_mod_cast hB
  refine ⟨A.length/(A.length+B.length),by positivity,?_,.inl (by field_simp),by rwa [one_div_div]⟩
  rw [div_lt_one (by positivity)]; linarith

/-- The hypothesis h·η_h ≤ εB for h ≥ εk gives η_h ≤ B/j for h ≥ εj, j ≥ k. -/
lemma eta_del (e0 : 0 < ε) (hk : 0 < k) (hB : ∀ h : ℕ, ε*k ≤ h → h*η h ≤ ε*B) (hj : k ≤ j) {h : ℕ}
    (hh : ε*j ≤ h) : η h ≤ B/j := by
  have j0 : (0:ℝ) < j := by exact_mod_cast hk.trans_le hj
  have : (k:ℝ) ≤ j := by exact_mod_cast hj
  have := hB h ((mul_le_mul_of_nonneg_left this e0.le).trans hh)
  have := mul_le_mul_of_nonneg_right hh (eta_nonneg h)
  rw [le_div_iff₀ j0]
  nlinarith

theorem two_cases (e0 : 0 < ε) (hk : 2 ≤ k) (hB : ∀ h : ℕ, ε*k ≤ h → h*η h ≤ ε*B) (hj : k ≤ j) (x : Ray) :
    Nr (B/j) (Ex j [false] x) (Ex j [false] (Lc.g false x)) ∨
    Li ε k j (Ex j [false] x) ((Ex j [false] x).length+(Ex j [false] (Lc.g false x)).length)
      (mt k (j-k) [false] x) ∨
    Li ε k j (Ex j [false] (Lc.g false x)) ((Ex j [false] x).length+(Ex j [false] (Lc.g false x)).length)
      (mt k (j-k) [false] (Lc.g false x)) := by
  wlog x0 : x 0 = false generalizing x
  · obtain ⟨z,hz⟩ : ∃ z, z = C (Lc.g false (Lc.g false x)) := ⟨_,rfl⟩
    have z0 : z 0 = false := by
      rcases split x with ⟨u,rfl⟩ | ⟨u,rfl⟩
      · exact absurd rfl x0
      · rw [hz,g1t,g1f,C_co]; rfl
    have gz : Lc.g false z = C (Lc.g false x) := by rw [hz]; exact g_C_g false _
    have r1 : Ex j [false] z = (Ex j [false] (Lc.g false x)).reverse := by rw [hz]; exact Ex_rev j [false] _
    have r2 : Ex j [false] (Lc.g false z) = (Ex j [false] x).reverse := by rw [gz]; exact Ex_rev j [false] _
    have r3 : mt k (j-k) [false] z = ((mt k (j-k) [false] (Lc.g false x)).map rv).reverse := by
      rw [hz]; exact mt_rev k (j-k) [false] _
    have r4 : mt k (j-k) [false] (Lc.g false z) = ((mt k (j-k) [false] x).map rv).reverse := by
      rw [gz]; exact mt_rev k (j-k) [false] _
    have back {A : List Bool} {S : ℝ} {M : List (List Bool × Bool)}
        (h : Li ε k j A.reverse S (M.map rv).reverse) : Li ε k j A S M := by
      refine ⟨by simpa using h.1,fun g q hq => ?_⟩
      exact h.2 g (rv q) (mem_reverse.2 (mem_map_of_mem hq))
    have := this z z0
    rw [r1,r2,r3,r4,length_reverse,length_reverse,add_comm] at this
    rcases this with h | h | h
    · refine .inl (Nr.symm ?_)
      obtain ⟨p,p0,p1,e,h⟩ := h
      exact ⟨p,p0,p1,by simpa using e,by simpa [be_reverse] using h⟩
    · exact .inr (.inr (back h))
    · exact .inr (.inl (back h))
  rcases run_split x j with ⟨l,hl,u,rfl⟩ | ⟨z,hz⟩
  · obtain ⟨m,rfl⟩ : ∃ m, l = m+1 := by
      cases l with
      | zero => exact absurd x0 (by simp [cf,co])
      | succ m => exact ⟨m,rfl⟩
    obtain ⟨a,rfl⟩ : ∃ a, j = a+2+m := ⟨j-2-m,by omega⟩
    have gg : Lc.g false (cf (m+1) (co true u)) = co true (ct m (co false (Lc.g true u))) := by
      rw [g_cf,g1t,ct_succ]
    have w1 : Ex (a+2+m) [false] (cf (m+1) (co true u)) = ex a u := by
      rw [show a+2+m = a+1+(m+1) by omega,wait_ex]; rfl
    have w2 : Ex (a+2+m) [false] (Lc.g false (cf (m+1) (co true u))) = Rw a u m := by
      rw [gg,show a+2+m = a+1+m+1 by omega]; rfl
    by_cases ha : ε*(a+2+m:ℕ) ≤ a
    · left
      have B0 : 0 ≤ B/((a+2+m:ℕ):ℝ) := (eta_nonneg a).trans (eta_del e0 (by omega) hB hj ha)
      have := eight_three B0 (fun h hh => eta_del e0 (by omega) hB hj
        (ha.trans (by exact_mod_cast hh))) u m
      rw [w1,w2]
      refine Nr_of (Nat.cast_pos.1 (Lw_pos a u)) (Nat.cast_pos.1 (Mw_pos a u m)) ?_
      rw [abs_sub_comm]; exact this
    · right; left
      rw [not_le] at ha
      constructor
      · rw [w1,w2]
        have s := share (a := a) u m
        have p : (4:ℝ)^a ≤ (4:ℝ)^(ε*(a+2+m:ℕ)) := by
          rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) ha.le
        have T : 0 < Lw a u+Mw a u m := add_pos (Lw_pos _ _) (Mw_pos _ _ _)
        change Lw a u ≤ lam ε (a+2+m)*(Lw a u+Mw a u m)
        unfold lam
        rw [div_mul_eq_mul_div,le_div_iff₀ (N_pos' _)]
        have := mul_le_mul_of_nonneg_right p T.le
        linarith
      · intro h
        have hak : a < k := by exact_mod_cast ha.trans_le h
        refine mt_false ?_
        obtain ⟨r,hr⟩ : ∃ r, m+1 = (a+2+m-k)+r := ⟨m+1-(a+2+m-k),by omega⟩
        have e : cf (m+1) (co true u) = cf (a+2+m-k) (cf r (co true u)) := by
          conv_lhs => rw [hr]
          exact Function.iterate_add_apply _ _ _ _
        have := wait_ex (a+2+m-k) 0 (cf r (co true u))
        rw [Nat.zero_add] at this
        rw [e,this]; rfl
  · right; left
    obtain ⟨i,rfl⟩ : ∃ i, j = i+1 := ⟨j-1,by omega⟩
    have w1 : Ex (i+1) [false] x = [false] := by
      rw [Ex_congr _ _ hz]; have := wait_ex (i+1) 0 z; rw [Nat.zero_add] at this; exact this
    constructor
    · have w2 : ((Ex (i+1) [false] (Lc.g false x)).length:ℝ)+1 = Tr.N i := by
        rw [Ex_congr _ _ (g_congr hz),g_cf,ct_succ]
        exact ones_len i _
      have n1 := N_two 1 i
      rw [add_comm 1 i,pow_one] at n1
      have p : (1:ℝ) ≤ (4:ℝ)^(ε*(i+1:ℕ)) := Real.one_le_rpow (by norm_num) (by positivity)
      have n0 := N_pos' i
      rw [w1,length_singleton,Nat.cast_one,add_comm (1:ℝ),w2]
      unfold lam
      rw [div_mul_eq_mul_div,le_div_iff₀ (N_pos' _)]
      nlinarith
    · intro _
      refine mt_false ?_
      have h : Ag (i+1-k) x (cf (i+1) z) := fun t ht => hz t (by omega)
      obtain ⟨r,hr⟩ : ∃ r, i+1 = (i+1-k)+r := ⟨k,by omega⟩
      have e : cf (i+1) z = cf (i+1-k) (cf r z) := by
        conv_lhs => rw [hr]
        exact Function.iterate_add_apply _ _ _ _
      have := wait_ex (i+1-k) 0 (cf r z)
      rw [Nat.zero_add] at this
      rw [Ex_congr _ _ h,e,this]; rfl

end Kol.Om
