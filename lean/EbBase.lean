import EbSum
import EbZmod
import SrSkew
import SrCopy

/-! equal-types-phases, Sections 1 and 2: the share of the copies of the cell of site 0 that stand at
another phase modulo 2^q, and its two monotonicities (Lemma M). -/
namespace Kol.Eb
open Kol.TT Kol.TZ Kol.FG Kol.FL Set MeasureTheory Filter Topology
variable {x y : ℤ → Bool} {η : Law} {q n H K : ℕ}

/-- The number of sites i with a ≤ i < b such that a run ends at i. Between two run starts a ≤ b
this is the number of runs. -/
def rn (a b : ℤ) (x : ℤ → Bool) : ℕ := ((Finset.Ico a b).filter fun i => x i ≠ x (i+1)).card

lemma rn_self (a : ℤ) (x : ℤ → Bool) : rn a a x = 0 := by simp [rn]
lemma rn_add {a b c : ℤ} (h : a ≤ b) (k : b ≤ c) (x : ℤ → Bool) : rn a c x = rn a b x+rn b c x := by
  unfold rn
  rw [← Finset.Ico_union_Ico_eq_Ico h k,Finset.filter_union,Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _))]
lemma rn_zsh (a b z : ℤ) (x : ℤ → Bool) : rn a b (zsh z x) = rn (a+z) (b+z) x := by
  unfold rn
  refine Finset.card_bij (fun i _ => i+z) ?_ (fun _ _ _ _ h => by simpa using h) ?_
  · intro i hi
    rw [Finset.mem_filter,Finset.mem_Ico] at hi ⊢
    refine ⟨by omega,?_⟩
    have := hi.2
    rw [zsh_apply,zsh_apply] at this
    rwa [show i+z+1 = i+1+z by ring]
  · intro i hi
    rw [Finset.mem_filter,Finset.mem_Ico] at hi
    refine ⟨i-z,?_,by ring⟩
    rw [Finset.mem_filter,Finset.mem_Ico,zsh_apply,zsh_apply,show i-z+z = i by ring,
      show i-z+1+z = i+1 by ring]
    exact ⟨by omega,hi.2⟩
lemma rn_congr {a b : ℤ} (h : ∀ i, a ≤ i → i ≤ b → x i = y i) : rn a b x = rn a b y := by
  unfold rn
  congr 1
  refine Finset.filter_congr fun i hi => ?_
  rw [Finset.mem_Ico] at hi
  rw [h i hi.1 hi.2.le,h (i+1) (by omega) (by omega)]

lemma measurable_rn (a b : ℤ) : Measurable (rn a b) := by
  have e : rn a b = fun x => ∑ i ∈ Finset.Ico a b, if x i ≠ x (i+1) then 1 else 0 := by
    funext x; rw [rn,Finset.card_filter]
  rw [e]
  refine Finset.measurable_fun_sum _ fun i _ => Measurable.ite ?_ measurable_const measurable_const
  exact (Kol.Od.meas_eq (measurable_pi_apply i) (measurable_pi_apply (i+1))).compl

open Classical in
/-- The starts of the n-cells in the H-cell of site 0 that have the type of the n-cell of site 0. -/
noncomputable def Cp (n H : ℕ) (x : ℤ → Bool) : Finset ℤ :=
  (Finset.Ico (tl H x) (th H x)).filter fun s => tl n (zsh s x) = 0 ∧ kz n (zsh s x) = kz n x

/-- One of these copies is chosen uniformly: the probability that the number of runs between the
start of the n-cell of site 0 and the start of the copy is not divisible by 2^q. -/
noncomputable def Fi (q n H : ℕ) (x : ℤ → Bool) : ℝ :=
  (((Cp n H x).filter fun s => ¬ 2^q ∣ rn (min s (tl n x)) (max s (tl n x)) x).card : ℝ)/(Cp n H x).card

/-- **The share** φ_{n,H}(λ) for the modulus 2^q. -/
noncomputable def phi (q n H : ℕ) (η : Law) : ℝ := ∫ x, Fi q n H x ∂η

/-- The phase of the site z, counted from a. -/
def pz (q : ℕ) (a : ℤ) (x : ℤ → Bool) (z : ℤ) : ZMod (2^q) := (rn a z x : ZMod (2^q))

/-- The complementary share, read off at the sites: among the sites of the tile with the same type
and the same place in the n-cell, the share of those with the same phase. -/
noncomputable def Dn (q n H : ℕ) (x : ℤ → Bool) : ℝ :=
  rat (Finset.Ico (tl H x) (th H x)) (fun z => Sr.FF n (zsh z x)) (pz q (tl H x) x) 0 (pz q (tl H x) x 0)

lemma Dn_nonneg (q n H : ℕ) (x : ℤ → Bool) : 0 ≤ Dn q n H x := rat_nonneg _ _
lemma Dn_le (q n H : ℕ) (x : ℤ → Bool) : Dn q n H x ≤ 1 := rat_le _ _

/-- Sites and starts of copies correspond to each other. -/
lemma Cp_eq (h : n ≤ H) (hx : x ∈ Xs) : Cp n H x =
    ((Finset.Ico (tl H x) (th H x)).filter fun z => Sr.FF n (zsh z x) = Sr.FF n x).image fun z => z+tl n x := by
  classical
  ext s
  have T := tl_nonpos_th_pos n hx
  have L := ln_int n hx
  rw [Cp,Finset.mem_filter,Finset.mem_Ico,Finset.mem_image]
  constructor
  · rintro ⟨hs,s0,k⟩
    have hy := zsh_mem_Xs hx s
    have a := Sr.tile_le h hy
    have b := tile_zsh H hx hs
    have l := ln_int n hy
    rw [k,s0] at l
    have c := tile_zsh n hy (z := -tl n x) (by omega)
    have d := kz_zsh n hy (z := -tl n x) (by omega)
    rw [zsh_zsh] at c d
    refine ⟨-tl n x+s,?_,by ring⟩
    rw [Finset.mem_filter,Finset.mem_Ico]
    exact ⟨by omega,Prod.ext (d.trans k) (by change tl n _ = tl n x; omega)⟩
  · rintro ⟨z,hz,rfl⟩
    rw [Finset.mem_filter,Finset.mem_Ico] at hz
    have k : kz n (zsh z x) = kz n x := congrArg Prod.fst hz.2
    have t : tl n (zsh z x) = tl n x := congrArg Prod.snd hz.2
    have hy := zsh_mem_Xs hx z
    have T' := tl_nonpos_th_pos n hy
    have a := Sr.tile_le h hy
    have b := tile_zsh H hx hz.1
    have c := tile_zsh n hy (z := tl n x) (by omega)
    have d := kz_zsh n hy (z := tl n x) (by omega)
    rw [zsh_zsh,add_comm] at c d
    exact ⟨by omega,by omega,d.trans k⟩

lemma phase_iff (h : n ≤ H) (hx : x ∈ Xs) {z : ℤ} (hz : tl H x ≤ z ∧ z < th H x)
    (e : Sr.FF n (zsh z x) = Sr.FF n x) :
    2^q ∣ rn (min (z+tl n x) (tl n x)) (max (z+tl n x) (tl n x)) x ↔
      pz q (tl H x) x z = pz q (tl H x) x 0 := by
  have k : kz n (zsh z x) = kz n x := congrArg Prod.fst e
  have t : tl n (zsh z x) = tl n x := congrArg Prod.snd e
  have hy := zsh_mem_Xs hx z
  have T := tl_nonpos_th_pos n hx
  have T' := tl_nonpos_th_pos n hy
  have a := Sr.tile_le h hx
  have a' := Sr.tile_le h hy
  have b := tile_zsh H hx hz
  have w : rn (z+tl n x) z x = rn (tl n x) 0 x := by
    have := rn_congr (a := tl n x) (b := 0) (x := zsh z x) (y := x) fun i h1 h2 =>
      same_tile n hy hx k t (by omega) (by omega)
    rw [rn_zsh,zero_add,add_comm (tl n x)] at this
    exact this
  unfold pz
  rw [rn_add (a := tl H x) (b := z+tl n x) (c := z) (by omega) (by omega) x,w,rn_add (a := tl H x) (b := tl n x) (c := 0) a.1 T.1 x,
    Nat.cast_add,Nat.cast_add,add_left_inj,← ZMod.natCast_eq_zero_iff]
  rcases le_total 0 z with p | p
  · rw [min_eq_right (by omega),max_eq_left (by omega),rn_add a.1 (by omega : tl n x ≤ z+tl n x) x,
      Nat.cast_add,add_eq_left]
  · rw [min_eq_left (by omega),max_eq_right (by omega),
      rn_add (by omega : tl H x ≤ z+tl n x) (by omega : z+tl n x ≤ tl n x) x,Nat.cast_add,left_eq_add]

/-- (2.3), before taking means. -/
theorem Fi_eq (q : ℕ) (h : n ≤ H) (hx : x ∈ Xs) : Fi q n H x = 1-Dn q n H x := by
  classical
  have T := tl_nonpos_th_pos H hx
  have inj : Function.Injective fun z : ℤ => z+tl n x := add_left_injective _
  set B := (Finset.Ico (tl H x) (th H x)).filter fun z => Sr.FF n (zsh z x) = Sr.FF n x with hB
  have p : (B.card : ℝ) ≠ 0 := by
    have : (0:ℤ) ∈ B := Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨T.1,T.2⟩,by rw [zsh_zero]⟩
    exact_mod_cast (Finset.card_pos.2 ⟨0,this⟩).ne'
  have e : ((Cp n H x).filter fun s => ¬ 2^q ∣ rn (min s (tl n x)) (max s (tl n x)) x).card =
      (B.filter fun z => ¬ pz q (tl H x) x z = pz q (tl H x) x 0).card := by
    rw [Cp_eq h hx,Finset.filter_image,Finset.card_image_of_injective _ inj]
    congr 1
    refine Finset.filter_congr fun z hz => not_congr ?_
    obtain ⟨a,b⟩ := Finset.mem_filter.1 hz
    exact phase_iff h hx (Finset.mem_Ico.1 a) b
  have c : (Cp n H x).card = B.card := by
    rw [Cp_eq h hx,Finset.card_image_of_injective _ inj]
  have s := Finset.card_filter_add_card_filter_not (s := B) fun z => pz q (tl H x) x z = pz q (tl H x) x 0
  have s' : (((B.filter fun z => pz q (tl H x) x z = pz q (tl H x) x 0).card : ℕ) : ℝ)+
      ((B.filter fun z => ¬ pz q (tl H x) x z = pz q (tl H x) x 0).card : ℕ) = B.card := by exact_mod_cast s
  unfold Fi Dn rat
  rw [e,c]
  simp only [zsh_zero]
  rw [← Finset.filter_filter,← hB,eq_sub_iff_add_eq,← add_div,add_comm,s',div_self p]

#print axioms Fi_eq
end Kol.Eb
