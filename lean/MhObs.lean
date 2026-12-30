import MhThm

/-! `results/measures/matched-share`: an observable on words that is odd under complementation, even
under reversal and almost additive, and that has a positive mean on long smooth words when the smooth
shift is not uniquely ergodic. -/
namespace Kol.Mh
open Kol.TT Kol.TZ Kol.FG Set MeasureTheory Filter Topology
open Kol.FL (Gd)
open Kol.Kc (UE rf_MX map_cr Nc mean_Nc cy cy_ext measurable_rf)
open Kol.DZ.Ray (rf)
open Kol.OM (cpl)
variable {μ ν ξ η : Measure (ℤ → Bool)} {p u v : List Bool} {n : ℕ}

lemma Nc_nil (hp : p ≠ []) : Nc p [] = 0 := by
  have := List.length_pos_iff.2 hp
  unfold Nc
  rw [List.length_nil,show 0+1-p.length = 0 by omega]; rfl

lemma Nc_cons (hp : p ≠ []) (a : Bool) (v : List Bool) :
    Nc p (a::v) = (if (a::v).take p.length = p then 1 else 0)+Nc p v := by
  have l := List.length_pos_iff.2 hp
  unfold Nc
  simp only [Finset.card_filter]
  by_cases h : p.length ≤ v.length+1
  · rw [List.length_cons,show v.length+1+1-p.length = (v.length+1-p.length)+1 by omega,
      Finset.sum_range_succ',add_comm]
    simp only [List.drop_zero,List.drop_succ_cons]
  · have t : (a::v).take p.length ≠ p := fun e => by
      have := congrArg List.length e
      rw [List.length_take,List.length_cons] at this; omega
    rw [ite_eq_right t,List.length_cons,show v.length+1+1-p.length = 0 by omega,
      show v.length+1-p.length = 0 by omega]; rfl

lemma Nc_le (hp : p ≠ []) (v : List Bool) : Nc p v ≤ v.length := by
  induction v with
  | nil => rw [Nc_nil hp]; exact Nat.zero_le _
  | cons a v ih => rw [Nc_cons hp,List.length_cons]; split_ifs <;> omega

lemma Nc_app (hp : p ≠ []) (u v : List Bool) : Nc p u+Nc p v ≤ Nc p (u++v) ∧
    Nc p (u++v) ≤ Nc p u+Nc p v+min u.length p.length := by
  induction u with
  | nil => rw [Nc_nil hp,List.nil_append]; omega
  | cons a u ih =>
    rw [List.cons_append,Nc_cons hp,Nc_cons hp,List.length_cons]
    by_cases h : p.length ≤ u.length+1
    · have : (a::(u++v)).take p.length = (a::u).take p.length := by
        rw [← List.cons_append,List.take_append_of_le_length (by simpa using h)]
      rw [this]; omega
    · have t : (a::u).take p.length ≠ p := fun e => by
        have := congrArg List.length e
        rw [List.length_take,List.length_cons] at this; omega
      rw [ite_eq_right t]
      split_ifs <;> omega

/-- An observable on words: odd under complementation, even under reversal, bounded by twice the
length and additive up to `m`. -/
structure Ob (T : List Bool → ℝ) (m : ℝ) : Prop where
  odd : ∀ v, T (v.map (!·)) = -T v
  even : ∀ v, T v.reverse = T v
  le : ∀ v, |T v| ≤ 2*v.length
  app : ∀ u v, |T (u++v)-T u-T v| ≤ m

/-- Occurrences of `p`, less those in the complement, with the same for the reversed word. -/
def Tp (p v : List Bool) : ℝ := ((Nc p v:ℝ)-Nc p (v.map (!·)))+((Nc p v.reverse:ℝ)-Nc p (v.map (!·)).reverse)

lemma ob_Tp (hp : p ≠ []) : Ob (Tp p) (2*p.length) where
  odd v := by
    unfold Tp
    rw [show (v.map (!·)).map (!·) = v by
      rw [List.map_map]; exact (List.map_congr_left fun b _ => Bool.not_not b).trans (List.map_id _)]; ring
  even v := by
    unfold Tp
    rw [List.map_reverse,List.reverse_reverse,List.reverse_reverse]; ring
  le v := by
    have a : (Nc p v:ℝ) ≤ v.length := by exact_mod_cast Nc_le hp v
    have b : (Nc p (v.map (!·)):ℝ) ≤ v.length := by
      have := Nc_le hp (v.map (!·)); rw [List.length_map] at this; exact_mod_cast this
    have c : (Nc p v.reverse:ℝ) ≤ v.length := by
      have := Nc_le hp v.reverse; rw [List.length_reverse] at this; exact_mod_cast this
    have d : (Nc p (v.map (!·)).reverse:ℝ) ≤ v.length := by
      have := Nc_le hp (v.map (!·)).reverse
      rw [List.length_reverse,List.length_map] at this; exact_mod_cast this
    have a0 : (0:ℝ) ≤ Nc p v := Nat.cast_nonneg _
    have b0 : (0:ℝ) ≤ Nc p (v.map (!·)) := Nat.cast_nonneg _
    have c0 : (0:ℝ) ≤ Nc p v.reverse := Nat.cast_nonneg _
    have d0 : (0:ℝ) ≤ Nc p (v.map (!·)).reverse := Nat.cast_nonneg _
    unfold Tp
    rw [abs_le]; constructor <;> linarith
  app u v := by
    have k (u v : List Bool) : (0:ℝ) ≤ (Nc p (u++v):ℝ)-Nc p u-Nc p v ∧
        (Nc p (u++v):ℝ)-Nc p u-Nc p v ≤ p.length := by
      obtain ⟨a,b⟩ := Nc_app hp u v
      have a' : (Nc p u:ℝ)+Nc p v ≤ Nc p (u++v) := by exact_mod_cast a
      have b' : (Nc p (u++v):ℝ) ≤ Nc p u+Nc p v+p.length := by
        exact_mod_cast b.trans (Nat.add_le_add_left (min_le_right _ _) _)
      constructor <;> linarith
    have a := k u v
    have b := k (u.map (!·)) (v.map (!·))
    have c := k v.reverse u.reverse
    have d := k (v.map (!·)).reverse (u.map (!·)).reverse
    unfold Tp
    rw [List.map_append,List.reverse_append,List.reverse_append,abs_le]
    constructor <;> linarith [a.1,a.2,b.1,b.2,c.1,c.2,d.1,d.2]

lemma map_wd (x : ℤ → Bool) (n : ℕ) : (wd x 0 n).map (!·) = wd (cpl x) 0 n := by
  unfold wd; rw [List.map_ofFn]; rfl

lemma rev_wd (x : ℤ → Bool) (n : ℕ) : (wd x 0 n).reverse = wd (zsh (-n:ℤ) (rf x)) 0 n := by
  refine List.ext_getElem (by simp [length_wd]) fun i h _ => ?_
  rw [List.length_reverse,length_wd] at h
  rw [List.getElem_reverse]
  simp only [wd,List.getElem_ofFn,List.length_ofFn,zsh,rf]
  congr 1
  omega

lemma mean_rev (hη : η ∈ MX) (p : List Bool) (n : ℕ) :
    Integrable (fun x => (Nc p (wd x 0 n).reverse:ℝ)) η ∧
      ∫ x, (Nc p (wd x 0 n).reverse:ℝ) ∂η = (n+1-p.length : ℕ)*(η.map rf).real (cy p) := by
  have m : Measurable fun x : ℤ → Bool => zsh (-n:ℤ) (rf x) := (measurable_zsh _).comp measurable_rf
  have e : η.map (fun x : ℤ → Bool => zsh (-n:ℤ) (rf x)) = η.map rf :=
    (Measure.map_map (measurable_zsh _) measurable_rf).symm.trans (mp_zsh (rf_MX hη) (-n:ℤ)).map_eq
  obtain ⟨a,b⟩ := mean_Nc (rf_MX hη) p n
  simp only [rev_wd]
  have a' := a
  rw [← e] at a'
  refine ⟨a'.comp_measurable m,?_⟩
  rw [← b,← e,integral_map m.aemeasurable a'.1]

lemma mean_cpl {f : List Bool → ℝ} (h : Integrable (fun x => f (wd x 0 n)) (ξ.map cpl)) :
    Integrable (fun x => f ((wd x 0 n).map (!·))) ξ ∧
      ∫ x, f ((wd x 0 n).map (!·)) ∂ξ = ∫ x, f (wd x 0 n) ∂ξ.map cpl := by
  simp only [map_wd]
  exact ⟨h.comp_measurable measurable_cpl,(integral_map measurable_cpl.aemeasurable h.1).symm⟩

lemma mean_Tp (hξ : ξ ∈ MX) (p : List Bool) (n : ℕ) :
    ∫ x, Tp p (wd x 0 n) ∂ξ = (n+1-p.length : ℕ)*(2*((star ξ).real (cy p)-((star ξ).map cpl).real (cy p))) := by
  have c := cpl_MX hξ
  obtain ⟨a,a'⟩ := mean_Nc hξ p n
  obtain ⟨b,b'⟩ := mean_rev hξ p n
  obtain ⟨d,d'⟩ := mean_Nc c p n
  obtain ⟨e,e'⟩ := mean_rev c p n
  obtain ⟨g,g'⟩ := mean_cpl (f := fun v => (Nc p v:ℝ)) d
  obtain ⟨h,h'⟩ := mean_cpl (f := fun v => (Nc p v.reverse:ℝ)) e
  unfold Tp
  refine (integral_add (a.sub g) (b.sub h)).trans ?_
  simp only [Pi.sub_apply]
  rw [integral_sub a g,integral_sub b h,a',b',g',h',d',e',star_cpl,
    star_real hξ,star_real c]
  ring

/-- **An observable with a positive mean** when the smooth shift is not uniquely ergodic. -/
theorem observable (h : ¬ UE) : ∃ T : List Bool → ℝ, ∃ m a : ℝ, 0 ≤ m ∧ 0 < a ∧ Ob T m ∧
    ∀ N : ℕ, ∃ v, DB.Smooth v ∧ N ≤ v.length ∧ a*v.length ≤ |T v| := by
  obtain ⟨ξ,g,l⟩ := single_law h
  have hs := star_MX g.1
  have ne : (star ξ).map cpl ≠ star ξ := fun e => by
    have : (fun n => F n (star ξ)) = fun _ => 1 := funext fun n => by unfold F; rw [e]; exact ov_self hs n
    rw [this] at l
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds l)
  obtain ⟨p,hp⟩ : ∃ p, (star ξ).real (cy p) ≠ ((star ξ).map cpl).real (cy p) := by
    by_contra q
    push Not at q
    exact ne (cy_ext (cpl_MX hs) hs fun w => (q w).symm)
  have p0 : p ≠ [] := by
    rintro rfl
    have := MX.prob hs
    have := MX.prob (cpl_MX hs)
    have e : cy [] = univ := by ext x; simp [cy,wd]
    rw [e,probReal_univ,probReal_univ] at hp
    exact hp rfl
  set c := |(star ξ).real (cy p)-((star ξ).map cpl).real (cy p)| with hc
  have c0 : 0 < c := abs_pos.2 (sub_ne_zero.2 hp)
  refine ⟨Tp p,2*p.length,c/2,by positivity,half_pos c0,ob_Tp p0,fun N => ?_⟩
  by_contra q
  push Not at q
  have := MX.prob g.1
  set n := N+2*p.length+1
  have b : |∫ x, Tp p (wd x 0 n) ∂ξ| ≤ c/2*n := by
    have k := norm_integral_le_of_norm_le_const (μ := ξ) (C := c/2*n) (f := fun x => Tp p (wd x 0 n)) (by
      filter_upwards [ae_Xs g.1] with x hx
      have := q (wd x 0 n) (hx 0 n) (by rw [length_wd]; omega)
      rw [length_wd] at this; exact this.le)
    rwa [probReal_univ,mul_one] at k
  rw [mean_Tp g.1,abs_mul,abs_mul,← hc,Nat.abs_cast,abs_two] at b
  have r : (n:ℝ)+1 ≤ 2*((n+1-p.length : ℕ):ℝ) := by exact_mod_cast (by omega : n+1 ≤ 2*(n+1-p.length))
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right r c0.le]

end Kol.Mh
