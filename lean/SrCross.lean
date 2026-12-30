import SrGrow
import SrWord
import OdSec

/-! short-returns, Section 6: the crossing rule (6.2) for the cells of a row, and the law of the
type of the n-cell of site 0 together with the row n above it (Claim 1). -/
namespace Kol.Sr
open Kol.TT Kol.TZ Kol.FG Kol.FL Kol.Dk Set MeasureTheory
variable {x y : ℤ → Bool}

/-- The cells of height n+r consist of the n-cells below an r-cell. -/
lemma En_comp (n r : ℕ) (x : ℤ → Bool) (k : ℤ) :
    Dk.En (n+r) x k = Dk.En n x (Dk.En r (DD^[n] x) k) := by
  induction n generalizing x with
  | zero => rw [zero_add]; rfl
  | succ n ih =>
    rw [show n+1+r = (n+r)+1 by omega,Dk.En,ih,Dk.En,Function.iterate_succ_apply]

/-- The last entry of the crossing rule. -/
lemma g_snoc (w s : List Bool) (c : Bool) :
    Od.g val w (s++[c]) = Od.g val w s++[c ^^ (run (Od.X val) w s).length.bodd] := by
  induction s generalizing w with
  | nil => simp [Od.g]
  | cons a s ih => simp only [List.cons_append,Od.g,ih,run_cons]

lemma En_succ (n : ℕ) (x : ℤ → Bool) (l : ℤ) :
    Dk.En (n+1) x l = st x+rs (hd x) (Dk.En n (DD x) l) := rfl

/-- The letter at the start of the l-th cell. -/
lemma start_letter' (n : ℕ) (hx : x ∈ Xs) (l : ℤ) :
    x (Dk.En (n+1) x l) = (x 0 ^^ (Dk.En n (DD x) l).bodd) := by
  have hN := noTri_of_mem_Xs hx
  have m := strictMono_rs (noTri_hd hN) (isRS_hd hN) (lt_add_one (Dk.En n (DD x) l))
  refine InRun.letter hN ⟨le_rfl,?_⟩
  rw [En_succ]; omega

/-- The row above the first l cells expands to the word on these cells. -/
theorem word_cross (n : ℕ) (hx : x ∈ Xs) (l : ℕ) :
    wd x (Dk.En n x 0) (Dk.En n x l-Dk.En n x 0).toNat = run (Od.X val) (wd (DD^[n] x) 0 l) (ps n x) := by
  induction n generalizing x with
  | zero => simp [Dk.En,ps]
  | succ n ih =>
    have hN := noTri_of_mem_Xs hx
    have hN' := noTri_hd hN
    have h0' := isRS_hd hN
    have hD := ih (DD_mem_Xs hx)
    have ht := (En_mono n (DD_mem_Xs hx)).monotone (show (0:ℤ) ≤ l by omega)
    set a := Dk.En n (DD x) 0 with ha
    set b := Dk.En n (DD x) l with hb
    set m := (b-a).toNat with hm
    set X := zsh (rs (hd x) a) (hd x) with hX
    have hNX : NoTri X := hN'.zsh _
    have h0X : IsRS X 0 := isRS_zsh.mpr (by simpa using isRS_rs hN' h0' a)
    have e := wd_rs hNX h0X m
    have hDz : Dz X = zsh a (DD x) := Dz_shift hN' h0' a
    have hrs : rs X m = rs (hd x) b-rs (hd x) a := by
      rw [hX,rs_shift hN' h0']; congr 2; omega
    rw [hDz,wd_zsh (DD x),zero_add,hD] at e
    have e1 : Dk.En (n+1) x 0 = st x+rs (hd x) a := rfl
    have e2 : Dk.En (n+1) x l = st x+rs (hd x) b := rfl
    have e3 : X 0 = FG.ph (n+1) x := by
      rw [FG.ph,← En_zero,e1,hX,zsh_apply,hd,zsh_apply]; congr 1; ring
    rw [ps,run_append,run_cons,run_nil,Od.X_E,Function.iterate_succ_apply,← e3,← e,hrs,e1,e2,hX,hd,
      wd_zsh,wd_zsh]
    congr 1
    · ring
    · congr 1; ring

/-- **(6.2)**: the first letters of the l-th cell to the right, and the row above it. -/
theorem cross (n : ℕ) (hx : x ∈ Xs) {z : ℤ} {l : ℕ} (h : Dk.En n x l ≤ z ∧ z < Dk.En n x (l+1)) :
    DD^[n] (zsh z x) = zsh l (DD^[n] x) ∧ ps n (zsh z x) = Od.g val (wd (DD^[n] x) 0 l) (ps n x) := by
  induction n generalizing x z with
  | zero =>
    have : z = l := by unfold Dk.En at h; omega
    subst this
    exact ⟨rfl,rfl⟩
  | succ n ih =>
    have hN := noTri_of_mem_Xs hx
    have sm := strictMono_rs (noTri_hd hN) (isRS_hd hN)
    have hD := DD_mem_Xs hx
    obtain ⟨k,hk⟩ := exists_inRun hN z
    have h' : Dk.En n (DD x) l ≤ k ∧ k < Dk.En n (DD x) (l+1) := by
      rw [En_succ,En_succ] at h
      obtain ⟨p,q⟩ := hk
      constructor
      · have := sm.lt_iff_lt.1 (show rs (hd x) (Dk.En n (DD x) l) < rs (hd x) (k+1) by omega); omega
      · exact sm.lt_iff_lt.1 (by omega)
    obtain ⟨i,j⟩ := ih hD h'
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,hk.DD_eq hN]
    refine ⟨i,?_⟩
    rw [ps,ps,hk.DD_eq hN,j,g_snoc]
    congr 2
    have w := congrArg List.length (word_cross n hD l)
    rw [length_wd] at w
    rw [← w,FG.ph,FG.ph,zsh_apply]
    have s := En_zsh (n+1) hx h 0
    rw [En_zero,add_zero] at s
    rw [show tl (n+1) (zsh z x)+z = Dk.En (n+1) x l by omega,← En_zero (n+1) x,start_letter' n hx,
      start_letter' n hx]
    have t := (En_mono n hD).monotone (show (0:ℤ) ≤ l by omega)
    obtain ⟨d,hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 t)
    rw [hd,Int.toNat_natCast,show Dk.En n (DD x) l = Dk.En n (DD x) 0+d by omega,Int.bodd_add,Int.bodd_coe]
    cases x 0 <;> cases (Dk.En n (DD x) 0).bodd <;> cases d.bodd <;> rfl

/-- The letter reached by the digits is the letter of the row n above site 0. -/
lemma top_eq (n : ℕ) (hx : x ∈ Xs) : top n (x 0) (addr n x) = DD^[n] x 0 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [top,addr_succ,Fin.cons_zero,Fin.tail_cons,← (dig_spec hx).2,ih (DD_mem_Xs hx)]; rfl

/-- **Claim 1**: the type of the n-cell of site 0 and the row n seen from its letter. -/
theorem type_row (n : ℕ) {v : List Bool} (hv : v ∈ KS n) {E : Set (ℤ → Bool)} (hE : MeasurableSet E) :
    nu.real ({x | kz n x = v} ∩ DD^[n] ⁻¹' E) = Lty v/3^n*nu.real (E ∩ {y | [y 0] = v.take 1}) := by
  have o (j : ℕ) (hj : j < Lty v) : nu.real (DD^[n] ⁻¹' E ∩ Of n v j) =
      1/3^n*nu.real (E ∩ {y | [y 0] = v.take 1}) := by
    have p : nu.real (Of n v j) ≠ 0 := by rw [offset_mass n hv hj]; positivity
    obtain ⟨a,ha,hX⟩ : ∃ a ∈ Of n v j, a ∈ Xs := by
      by_contra q
      push Not at q
      refine p ((measureReal_eq_zero_iff (measure_ne_top _ _)).2 (measure_eq_zero_iff_ae_notMem.2 ?_))
      filter_upwards [ae_Xs nu_mem] with x hx h using q x h hx
    have c := cell_law hE n (a 0) (addr n a)
    rw [top_eq n hX] at c
    have t : at0 (DD^[n] a 0) = {y | [y 0] = v.take 1} := by
      have h : kz n a = v := ha.1
      ext y; rw [← h]; simp [at0,kz]
    rw [t,one_div_pow] at c
    rw [← c]
    refine measureReal_congr ?_
    filter_upwards [ae_Xs nu_mem] with x hx
    have k := addr_iff_key n hx hX
    have u : a ∈ Of n v j ↔ kz n a = v ∧ tl n a = -(j:ℤ) := Iff.rfl
    have u' : x ∈ Of n v j ↔ kz n x = v ∧ tl n x = -(j:ℤ) := Iff.rfl
    have r := u.1 ha
    have s : x ∈ cell n (a 0) (addr n a) ↔ x ∈ Of n v j := by
      rw [u',← r.1,← r.2]; exact k
    exact ⟨fun h => ⟨s.2 h.2,h.1⟩,fun h => ⟨h.2,s.1 h.1⟩⟩
  rw [inter_comm,sum_Of nu_mem,Finset.sum_congr rfl fun j hj => o j (Finset.mem_range.1 hj),
    Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  ring

end Kol.Sr
#print axioms Kol.Sr.cross
#print axioms Kol.Sr.type_row
