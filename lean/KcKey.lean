import KcMir
import KcCor

/-! `results/measures/keane-criteria`, Section 2.3: the type of the mirror tile. Reflection in the
site 0 turns the tile of the origin around, and its type into the mirror type. -/
namespace Kol.Kc
open Kol.TT Kol.TZ Kol.FG Kol.DZ.Ray Set MeasureTheory
variable {x y : ℤ → Bool} {ξ : Measure (ℤ → Bool)} {m : ℕ}

/-- Reflection in the site 0. -/
def rr (x : ℤ → Bool) : ℤ → Bool := fun k => x (-k)

lemma rr_rf (x : ℤ → Bool) : rr x = rf (zsh 1 x) := by
  funext k; simp only [rr,rf,zsh_apply]; congr 1; ring

lemma rf_rr (x : ℤ → Bool) : rf x = rr (zsh (-1) x) := by
  funext k; simp only [rr,rf,zsh_apply]; congr 1; ring

lemma rr_mem (hx : x ∈ Xs) : rr x ∈ Xs := by rw [rr_rf]; exact rf_mem_Xs (zsh_mem_Xs hx 1)

lemma rs_rf (hN : NoTri x) (h0 : IsRS x 0) (j : ℤ) : rs (rf x) j = -rs x (-j) := by
  rcases le_or_gt 0 j with h | h
  · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le h
    exact (rf_aux hN h0 n).1
  · obtain ⟨n,hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -j by omega)
    have := (rf_aux (noTri_rf hN) (isRS_rf.2 h0) n).1
    rw [rf_rf] at this
    rw [hn,this,show -(n:ℤ) = j by omega,neg_neg]

/-- One level: the derived sequence of the reflection, and its runs. -/
lemma rr_step (hx : x ∈ Xs) : DD (rr x) = rr (DD x) ∧
    ∀ j, st (rr x)+rs (hd (rr x)) j = 1-(st x+rs (hd x) (1-j)) := by
  have hN := noTri_of_mem_Xs hx
  have yN := noTri_hd hN
  have y0 := isRS_hd hN
  set R := rf (hd x) with hR
  have RN : NoTri R := noTri_rf yN
  have R0 : IsRS R 0 := isRS_rf.2 y0
  have sR : st R = 0 := by
    rcases st_cases R with h | h
    · exact absurd h.2 (by have := R0; rwa [IsRS,zero_sub] at this)
    · exact h.1
  have hdR : hd R = R := by rw [hd,sR,zsh_zero]
  have e : rr x = zsh (st x-1) R := by
    funext k; simp only [rr,hR,rf,hd,zsh_apply]; congr 1; ring
  have i := (inRun_zero hN).2
  have s : st x ≤ 0 := by rcases st_cases x with q | q <;> omega
  have hk : InRun R (st x-1) (-1) := by
    rw [InRun,hdR,sR,rs_rf yN y0,rs_rf yN y0]
    norm_num
    rw [zero_add] at i
    constructor <;> omega
  constructor
  · rw [e,hk.DD_eq RN,show DD R = Dz R by rw [DD,hdR],hR,Dz_rf yN y0]
    funext k
    simp only [rr,rf,zsh_apply,DD]; congr 1; ring
  · intro j
    rw [e,hk.st_eq RN,hk.hd_eq RN,hdR,sR,rs_shift RN R0,rs_rf yN y0,rs_rf yN y0]
    rw [show -(-1+j) = 1-j by ring]; ring

/-- The ends of the tile of the reflection. -/
lemma rr_ends (m : ℕ) (hx : x ∈ Xs) : tl m (rr x) = 1-th m x ∧ th m (rr x) = 1-tl m x := by
  induction m generalizing x with
  | zero => simp [TZ.tl,th]
  | succ m ih =>
    obtain ⟨a,b⟩ := rr_step hx
    obtain ⟨c,d⟩ := ih (DD_mem_Xs hx)
    simp only [TZ.tl,th]
    rw [a,b,b,c,d]
    constructor <;> congr 3 <;> ring

lemma wd_rr (x : ℤ → Bool) (a : ℤ) (n : ℕ) : wd (rr x) a n = (wd x (1-a-n) n).reverse := by
  rw [rr_rf,Aer.wd_rf,wd_zsh]; congr 2; ring

lemma mi_snoc (hw : w ≠ []) (b : Bool) : ∃ c, mi (w++[b]) = mi w++[c] := by
  cases w with
  | nil => exact absurd rfl hw
  | cons a t =>
    refine ⟨!(b ^^ (Wf [a] t).length.bodd),?_⟩
    rw [List.cons_append,mi_cons,mi_cons,Bf_app']
    simp [J,Bf]

lemma E_head {u v : List Bool} (hu : u ≠ []) {b c : Bool} (h : E b u = E c v) : b = c := by
  cases u with
  | nil => exact absurd rfl hu
  | cons s u =>
    cases v with
    | nil => cases s <;> simp [E,val] at h
    | cons t v =>
      cases s <;> cases t <;> cases b <;> cases c <;> simp [E,val,List.replicate] at h <;> rfl

lemma Wty_snoc (hw : w ≠ []) (b : Bool) : Wty (w++[b]) = E b (Wty w) := by
  cases w with
  | nil => exact absurd rfl hw
  | cons c t => exact W_snoc c t b

/-- **The type of the mirror tile is the mirror type.** -/
theorem kz_rr (m : ℕ) (hx : x ∈ Xs) : kz m (rr x) = mi (kz m x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    have t := tl_nonpos_th_pos (m+1) hx
    obtain ⟨a,b⟩ := rr_ends (m+1) hx
    have w1 := wd_tile (m+1) (rr_mem hx)
    have w2 := wd_tile (m+1) hx
    have e : Wty (kz (m+1) (rr x)) = Wty (mi (kz (m+1) x)) := by
      rw [← w1,Wty_mi,← w2,wd_rr,a,b]
      congr 2
      · omega
      · congr 1; ring
    have n0 : kz m (DD x) ≠ [] := by simp [kz]
    have n1 : mi (kz m (DD x)) ≠ [] := fun h => n0 (by rw [← mi_mi (kz m (DD x)),h]; rfl)
    obtain ⟨c,hc⟩ := mi_snoc n0 (ph (m+1) x)
    rw [kz_succ,kz_succ,(rr_step hx).1,ih (DD_mem_Xs hx),hc,Wty_snoc n1,Wty_snoc n1] at e
    have l : Wty (mi (kz m (DD x))) ≠ [] := by
      have := Lty_pos _ n1
      exact fun h => by rw [Lty,h] at this; simp at this
    rw [kz_succ,kz_succ,(rr_step hx).1,ih (DD_mem_Xs hx),hc,E_head l e]

/-- The law of the types under the mirror law. -/
theorem kz_map_rf (hξ : ξ ∈ MX) (m : ℕ) (v : List Bool) :
    (ξ.map rf).real {x | kz m x = v} = ξ.real {x | kz m x = mi v} := by
  have h := measurableSet_kz_eq m v
  rw [measureReal_def,measureReal_def,Measure.map_apply measurable_rf h]
  congr 1
  rw [← (mp_zsh hξ (-1)).measure_preimage (measurableSet_kz_eq m (mi v)).nullMeasurableSet]
  refine measure_congr ?_
  filter_upwards [ae_Xs hξ] with x hx
  change (kz m (rf x) = v) ↔ (kz m (zsh (-1) x) = mi v)
  rw [rf_rr,kz_rr m (zsh_mem_Xs hx _)]
  exact ⟨fun h => by rw [← h,mi_mi],fun h => by rw [h,mi_mi]⟩

end Kol.Kc
