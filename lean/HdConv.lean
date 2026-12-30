import HdFive
import KolakoskiCore.DZDouble

/-!
# measures/history-density, Appendix D: the converse for the means

* `addr_window`: the h-address is determined by the letters at distance at most 2^{h+1} (here even 2^{h+1} − 2).
* `odd_le`: o(2^{h+3}) ≤ E_ν O_h.
* `means_iff`: Σ_h E_Q D_h < ∞ if and only if Σ_k o(2^k) < ∞.
-/

namespace Kol.Hd
open MeasureTheory ProbabilityTheory Set Filter Topology Kol.Uq
open Dk hiding pt
open FG hiding Q
open TT hiding rs
open TZ hiding lt
open DZ.Ray (R Agr Cy fm)
open scoped ENNReal

variable {x y : ℤ → Bool}

/-- Letters at distance ≤ 2s+2 give the place in the run and the letters of the derivative at distance ≤ s. -/
lemma window_step (hx : x ∈ Xs) (hy : y ∈ Xs) {s : ℕ} (e : ∀ z : ℤ, -(2*s+2) ≤ z → z ≤ 2*s+2 → x z = y z) :
    dig x = dig y ∧ ∀ k : ℤ, -s ≤ k → k ≤ s → DD x k = DD y k := by
  have nx := noTri_of_mem_Xs hx
  have ny := noTri_of_mem_Xs hy
  have a := e (-1) (by omega) (by omega)
  have b := e 0 (by omega) (by omega)
  have c := e 1 (by omega) (by omega)
  have t : st x = st y := by unfold st; rw [a,b]
  refine ⟨by unfold dig; rw [a,b,c],?_⟩
  refine DZ.Ray.Dz_agree (noTri_hd nx) (isRS_hd nx) (noTri_hd ny) (isRS_hd ny) fun k h1 h2 => ?_
  push_cast at h1 h2
  have := st_cases x
  show x (k+st x) = y (k+st y)
  rw [← t]
  exact e _ (by omega) (by omega)

theorem addr_window (h : ℕ) : ∀ {x y : ℤ → Bool}, x ∈ Xs → y ∈ Xs →
    (∀ z : ℤ, -(2^(h+1)-2) ≤ z → z ≤ 2^(h+1)-2 → x z = y z) → addr h x = addr h y := by
  induction h with
  | zero => intro x y _ _ _; exact funext fun i => i.elim0
  | succ h ih =>
    intro x y hx hy e
    obtain ⟨s,hs⟩ : ∃ s : ℕ, (s:ℤ) = 2^(h+1)-2 := ⟨2^(h+1)-2,by
      have : 2 ≤ 2^(h+1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := h); omega
      rw [Nat.cast_sub this]; push_cast; rfl⟩
    have p : (2:ℤ)^(h+1+1) = 2*2^(h+1) := by ring
    obtain ⟨a,b⟩ := window_step hx hy (s := s) fun z h1 h2 => e z (by omega) (by omega)
    have c := ih (DD_mem_Xs hx) (DD_mem_Xs hy) fun z h1 h2 => b z (by omega) (by omega)
    funext i
    refine Fin.cases a (fun j => ?_) i
    exact congrFun c j

/-- The window of the letters at distance at most 2^{h+2}. -/
def win (h : ℕ) (x : ℤ → Bool) : List Bool := wd x (-2^(h+2)) (2^(h+3))

theorem ad_window (h : ℕ) (hx : x ∈ Xs) (hy : y ∈ Xs) (e : win h x = win h y) : ad h x = ad h y := by
  have f := List.ofFn_injective e
  have p : (2:ℤ)^(h+2) = 2*2^(h+1) := by ring
  have q : (0:ℤ) < 2^(h+1) := by positivity
  have g (z : ℤ) (h1 : -(2^(h+1)-2) ≤ z) (h2 : z ≤ 2^(h+1)-2) : x z = y z := by
    obtain ⟨n,hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ z+2^(h+2) by omega)
    have : n < 2^(h+3) := by
      have r : (2:ℤ)^(h+3) = 4*2^(h+1) := by ring
      have : (n:ℤ) < 2^(h+3) := by omega
      exact_mod_cast this
    have := congrFun f ⟨n,this⟩
    have s : -2^(h+2)+(n:ℤ) = z := by omega
    change x (-2^(h+2)+(n:ℤ)) = y (-2^(h+2)+(n:ℤ)) at this
    rwa [s] at this
  by_cases c : x 0 = y 0
  · exact (ad_eq h hy hx).2 ((addr_iff_key h hx hy).1 ⟨c,addr_window h hx hy g⟩)
  · have : (1:ℤ) ≤ 2^h := one_le_pow₀ (by norm_num)
    have r : (2:ℤ)^(h+1) = 2*2^h := by ring
    exact absurd (g 0 (by omega) (by omega)) c

open Classical in
/-- The h-address as a function of the window (away from a null set). -/
noncomputable def aw (h : ℕ) (w : List Bool) : List Bool :=
  if e : ∃ y ∈ Xs, win h y = w then ad h e.choose else []

lemma aw_eq (h : ℕ) (hx : x ∈ Xs) : aw h (win h x) = ad h x := by
  have e : ∃ y ∈ Xs, win h y = win h x := ⟨x,hx,rfl⟩
  rw [aw,dite_eq_left e]
  exact ad_window h e.choose_spec.1 hx e.choose_spec.2

lemma win_pw (h : ℕ) (x : ℤ → Bool) : win h x = Cp.pw (2^(h+3)) (zsh (-2^(h+2)) x) := by
  rw [Cp.pw,wd_zsh,zero_add]; rfl

lemma cl_win (h : ℕ) (F : List Bool → List Bool) : Cp.Cl fun x => F (win h x) := fun w => by
  have e : {x | F (win h x) = w} = zsh (-2^(h+2)) ⁻¹' (⋃ v ∈ {v | F v = w}, {x | Cp.pw (2^(h+3)) x = v}) := by
    ext x
    simp only [mem_preimage,mem_iUnion,Set.mem_ofPred_eq,exists_prop,exists_eq_right',win_pw]
  rw [e]
  exact measurable_zsh _ (.biUnion (Set.to_countable _) fun v _ => Cp.cl_pw _ v)

lemma ra_congr {c c' : (ℤ → Bool) → List Bool} (e : ∀ j : ℕ, c (zsh j x) = c x ↔ c' (zsh j y) = c' y) :
    Cp.ra c x = Cp.ra c' y := by rw [Cp.ra,Cp.ra,dl_congr e]

lemma oo_win (h : ℕ) : Cp.oo Cp.pI (win h) = Cp.om (2^(h+3)) := by
  have a := Cp.int_ra (cl_win h id)
  have b := Cp.int_ra (Cp.cl_pw (2^(h+3)))
  have c : ∫ x, Cp.ra (win h) x ∂nu = ∫ x, Cp.ra (Cp.pw (2^(h+3))) x ∂nu := by
    have m := mp_zsh nu_mem (-2^(h+2))
    have : ∫ x, Cp.ra (Cp.pw (2^(h+3))) (zsh (-2^(h+2)) x) ∂nu = ∫ x, Cp.ra (Cp.pw (2^(h+3))) x ∂nu := by
      rw [← integral_map m.measurable.aemeasurable (Cp.measurable_ra (Cp.cl_pw _)).aestronglyMeasurable,m.map_eq]
    rw [← this]
    refine integral_congr_ae (.of_forall fun x => ra_congr fun j => ?_)
    rw [win_pw,win_pw,zsh_zsh,zsh_zsh,add_comm (-2^(h+2):ℤ)]
  change ∫ x, Cp.ra (win h) x ∂nu = 2*Cp.oo Cp.pI (win h) at a
  unfold Cp.om; linarith

/-- o(2^{h+3}) ≤ E_ν O_h. -/
theorem odd_le (h : ℕ) : Cp.om (2^(h+3)) ≤ ∫ x, Oh h x ∂nu := by
  have a := Cp.oo_anti (cl_win h (aw h)) (cl_win h id) fun x y e => congrArg (aw h) e
  have b := Cp.int_ra (cl_win h (aw h))
  have c : ∫ x, Cp.ra (fun x => aw h (win h x)) x ∂nu = ∫ x, Cp.ra (ad h) x ∂nu := by
    refine integral_congr_ae ?_
    filter_upwards [ae_Xs nu_mem] with x hx
    refine ra_congr fun j => ?_
    show aw h (win h _) = aw h (win h x) ↔ _
    rw [aw_eq h hx,aw_eq h (zsh_mem_Xs hx j)]
  change Cp.oo Cp.pI (win h) ≤ _ at a
  rw [oo_win] at a
  unfold Oh
  rw [integral_div]; linarith

/-- **The converse for the means**, with the direction used for Theorem 5. -/
theorem means_iff : (Summable fun h : ℕ => ∫ w, Dh (h+1) (pt w) ∂Q) ↔ Summable fun k : ℕ => Cp.om (2^k) := by
  refine ⟨fun s => (summable_nat_add_iff 4).1 ?_,sum_means⟩
  refine Summable.of_nonneg_of_le (fun h => Cp.om_nonneg _) (fun h => ?_) s
  rw [lemma_two_a (by omega)]
  exact odd_le (h+1)

end Kol.Hd
