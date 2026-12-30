import RgMark

/-!
# structure/decoding-group-random-elements, §9.2: Theorem L (a)

A function is called flat if its conditional mean given the coset gN is constant on 𝓔. Single marks and
lifts are flat, and the mean of a join with one flat factor is twice the product of the means.
-/

namespace Kol.Rg
open Finset
open Kol.Fx

variable {n : ℕ}

/-- The conditional mean is the constant 4·E R on 𝓔. -/
def Fl (n : ℕ) (R : Pn (n+2) → ℝ) : Prop :=
  ∀ g ∈ Ga (n+2), hat (n+2) R g = 4*Ex (n+2) R*Ei (n+1) g
/-- R vanishes off 𝓔. -/
def Es (n : ℕ) (R : Pn (n+2) → ℝ) : Prop := ∀ g ∈ Ga (n+2), Ei (n+1) g = 0 → R g = 0

lemma Ei_inv_le {w : Pn (n+1)} (h : Ei n w = 1) : Ei n w⁻¹ = 1 := by
  by_cases q : w ∈ Lk (n+1)
  · obtain ⟨⟨u,v⟩,hp,rfl⟩ := mem_Lg.1 q
    have hu : u ∈ Lk n := by_contra fun r => by rw [Ei_J' r] at h; exact one_ne_zero h.symm
    rw [← map_inv]
    exact Ei_J (u := u⁻¹) (v := v⁻¹) (inv_mem hp) (inv_mem hu)
  · rw [Ei_off q] at h; exact absurd h.symm one_ne_zero
lemma Ei_inv (w : Pn (n+1)) : Ei n w⁻¹ = Ei n w := by
  rcases Ei_01 w with e | e
  · rcases Ei_01 w⁻¹ with f | f
    · rw [e,f]
    · have := Ei_inv_le f
      rw [inv_inv,e] at this; exact absurd this zero_ne_one
  · rw [e,Ei_inv_le e]

lemma Rn_Es (es : List ℕ) : Es n (Rn (n+2) es) := fun g hg h => by
  unfold Rn; rw [Nv_off es (fx_Ei hg h),Nat.cast_zero]

/-- The conditional mean of a lift. -/
theorem Li_hat {R : Pn (n+1) → ℝ} (hR : Van (n+1) R) {w : Pn (n+2)} (hw : w ∈ Ga (n+2)) :
    hat (n+2) (Li R) w = 4*Ex (n+1) R*Ei (n+1) w := by
  unfold Li
  rw [hat_add,hat_leftV hR hw,hat_rightV hR hw]; ring
/-- **Lifts keep means.** -/
theorem Li_mean {R : Pn (n+1) → ℝ} (hR : Van (n+1) R) : Ex (n+2) (Li R) = Ex (n+1) R := by
  rw [← Ex_hat_one,Ex_congr fun g hg => Li_hat hR hg,Ex_mul,Ex_Ei]; ring
theorem Li_fl {R : Pn (n+1) → ℝ} (hR : Van (n+1) R) : Fl n (Li R) := fun g hg => by
  rw [Li_hat hR hg,Li_mean hR]
/-- **The mean of a join** with a flat second factor. -/
theorem jo_fl {R S : Pn (n+2) → ℝ} (hV : Van (n+2) R) (hE : Es n R) (hS : Fl n S) :
    Ex (n+3) (jo R S) = 2*Ex (n+2) R*Ex (n+2) S := by
  rw [Ex_congr fun g _ => jo_congr (cut_eq hV) (fun _ _ => rfl) g,Ex_jo _ _ (cut_off R),
    Ex_congr (f' := fun g => 4*Ex (n+2) S*R g) fun g hg => ?_,Ex_mul]
  · ring
  · rw [← cut_eq hV g hg,← hat_inv S hg,hS _ (inv_mem hg),Ei_inv]
    rcases Ei_01 g with e | e
    · rw [hE g hg e]; ring
    · rw [e]; ring
theorem jo_fl' {R S : Pn (n+2) → ℝ} (hV : Van (n+2) R) (hE : Es n R) (hS : Fl n S) :
    Ex (n+3) (jo S R) = 2*Ex (n+2) S*Ex (n+2) R := by
  rw [Ex_jo' (n := n+1) R S,jo_fl hV hE hS]; ring

/-! ### Theorem L (a) -/

/-- The three forms of an admissible vector. -/
lemma Adm_form {es : List ℕ} (h : Adm es) : es = [] ∨ (∃ s, es = s.map (·+1) ∧ Adm s ∧ es ≠ []) ∨
    ∃ l r, es = l.map (·+1)++0::r.map (·+1) ∧ Adm l ∧ Adm r := by
  cases h with
  | nil => exact Or.inl rfl
  | @mk l r e hl hr al ar =>
    right
    rcases Nat.eq_zero_or_pos e with rfl | he
    · right
      obtain ⟨l',rfl⟩ := down 1 l hl
      obtain ⟨r',rfl⟩ := down 1 r hr
      exact ⟨l',r',rfl,Adm_down 1 al l' rfl,Adm_down 1 ar r' rfl⟩
    · left
      obtain ⟨s,hs⟩ := down 1 (l++e::r) fun x hx => by
        rcases List.mem_append.1 hx with q | q
        · exact Nat.succ_le_of_lt (lt_trans he (hl x q))
        · rcases List.mem_cons.1 q with rfl | q
          · exact he
          · exact Nat.succ_le_of_lt (lt_trans he (hr x q))
      exact ⟨s,hs,Adm_down 1 (Adm.mk hl hr al ar) s hs,by simp⟩
lemma pos_up (l : List ℕ) : ∀ x ∈ l.map (·+1), 0 < x := fun x hx => by
  obtain ⟨y,_,rfl⟩ := List.mem_map.1 hx
  exact Nat.succ_pos y

lemma mean_F' (n : ℕ) : Ex (n+1) (Rn (n+1) []) = 1 := by
  rw [← mean_F n]; exact Ex_congr fun g _ => by unfold Rn; rw [Nv_nil]
/-- A single mark is flat, and so is a count with no split at depth 0. -/
lemma Rn_fl {s : List ℕ} (h : Adm s) (h0 : 0 ∉ s) : Fl n (Rn (n+2) s) := by
  rcases Adm_form h with rfl | ⟨t,rfl,_,_⟩ | ⟨l,r,rfl,_,_⟩
  · intro g hg
    rw [mean_F',mul_one,← hat_F n hg]
    exact hat_congr hg fun g _ => by unfold Rn; rw [Nv_nil]
  · intro g hg
    rw [hat_congr hg fun g hg => Rn_up t hg,Ex_congr fun g hg => Rn_up t hg]
    exact Li_fl (Rn_V t) g hg
  · exact absurd (by simp) h0

/-- **Theorem L (a)**: if e is admissible and not doubled, and all e_i ≤ n − 3, then
E N_{n,e} = 2^{k−1}. (The remark "one level deeper" is included; the note has e_i ≤ n − 4.) -/
theorem theorem_L_a : ∀ (n : ℕ) (es : List ℕ), Adm es → ¬Dbl es → (∀ e ∈ es, e+3 ≤ n+1) →
    Ex (n+1) (Rn (n+1) es) = 2^es.length
  | 0,es,h,_,hb => by
    rcases es with _ | ⟨e,es⟩
    · exact mean_F' 0
    · have := hb e List.mem_cons_self; omega
  | n+1,es,h,hd,hb => by
    rcases Adm_form h with rfl | ⟨s,rfl,hs,hne⟩ | ⟨l,r,rfl,hl,hr⟩
    · exact mean_F' (n+1)
    · rw [Ex_congr fun g hg => Rn_up s hg,Li_mean (Rn_V s),theorem_L_a n s hs
        (fun q => hd (Dbl_up q 1)) fun e he => by
          have := hb (e+1) (List.mem_map_of_mem (f := (·+1)) he); omega,List.length_map]
    · obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by have := hb 0 (by simp); omega⟩
      have L := theorem_L_a (m+1) l hl (fun q => hd (Dbl.left (pos_up l) (pos_up r) (Dbl_up q 1)))
        fun e he => by
          have := hb (e+1) (List.mem_append_left _ (List.mem_map_of_mem (f := (·+1)) he)); omega
      have R := theorem_L_a (m+1) r hr (fun q => hd (Dbl.right (pos_up l) (pos_up r) (Dbl_up q 1)))
        fun e he => by
          have := hb (e+1) (List.mem_append_right _ (List.mem_cons_of_mem _
            (List.mem_map_of_mem (f := (·+1)) he)))
          omega
      have key : Ex (m+3) (jo (Rn (m+2) l) (Rn (m+2) r)) = 2*Ex (m+2) (Rn (m+2) l)*Ex (m+2) (Rn (m+2) r) := by
        by_cases a : 0 ∈ r
        · have b : 0 ∉ l := fun q => hd (Dbl.here (pos_up l) (pos_up r)
            (List.mem_map_of_mem (f := (·+1)) q) (List.mem_map_of_mem (f := (·+1)) a))
          exact jo_fl' (Rn_V r) (Rn_Es r) (Rn_fl hl b)
        · exact jo_fl (Rn_V l) (Rn_Es l) (Rn_fl hr a)
      rw [Ex_congr fun g hg => Rn_join l r hg,key,L,R]
      simp only [List.length_append,List.length_cons,List.length_map]
      ring

#print axioms theorem_L_a
end Kol.Rg
