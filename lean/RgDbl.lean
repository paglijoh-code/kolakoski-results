import RgBra
import RgKer

/-!
# structure/decoding-group-random-elements, §9.2: Theorem L (c)

For four marks with e₁ = e₃ = e₂ + 1 the mean is 16. The conditional mean of R = F ∗ F is 16 on the
subgroup of 𝓔 on which d is divisible by 4, and 0 elsewhere.
-/

namespace Kol.Rg
open Finset
open Kol.Fx
open GS (wk sc0 sc1 aiG ajG)
open BinaryTreeAut (fl C2)

variable {n : ℕ}

/-! ### Exponent sums of elements with fixed strings -/

lemma sec_H {a : GS.G} (h : a ∈ GS.H) (z : C2) :
    (GS.secG a).left z ∈ GS.H ↔ (2:ℤ) ∣ aiG a+ajG a := by
  have c := GS.chi_H ⟨a,h⟩
  rw [← GS.aiG_mk h,← GS.ajG_mk h] at c
  show GS.rho _ = 1 ↔ _
  rw [GS.rho_sec,c,← ofAdd_zero,Multiplicative.ofAdd.injective.eq_iff]
  exact ZMod.intCast_zmod_eq_zero_iff_dvd _ 2

/-- An element with a fixed string is in H, and so are its sections. -/
lemma fx_even {a : GS.G} (h : fx (n+2) (lev (n+2) a) ≠ 0) :
    a ∈ GS.H ∧ (2:ℤ) ∣ aiG a+ajG a := by
  have hL : lev (n+2) a ∈ Lk (n+2) := by_contra fun q => h (fx_off (lev_Ga _ _) q)
  have aH := mem_H_lev.1 hL
  refine ⟨aH,?_⟩
  rw [lev_sec _ aH,fx_J] at h
  by_cases q : fx (n+1) (lev (n+1) (sc0 a)) = 0
  · have q' : fx (n+1) (lev (n+1) (sc1 a)) ≠ 0 := fun r => h (by rw [q,r])
    have : lev (n+1) (sc1 a) ∈ Lk (n+1) := by_contra fun r => q' (fx_off (lev_Ga _ _) r)
    exact (sec_H aH fl).1 (mem_H_lev.1 this)
  · have : lev (n+1) (sc0 a) ∈ Lk (n+1) := by_contra fun r => q (fx_off (lev_Ga _ _) r)
    exact (sec_H aH 1).1 (mem_H_lev.1 this)
lemma fx_even' {a : GS.G} (h : fx (n+3) (lev (n+3) a) ≠ 0) :
    a ∈ GS.H ∧ (2:ℤ) ∣ aiG a ∧ (2:ℤ) ∣ ajG a := by
  obtain ⟨aH,e⟩ := fx_even h
  refine ⟨aH,?_⟩
  obtain ⟨s0,s1,-⟩ := sec_sums aH ((sec_H aH 1).2 e) ((sec_H aH fl).2 e)
  rw [lev_sec _ aH,fx_J] at h
  by_cases q : fx (n+2) (lev (n+2) (sc0 a)) = 0
  · have q' : fx (n+2) (lev (n+2) (sc1 a)) ≠ 0 := fun r => h (by rw [q,r])
    have := (fx_even q').2
    omega
  · have := (fx_even q).2
    omega

/-! ### The subgroup d ∈ 4ℤ -/

open Classical in
/-- The indicator of the elements of L_n with d divisible by 4. -/
noncomputable def Uf (n : ℕ) (w : Pn n) : ℝ :=
  if ∃ g ∈ GS.H, lev n g = w ∧ (4:ℤ) ∣ aiG g-ajG g then 1 else 0
lemma Uf_01 (w : Pn n) : Uf n w = 0 ∨ Uf n w = 1 := by unfold Uf; split_ifs <;> simp

lemma stb_le {g : GS.G} (m : ℕ) : ∀ j, g ∈ Stb (m+j) → g ∈ Stb m
  | 0,h => h
  | j+1,h => stb_le m j (stb_mono h)
lemma stb_four {g : GS.G} (h : g ∈ Stb (n+4)) : (4:ℤ) ∣ aiG g-ajG g := by
  have := ((div_stb 1).2 g (stb_le 4 n (by rwa [Nat.add_comm]))).2
  norm_num at this
  exact this

/-- From level 4 on, d mod 4 depends on the action only. -/
lemma Uf_lev {g : GS.G} (hg : g ∈ GS.H) :
    Uf (n+4) (lev (n+4) g) = 1 ↔ (4:ℤ) ∣ aiG g-ajG g := by
  constructor
  · intro h
    by_cases q : ∃ g' ∈ GS.H, lev (n+4) g' = lev (n+4) g ∧ (4:ℤ) ∣ aiG g'-ajG g'
    · obtain ⟨g',h',e,d⟩ := q
      have s : g⁻¹*g' ∈ Stb (n+4) := mem_Stb.2 (by rw [map_mul,map_inv,e,inv_mul_cancel])
      have := stb_four s
      rw [GS.aiG_mul (inv_mem hg) h',GS.ajG_mul (inv_mem hg) h',GS.aiG_inv hg,GS.ajG_inv hg] at this
      omega
    · unfold Uf at h
      rw [ite_eq_right q] at h; exact absurd h zero_ne_one
  · exact fun h => ite_eq_left ⟨g,hg,rfl,h⟩
lemma Uf_mem {w : Pn n} (h : Uf n w = 1) : ∃ g ∈ GS.H, lev n g = w ∧ (4:ℤ) ∣ aiG g-ajG g := by
  by_contra q
  unfold Uf at h
  rw [ite_eq_right q] at h; exact zero_ne_one h

lemma Uf_mul {w m : Pn (n+4)} (hm : m ∈ Nk (n+4)) (h : Uf (n+4) w = 1) : Uf (n+4) (w*m) = 1 := by
  obtain ⟨g,hg,rfl,d⟩ := Uf_mem h
  have mL := Nk_Lk hm
  rw [← lev_H] at mL
  obtain ⟨b,hb,rfl⟩ := mL
  obtain ⟨c,hc,e⟩ := (Nk_iff (n := n+3) hb).1 hm
  have := stb_four hc
  rw [← map_mul]
  refine (Uf_lev (mul_mem hg hb)).2 ?_
  rw [GS.aiG_mul hg hb,GS.ajG_mul hg hb]
  omega
lemma Uf_coset {w m : Pn (n+4)} (hm : m ∈ Nk (n+4)) : Uf (n+4) (w*m) = Uf (n+4) w := by
  rcases Uf_01 w with e | e
  · rcases Uf_01 (w*m) with f | f
    · rw [e,f]
    · have := Uf_mul (inv_mem hm) f
      rw [mul_inv_cancel_right,e] at this; exact absurd this zero_ne_one
  · rw [e,Uf_mul hm e]
lemma Uf_inv {w : Pn n} (h : Uf n w = 1) : Uf n w⁻¹ = 1 := by
  obtain ⟨g,hg,rfl,d⟩ := Uf_mem h
  refine ite_eq_left ⟨g⁻¹,inv_mem hg,map_inv _ _,?_⟩
  rw [GS.aiG_inv hg,GS.ajG_inv hg]
  omega

lemma Ei_lev {g : GS.G} (hg : g ∈ GS.H) (h : (2:ℤ) ∣ aiG g-ajG g) :
    Ei (n+1) (lev (n+2) g) = 1 := by
  have q : sc0 g ∈ GS.H := (sec_H hg 1).2 (by omega)
  rw [lev_sec _ hg]
  exact Ei_J (lev_La _ hg) (mem_H_lev.2 q)

/-- The subgroup has at most half the mass of 𝓔. -/
lemma Uf_mean : Ex (n+4) (Uf (n+4)) ≤ 1/8 := by
  have xx := pow_mem GS.x_mem_H 2
  have ax : aiG (GS.x^2) = 2 ∧ ajG (GS.x^2) = 0 := by
    rw [pow_two,GS.aiG_mul GS.x_mem_H GS.x_mem_H,GS.ajG_mul GS.x_mem_H GS.x_mem_H,GS.aiG_x,GS.ajG_x]
    norm_num
  have s := Ex_shift (Uf (n+4)) (lev_Ga (n+4) (GS.x^2))
  have b : Ex (n+4) (fun g => Uf (n+4) g+Uf (n+4) (g*lev (n+4) (GS.x^2))) ≤ Ex (n+4) (Ei (n+3)) :=
    Ex_mono fun g hg => by
      rcases Uf_01 g with e | e
      · rcases Uf_01 (g*lev (n+4) (GS.x^2)) with f | f
        · rw [e,f,add_zero]; exact Ei_nonneg _
        · obtain ⟨a,ha,q,d⟩ := Uf_mem f
          have r : g = lev (n+4) (a*(GS.x^2)⁻¹) := by rw [map_mul,map_inv,q,mul_inv_cancel_right]
          rw [e,f,zero_add,r]
          refine (Ei_lev (n := n+2) (mul_mem ha (inv_mem xx)) ?_).ge
          rw [GS.aiG_mul ha (inv_mem xx),GS.ajG_mul ha (inv_mem xx),GS.aiG_inv xx,GS.ajG_inv xx,
            ax.1,ax.2]
          omega
      · obtain ⟨a,ha,rfl,d⟩ := Uf_mem e
        have f : Uf (n+4) (lev (n+4) a*lev (n+4) (GS.x^2)) = 0 := by
          rcases Uf_01 (lev (n+4) a*lev (n+4) (GS.x^2)) with f | f
          · exact f
          · rw [← map_mul] at f
            have := (Uf_lev (mul_mem ha xx)).1 f
            rw [GS.aiG_mul ha xx,GS.ajG_mul ha xx,ax.1,ax.2] at this
            omega
        rw [e,f,add_zero]
        exact (Ei_lev (n := n+2) ha (by omega)).ge
  rw [Ex_add,s,Ex_Ei (n+2)] at b
  linarith

/-! ### The conditional mean of F ∗ F -/

/-- R = F ∗ F. -/
lemma Rz (m : ℕ) {g : Pn (m+4)} (hg : g ∈ Ga (m+4)) :
    Rn (m+4) [0] g = jo (Rn (m+3) []) (Rn (m+3) []) g := Rn_join [] [] hg
/-- F ∗ F vanishes unless d is divisible by 4. -/
lemma Rz_off {m : ℕ} {g : Pn (m+4)} (hg : g ∈ Ga (m+4)) (h : Uf (m+4) g = 0) : Rn (m+4) [0] g = 0 := by
  by_cases q : g ∈ Lk (m+4)
  · obtain ⟨p,hp,rfl⟩ := mem_Lg.1 q
    rw [Rz m hg,jo_J _ _ hp]
    obtain ⟨a,ha,rfl⟩ := La_lev hp
    by_contra c
    have c0 : fx (m+3) (lev (m+3) (sc0 a)) ≠ 0 := fun r => c (by
      show Rn (m+3) [] (lev (m+3) (sc0 a))*_ = 0
      unfold Rn; rw [Nv_nil,r,Nat.cast_zero,zero_mul])
    have c1 : fx (m+3) (lev (m+3) (sc1 a)) ≠ 0 := fun r => c (by
      show _*Rn (m+3) [] (lev (m+3) (sc1 a)) = 0
      unfold Rn; rw [Nv_nil (lev (m+3) (sc1 a)),r,Nat.cast_zero,mul_zero])
    obtain ⟨h0,i0,j0⟩ := fx_even' c0
    obtain ⟨h1,i1,j1⟩ := fx_even' c1
    obtain ⟨e0,e1,e2⟩ := sec_sums ha h0 h1
    have : (4:ℤ) ∣ aiG a-ajG a := by omega
    rw [← lev_sec _ ha,(Uf_lev ha).2 this] at h
    exact one_ne_zero h
  · exact Rn_V _ g hg q

/-- Averaging the second section over the commutator group. -/
lemma Rz_hat {m : ℕ} {g : Pn (m+4)} (hg : g ∈ Ga (m+4)) : hat (m+4) (Rn (m+4) [0]) g ≤ 16 := by
  have B : Bd (m+3) (Rn (m+3) []) 8 := by
    have := Rn_Bd m [] Adm.nil fun _ h => absurd h List.not_mem_nil
    norm_num at this; exact this
  have D := Df_pos (m+3)
  have key : ∀ z ∈ Ga (m+4), ∑ k ∈ Df (m+3), Rn (m+4) [0] (z*Jn (m+3) (1,k)) ≤
      #(Df (m+3))*(8*jo (Rn (m+3) []) (fun _ => 1) z) := fun z hz => by
    have G : ∀ k ∈ Df (m+3), Jn (m+3) (1,k) ∈ Dk (m+4) := fun k hk => Dk_J (mem_Df.1 hk)
    by_cases h : z ∈ Lk (m+4)
    · obtain ⟨⟨u,v⟩,hp,rfl⟩ := mem_Lg.1 h
      have e : ∀ k ∈ Df (m+3), Rn (m+4) [0] (Jn (m+3) (u,v)*Jn (m+3) (1,k)) =
          Rn (m+3) [] u*Rn (m+3) [] (v*k) := fun k hk => by
        rw [Rz m (mul_mem hz (Dk_Ga (G k hk))),← map_mul]
        have := jo_J (Rn (m+3) []) (Rn (m+3) []) (JD_La hp (one_mem _) (mem_Df.1 hk))
        rwa [mul_one] at this
      rw [sum_congr rfl e,← mul_sum,jo_J _ _ hp]
      calc _ ≤ Rn (m+3) [] u*(#(Df (m+3))*8) := mul_le_mul_of_nonneg_left
            (Bd_sum B (Gp.lam_fst (Gp.lam_swap hp))) (Rn_nonneg _ _)
        _ = _ := by ring
    · rw [jo_off _ _ h,sum_eq_zero fun k hk => ?_]
      · simp
      · exact Rn_V _ _ (mul_mem hz (Dk_Ga (G k hk))) fun q =>
          h ((Subgroup.mul_mem_cancel_right _ (Nk_Lk (Dk_Nk (G k hk)))).1 q)
  have a : ∑ k ∈ Df (m+3), hat (m+4) (fun z => Rn (m+4) [0] (z*Jn (m+3) (1,k))) g =
      #(Df (m+3))*hat (m+4) (Rn (m+4) [0]) g := by
    rw [sum_congr rfl fun k hk => ?_,sum_const,nsmul_eq_mul]
    unfold hat
    congr 1
    have hk' := Dk_Nk (Dk_J (mem_Df.1 hk))
    exact sum_nbij' (fun q => q*Jn (m+3) (1,k)) (fun q => q*(Jn (m+3) (1,k))⁻¹)
      (fun _ h => mem_Nf.2 (mul_mem (mem_Nf.1 h) hk'))
      (fun _ h => mem_Nf.2 (mul_mem (mem_Nf.1 h) (inv_mem hk'))) (fun _ _ => mul_inv_cancel_right _ _)
      (fun _ _ => inv_mul_cancel_right _ _) fun q _ => by
        show Rn (m+4) [0] (g*q*Jn (m+3) (1,k)) = Rn (m+4) [0] (g*(q*Jn (m+3) (1,k)))
        rw [mul_assoc]
  have b : ∑ k ∈ Df (m+3), hat (m+4) (fun z => Rn (m+4) [0] (z*Jn (m+3) (1,k))) g =
      hat (m+4) (fun z => ∑ k ∈ Df (m+3), Rn (m+4) [0] (z*Jn (m+3) (1,k))) g := by
    unfold hat; rw [← sum_div,sum_comm]
  have c := hat_mono hg key
  rw [← b,a] at c
  have d : hat (m+4) (fun z => #(Df (m+3))*(8*jo (Rn (m+3) []) (fun _ => 1) z)) g =
      #(Df (m+3))*(16*Ei (m+3) g) := by
    rw [hat_mul,hat_mul,hat_leftV (n := m+2) (Rn_V _) hg,mean_F']; ring
  rw [d] at c
  refine (le_of_mul_le_mul_left c D).trans ?_
  rcases Ei_01 g with e | e <;> rw [e] <;> norm_num

theorem Rz_two (m : ℕ) : Ex (m+4) (Rn (m+4) [0]) = 2 := by
  have h := theorem_L_a (m+2) [] Adm.nil (fun h => by
    generalize hq : ([]:List ℕ) = q at h
    cases h <;> simp at hq) (by simp)
  have : Ex (m+4) (Rn (m+4) [0]) = 2*Ex (m+3) (Rn (m+3) [])*Ex (m+3) (Rn (m+3) []) := by
    rw [Ex_congr fun g hg => Rz m hg]
    exact jo_fl (n := m+1) (Rn_V _) (Rn_Es _) (Rn_fl Adm.nil List.not_mem_nil)
  rw [this,h]; norm_num

/-- **The conditional mean of F ∗ F** is 16 where d ∈ 4ℤ, and 0 elsewhere. -/
theorem Rz_mean {m : ℕ} {g : Pn (m+4)} (hg : g ∈ Ga (m+4)) :
    hat (m+4) (Rn (m+4) [0]) g = 16*Uf (m+4) g := by
  have le : ∀ g ∈ Ga (m+4), hat (m+4) (Rn (m+4) [0]) g ≤ 16*Uf (m+4) g := fun g hg => by
    rcases Uf_01 g with e | e
    · rw [e,mul_zero]
      unfold hat
      rw [sum_eq_zero fun k hk => Rz_off (mul_mem hg (Nk_Ga (mem_Nf.1 hk)))
        ((Uf_coset (mem_Nf.1 hk)).trans e),zero_div]
    · rw [e,mul_one]; exact Rz_hat hg
  have E2 := Rz_two m
  have z : Ex (m+4) (fun g => 16*Uf (m+4) g-hat (m+4) (Rn (m+4) [0]) g) ≤ 0 := by
    rw [Ex_sub,Ex_mul,Ex_hat_one,E2]
    linarith [Uf_mean (n := m)]
  have p : ∑ g ∈ Gf (m+4), (16*Uf (m+4) g-hat (m+4) (Rn (m+4) [0]) g) ≤ 0 := by
    unfold Ex at z
    rw [div_le_iff₀ (Gf_pos _),zero_mul] at z; exact z
  have nn : ∀ g ∈ Gf (m+4), 0 ≤ 16*Uf (m+4) g-hat (m+4) (Rn (m+4) [0]) g := fun g hg =>
    sub_nonneg.2 (le g (mem_Gf.1 hg))
  have := (sum_eq_zero_iff_of_nonneg nn).1 (le_antisymm p (sum_nonneg nn)) g (mem_Gf.2 hg)
  linarith

/-- **Theorem L (c)**: for four marks with e₁ = e₃ = e₂ + 1, all at most n − 4, the mean is 16. -/
theorem theorem_L_c (m e : ℕ) : Ex (m+5+e) (Rn (m+5+e) [e+1,e,e+1]) = 16 := by
  have u := mean_up (n := m+4) [1,0,1] e
  have l : [1,0,1].map (·+e) = [e+1,e,e+1] := by simp [Nat.add_comm]
  rw [l] at u
  have J : ∀ g ∈ Ga (m+5), Rn (m+5) [1,0,1] g = jo (Rn (m+4) [0]) (Rn (m+4) [0]) g :=
    fun g hg => Rn_join [0] [0] hg
  rw [u,Ex_congr J,Ex_congr fun g _ => jo_congr (cut_eq (Rn_V (n := m+3) [0])) (fun _ _ => rfl) g,
    Ex_jo _ _ (cut_off _),Ex_congr (f' := fun g => 16*Rn (m+4) [0] g) fun g hg => ?_,Ex_mul,Rz_two]
  · norm_num
  · rw [← cut_eq (Rn_V (n := m+3) [0]) g hg,← hat_inv _ hg,Rz_mean (inv_mem hg)]
    rcases Uf_01 g with e | e
    · rw [Rz_off hg e]; ring
    · rw [Uf_inv e]; ring

/-- Both sections of an element of L are in 𝓔, or none is. -/
lemma Ei_pair {u v : Pn (n+2)} (h : (u,v) ∈ La (n+2)) : Ei (n+1) u = Ei (n+1) v := by
  have key : ∀ {u v : Pn (n+2)}, (u,v) ∈ La (n+2) → Ei (n+1) u = 1 → Ei (n+1) v = 1 := fun h e => by
    obtain ⟨a,ha,q⟩ := La_lev h
    obtain ⟨rfl,rfl⟩ := Prod.ext_iff.1 q
    have L : lev (n+2) (sc0 a) ∈ Lk (n+2) := by_contra fun r => by
      rw [Ei_off r] at e; exact zero_ne_one e
    have h0 := mem_H_lev.1 L
    have h1 := mem_H_lev.1 (La_Lk h L)
    rw [lev_sec _ h0] at e
    have s : lev (n+1) (sc0 (sc0 a)) ∈ Lk (n+1) := by_contra fun r => by
      rw [Ei_J' r] at e; exact zero_ne_one e
    have e0 := (sec_H h0 1).1 (mem_H_lev.1 s)
    obtain ⟨_,_,e2⟩ := sec_sums ha h0 h1
    exact Ei_lev h1 (by omega)
  rcases Ei_01 u with e | e
  · rcases Ei_01 v with f | f
    · rw [e,f]
    · have := key (Gp.lam_swap h) f
      rw [e] at this; exact absurd this zero_ne_one
  · rw [e,key h e]
/-- **Remark (one level deeper)**: at the last possible depth the doubled triple has mean 8. -/
theorem theorem_L_last (e : ℕ) : Ex (4+e) (Rn (4+e) [e+1,e,e+1]) = 8 := by
  have u := mean_up (n := 3) [1,0,1] e
  have l : [1,0,1].map (·+e) = [e+1,e,e+1] := by simp [Nat.add_comm]
  rw [l] at u
  have F : ∀ g ∈ Ga 2, Rn 2 [] g = 4*Ei 1 g := fun g hg => by
    unfold Rn
    rw [Nv_nil]
    rcases Ei_01 g with e | e
    · rw [fx_Ei hg e,e]; norm_num
    · rw [fx_two hg e,e]; norm_num
  have R : ∀ g ∈ Ga 3, Rn 3 [0] g = 4*jo (Rn 2 []) (fun _ => 1) g := fun g hg => by
    rw [show Rn 3 [0] g = jo (Rn 2 []) (Rn 2 []) g from Rn_join [] [] hg]
    by_cases h : g ∈ Lk 3
    · obtain ⟨⟨u,v⟩,hp,rfl⟩ := mem_Lg.1 h
      rw [jo_J _ _ hp,jo_J _ _ hp]
      show Rn 2 [] u*Rn 2 [] v = 4*(Rn 2 [] u*1)
      have hu := Gp.lam_fst hp
      have hv : v ∈ Ga 2 := Gp.lam_fst (Gp.lam_swap hp)
      rw [F u hu,F v hv,Ei_pair hp]
      rcases Ei_01 v with e | e <;> rw [e] <;> norm_num
    · rw [jo_off _ _ h,jo_off _ _ h,mul_zero]
  have M : Ex 3 (Rn 3 [0]) = 2 := by
    rw [show Ex 3 (Rn 3 [0]) = 2*Ex 2 (Rn 2 [])*Ex 2 (Rn 2 []) by
      rw [Ex_congr fun g hg => show Rn 3 [0] g = jo (Rn 2 []) (Rn 2 []) g from Rn_join [] [] hg]
      exact jo_fl (n := 0) (Rn_V _) (Rn_Es _) (Rn_fl Adm.nil List.not_mem_nil),mean_F' 1]
    norm_num
  have f : Fl 1 (Rn 3 [0]) := fun g hg => by
    rw [hat_congr hg R,hat_mul,hat_leftV (n := 1) (Rn_V _) hg,mean_F' 1,M]; ring
  have J : ∀ g ∈ Ga 4, Rn 4 [1,0,1] g = jo (Rn 3 [0]) (Rn 3 [0]) g :=
    fun g hg => Rn_join [0] [0] hg
  rw [u,Ex_congr J]
  rw [jo_fl (n := 1) (Rn_V _) (Rn_Es _) f,M]; norm_num

#print axioms theorem_L_c
#print axioms theorem_L_last
end Kol.Rg
