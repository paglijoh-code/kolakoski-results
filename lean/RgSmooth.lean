import RgComm

/-!
# structure/decoding-group-random-elements, §6: Lemma 5 (joint smoothing)

Here q = 0, so h_n = Pr(F_n > 0) and Φ_n is the conditional mean of the indicator of F_n > 0.
-/

namespace Kol.Rg
open Finset
open Kol.Fx

variable {n : ℕ}

/-- The indicator of F_n > 0. -/
lemma wf_zero (g : Pn n) : wf n 0 g = if 0 < fx n g then 1 else 0 := by
  unfold wf qf
  split_ifs with h
  · rw [zero_pow h.ne',sub_zero]
  · rw [Nat.eq_zero_of_not_pos h,pow_zero,sub_self]
lemma wz_01 (g : Pn n) : 0 ≤ wf n 0 g ∧ wf n 0 g ≤ 1 := by rw [wf_zero]; split_ifs <;> norm_num

open Classical in
/-- L_n and K_n as finite sets. -/
noncomputable def Ll (n : ℕ) : Finset (Pn n) := univ.filter (· ∈ Lk n)
open Classical in
noncomputable def Kf (n : ℕ) : Finset (Pn n) := univ.filter (· ∈ Kk n)
lemma mem_Ll {g : Pn n} : g ∈ Ll n ↔ g ∈ Lk n := by unfold Ll; simp
lemma mem_Kf {g : Pn n} : g ∈ Kf n ↔ g ∈ Kk n := by unfold Kf; simp
lemma Ll_pos (n : ℕ) : (0:ℝ) < #(Ll n) := Nat.cast_pos.2 (card_pos.2 ⟨1,mem_Ll.2 (one_mem _)⟩)
lemma Kf_pos (n : ℕ) : (0:ℝ) < #(Kf n) := Nat.cast_pos.2 (card_pos.2 ⟨1,mem_Kf.2 (one_mem _)⟩)
/-- L has index 2. -/
lemma card_Ll (n : ℕ) : (#(Gf (n+1)):ℝ) = 2*#(Ll (n+1)) := by
  classical
  have a := Ex_cut n
  have e : ∑ g ∈ Gf (n+1), cut (fun _ => (1:ℝ)) g = #(Ll (n+1)) := by
    rw [← sum_filter_add_sum_filter_not _ (· ∈ Lk (n+1)),
      sum_congr rfl fun g hg => cut_in _ (mem_filter.1 hg).2,
      sum_congr (rfl : filter (fun g => g ∉ Lk (n+1)) (Gf (n+1)) = _) fun g hg =>
        cut_off (fun _ => (1:ℝ)) g (mem_filter.1 hg).2,sum_const,sum_const,smul_zero,add_zero,
      nsmul_eq_mul,mul_one]
    congr 2
    ext g
    rw [mem_filter,mem_Ll,mem_Gf]
    exact ⟨fun h => h.2,fun h => ⟨Gp.Lg_le h,h⟩⟩
  unfold Ex at a
  rw [e] at a
  have := Gf_pos (n+1)
  field_simp at a
  linarith

/-- Summing over a coset of L. -/
lemma sum_one (a : Pn (n+1)) (ha : a ∈ Ga (n+1)) :
    ∑ r ∈ Ll (n+1), wf (n+1) 0 (a*r) ≤ 2*hh (n+1) 0*#(Ll (n+1)) := by
  classical
  have e : ∑ g ∈ Gf (n+1), wf (n+1) 0 g = 2*hh (n+1) 0*#(Ll (n+1)) := by
    unfold hh Ex
    rw [mul_right_comm,← card_Ll]
    field_simp [(Gf_pos (n+1)).ne']
  rw [← e,← sum_image (f := wf (n+1) 0) (g := fun r => a*r) fun x _ y _ h => mul_left_cancel h]
  refine sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun g _ _ => (wz_01 g).1
  obtain ⟨r,hr,rfl⟩ := mem_image.1 hz
  exact mem_Gf.2 (mul_mem ha (Gp.Lg_le (mem_Ll.1 hr)))
lemma sum_inv (f : Pn n → ℝ) : ∑ r ∈ Ll n, f r⁻¹ = ∑ r ∈ Ll n, f r :=
  sum_nbij' (fun r => r⁻¹) (fun r => r⁻¹) (fun _ h => mem_Ll.2 (inv_mem (mem_Ll.1 h)))
    (fun _ h => mem_Ll.2 (inv_mem (mem_Ll.1 h))) (fun _ _ => inv_inv _) (fun _ _ => inv_inv _)
    fun _ _ => rfl

lemma wz_J {p : Pn n×Pn n} : wf (n+1) 0 (Jn n p) ≤ wf n 0 p.1+wf n 0 p.2 := by
  have a := wz_01 p.1
  have b := wz_01 p.2
  have : wf (n+1) 0 (Jn n p) = wf n 0 p.1+wf n 0 p.2-wf n 0 p.1*wf n 0 p.2 := by
    unfold wf qf; rw [fx_J,pow_add]; ring
  rw [this]
  linarith [mul_nonneg a.1 b.1]

lemma sum_two {u : Pn (n+2)} (hu : u ∈ Ga (n+2)) :
    ∑ r ∈ Ll (n+1), wf (n+2) 0 (u*Jn (n+1) (r,r⁻¹)) ≤ 4*hh (n+1) 0*#(Ll (n+1)) := by
  by_cases h : u ∈ Lk (n+2)
  · obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_Lg.1 h
    have gb : b ∈ Ga (n+1) := Gp.lam_fst (Gp.lam_swap hp)
    have s1 := sum_one a (Gp.lam_fst hp)
    have s2 := sum_one b gb
    rw [← sum_inv] at s2
    calc _ ≤ ∑ r ∈ Ll (n+1), (wf (n+1) 0 (a*r)+wf (n+1) 0 (b*r⁻¹)) := sum_le_sum fun r _ => by
          rw [← map_mul]; exact wz_J
      _ ≤ _ := by rw [sum_add_distrib]; linarith
  · rw [sum_eq_zero fun r hr => ?_]
    · have := hh_nonneg le_rfl zero_le_one (n+1)
      have := Ll_pos (n+1)
      positivity
    · have k : Jn (n+1) (r,r⁻¹) ∈ Lk (n+2) := J_L (inv_La (mem_Ll.1 hr))
      exact wf_off 0 (mul_mem hu (Gp.Lg_le k)) fun q => h ((Subgroup.mul_mem_cancel_right _ k).1 q)
lemma sum_two' {u : Pn (n+2)} (hu : u ∈ Ga (n+2)) :
    ∑ r ∈ Ll (n+1), wf (n+2) 0 (u*Jn (n+1) (r⁻¹,r)) ≤ 4*hh (n+1) 0*#(Ll (n+1)) := by
  rw [← sum_inv]
  simpa only [inv_inv] using sum_two hu
/-- Summing over the elements J(J(r,r⁻¹),J(r⁻¹,r)). -/
lemma sum_four {w : Pn (n+3)} (hw : w ∈ Ga (n+3)) :
    ∑ r ∈ Ll (n+1), wf (n+3) 0 (w*qd r) ≤ 8*hh (n+1) 0*#(Ll (n+1)) := by
  by_cases h : w ∈ Lk (n+3)
  · obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_Lg.1 h
    have gb : b ∈ Ga (n+2) := Gp.lam_fst (Gp.lam_swap hp)
    have s1 := sum_two (Gp.lam_fst hp)
    have s2 := sum_two' gb
    calc _ ≤ ∑ r ∈ Ll (n+1), (wf (n+2) 0 (a*Jn (n+1) (r,r⁻¹))+wf (n+2) 0 (b*Jn (n+1) (r⁻¹,r))) :=
          sum_le_sum fun r _ => by
            unfold qd
            rw [← map_mul]; exact wz_J
      _ ≤ _ := by rw [sum_add_distrib]; linarith
  · rw [sum_eq_zero fun r hr => ?_]
    · have := hh_nonneg le_rfl zero_le_one (n+1)
      have := Ll_pos (n+1)
      positivity
    · have k : qd r ∈ Lk (n+3) := Nk_Lk (Kk_Nk (qd_Kk (mem_Ll.1 hr)))
      exact wf_off 0 (mul_mem hw (Gp.Lg_le k)) fun q => h ((Subgroup.mul_mem_cancel_right _ k).1 q)

lemma sum_K (f : Pn n → ℝ) {k : Pn n} (hk : k ∈ Kk n) : ∑ g ∈ Kf n, f (g*k) = ∑ g ∈ Kf n, f g :=
  sum_nbij' (fun g => g*k) (fun g => g*k⁻¹) (fun _ h => mem_Kf.2 (mul_mem (mem_Kf.1 h) hk))
    (fun _ h => mem_Kf.2 (mul_mem (mem_Kf.1 h) (inv_mem hk))) (fun _ _ => mul_inv_cancel_right _ _)
    (fun _ _ => inv_mul_cancel_right _ _) fun _ _ => rfl

/-- **Lemma 5(a)**: given the coset vK (that is, given χ and d), F_{n+3} > 0 has probability at most
8h_{n+1}. -/
theorem five_a {v : Pn (n+3)} (hv : v ∈ Ga (n+3)) :
    (∑ k ∈ Kf (n+3), wf (n+3) 0 (v*k))/#(Kf (n+3)) ≤ 8*hh (n+1) 0 := by
  rw [div_le_iff₀ (Kf_pos _)]
  have a : ∑ r ∈ Ll (n+1), ∑ k ∈ Kf (n+3), wf (n+3) 0 (v*(k*qd r)) =
      #(Ll (n+1))*∑ k ∈ Kf (n+3), wf (n+3) 0 (v*k) := by
    rw [sum_congr rfl fun r hr => sum_K (fun g => wf (n+3) 0 (v*g)) (qd_Kk (mem_Ll.1 hr)),sum_const,
      nsmul_eq_mul]
  have b : ∑ r ∈ Ll (n+1), ∑ k ∈ Kf (n+3), wf (n+3) 0 (v*(k*qd r)) ≤
      ∑ k ∈ Kf (n+3), 8*hh (n+1) 0*#(Ll (n+1)) := by
    rw [sum_comm]
    refine sum_le_sum fun k hk => ?_
    have := sum_four (mul_mem hv (Gp.Lg_le (Nk_Lk (Kk_Nk (mem_Kf.1 hk)))))
    simpa only [mul_assoc] using this
  rw [a,sum_const,nsmul_eq_mul] at b
  refine le_of_mul_le_mul_left (b.trans_eq ?_) (Ll_pos (n+1))
  ring

/-- The overlap term g_j. -/
noncomputable def gv (n : ℕ) (w : Pn (n+1)) : ℝ := hat (n+1) (jo (wf n 0) (wf n 0)) w

/-- **Lemma 5(b)**: Φ_{j+1} = 4h_j·1_𝓔 − g_j, j = n + 3. -/
theorem five_b {w : Pn (n+4)} (hw : w ∈ Ga (n+4)) :
    Ph (n+4) 0 w = 4*hh (n+3) 0*Ei (n+3) w-gv (n+3) w := by
  have a := hat_leftV (wf_V (n := n+2) 0) hw
  have b := hat_rightV (wf_V (n := n+2) 0) hw
  unfold Ph gv
  rw [hat_congr hw fun g hg => wf_jo 0 hg,hat_sub,hat_add,a,b]
  unfold hh; ring
lemma gv_nonneg {w : Pn (n+1)} (hw : w ∈ Ga (n+1)) : 0 ≤ gv n w :=
  hat_nonneg hw fun g _ => jo_nonneg (fun g _ => (wz_01 g).1) (fun g _ => (wz_01 g).1) g
/-- **Lemma 5(b)**: 0 ≤ g_j ≤ 16h_{j−2}h_j·1_𝓔. -/
theorem five_b_le {w : Pn (n+4)} (hw : w ∈ Ga (n+4)) :
    gv (n+3) w ≤ 16*hh (n+1) 0*hh (n+3) 0*Ei (n+3) w := by
  have b := hat_leftV (wf_V (n := n+2) 0) hw
  have key : ∀ z ∈ Ga (n+4), ∑ k ∈ Kf (n+3), jo (wf (n+3) 0) (wf (n+3) 0) (z*Jn (n+3) (1,k)) ≤
      #(Kf (n+3))*(8*hh (n+1) 0*jo (wf (n+3) 0) (fun _ => 1) z) := fun z hz => by
    by_cases h : z ∈ Lk (n+4)
    · obtain ⟨⟨u,v⟩,hp,rfl⟩ := mem_Lg.1 h
      have gb : v ∈ Ga (n+3) := Gp.lam_fst (Gp.lam_swap hp)
      have s := five_a gb
      rw [div_le_iff₀ (Kf_pos _)] at s
      have e : ∀ k ∈ Kf (n+3), jo (wf (n+3) 0) (wf (n+3) 0) (Jn (n+3) (u,v)*Jn (n+3) (1,k)) =
          wf (n+3) 0 u*wf (n+3) 0 (v*k) := fun k hk => by
        have m : (u*1,v*k) ∈ La (n+3) := mul_mem hp (mem_Nk.1 (Kk_Nk (mem_Kf.1 hk)))
        rw [← map_mul,Prod.mk_mul_mk,jo_J _ _ m,mul_one]
      rw [sum_congr rfl e,← mul_sum,jo_J _ _ hp]
      calc _ ≤ wf (n+3) 0 u*(8*hh (n+1) 0*#(Kf (n+3))) := mul_le_mul_of_nonneg_left s (wz_01 u).1
        _ = _ := by ring
    · rw [jo_off _ _ h,sum_eq_zero fun k hk => ?_]
      · norm_num
      · exact jo_off _ _ fun q => h ((Subgroup.mul_mem_cancel_right _
          (J_L (mem_Nk.1 (Kk_Nk (mem_Kf.1 hk))))).1 q)
  have s : #(Kf (n+3))*gv (n+3) w ≤
      #(Kf (n+3))*(8*hh (n+1) 0*hat (n+4) (jo (wf (n+3) 0) fun _ => 1) w) := by
    have e : #(Kf (n+3))*gv (n+3) w = hat (n+4) (fun z => ∑ k ∈ Kf (n+3),
        jo (wf (n+3) 0) (wf (n+3) 0) (z*Jn (n+3) (1,k))) w := by
      have c : ∀ k ∈ Kf (n+3), ∑ m ∈ Nf (n+4), jo (wf (n+3) 0) (wf (n+3) 0) (w*m*Jn (n+3) (1,k)) =
          ∑ m ∈ Nf (n+4), jo (wf (n+3) 0) (wf (n+3) 0) (w*m) := fun k hk => by
        have q : Jn (n+3) (1,k) ∈ Nk (n+4) := mem_Kf.1 hk
        exact sum_nbij' (fun m => m*Jn (n+3) (1,k)) (fun m => m*(Jn (n+3) (1,k))⁻¹)
          (fun _ h => mem_Nf.2 (mul_mem (mem_Nf.1 h) q))
          (fun _ h => mem_Nf.2 (mul_mem (mem_Nf.1 h) (inv_mem q)))
          (fun _ _ => mul_inv_cancel_right _ _) (fun _ _ => inv_mul_cancel_right _ _)
          fun _ _ => by rw [mul_assoc]
      unfold gv hat
      rw [sum_comm,sum_congr rfl c,sum_const,nsmul_eq_mul,mul_div_assoc]
    rw [e]
    refine (hat_mono hw key).trans_eq ?_
    rw [hat_mul,hat_mul]
  have t := le_of_mul_le_mul_left s (Kf_pos _)
  rw [b] at t
  refine t.trans_eq ?_
  unfold hh; ring

/-- **Lemma 5(c)**: h_{j+1} − h_{j+2} = 2h_{j+1}² + O(h_{j+1}⁴), with explicit bounds; j = n + 3. -/
theorem five_c (n : ℕ) : 0 ≤ hh (n+4) 0-hh (n+5) 0-2*hh (n+4) 0^2 ∧
    hh (n+4) 0-hh (n+5) 0-2*hh (n+4) 0^2 ≤ 32*hh (n+1) 0^2*hh (n+3) 0^2 := by
  have p0 := hh_nonneg (q := 0) le_rfl zero_le_one
  refine ⟨sub_nonneg.2 (four_a le_rfl zero_le_one (n+2)).1,?_⟩
  have s := hh_step (n+3) 0
  have a := p0 (n+1)
  have b := p0 (n+3)
  have m : Ex (n+4) (Ph (n+4) 0) = hh (n+4) 0 := Ex_Ph _
  have up : hh (n+4) 0 ≤ hh (n+3) 0 := by
    rw [← m]
    calc _ ≤ Ex (n+4) fun g => 4*hh (n+3) 0*Ei (n+3) g :=
          Ex_mono fun g hg => Ph_le le_rfl zero_le_one hg
      _ = _ := by rw [Ex_mul,Ex_Ei]; ring
  have lo : hh (n+3) 0-4*hh (n+1) 0*hh (n+3) 0 ≤ hh (n+4) 0 := by
    rw [← m]
    calc _ = Ex (n+4) fun g => (4*hh (n+3) 0-16*hh (n+1) 0*hh (n+3) 0)*Ei (n+3) g := by
          rw [Ex_mul,Ex_Ei]; ring
      _ ≤ _ := Ex_mono fun g hg => by
          have := five_b_le hg
          have e := five_b hg
          rw [e]; linarith
  have v : Ex (n+4) (fun g => (Ph (n+4) 0 g-4*hh (n+4) 0*Ei (n+3) g)^2) ≤
      Ex (n+4) fun g => (16*hh (n+1) 0*hh (n+3) 0)^2*Ei (n+3) g := Ex_mono fun g hg => by
    have l := five_b_le hg
    have l' := gv_nonneg hg
    rw [five_b hg]
    rcases Ei_01 g with e | e
    · rw [e] at l ⊢
      have : gv (n+3) g = 0 := le_antisymm (by linarith) l'
      rw [this]; norm_num
    · rw [e] at l ⊢
      rw [mul_one,mul_one,mul_one]
      refine sq_le_sq' ?_ ?_ <;> linarith
  rw [Ex_congr (f' := fun g => Ph (n+4) 0 g^2-8*hh (n+4) 0*Ph (n+4) 0 g+16*hh (n+4) 0^2*Ei (n+3) g)
    fun g hg => by
      rcases Ei_01 g with e | e
      · rw [Ph_off le_rfl zero_le_one hg e,e]; ring
      · rw [e]; ring,Ex_add,Ex_sub,Ex_mul,Ex_mul,Ex_mul,Ex_Ei,
    show Ex (n+4) (fun g => Ph (n+4) 0 g) = _ from m] at v
  rw [show hh (n+5) 0 = _ from s]
  nlinarith

#print axioms five_c
end Kol.Rg
