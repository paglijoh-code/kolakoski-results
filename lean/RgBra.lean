import RgFlat
import RgSmooth

/-!
# structure/decoding-group-random-elements, §9.2: Theorem L (b)

The bound on the conditional mean ‖[R]‖ of the note is used here for the means over the cosets of the
commutator group of L_n. A join costs the product of the bounds, one lift a factor 2, and two or more
lifts together also only a factor 2.
-/

namespace Kol.Rg
open Finset
open Kol.Fx

variable {n : ℕ}

/-- **All J(J(r,r⁻¹),J(r⁻¹,r)) are products of commutators of L.** -/
theorem qd_Dk {r : Pn n} (hr : r ∈ Lk n) : qd r ∈ Dk (n+2) := by
  have X : Jn n (xe n,(xe n)⁻¹) = (xe (n+1))⁻¹*ye (n+1) := by
    show _ = ((aa (n+1))⁻¹*bb (n+1))⁻¹*(bb (n+1)*(aa (n+1))⁻¹)
    rw [← Jx,← Jy,← map_inv,← map_mul]
    congr 1
  have Y : Jn n (ye n,(ye n)⁻¹) = ye (n+1)*(xe (n+1))⁻¹ := by
    show _ = (bb (n+1)*(aa (n+1))⁻¹)*((aa (n+1))⁻¹*bb (n+1))⁻¹
    rw [← Jx,← Jy,← map_inv,← map_mul]
    congr 1
  have i : ∀ u : Pn n, Jn n (u⁻¹,u) = (Jn n (u,u⁻¹))⁻¹ := fun u => by
    rw [← map_inv]; congr 1
  have X' : Jn (n+1) (xe (n+1),(xe (n+1))⁻¹) = (xe (n+2))⁻¹*ye (n+2) := by
    show _ = ((aa (n+2))⁻¹*bb (n+2))⁻¹*(bb (n+2)*(aa (n+2))⁻¹)
    rw [← Jx,← Jy,← map_inv,← map_mul]
    congr 1
  have Y' : Jn (n+1) (ye (n+1),(ye (n+1))⁻¹) = ye (n+2)*(xe (n+2))⁻¹ := by
    show _ = (bb (n+2)*(aa (n+2))⁻¹)*((aa (n+2))⁻¹*bb (n+2))⁻¹
    rw [← Jx,← Jy,← map_inv,← map_mul]
    congr 1
  have xm := xe_L (n := n+1)
  have ym := ye_L (n := n+1)
  have xm' := xe_L (n := n+2)
  have ym' := ye_L (n := n+2)
  induction hr using Subgroup.closure_induction with
  | mem r hr =>
    rcases hr with rfl | rfl
    · show Jn (n+1) (Jn n (xe n,(xe n)⁻¹),Jn n ((xe n)⁻¹,xe n)) ∈ _
      rw [i,X]
      have a := Dk_J (comm_mem (inv_mem ym) xm)
      have b : ((xe (n+2))⁻¹*ye (n+2))⁻¹*(ye (n+2)*(xe (n+2))⁻¹) ∈ Dk (n+2) :=
        comm_mem (inv_mem xm') ym'
      have c := mul_mem (mul_mem b (one_mem _)) (Dk_J (comm_mem xm (inv_mem ym)))
      rw [mul_one,← X',← Y',← map_inv,← map_mul,← map_mul] at c
      convert c using 2
      refine Prod.ext ?_ ?_
      · show (xe (n+1))⁻¹*ye (n+1) = (xe (n+1))⁻¹*ye (n+1)*1
        group
      · show ((xe (n+1))⁻¹*ye (n+1))⁻¹ =
          (xe (n+1))⁻¹⁻¹*(ye (n+1))⁻¹*((xe (n+1)*(ye (n+1))⁻¹)⁻¹*((ye (n+1))⁻¹*xe (n+1)))
        group
    · show Jn (n+1) (Jn n (ye n,(ye n)⁻¹),Jn n ((ye n)⁻¹,ye n)) ∈ _
      rw [i,Y]
      have b : (ye (n+2)*(xe (n+2))⁻¹)*((xe (n+2))⁻¹*ye (n+2))⁻¹ ∈ Dk (n+2) := by
        have := Dk_conj (Gp.Lg_le (mul_mem ym' (inv_mem xm'))) (comm_mem (inv_mem xm') ym')
        rwa [show ye (n+2)*(xe (n+2))⁻¹*(((xe (n+2))⁻¹*ye (n+2))⁻¹*(ye (n+2)*(xe (n+2))⁻¹))*
          (ye (n+2)*(xe (n+2))⁻¹)⁻¹ = (ye (n+2)*(xe (n+2))⁻¹)*((xe (n+2))⁻¹*ye (n+2))⁻¹ by group] at this
      have c := mul_mem b (Dk_J (comm_mem (inv_mem ym) xm))
      rw [← X',← Y',← map_inv,← map_mul,← map_mul] at c
      convert c using 2
      refine Prod.ext ?_ ?_
      · show ye (n+1)*(xe (n+1))⁻¹ = ye (n+1)*(xe (n+1))⁻¹*1
        group
      · show (ye (n+1)*(xe (n+1))⁻¹)⁻¹ =
          (ye (n+1))⁻¹*(xe (n+1))⁻¹⁻¹*(((ye (n+1))⁻¹*xe (n+1))⁻¹*(xe (n+1)*(ye (n+1))⁻¹))
        group
  | one =>
    have : qd (1 : Pn n) = 1 := by
      unfold qd
      rw [inv_one,show ((1:Pn n),(1:Pn n)) = 1 from rfl,map_one]; exact map_one _
    rw [this]; exact one_mem _
  | mul u v hu hv iu iv =>
    have w := comm_mem (inv_mem hu) (inv_mem hv)
    have c := mul_mem (mul_mem iu iv) (Dk_JJ (Dk_J w) (Dk_J' w))
    unfold qd at c ⊢
    rw [← map_mul,← map_mul] at c
    convert c using 2
    refine Prod.ext ?_ ?_
    · show Jn n (u*v,(u*v)⁻¹) = Jn n (u,u⁻¹)*Jn n (v,v⁻¹)*Jn n (1,_)
      rw [← map_mul,← map_mul]
      congr 1
      exact Prod.ext (mul_one _).symm (by
        show (u*v)⁻¹ = u⁻¹*v⁻¹*((u⁻¹*v⁻¹)⁻¹*(v⁻¹*u⁻¹)); group)
    · show Jn n ((u*v)⁻¹,u*v) = Jn n (u⁻¹,u)*Jn n (v⁻¹,v)*Jn n (_,1)
      rw [← map_mul,← map_mul]
      congr 1
      exact Prod.ext (by show (u*v)⁻¹ = u⁻¹*v⁻¹*((u⁻¹*v⁻¹)⁻¹*(v⁻¹*u⁻¹)); group) (mul_one _).symm
  | inv u hu iu =>
    have := inv_mem iu
    unfold qd at this ⊢
    rw [← map_inv] at this
    convert this using 2
    refine Prod.ext ?_ ?_
    · show Jn n (u⁻¹,u⁻¹⁻¹) = (Jn n (u,u⁻¹))⁻¹
      rw [← map_inv]; rfl
    · show Jn n (u⁻¹⁻¹,u⁻¹) = (Jn n (u⁻¹,u))⁻¹
      rw [← map_inv]; rfl

open Classical in
noncomputable def Df (n : ℕ) : Finset (Pn n) := univ.filter (· ∈ Dk n)
lemma mem_Df {g : Pn n} : g ∈ Df n ↔ g ∈ Dk n := by unfold Df; simp
lemma Df_pos (n : ℕ) : (0:ℝ) < #(Df n) := Nat.cast_pos.2 (card_pos.2 ⟨1,mem_Df.2 (one_mem _)⟩)
lemma Dk_Ga {g : Pn n} (h : g ∈ Dk n) : g ∈ Ga n := Nk_Ga (Dk_Nk h)

/-- The mean over the coset g·[L_n,L_n]. -/
noncomputable def br (n : ℕ) (R : Pn n → ℝ) (g : Pn n) : ℝ := (∑ d ∈ Df n, R (g*d))/#(Df n)
/-- All these means are at most C. -/
def Bd (n : ℕ) (R : Pn n → ℝ) (C : ℝ) : Prop := ∀ g ∈ Ga n, br n R g ≤ C

lemma Bd_sum {R : Pn n → ℝ} {C : ℝ} (h : Bd n R C) {g : Pn n} (hg : g ∈ Ga n) :
    ∑ d ∈ Df n, R (g*d) ≤ #(Df n)*C := by
  have := h g hg
  unfold br at this
  rwa [div_le_iff₀ (Df_pos n),mul_comm] at this
lemma Bd_congr {R R' : Pn n → ℝ} {C : ℝ} (h : Bd n R C) (e : ∀ g ∈ Ga n, R' g = R g) : Bd n R' C :=
  fun g hg => by
    unfold br
    rw [sum_congr rfl fun d hd => e _ (mul_mem hg (Dk_Ga (mem_Df.1 hd)))]
    exact h g hg
lemma sum_D (f : Pn n → ℝ) {k : Pn n} (hk : k ∈ Dk n) : ∑ g ∈ Df n, f (g*k) = ∑ g ∈ Df n, f g :=
  sum_nbij' (fun g => g*k) (fun g => g*k⁻¹) (fun _ h => mem_Df.2 (mul_mem (mem_Df.1 h) hk))
    (fun _ h => mem_Df.2 (mul_mem (mem_Df.1 h) (inv_mem hk))) (fun _ _ => mul_inv_cancel_right _ _)
    (fun _ _ => inv_mul_cancel_right _ _) fun _ _ => rfl

/-- It is enough to average over a family in the commutator group. -/
lemma Bd_of {ι : Type*} (I : Finset ι) (hI : (0:ℝ) < #I) (c : ι → Pn n) (hc : ∀ i ∈ I, c i ∈ Dk n)
    {f : Pn n → ℝ} {C : ℝ} (h : ∀ z ∈ Ga n, ∑ i ∈ I, f (z*c i) ≤ #I*C) : Bd n f C := fun v hv => by
  unfold br
  rw [div_le_iff₀ (Df_pos _)]
  have a : ∑ i ∈ I, ∑ k ∈ Df n, f (v*(k*c i)) = #I*∑ k ∈ Df n, f (v*k) := by
    rw [sum_congr rfl fun i hi => sum_D (fun g => f (v*g)) (hc i hi),sum_const,nsmul_eq_mul]
  have b : ∑ i ∈ I, ∑ k ∈ Df n, f (v*(k*c i)) ≤ ∑ k ∈ Df n, #I*C := by
    rw [sum_comm]
    refine sum_le_sum fun k hk => ?_
    have := h _ (mul_mem hv (Dk_Ga (mem_Df.1 hk)))
    simpa only [mul_assoc] using this
  rw [a,sum_const,nsmul_eq_mul] at b
  refine le_of_mul_le_mul_left (b.trans_eq ?_) hI
  ring

lemma Df_two : (#(Df n ×ˢ Df n):ℝ) = #(Df n)*#(Df n) := by rw [card_product]; push_cast; rfl
lemma JD_La {u v a b : Pn n} (h : (u,v) ∈ La n) (ha : a ∈ Dk n) (hb : b ∈ Dk n) :
    (u*a,v*b) ∈ La n := by
  have := mul_mem (J_L h) (Nk_Lk (Dk_Nk (Dk_JJ ha hb)))
  rw [← map_mul] at this
  obtain ⟨p,hp,e⟩ := mem_Lg.1 this
  rw [Jn_inj n e] at hp
  exact hp

/-- **Joins**: the bound is the product of the bounds. -/
theorem Bd_jo {R S : Pn n → ℝ} {C C' : ℝ} (hS : ∀ g, 0 ≤ S g) (h0 : 0 ≤ C)
    (h0' : 0 ≤ C') (h : Bd n R C) (h' : Bd n S C') : Bd (n+1) (jo R S) (C*C') := by
  have D := Df_pos n
  refine Bd_of (Df n ×ˢ Df n) (by rw [Df_two]; positivity) (fun p => Jn n p)
    (fun p hp => Dk_JJ (mem_Df.1 (mem_product.1 hp).1) (mem_Df.1 (mem_product.1 hp).2)) fun z hz => ?_
  rw [Df_two]
  by_cases q : z ∈ Lk (n+1)
  · obtain ⟨⟨u,v⟩,hp,rfl⟩ := mem_Lg.1 q
    have e : ∀ p ∈ Df n ×ˢ Df n, jo R S (Jn n (u,v)*Jn n p) = R (u*p.1)*S (v*p.2) := fun p hp' => by
      rw [← map_mul]
      exact jo_J R S (JD_La hp (mem_Df.1 (mem_product.1 hp').1) (mem_Df.1 (mem_product.1 hp').2))
    rw [sum_congr rfl e,sum_product]
    show ∑ x ∈ Df n, ∑ y ∈ Df n, R (u*x)*S (v*y) ≤ _
    rw [← sum_mul_sum]
    calc _ ≤ (#(Df n)*C)*(#(Df n)*C') := mul_le_mul (Bd_sum h (Gp.lam_fst hp))
          (Bd_sum h' (Gp.lam_fst (Gp.lam_swap hp))) (sum_nonneg fun _ _ => hS _) (by positivity)
      _ = _ := by ring
  · rw [sum_eq_zero fun p hp => jo_off _ _ fun r => q ((Subgroup.mul_mem_cancel_right _
      (Nk_Lk (Dk_Nk (Dk_JJ (mem_Df.1 (mem_product.1 hp).1) (mem_Df.1 (mem_product.1 hp).2))))).1 r)]
    positivity

lemma Li_J (R : Pn n → ℝ) {p : Pn n×Pn n} (h : p ∈ La n) : Li R (Jn n p) = R p.1+R p.2 := by
  unfold Li; rw [jo_J _ _ h,jo_J _ _ h]; ring
lemma Li_off (R : Pn n → ℝ) {w : Pn (n+1)} (h : w ∉ Lk (n+1)) : Li R w = 0 := by
  unfold Li; rw [jo_off _ _ h,jo_off _ _ h,add_zero]

/-- **One lift** costs a factor 2. -/
theorem Bd_Li {R : Pn n → ℝ} {C : ℝ} (h0 : 0 ≤ C) (h : Bd n R C) : Bd (n+1) (Li R) (2*C) := by
  have D := Df_pos n
  refine Bd_of (Df n ×ˢ Df n) (by rw [Df_two]; positivity) (fun p => Jn n p)
    (fun p hp => Dk_JJ (mem_Df.1 (mem_product.1 hp).1) (mem_Df.1 (mem_product.1 hp).2)) fun z hz => ?_
  rw [Df_two]
  by_cases q : z ∈ Lk (n+1)
  · obtain ⟨⟨u,v⟩,hp,rfl⟩ := mem_Lg.1 q
    have e : ∀ p ∈ Df n ×ˢ Df n, Li R (Jn n (u,v)*Jn n p) = R (u*p.1)+R (v*p.2) := fun p hp' => by
      rw [← map_mul]
      exact Li_J R (JD_La hp (mem_Df.1 (mem_product.1 hp').1) (mem_Df.1 (mem_product.1 hp').2))
    rw [sum_congr rfl e,sum_product]
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul]
    rw [← mul_sum]
    have a : #(Df n)*∑ d ∈ Df n, R (u*d) ≤ #(Df n)*(#(Df n)*C) :=
      mul_le_mul_of_nonneg_left (Bd_sum h (Gp.lam_fst hp)) D.le
    have b : #(Df n)*∑ d ∈ Df n, R (v*d) ≤ #(Df n)*(#(Df n)*C) :=
      mul_le_mul_of_nonneg_left (Bd_sum h (Gp.lam_fst (Gp.lam_swap hp))) D.le
    linarith
  · rw [sum_eq_zero fun p hp => Li_off _ fun r => q ((Subgroup.mul_mem_cancel_right _
      (Nk_Lk (Dk_Nk (Dk_JJ (mem_Df.1 (mem_product.1 hp).1) (mem_Df.1 (mem_product.1 hp).2))))).1 r)]
    positivity

/-! ### Two lifts -/

lemma L_one {R : Pn (n+1) → ℝ} (hR : ∀ g, 0 ≤ R g) {a : Pn (n+1)} (ha : a ∈ Ga (n+1)) :
    ∑ r ∈ Ll (n+1), R (a*r) ≤ 2*Ex (n+1) R*#(Ll (n+1)) := by
  classical
  have e : ∑ g ∈ Gf (n+1), R g = 2*Ex (n+1) R*#(Ll (n+1)) := by
    unfold Ex
    rw [mul_right_comm,← card_Ll]
    field_simp [(Gf_pos (n+1)).ne']
  rw [← e,← sum_image (f := R) (g := fun r => a*r) fun x _ y _ h => mul_left_cancel h]
  refine sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun g _ _ => hR g
  obtain ⟨r,hr,rfl⟩ := mem_image.1 hz
  exact mem_Gf.2 (mul_mem ha (Gp.Lg_le (mem_Ll.1 hr)))
lemma L_two {R : Pn (n+1) → ℝ} (hR : ∀ g, 0 ≤ R g) {u : Pn (n+2)} (hu : u ∈ Ga (n+2)) :
    ∑ r ∈ Ll (n+1), Li R (u*Jn (n+1) (r,r⁻¹)) ≤ 4*Ex (n+1) R*#(Ll (n+1)) := by
  by_cases h : u ∈ Lk (n+2)
  · obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_Lg.1 h
    have s1 := L_one hR (Gp.lam_fst hp)
    have s2 := L_one hR (Gp.lam_fst (Gp.lam_swap hp))
    rw [← sum_inv] at s2
    have e : ∀ r ∈ Ll (n+1), Li R (Jn (n+1) (a,b)*Jn (n+1) (r,r⁻¹)) = R (a*r)+R (b*r⁻¹) :=
      fun r hr => by
        rw [← map_mul]
        exact Li_J R (mul_mem hp (inv_La (mem_Ll.1 hr)))
    rw [sum_congr rfl e,sum_add_distrib]
    have s2' : ∑ r ∈ Ll (n+1), R (b*r⁻¹) ≤ 2*Ex (n+1) R*#(Ll (n+1)) := s2
    linarith
  · rw [sum_eq_zero fun r hr => Li_off _ fun q => h ((Subgroup.mul_mem_cancel_right _
      (J_L (inv_La (mem_Ll.1 hr)))).1 q)]
    have := Ex_nonneg fun g (_ : g ∈ Ga (n+1)) => hR g
    have := Ll_pos (n+1)
    positivity
/-- **Two lifts**: the means are at most 8·E R. -/
theorem Bd_two {R : Pn (n+1) → ℝ} (hR : ∀ g, 0 ≤ R g) :
    Bd (n+3) (Li (Li R)) (8*Ex (n+1) R) := by
  refine Bd_of (Ll (n+1)) (Ll_pos _) qd (fun r hr => qd_Dk (mem_Ll.1 hr)) fun z hz => ?_
  by_cases h : z ∈ Lk (n+3)
  · obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_Lg.1 h
    have s1 := L_two hR (Gp.lam_fst hp)
    have s2 := L_two hR (Gp.lam_fst (Gp.lam_swap hp))
    rw [← sum_inv] at s2
    have e : ∀ r ∈ Ll (n+1), Li (Li R) (Jn (n+2) (a,b)*qd r) =
        Li R (a*Jn (n+1) (r,r⁻¹))+Li R (b*Jn (n+1) (r⁻¹,r)) := fun r hr => by
      have q := Nk_Lk (Dk_Nk (qd_Dk (mem_Ll.1 hr)))
      have q' := mul_mem h q
      unfold qd at q' ⊢
      rw [← map_mul] at q' ⊢
      obtain ⟨p,hp',e⟩ := mem_Lg.1 q'
      exact Li_J (Li R) (Jn_inj _ e ▸ hp')
    rw [sum_congr rfl e,sum_add_distrib]
    have s2' : ∑ r ∈ Ll (n+1), Li R (b*Jn (n+1) (r⁻¹,r)) ≤ 4*Ex (n+1) R*#(Ll (n+1)) := by
      refine le_trans (le_of_eq (sum_congr rfl fun r _ => ?_)) s2
      show _ = Li R (b*Jn (n+1) (r⁻¹,r⁻¹⁻¹))
      rw [inv_inv]
    linarith
  · rw [sum_eq_zero fun r hr => Li_off _ fun q => h ((Subgroup.mul_mem_cancel_right _
      (Nk_Lk (Dk_Nk (qd_Dk (mem_Ll.1 hr))))).1 q)]
    have := Ex_nonneg fun g (_ : g ∈ Ga (n+1)) => hR g
    have := Ll_pos (n+1)
    positivity

/-- **The mean is at most a quarter of the bound.** -/
theorem Ex_Bd {R : Pn (n+2) → ℝ} {C : ℝ} (hE : Es n R) (h : Bd (n+2) R C) : Ex (n+2) R ≤ C/4 := by
  have a : Ex (n+2) (br (n+2) R) = Ex (n+2) R := by
    have : ∑ d ∈ Df (n+2), Ex (n+2) (fun g => R (g*d)) = #(Df (n+2))*Ex (n+2) R := by
      rw [sum_congr rfl fun d hd => Ex_shift R (Dk_Ga (mem_Df.1 hd)),sum_const,nsmul_eq_mul]
    unfold Ex br at *
    rw [← sum_div,sum_comm] at this
    rw [← sum_div,div_right_comm,this]
    exact mul_div_cancel_left₀ _ (Df_pos _).ne'
  have b : Ex (n+2) (br (n+2) R) ≤ Ex (n+2) fun g => C*Ei (n+1) g := Ex_mono fun g hg => by
    rcases Ei_01 g with e | e
    · rw [e,mul_zero]
      unfold br
      rw [sum_eq_zero fun d hd => hE _ (mul_mem hg (Dk_Ga (mem_Df.1 hd)))
        ((Ei_coset (Dk_Nk (mem_Df.1 hd))).trans e),zero_div]
    · rw [e,mul_one]; exact h g hg
  rw [a,Ex_mul,Ex_Ei] at b
  linarith

/-! ### Theorem L (b) -/

lemma map_up (j : ℕ) (s : List ℕ) : (s.map (·+j)).map (·+1) = s.map (·+(j+1)) := by
  rw [List.map_map]; rfl
lemma Rn_up' (s : List ℕ) (j : ℕ) {g : Pn (n+1)} (hg : g ∈ Ga (n+1)) :
    Rn (n+1) (s.map (·+(j+1))) g = Li (Rn n (s.map (·+j))) g := by rw [← map_up,Rn_up _ hg]
lemma Li_congr {R R' : Pn n → ℝ} (h : ∀ g ∈ Ga n, R g = R' g) (w : Pn (n+1)) : Li R w = Li R' w := by
  unfold Li
  rw [jo_congr h (fun _ _ => rfl) w,jo_congr (fun _ _ => rfl) h w]
/-- Lifts keep means. -/
lemma mean_up (s : List ℕ) : ∀ j, Ex (n+1+j) (Rn (n+1+j) (s.map (·+j))) = Ex (n+1) (Rn (n+1) s)
  | 0 => by simp
  | j+1 => by
    rw [← mean_up s j]
    obtain ⟨m,hm⟩ : ∃ m, n+1+j = m+1 := ⟨n+j,by omega⟩
    show Ex (n+1+j+1) (Rn (n+1+j+1) _) = _
    rw [hm,Ex_congr fun g hg => Rn_up' s j hg]
    exact Li_mean (Rn_V _)
/-- **All lifts together** cost a factor 2. -/
theorem Bd_up (s : List ℕ) {C : ℝ} (h0 : 0 ≤ C) (h : Bd (n+2) (Rn (n+2) s) C) :
    ∀ j, Bd (n+2+j) (Rn (n+2+j) (s.map (·+j))) (2*C)
  | 0 => fun g hg => by
    have := h g hg
    have e : s.map (·+0) = s := by simp
    rw [e]
    exact this.trans (by linarith)
  | 1 => Bd_congr (Bd_Li h0 h) fun g hg => by
    have := Rn_up' s 0 hg
    simpa using this
  | j+2 => by
    have m : Ex (n+2+j) (Rn (n+2+j) (s.map (·+j))) ≤ C/4 := by
      have := mean_up (n := n+1) s j
      exact this.trans_le (Ex_Bd (Rn_Es s) h)
    obtain ⟨q,hq⟩ : ∃ q, n+2+j = q+1 := ⟨n+1+j,by omega⟩
    show Bd (n+2+j+1+1) (Rn (n+2+j+1+1) _) _
    rw [hq] at m ⊢
    have b := Bd_congr (R' := Rn (q+3) (s.map (·+(j+2))))
      (Bd_two (R := Rn (q+1) (s.map (·+j))) (Rn_nonneg _)) fun g hg =>
        (Rn_up' s (j+1) hg).trans (Li_congr (fun g hg => Rn_up' s j hg) g)
    exact fun g hg => (b g hg).trans (by linarith)

/-- The conditional bound: ‖[N_{n,e}]‖ ≤ 2^{4k−1}. -/
theorem Rn_Bd : ∀ (n : ℕ) (es : List ℕ), Adm es → (∀ e ∈ es, e+4 ≤ n+3) →
    Bd (n+3) (Rn (n+3) es) (2^(4*es.length+3)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro es h hb
    cases h with
    | nil =>
      have b := Bd_two (R := Rn (n+1) []) (Rn_nonneg _)
      rw [mean_F'] at b
      have c := Bd_congr (R' := Rn (n+3) []) b fun g hg =>
        (Rn_up [] hg).trans (Li_congr (fun g hg => Rn_up [] hg) g)
      norm_num at c ⊢
      exact c
    | @mk l r e hl hr al ar =>
      obtain ⟨l',rfl⟩ := down (e+1) l hl
      obtain ⟨r',rfl⟩ := down (e+1) r hr
      obtain ⟨m,rfl⟩ : ∃ m, n = m+1+e := ⟨n-1-e,by have := hb e (by simp); omega⟩
      have L := ih m (by omega) l' (Adm_down (e+1) al l' rfl) fun x hx => by
        have := hb (x+(e+1)) (List.mem_append_left _ (List.mem_map_of_mem (f := (·+(e+1))) hx)); omega
      have R := ih m (by omega) r' (Adm_down (e+1) ar r' rfl) fun x hx => by
        have := hb (x+(e+1)) (List.mem_append_right _ (List.mem_cons_of_mem _
          (List.mem_map_of_mem (f := (·+(e+1))) hx)))
        omega
      have J := Bd_congr (R' := Rn (m+4) (l'.map (·+1)++0::r'.map (·+1)))
        (Bd_jo (Rn_nonneg r') (by positivity) (by positivity) L R) fun g hg =>
          Rn_join l' r' hg
      have U := Bd_up (n := m+2) _ (by positivity) J e
      have e1 : (l'.map (·+1)++0::r'.map (·+1)).map (·+e) =
          l'.map (·+(e+1))++e::r'.map (·+(e+1)) := by
        simp [List.map_map,Function.comp_def,Nat.add_comm,Nat.add_left_comm]
      rw [e1] at U
      have e2 : m+1+e+3 = m+2+2+e := by omega
      rw [e2]
      refine fun g hg => (U g hg).trans (le_of_eq ?_)
      simp only [List.length_append,List.length_cons,List.length_map]
      ring

/-- **Theorem L (b)**: E N_{n,e} ≤ 2^{4k−3} for every admissible e with all e_i ≤ n − 4. -/
theorem theorem_L_b (n : ℕ) (es : List ℕ) (h : Adm es) (hb : ∀ e ∈ es, e+4 ≤ n+3) :
    Ex (n+3) (Rn (n+3) es) ≤ 2^(4*es.length+1) := by
  refine (Ex_Bd (Rn_Es es) (Rn_Bd n es h hb)).trans (le_of_eq ?_)
  rw [pow_add,pow_add]; norm_num; ring

#print axioms theorem_L_b
end Kol.Rg
