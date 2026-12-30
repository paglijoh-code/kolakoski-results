import RgLift

/-!
# structure/decoding-group-random-elements, §§4–5: Theorem C and Lemma 4

The exact means of F_n, C_{n,k} and F_nC_{n,k}, and the inequalities between successive levels.
-/

namespace Kol.Rg
open Finset
open Kol.Fx

variable {n : ℕ}

/-! ### The measure of 𝓔 -/

lemma cut_in (R : Pn n → ℝ) {g : Pn n} (h : g ∈ Lk n) : cut R g = R g := ite_eq_left h
lemma Ex_cut (n : ℕ) : Ex (n+1) (cut fun _ => 1) = 1/2 := by
  have a := mean_L (cut fun _ => 1) (cut_off (n := n+1) fun _ => 1)
  have L0 := Hn_pos (n+1)
  rw [sum_congr rfl fun l hl => cut_in _ (mem_Hn.1 hl),sum_const,
    nsmul_eq_mul,mul_one,div_self L0.ne'] at a
  linarith
lemma cut_V : Van n (cut fun _ => 1) := fun g _ h => cut_off _ g h
/-- **𝓔 has measure ¼.** -/
theorem Ex_Ei (n : ℕ) : Ex (n+2) (Ei (n+1)) = 1/4 := by
  rw [Ex_congr fun g _ => Ei_jo g,Ex_joV cut_V fun _ => rfl,
    Ex_congr (f' := hat (n+1) (cut fun _ => 1)) fun g _ => by rw [hat_const,mul_one],Ex_hat_one,Ex_cut]
  norm_num
lemma Ei_01 (w : Pn (n+1)) : Ei n w = 0 ∨ Ei n w = 1 := by unfold Ei; split_ifs <;> simp

/-- 𝓔 is a union of cosets of N. -/
lemma Ei_coset {w m : Pn (n+2)} (hm : m ∈ Nk (n+2)) : Ei (n+1) (w*m) = Ei (n+1) w := by
  by_cases hw : w ∈ Lk (n+2)
  swap
  · rw [Ei_off hw,Ei_off fun q => hw ((Subgroup.mul_mem_cancel_right _ (Nk_Lk hm)).1 q)]
  obtain ⟨⟨u,v⟩,h,rfl⟩ := mem_Lg.1 hw
  obtain ⟨⟨p,q⟩,hp,rfl⟩ := mem_Lg.1 (Nk_Lk hm)
  have c : u*p ∈ Lk (n+1) ↔ u ∈ Lk (n+1) := Subgroup.mul_mem_cancel_right _ (Nk_sec hp hm)
  rw [← map_mul,Prod.mk_mul_mk]
  by_cases hu : u ∈ Lk (n+1)
  · have m : (u*p,v*q) ∈ La (n+1) := mul_mem h hp
    rw [Ei_J h hu,Ei_J m (c.2 hu)]
  · rw [Ei_J' hu,Ei_J' fun r => hu (c.1 r)]
lemma Ei_hat (w : Pn (n+2)) : hat (n+2) (Ei (n+1)) w = Ei (n+1) w := by
  unfold hat
  rw [sum_congr rfl fun m hm => Ei_coset (mem_Nf.1 hm),sum_const,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (Nf_pos (n+2)).ne'

/-- An element with a fixed string is in 𝓔. -/
lemma fx_Ei {w : Pn (n+2)} (hw : w ∈ Ga (n+2)) (h : Ei (n+1) w = 0) : fx (n+2) w = 0 := by
  by_cases q : w ∈ Lk (n+2)
  · obtain ⟨⟨u,v⟩,hp,rfl⟩ := mem_Lg.1 q
    have hu : u ∉ Lk (n+1) := fun r => by rw [Ei_J hp r] at h; exact one_ne_zero h
    have hv : v ∉ Lk (n+1) := fun r => hu (La_Lk (Gp.lam_swap hp) r)
    have gv : v ∈ Ga (n+1) := Gp.lam_fst (Gp.lam_swap hp)
    rw [fx_J,fx_off (Gp.lam_fst hp) hu,fx_off gv hv]
  · exact fx_off hw q
/-- F₂ is 4 on 𝓔. -/
lemma fx_one {u : Pn 1} (hu : u ∈ Lk 1) : fx 1 u = 2 := by
  classical
  obtain ⟨p,_,rfl⟩ := mem_Lg.1 hu
  have : ∀ g : Pn 0, fx 0 g = 1 := fun g => by
    unfold fx
    rw [sum_congr rfl fun z _ => ite_eq_left (Subsingleton.elim (g z) z)]; simp
  rw [fx_J,this,this]
theorem fx_two {w : Pn 2} (hw : w ∈ Ga 2) (h : Ei 1 w = 1) : fx 2 w = 4 := by
  by_cases q : w ∈ Lk 2
  · obtain ⟨⟨u,v⟩,hp,rfl⟩ := mem_Lg.1 q
    have hu : u ∈ Lk 1 := by_contra fun r => by rw [Ei_J' r] at h; exact one_ne_zero h.symm
    rw [fx_J,fx_one hu,fx_one (La_Lk hp hu)]
  · rw [Ei_off q] at h; exact absurd h.symm one_ne_zero

/-! ### Theorem C -/

lemma Ph_one (g : Pn n) : Ph n 1 g = 0 := by
  have : ∀ g : Pn n, wf n 1 g = 0 := fun g => by unfold wf qf; rw [one_pow,sub_self]
  unfold Ph hat; rw [sum_eq_zero fun m _ => this _,zero_div]
lemma lift_one {R : Pn (n+1) → ℝ} (hR : Van (n+1) R) :
    Ex (n+2) (lift (n+1) 1 R) = Ex (n+1) R := by
  have e : Ex (n+1) (fun g => hat (n+1) R g*Ph (n+1) 1 g) = 0 := by
    rw [Ex_congr (f' := fun _ => 0) fun g _ => by rw [Ph_one,mul_zero],Ex_const]
  rw [lift_mean 1 hR,e,sub_zero]
lemma Mf_one (g : Pn n) : Mf n 1 g = fx n g := by unfold Mf; rw [one_pow,mul_one]
lemma Cf_one (k : ℕ) (g : Pn n) : Cf n k 1 g = cx n k g := by unfold Cf; rw [one_pow,mul_one]

lemma cut_two (g : Pn 1) (hg : g ∈ Ga 1) : (fx 1 g:ℝ) = 2*cut (fun _ => 1) g := by
  by_cases h : g ∈ Lk 1
  · rw [fx_one h,show cut (fun _ => (1:ℝ)) g = 1 from ite_eq_left h]; norm_num
  · rw [fx_off hg h,cut_off _ g h]; norm_num

/-- **Theorem C(a)**: E F_n = 1. -/
theorem mean_F : ∀ n, Ex (n+1) (fun g => (fx (n+1) g:ℝ)) = 1
  | 0 => by rw [Ex_congr cut_two,Ex_mul,Ex_cut]; norm_num
  | n+1 => by
    rw [← Ex_congr fun g _ => Mf_one g,Ex_congr fun g hg => Mf_lift 1 hg,lift_one (Mf_V 1),
      Ex_congr fun g _ => Mf_one g,mean_F n]
/-- **The conditional mean of F_n is 4·1_𝓔** (n ≥ 2). -/
theorem hat_F (n : ℕ) {w : Pn (n+2)} (hw : w ∈ Ga (n+2)) :
    hat (n+2) (fun g => (fx (n+2) g:ℝ)) w = 4*Ei (n+1) w := by
  rw [← hat_congr hw fun g _ => Mf_one g,hat_congr hw fun g hg => Mf_lift 1 hg,
    lift_hat_one (Mf_V 1) hw,Ex_congr fun g _ => Mf_one g,mean_F,mul_one]
lemma hat_F_one {w : Pn 1} (hw : w ∈ Ga 1) :
    hat 1 (fun g => (fx 1 g:ℝ)) w = 2*cut (fun _ => 1) w := by
  rw [hat_congr hw cut_two,hat_mul]
  congr 1
  unfold hat
  rw [sum_congr rfl fun m hm => (?_ : cut (fun _ => (1:ℝ)) (w*m) = cut (fun _ => 1) w),sum_const,
    nsmul_eq_mul]
  · exact mul_div_cancel_left₀ _ (Nf_pos 1).ne'
  · have c : w*m ∈ Lk 1 ↔ w ∈ Lk 1 := Subgroup.mul_mem_cancel_right _ (Nk_Lk (n := 0) (mem_Nf.1 hm))
    by_cases h : w ∈ Lk 1
    · exact (ite_eq_left (c.2 h)).trans (ite_eq_left h).symm
    · exact (ite_eq_right fun r => h (c.1 r)).trans (ite_eq_right h).symm

/-- The mean of C_{n,k}. -/
noncomputable def eC (n k : ℕ) : ℝ := Ex n fun g => (cx n k g:ℝ)
lemma eC_step (n k : ℕ) : eC (n+2) (k+1) = eC (n+1) k := by
  unfold eC
  rw [← Ex_congr fun g _ => Cf_one (k+1) g,Ex_congr fun g hg => Cf_lift k 1 hg,lift_one (Cf_V k 1),
    Ex_congr fun g _ => Cf_one k g]
lemma eC_zero (n : ℕ) : eC (n+2) 0 = Ex (n+1) fun g => hat (n+1) (fun g => (fx (n+1) g:ℝ)) g^2 := by
  unfold eC
  rw [← Ex_congr fun g _ => Cf_one 0 g,Cf_zero]
  exact Ex_congr fun g hg => by rw [hat_congr hg fun g _ => Mf_one g]
lemma eC_b3 (n : ℕ) : eC (n+3) 0 = 4 := by
  rw [eC_zero,Ex_congr (f' := fun g => 16*Ei (n+1) g) fun g hg => by
    rw [hat_F n hg,mul_pow,sq (Ei _ _),Ei_sq]; norm_num,Ex_mul,Ex_Ei]; norm_num
lemma eC_b2 : eC 2 0 = 2 := by
  rw [eC_zero,Ex_congr (f' := fun g => 4*cut (fun _ => 1) g) fun g hg => by
    rw [hat_F_one hg]; unfold cut; split_ifs <;> norm_num,Ex_mul,Ex_cut]; norm_num
lemma fx_zero (g : Pn 0) : fx 0 g = 1 := by
  classical
  unfold fx
  rw [sum_congr rfl fun z _ => ite_eq_left (Subsingleton.elim (g z) z)]; simp
lemma eC_b1 : eC 1 0 = 1 := by
  unfold eC
  rw [Ex_congr (f' := fun g => 2*cut (fun _ => 1) g),Ex_mul,Ex_cut]
  · norm_num
  intro g hg
  by_cases h : g ∈ Lk 1
  · rw [show cut (fun _ => (1:ℝ)) g = 1 from ite_eq_left h]
    obtain ⟨p,_,rfl⟩ := mem_Lg.1 h
    rw [cx_Z,fx_zero,fx_zero]; norm_num
  · rw [cx_off 0 (fx_off hg h),cut_off _ g h]; norm_num

/-- **Theorem C(a)**: E C_{n,k} = 4 for k ≤ n − 3. -/
theorem mean_C : ∀ n k, eC (n+k+3) k = 4
  | n,0 => eC_b3 n
  | n,k+1 => (eC_step (n+k+2) k).trans (mean_C n k)
/-- **Theorem C(a)**: E C_{n,n−2} = 2. -/
theorem mean_C2 : ∀ k, eC (k+2) k = 2
  | 0 => eC_b2
  | k+1 => (eC_step (k+1) k).trans (mean_C2 k)
/-- **Theorem C(a)**: E C_{n,n−1} = 1. -/
theorem mean_C1 : ∀ k, eC (k+1) k = 1
  | 0 => eC_b1
  | k+1 => (eC_step k k).trans (mean_C1 k)

lemma sum_eC (n : ℕ) : ∑ k ∈ range (n+2), eC (n+2) k = 4*n+3 := by
  rw [sum_range_succ,sum_range_succ,mean_C2 n,mean_C1 (n+1),sum_congr rfl fun k hk => (?_ :
    eC (n+2) k = 4),sum_const,card_range,nsmul_eq_mul]
  · ring
  · obtain ⟨m,rfl⟩ : ∃ m, n = m+k+1 := ⟨n-k-1,by have := mem_range.1 hk; omega⟩
    exact mean_C m k
lemma sq_mean (n : ℕ) : Ex n (fun g => (fx n g:ℝ)^2) =
    Ex n (fun g => (fx n g:ℝ))+∑ k ∈ range n, eC n k := by
  have a : Ex n (fun g => ∑ k ∈ range n, (cx n k g:ℝ)) = ∑ k ∈ range n, eC n k := by
    unfold eC Ex; rw [sum_comm,sum_div]
  rw [← a,← Ex_add]
  exact Ex_congr fun g hg => by exact_mod_cast fx_sq n g hg
/-- **E F_n² = 4n − 4** (n ≥ 2). -/
theorem mean_F2 (n : ℕ) : Ex (n+2) (fun g => (fx (n+2) g:ℝ)^2) = 4*((n:ℝ)+2)-4 := by
  rw [sq_mean,sum_eC,mean_F]; ring
/-- **Theorem C(a)**: E F_n(F_n − 1) = 4n − 5 (n ≥ 2). -/
theorem mean_pairs (n : ℕ) :
    Ex (n+2) (fun g => (fx (n+2) g:ℝ)*(fx (n+2) g-1)) = 4*((n:ℝ)+2)-5 := by
  rw [Ex_congr (f' := fun g => (fx (n+2) g:ℝ)^2-fx (n+2) g) fun g _ => by ring,Ex_sub,mean_F2,mean_F]
  ring

/-- **The pair-tilted law of the split depth**: Pr(D = k) = E C_{n,k}/E F(F − 1). -/
noncomputable def pD (n k : ℕ) : ℝ := eC n k/Ex n fun g => (fx n g:ℝ)*(fx n g-1)
/-- **Theorem C(b).** -/
theorem tilt_C (n k : ℕ) : pD (n+k+3) k = 4/(4*((n:ℝ)+k+3)-5) := by
  have := mean_pairs (n+k+1)
  unfold pD
  rw [mean_C,this]; push_cast; congr 1; ring
theorem tilt_C2 (n : ℕ) : pD (n+2) n = 2/(4*((n:ℝ)+2)-5) := by
  unfold pD; rw [mean_C2,mean_pairs]
theorem tilt_C1 (n : ℕ) : pD (n+2) (n+1) = 1/(4*((n:ℝ)+2)-5) := by
  unfold pD; rw [mean_C1 (n+1),mean_pairs]

/-- The mean of F_nC_{n,k}. -/
noncomputable def eD (n k : ℕ) : ℝ := Ex n fun g => (fx n g:ℝ)*cx n k g
lemma mulV {R S : Pn n → ℝ} (hR : Van n R) : Van n fun g => R g*S g := fun g hg h => by
  show R g*S g = 0
  rw [hR g hg h,zero_mul]
lemma fx_V : Van (n+1) fun g => (fx (n+1) g:ℝ) := fun g hg h => by
  show (fx (n+1) g:ℝ) = 0
  rw [fx_off hg h,Nat.cast_zero]
lemma cx_V (k : ℕ) : Van (n+1) fun g => (cx (n+1) k g:ℝ) := fun g hg h => by
  show (cx (n+1) k g:ℝ) = 0
  rw [cx_off k (fx_off hg h),Nat.cast_zero]
lemma fx_S : Sy n fun g => (fx n g:ℝ) := fun g => congrArg Nat.cast (fx_sg g)
lemma cx_S (k : ℕ) : Sy n fun g => (cx n k g:ℝ) := fun g => congrArg Nat.cast (cx_sg k g)

/-- E[R̂F̂] = 4·E R for functions that vanish with F (level ≥ 2). -/
lemma hatF_mean {R : Pn (n+2) → ℝ} (hR : ∀ g, fx (n+2) g = 0 → R g = 0) :
    Ex (n+2) (fun g => hat (n+2) R g*hat (n+2) (fun g => (fx (n+2) g:ℝ)) g) = 4*Ex (n+2) R := by
  rw [Ex_congr (f' := fun g => hat (n+2) R g*(4*Ei (n+1) g)) fun g hg => by rw [hat_F n hg],
    Ex_hat R (fun g => 4*Ei (n+1) g) fun g m hm => by rw [Ei_coset hm],← Ex_mul]
  refine Ex_congr fun g hg => ?_
  rcases Ei_01 g with h | h
  · rw [hR g (fx_Ei hg h)]; ring
  · rw [h]; ring

lemma jo_one (R : Pn (n+1) → ℝ) (hR : Van (n+1) R) :
    Ex (n+2) (jo R fun _ => 1)+Ex (n+2) (jo (fun _ => 1) R) = Ex (n+1) R := by
  rw [Ex_jo' R fun _ => 1,Ex_joV hR fun _ => rfl,add_halves,
    Ex_congr (f' := hat (n+1) R) fun g _ => by rw [hat_const,mul_one],Ex_hat_one]

lemma eD_step (n k : ℕ) : eD (n+3) (k+1) = eD (n+2) k+4*eC (n+2) k := by
  let F : Pn (n+2) → ℝ := fun g => fx (n+2) g
  let C : Pn (n+2) → ℝ := fun g => cx (n+2) k g
  let FC : Pn (n+2) → ℝ := fun g => F g*C g
  have e : ∀ w ∈ Ga (n+3), (fx (n+3) w:ℝ)*cx (n+3) (k+1) w =
      (jo FC (fun _ => 1) w+jo (fun _ => 1) FC w)+(jo C F w+jo F C w) := fun w hw => by
    by_cases h : w ∈ Lk (n+3)
    · obtain ⟨p,hp,rfl⟩ := mem_Lg.1 h
      rw [jo_J _ _ hp,jo_J _ _ hp,jo_J _ _ hp,jo_J _ _ hp,fx_J,cx_J]
      simp only [FC,F,C]; push_cast; ring
    · rw [jo_off _ _ h,jo_off _ _ h,jo_off _ _ h,jo_off _ _ h,fx_off hw h]; norm_num
  unfold eD
  rw [Ex_congr e,Ex_add,Ex_add,jo_one FC (mulV fx_V),Ex_add,Ex_jo' C F,Ex_joV (cx_V k) fx_S,
    add_halves,hatF_mean fun g hg => by show (cx _ k g:ℝ) = 0; rw [cx_off k hg,Nat.cast_zero]]
  rfl
lemma eD_zero (n : ℕ) : eD (n+3) 0 = 32*((n:ℝ)+1) := by
  let F : Pn (n+2) → ℝ := fun g => fx (n+2) g
  let G : Pn (n+2) → ℝ := fun g => F g^2
  have e : ∀ w ∈ Ga (n+3), (fx (n+3) w:ℝ)*cx (n+3) 0 w = 2*(jo G F w+jo F G w) := fun w hw => by
    by_cases h : w ∈ Lk (n+3)
    · obtain ⟨p,hp,rfl⟩ := mem_Lg.1 h
      rw [jo_J _ _ hp,jo_J _ _ hp,fx_J,cx_Z]
      simp only [G,F]; push_cast; ring
    · rw [jo_off _ _ h,jo_off _ _ h,fx_off hw h]; norm_num
  have v : Van (n+2) G := fun g hg h => by
    show (fx (n+2) g:ℝ)^2 = 0
    rw [fx_off hg h]; norm_num
  unfold eD
  rw [Ex_congr e,Ex_mul,Ex_add,Ex_jo' G F,Ex_joV v fx_S,add_halves,
    hatF_mean fun g hg => by show (fx _ g:ℝ)^2 = 0; rw [hg]; norm_num,mean_F2]
  ring
/-- C_{n,n−1} = F_n and C_{n,n−2} = 2F_n in the mean with weight F, at n = 2. -/
lemma eD_two : eD 2 0 = 8 ∧ eD 2 1 = 4 := by
  have c1 : ∀ w ∈ Ga 2, (fx 2 w:ℝ)*cx 2 1 w = 16*Ei 1 w ∧ (fx 2 w:ℝ)*cx 2 0 w = 32*Ei 1 w :=
      fun w hw => by
    rcases Ei_01 w with h | h
    · rw [fx_Ei hw h,h]; norm_num
    · have q : w ∈ Lk 2 := by_contra fun q => by rw [Ei_off q] at h; exact zero_ne_one h
      have f := fx_two hw h
      obtain ⟨⟨u,v⟩,hp,rfl⟩ := mem_Lg.1 q
      have hu : u ∈ Lk 1 := by_contra fun r => by rw [Ei_J' r] at h; exact zero_ne_one h
      have hv := La_Lk hp hu
      have o : ∀ g ∈ Lk 1, cx 1 0 g = 2 := fun g hg => by
        obtain ⟨p,_,rfl⟩ := mem_Lg.1 hg
        rw [cx_Z,fx_zero,fx_zero]
      rw [f,h,cx_J,cx_Z,o u hu,o v hv,fx_one hu,fx_one hv]; norm_num
  unfold eD
  rw [Ex_congr fun w hw => (c1 w hw).2,Ex_congr fun w hw => (c1 w hw).1,Ex_mul,Ex_mul,Ex_Ei]
  norm_num

/-- **Theorem C(c)**: E[F_nC_{n,k}] = 16(2n − k − 4) for k ≤ n − 3. -/
theorem mean_FC : ∀ n k : ℕ, eD (n+k+3) k = 16*(2*((n:ℝ)+k+3)-k-4)
  | n,0 => by rw [show n+0+3 = n+3 from rfl,eD_zero]; push_cast; ring
  | n,k+1 => by
    rw [show n+(k+1)+3 = (n+k+1)+3 by ring,eD_step,show n+k+1+2 = n+k+3 from rfl,mean_FC n k,mean_C]
    push_cast; ring
/-- **Theorem C(c)**: E[F_nC_{n,n−2}] = 8(n − 1). -/
theorem mean_FC2 : ∀ k : ℕ, eD (k+2) k = 8*((k:ℝ)+2-1)
  | 0 => by rw [eD_two.1]; norm_num
  | k+1 => by rw [eD_step,mean_FC2 k,mean_C2]; push_cast; ring
/-- **Theorem C(c)**: E[F_nC_{n,n−1}] = 4(n − 1). -/
theorem mean_FC1 : ∀ k : ℕ, eD (k+2) (k+1) = 4*((k:ℝ)+2-1)
  | 0 => by rw [eD_two.2]; norm_num
  | k+1 => by rw [eD_step,mean_FC1 k,mean_C1 (k+1)]; push_cast; ring

/-! ### Lemma 4 -/

/-- Cauchy–Schwarz on 𝓔. -/
lemma cs {f : Pn (n+2) → ℝ} (h : ∀ g ∈ Ga (n+2), Ei (n+1) g = 0 → f g = 0) :
    4*Ex (n+2) f^2 ≤ Ex (n+2) fun g => f g^2 := by
  have a : 0 ≤ Ex (n+2) fun g => (f g-4*Ex (n+2) f*Ei (n+1) g)^2 := Ex_nonneg fun g _ => sq_nonneg _
  rw [Ex_congr (f' := fun g => f g^2-8*Ex (n+2) f*f g+16*Ex (n+2) f^2*Ei (n+1) g) fun g hg => by
    rcases Ei_01 g with q | q
    · rw [h g hg q,q]; ring
    · rw [q]; ring] at a
  rw [Ex_add,Ex_sub,Ex_mul,Ex_mul,Ex_Ei] at a
  nlinarith

section four
variable {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1)
include h0 h1

lemma Ph_nonneg {g : Pn n} (hg : g ∈ Ga n) : 0 ≤ Ph n q g := hat_nonneg hg fun g _ => wf_nonneg h0 h1 g
lemma hh_nonneg (n : ℕ) : 0 ≤ hh n q := Ex_nonneg fun g _ => wf_nonneg h0 h1 g
lemma Ph_off {g : Pn (n+2)} (hg : g ∈ Ga (n+2)) (h : Ei (n+1) g = 0) : Ph (n+2) q g = 0 := by
  have := Ph_le h0 h1 hg
  rw [h,mul_zero] at this
  exact le_antisymm this (Ph_nonneg h0 h1 hg)
omit h0 h1 in
lemma Ex_Ph (n : ℕ) : Ex n (Ph n q) = hh n q := Ex_hat_one _

/-- **Lemma 4(a)**: 2h_j² ≤ h_j − h_{j+1} ≤ 2h_{j−1}h_j for j ≥ 2. -/
theorem four_a (n : ℕ) : 2*hh (n+2) q^2 ≤ hh (n+2) q-hh (n+3) q ∧
    hh (n+2) q-hh (n+3) q ≤ 2*hh (n+1) q*hh (n+2) q := by
  have s := hh_step (n+1) q
  have a := cs fun g hg => Ph_off (n := n) h0 h1 hg
  have b : Ex (n+2) (fun g => Ph (n+2) q g^2) ≤ Ex (n+2) fun g => 4*hh (n+1) q*Ph (n+2) q g :=
    Ex_mono fun g hg => by
      have p := Ph_nonneg h0 h1 hg
      have l := Ph_le h0 h1 hg
      have r := hh_nonneg h0 h1 (n+1)
      rcases Ei_01 g with e | e
      · rw [Ph_off h0 h1 hg e]; norm_num
      · rw [e,mul_one] at l
        rw [sq]; exact mul_le_mul_of_nonneg_right l p
  rw [Ex_mul] at b
  have c : Ex (n+2) (fun g => Ph (n+2) q g) = hh (n+2) q := Ex_Ph (n+2)
  rw [c] at a b
  constructor <;> linarith

omit h0 h1 in
/-- Lemma 4(a) at j = 2: equality on the left. -/
theorem four_a_two : hh 2 q-hh 3 q = 2*hh 2 q^2 := by
  have w : ∀ g ∈ Ga 2, wf 2 q g = (1-q^4)*Ei 1 g := fun g hg => by
    unfold wf qf
    rcases Ei_01 g with e | e
    · rw [fx_Ei hg e,e]; ring
    · rw [fx_two hg e,e]; ring
  have p : ∀ g ∈ Ga 2, Ph 2 q g^2 = (1-q^4)^2*Ei 1 g := fun g hg => by
    unfold Ph
    rw [hat_congr hg w,hat_mul,Ei_hat,mul_pow,sq (Ei 1 g),Ei_sq]
  have h : hh 2 q = (1-q^4)/4 := by unfold hh; rw [Ex_congr w,Ex_mul,Ex_Ei]; ring
  have s := hh_step 1 q
  rw [Ex_congr p,Ex_mul,Ex_Ei] at s
  rw [show hh 3 q = _ from s,h]; ring
omit h0 h1 in
/-- h₂ = (1 − q⁴)/4. -/
theorem hh_two : hh 2 q = (1-q^4)/4 := by
  have w : ∀ g ∈ Ga 2, wf 2 q g = (1-q^4)*Ei 1 g := fun g hg => by
    unfold wf qf
    rcases Ei_01 g with e | e
    · rw [fx_Ei hg e,e]; ring
    · rw [fx_two hg e,e]; ring
  unfold hh; rw [Ex_congr w,Ex_mul,Ex_Ei]; ring

lemma lift_nonneg {R : Pn (n+1) → ℝ} (hR : ∀ g ∈ Ga (n+1), 0 ≤ R g) (w : Pn (n+2)) :
    0 ≤ lift (n+1) q R w :=
  add_nonneg (jo_nonneg hR (fun g _ => (qf_01 h0 h1 g).1) w)
    (jo_nonneg (fun g _ => (qf_01 h0 h1 g).1) hR w)
omit h0 h1 in
lemma lift_V (R : Pn n → ℝ) : Van (n+1) (lift n q R) := fun _ _ h => lift_off q R h

/-- **Lemma 4(b)**: 4h_{j−1}r_j − 4r_{j−1}(h_{j−1} − h_j) ≤ r_j − r_{j+1} ≤ 4h_{j−1}r_j. -/
theorem four_b {R : Pn (n+1) → ℝ} (hV : Van (n+1) R) (hR : ∀ g ∈ Ga (n+1), 0 ≤ R g) :
    let r₀ := Ex (n+1) R
    let r₁ := Ex (n+2) (lift (n+1) q R)
    let r₂ := Ex (n+3) (lift (n+2) q (lift (n+1) q R))
    4*hh (n+1) q*r₁-4*r₀*(hh (n+1) q-hh (n+2) q) ≤ r₁-r₂ ∧ r₁-r₂ ≤ 4*hh (n+1) q*r₁ := by
  intro r₀ r₁ r₂
  let S := lift (n+1) q R
  have m : r₂ = r₁-Ex (n+2) fun g => hat (n+2) S g*Ph (n+2) q g := lift_mean q (lift_V R)
  have s0 : ∀ g ∈ Ga (n+2), 0 ≤ hat (n+2) S g := fun g hg =>
    hat_nonneg hg fun g _ => lift_nonneg h0 h1 hR g
  have sl : ∀ g ∈ Ga (n+2), hat (n+2) S g ≤ 4*r₀*Ei (n+1) g := fun g hg => lift_hat h0 h1 hV hR hg
  have e1 : Ex (n+2) (hat (n+2) S) = r₁ := Ex_hat_one _
  have e2 : Ex (n+2) (Ph (n+2) q) = hh (n+2) q := Ex_Ph _
  constructor
  · have a : 0 ≤ Ex (n+2) fun g => (4*r₀*Ei (n+1) g-hat (n+2) S g)*
        (4*hh (n+1) q*Ei (n+1) g-Ph (n+2) q g) := Ex_nonneg fun g hg =>
      mul_nonneg (sub_nonneg.2 (sl g hg)) (sub_nonneg.2 (Ph_le h0 h1 hg))
    rw [Ex_congr (f' := fun g => (16*r₀*hh (n+1) q*Ei (n+1) g-4*r₀*Ph (n+2) q g)-
      (4*hh (n+1) q*hat (n+2) S g-hat (n+2) S g*Ph (n+2) q g)) fun g hg => by
        rcases Ei_01 g with e | e
        · have : hat (n+2) S g = 0 := le_antisymm (by have := sl g hg; rwa [e,mul_zero] at this) (s0 g hg)
          rw [Ph_off h0 h1 hg e,this,e]; ring
        · rw [e]; ring] at a
    rw [Ex_sub,Ex_sub,Ex_sub,Ex_mul,Ex_mul,Ex_mul,Ex_Ei,e1,
      show Ex (n+2) (fun g => Ph (n+2) q g) = _ from e2] at a
    rw [m]; linarith
  · have b : Ex (n+2) (fun g => hat (n+2) S g*Ph (n+2) q g) ≤
        Ex (n+2) fun g => 4*hh (n+1) q*hat (n+2) S g := Ex_mono fun g hg => by
      have l := Ph_le h0 h1 hg
      rcases Ei_01 g with e | e
      · have : hat (n+2) S g = 0 := le_antisymm (by have := sl g hg; rwa [e,mul_zero] at this) (s0 g hg)
        rw [this]; norm_num
      · rw [e,mul_one] at l
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right l (s0 g hg)
    rw [Ex_mul,e1] at b
    rw [m]; linarith

omit h1 in
lemma Mf_nonneg (g : Pn n) : 0 ≤ Mf n q g := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h0 _)
/-- **μ_n = E[Fq^F].** -/
noncomputable def mu (n : ℕ) (q : ℝ) : ℝ := Ex n (Mf n q)

/-- **Lemma 4(c)**: 4μ_j² ≤ E[C_{j+1,0}q^F] ≤ 4μ_{j−1}μ_j for j ≥ 2. -/
theorem four_c (n : ℕ) : 4*mu (n+2) q^2 ≤ Ex (n+3) (Cf (n+3) 0 q) ∧
    Ex (n+3) (Cf (n+3) 0 q) ≤ 4*mu (n+1) q*mu (n+2) q := by
  have s0 : ∀ g ∈ Ga (n+2), 0 ≤ hat (n+2) (Mf (n+2) q) g := fun g hg =>
    hat_nonneg hg fun g _ => Mf_nonneg h0 g
  have sl : ∀ g ∈ Ga (n+2), hat (n+2) (Mf (n+2) q) g ≤ 4*mu (n+1) q*Ei (n+1) g := fun g hg => by
    rw [hat_congr hg fun g hg => Mf_lift q hg]
    exact lift_hat h0 h1 (Mf_V q) (fun g _ => Mf_nonneg h0 g) hg
  have z : ∀ g ∈ Ga (n+2), Ei (n+1) g = 0 → hat (n+2) (Mf (n+2) q) g = 0 := fun g hg e =>
    le_antisymm (by have := sl g hg; rwa [e,mul_zero] at this) (s0 g hg)
  have e1 : Ex (n+2) (hat (n+2) (Mf (n+2) q)) = mu (n+2) q := Ex_hat_one _
  rw [Cf_zero]
  constructor
  · have := cs z
    rwa [show Ex (n+2) (fun g => hat (n+2) (Mf (n+2) q) g) = _ from e1] at this
  · rw [← e1,← Ex_mul]
    refine Ex_mono fun g hg => ?_
    rcases Ei_01 g with e | e
    · rw [z g hg e]; norm_num
    · have := sl g hg
      rw [e,mul_one] at this
      rw [sq]; exact mul_le_mul_of_nonneg_right this (s0 g hg)
end four

/-- μ₂ = q⁴, and at j = 2 equality holds on the left of Lemma 4(c). -/
theorem four_c_two (q : ℝ) : mu 2 q = q^4 ∧ Ex 3 (Cf 3 0 q) = 4*mu 2 q^2 := by
  have w : ∀ g ∈ Ga 2, Mf 2 q g = 4*q^4*Ei 1 g := fun g hg => by
    unfold Mf
    rcases Ei_01 g with e | e
    · rw [fx_Ei hg e,e]; norm_num
    · rw [fx_two hg e,e]; norm_num
  have m : mu 2 q = q^4 := by unfold mu; rw [Ex_congr w,Ex_mul,Ex_Ei]; ring
  refine ⟨m,?_⟩
  rw [Cf_zero 1 q,m,Ex_congr (f' := fun g => 16*(q^4)^2*Ei 1 g) fun g hg => by
    rw [hat_congr hg w,hat_mul,Ei_hat,mul_pow,sq (Ei 1 g),Ei_sq]; ring,Ex_mul,Ex_Ei]
  ring

#print axioms mean_FC
#print axioms four_a
#print axioms four_b
#print axioms four_c_two
end Kol.Rg
