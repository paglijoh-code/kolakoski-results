import SrCopy
import EsRow

/-! exact-birth, the counting behind Lemmas 2 and 5: the mass of an event inside an H-cell is the
number of its sites there, and copies of a cell can be counted at any fixed place of the cell. -/
namespace Kol.Xb
open Kol.TT Kol.TZ Kol.FG Kol.FL Kol.Dk Kol.Sr Set MeasureTheory Filter Topology ProbabilityTheory
open Kol.OM (cpl)
variable {x y : ℤ → Bool} {η : Law}

lemma W0_pos (hη : η ∈ MX) (H : ℕ) : ∀ᵐ x ∂η, 0 < W0 η H (kz H x) := by
  have := MX.prob hη
  filter_upwards [ms_pos (μ := η) (fm_kz H)] with x p
  have o := mass_key hη inv_Xs H (kz H x)
  rw [Xs_inter hη,Xs_inter hη] at o
  change ms η (kz H) x = _*W0 η H (kz H x) at o
  rw [o] at p
  exact pos_of_mul_pos_right p (Nat.cast_nonneg _)

open Classical in
/-- An event that is seen from the H-cell and the place in it: its mass, together with the type of
the H-cell of x, is the number of its sites in this cell times the mass of one place. -/
lemma cnt (hη : η ∈ MX) (H : ℕ) {G : Set (ℤ → Bool)}
    (g : ∀ x ∈ Xs, ∀ y ∈ Xs, kz H y = kz H x → tl H y = tl H x → (y ∈ G ↔ x ∈ G)) (hx : x ∈ Xs) :
    η.real (G ∩ {y | kz H y = kz H x}) =
      ((Finset.Ico (tl H x) (th H x)).filter fun z => zsh z x ∈ G).card*W0 η H (kz H x) := by
  have := MX.prob hη
  have tx := tl_nonpos_th_pos H hx
  have lx := ln_int H hx
  set S := (Finset.Ico (tl H x) (th H x)).filter fun z => zsh z x ∈ G with hS
  have mS {z : ℤ} : z ∈ S ↔ (tl H x ≤ z ∧ z < th H x) ∧ zsh z x ∈ G := by
    rw [hS,Finset.mem_filter,Finset.mem_Ico]
  have s : η.real (G ∩ {y | kz H y = kz H x}) =
      ∑ z ∈ S, η.real (Of H (kz H x) (z-tl H x).toNat) := by
    rw [← measureReal_biUnion_finset]
    · refine measureReal_congr ?_
      filter_upwards [ae_Xs hη] with y hy
      change (y ∈ G ∧ kz H y = kz H x) ↔ y ∈ ⋃ i ∈ _, _
      simp only [Set.mem_iUnion,exists_prop,Of,Set.mem_inter_iff,Set.mem_ofPred_eq]
      have ty := tl_nonpos_th_pos H hy
      have ly := ln_int H hy
      constructor
      · rintro ⟨a,k⟩
        rw [k] at ly
        have hz : tl H x ≤ tl H x-tl H y ∧ tl H x-tl H y < th H x := by omega
        refine ⟨tl H x-tl H y,mS.2 ⟨hz,?_⟩,k,by omega⟩
        refine (g y hy _ (zsh_mem_Xs hx _) ?_ ?_).2 a
        · rw [kz_zsh H hx hz,k]
        · rw [(tile_zsh H hx hz).1]; ring
      · rintro ⟨z,hz,k,t⟩
        obtain ⟨a,b⟩ := mS.1 hz
        refine ⟨(g _ (zsh_mem_Xs hx z) y hy ?_ ?_).2 b,k⟩
        · rw [kz_zsh H hx a,k]
        · rw [(tile_zsh H hx a).1,t]; omega
    · intro i hi j hj ij
      have a := (mS.1 hi).1
      have b := (mS.1 hj).1
      refine Set.disjoint_left.2 fun y hi hj => ij ?_
      have := hi.2.symm.trans hj.2
      omega
    · exact fun i _ => measurableSet_Of _ _ _
  have u : ∀ z ∈ S, η.real (Of H (kz H x) (z-tl H x).toNat) = W0 η H (kz H x) := fun z hz => by
    have a := (mS.1 hz).1
    have := offset_uniform hη inv_Xs H (y := kz H x) (j := (z-tl H x).toNat) (by omega)
    rwa [Xs_inter hη,Xs_inter hη] at this
  rw [s,Finset.sum_congr rfl u,Finset.sum_const,nsmul_eq_mul]

/-- The same for a predicate. -/
lemma cnt' (hη : η ∈ MX) (H : ℕ) (P : (ℤ → Bool) → Prop) [DecidablePred P]
    (g : ∀ x ∈ Xs, ∀ y ∈ Xs, kz H y = kz H x → tl H y = tl H x → (P y ↔ P x)) (hx : x ∈ Xs) :
    η.real {y | P y ∧ kz H y = kz H x} =
      ((Finset.Ico (tl H x) (th H x)).filter fun z => P (zsh z x)).card*W0 η H (kz H x) := by
  classical
  refine (cnt hη H (G := {y | P y}) g hx).trans ?_
  congr 2
  convert rfl

open Classical in
/-- Copies of the n-cell of site 0, counted at the place of site 0 in its n-cell. -/
lemma NN_at {n H : ℕ} (h : n ≤ H) (hx : x ∈ Xs) : NN n H x =
    ((Finset.Ico (tl H x) (th H x)).filter fun z =>
      tl n (zsh z x) = tl n x ∧ kz n (zsh z x) = kz n x).card := by
  have tx := tl_nonpos_th_pos n hx
  have lx := ln_int n hx
  have go {z : ℤ} (hz : tl H x ≤ z ∧ z < th H x) (k : kz n (zsh z x) = kz n x) {j : ℤ}
      (a : 0 ≤ j-tl n (zsh z x)) (b : j-tl n (zsh z x) < Lty (kz n x)) :
      (tl H x ≤ z+j ∧ z+j < th H x) ∧ tl n (zsh (z+j) x) = tl n (zsh z x)-j ∧
        kz n (zsh (z+j) x) = kz n x := by
    have hy := zsh_mem_Xs hx z
    have ly := ln_int n hy
    rw [k] at ly
    have hj : tl n (zsh z x) ≤ j ∧ j < th n (zsh z x) := by omega
    have a := Sr.tile_le h hy
    have b := tile_zsh H hx hz
    have c := tile_zsh n hy hj
    have d := kz_zsh n hy hj
    rw [zsh_zsh,add_comm] at c d
    exact ⟨by omega,c.1,d.trans k⟩
  refine Finset.card_bij (fun z _ => z-tl n x) (fun z hz => ?_) (fun a _ b _ e => by omega)
    (fun z hz => ⟨z+tl n x,?_,by omega⟩)
  · simp only [Finset.mem_filter,Finset.mem_Ico] at hz ⊢
    obtain ⟨a,b,c⟩ := go hz.1 hz.2.2 (j := -tl n x) (by omega) (by omega)
    rw [← sub_eq_add_neg] at a b c
    exact ⟨a,by rw [b,hz.2.1]; ring,c⟩
  · simp only [Finset.mem_filter,Finset.mem_Ico] at hz ⊢
    obtain ⟨a,b,c⟩ := go hz.1 hz.2.2 (j := tl n x) (by omega) (by omega)
    exact ⟨a,by rw [b,hz.2.1]; ring,c⟩

/-- The sites z with the digit of site 0 are, one to one, the runs with the letter of the run of
site 0; and both lie in the same cells. -/
lemma run_place (hx : x ∈ Xs) {k : ℤ}
    (e : zsh k (DD x) 0 = DD x 0) :
    ∃ z, InRun x z k ∧ dig (zsh z x) = dig x := by
  have hN := noTri_of_mem_Xs hx
  have hs := rs_succ_eq (noTri_hd hN) (isRS_hd hN) k
  have hD : Dz (hd x) k = DD x 0 := by rw [← e]; simp only [zsh_apply,zero_add]; rfl
  have r : InRun x (st x+rs (hd x) k-st x) k := by
    refine ⟨by rcases st_cases x with h | h <;> omega,?_⟩
    rw [hs,hD]
    rcases st_cases x with h | h
    · have : DD x 0 = true := by
        rw [(dig_spec hx).2,dig_eq_two_iff.2 h.1]; rfl
      rw [this,h.1]; simp only [val]; push_cast; omega
    · have := Kol.val_pos (DD x 0)
      rw [h.1]; omega
  refine ⟨_,r,?_⟩
  have s := r.st_eq hN
  have hz := zsh_mem_Xs hx (st x+rs (hd x) k-st x)
  have d : DD (zsh (st x+rs (hd x) k-st x) x) 0 = DD x 0 := by rw [r.DD_eq hN,e]
  rw [(dig_spec hz).2,(dig_spec hx).2] at d
  have t : dig (zsh (st x+rs (hd x) k-st x) x) = 2 ↔ dig x = 2 := by
    rw [dig_eq_two_iff,dig_eq_two_iff,s]; constructor <;> intro <;> omega
  revert d t
  generalize dig (zsh (st x+rs (hd x) k-st x) x) = a
  generalize dig x = b
  revert a b; decide

/-- Sites of the (H+1)-cell with the digit of site 0, counted through their runs. -/
lemma row_count (H : ℕ) (hx : x ∈ Xs) (R : (ℤ → Bool) → Prop) [DecidablePred R] :
    ((Finset.Ico (tl (H+1) x) (th (H+1) x)).filter fun z => dig (zsh z x) = dig x ∧
      R (DD (zsh z x))).card =
    ((Finset.Ico (tl H (DD x)) (th H (DD x))).filter fun k => zsh k (DD x) 0 = DD x 0 ∧
      R (zsh k (DD x))).card := by
  have hN := noTri_of_mem_Xs hx
  have hm := strictMono_rs (noTri_hd hN) (isRS_hd hN)
  choose f hf using fun z => exists_inRun hN z
  refine Finset.card_bij (fun z _ => f z) (fun z hz => ?_) (fun a ha b hb e => ?_) fun k hk => ?_
  · simp only [Finset.mem_filter,Finset.mem_Ico] at hz ⊢
    have d := (hf z).DD_eq hN
    refine ⟨idx_mem hx (hf z) hz.1,?_,d ▸ hz.2.2⟩
    rw [← d,(dig_spec (zsh_mem_Xs hx z)).2,hz.2.1,(dig_spec hx).2]
  · simp only [Finset.mem_filter,Finset.mem_Ico] at ha hb
    have p := (hf a).st_eq hN
    have q := (hf b).st_eq hN
    have s : st (zsh a x) = st (zsh b x) := by
      have t := dig_eq_two_iff (x := zsh a x)
      have u := dig_eq_two_iff (x := zsh b x)
      rw [ha.2.1] at t; rw [hb.2.1] at u
      have v := t.symm.trans u
      rcases st_cases (zsh a x) with h | h <;> rcases st_cases (zsh b x) with k | k <;> omega
    have e' : f a = f b := e
    rw [e'] at p; omega
  · simp only [Finset.mem_filter,Finset.mem_Ico] at hk
    obtain ⟨z,r,d⟩ := run_place hx hk.2.1
    have e : f z = k := by
      obtain ⟨a,b⟩ := r
      obtain ⟨a',b'⟩ := hf z
      have p := hm.lt_iff_lt.1 (show rs (hd x) k < rs (hd x) (f z+1) by omega)
      have q := hm.lt_iff_lt.1 (show rs (hd x) (f z) < rs (hd x) (k+1) by omega)
      omega
    refine ⟨z,?_,e⟩
    simp only [Finset.mem_filter,Finset.mem_Ico]
    refine ⟨?_,d,by rw [r.DD_eq hN]; exact hk.2.2⟩
    obtain ⟨a,b⟩ := r
    have p := hm.monotone hk.1.1
    have q := hm.monotone (show k+1 ≤ th H (DD x) by omega)
    simp only [tl,th]
    omega

open Classical in
/-- The sites of the (H+1)-cell with the address of site 0 are the copies of its cell one row up. -/
lemma NN_row {n H : ℕ} (h : n ≤ H) (hx : x ∈ Xs) : NN n H (DD x) =
    ((Finset.Ico (tl (H+1) x) (th (H+1) x)).filter fun z =>
      addr (n+1) (zsh z x) = addr (n+1) x).card := by
  have hd := DD_mem_Xs hx
  have r := row_count H hx fun y => addr n y = addr n (DD x)
  rw [NN_at h hd]
  refine Eq.trans ?_ (r.symm.trans ?_)
  · congr 1; ext k
    rw [Finset.mem_filter,Finset.mem_filter]
    exact and_congr_right fun _ => and_comm.trans (addr_iff_key n (zsh_mem_Xs hd k) hd).symm
  · congr 1; ext z
    rw [Finset.mem_filter,Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    rw [TZ.addr_succ,TZ.addr_succ,Fin.cons_inj]

open Classical in
/-- With the letter of site 0 in addition they are the copies of its (n+1)-cell. -/
lemma NN_letter {n H : ℕ} (h : n ≤ H) (hx : x ∈ Xs) : NN (n+1) (H+1) x =
    ((Finset.Ico (tl (H+1) x) (th (H+1) x)).filter fun z =>
      zsh z x 0 = x 0 ∧ addr (n+1) (zsh z x) = addr (n+1) x).card := by
  rw [NN_at (Nat.succ_le_succ h) hx]
  congr 1
  refine Finset.filter_congr fun k _ => ?_
  exact and_comm.trans (addr_iff_key (n+1) (zsh_mem_Xs hx k) hx).symm

end Kol.Xb
