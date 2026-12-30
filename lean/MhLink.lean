import MhDich
import MhMatch
import KcFreq
import XbRare

/-! `results/measures/matched-share`, the shares of finite blocks of expanded tiles: a block is a
finite word of a smooth row, expanded `t` times. -/
namespace Kol.Mh
open Kol.TT Kol.TZ Kol.FG Kol.Es Kol.Sr Set MeasureTheory Filter Topology
open Kol.Kc (cut cut_ty Lty_last mi mi_mi Lty_mi mi_KS length_mi empirical_clopen sum_count)
open Kol.OM (cpl)
variable {x y z : ℤ → Bool} {μ ν ξ η : Measure (ℤ → Bool)} {n t : ℕ} {u ts : List Bool}

/-- Exchange the last entry of a type, so that the letters of the bottom row are exchanged. -/
def fz (y : List Bool) : List Bool := (match y.reverse with
  | [] => []
  | b::u => (!b)::u).reverse

@[simp] lemma fz_nil : fz [] = [] := rfl
@[simp] lemma fz_snoc (u : List Bool) (b : Bool) : fz (u++[b]) = u++[!b] := by simp [fz]

lemma fz_fz (y : List Bool) : fz (fz y) = y := by
  rcases y.eq_nil_or_concat' with rfl | ⟨u,b,rfl⟩ <;> simp
lemma length_fz (y : List Bool) : (fz y).length = y.length := by
  rcases y.eq_nil_or_concat' with rfl | ⟨u,b,rfl⟩ <;> simp
lemma Lty_fz (y : List Bool) : Lty (fz y) = Lty y := by
  rcases y.eq_nil_or_concat' with rfl | ⟨u,b,rfl⟩
  · rfl
  · rw [fz_snoc,Lty_last,Lty_last u b]

/-- Complement and reflection of tile types commute. -/
lemma fz_mi (y : List Bool) : fz (mi y) = mi (fz y) := by
  rcases y.eq_nil_or_concat' with rfl | ⟨w,b,rfl⟩
  · rfl
  cases w with
  | nil => cases b <;> rfl
  | cons a s =>
    rw [fz_snoc,List.cons_append,List.cons_append,Kc.mi_cons,Kc.mi_cons,Bf_snoc,Bf_snoc,J,J,List.map_append,
      List.map_append]
    change fz ((a::_)++[_]) = _
    rw [fz_snoc]
    cases b <;> cases (Wf [a] s).length.bodd <;> rfl

lemma kz_fz (n : ℕ) (x : ℤ → Bool) : kz n (cpl x) = fz (kz n x) := by
  cases n with
  | zero => rfl
  | succ n => rw [kz_cpl,kz_succ,fz_snoc]

/-- The two versions: `rev = false` allows complementation only, `rev = true` also reversal. -/
def rho (rev : Bool) (y : List Bool) : List Bool := if rev then mi y else y

lemma sy (rev : Bool) (t : ℕ) : Sy fz (rho rev) Lty (KS t) where
  JJ := fz_fz
  rr y := by cases rev <;> simp [rho,mi_mi]
  comm y := by cases rev <;> simp [rho,fz_mi]
  wJ := Lty_fz
  wr y := by cases rev <;> simp [rho,Lty_mi]
  KJ y h := by rw [mem_KS] at *; rwa [length_fz]
  Kr y h := by cases rev <;> simp [rho,h,mi_KS]

/-- The list of the types of the tiles of a block: the word of `n` letters of the row `x` from place
0, expanded with the colours `ts`. -/
def blk (x : ℤ → Bool) (n : ℕ) (ts : List Bool) : List (List Bool) := cut (wd x 0 n) ts

/-- The optimal share of a block. -/
noncomputable def shr (rev : Bool) (x : ℤ → Bool) (n : ℕ) (ts : List Bool) : ℝ :=
  share fz (rho rev) Lty (blk x n ts)

/-- The optimal share for masses of the types. -/
noncomputable def gm (rev : Bool) (t : ℕ) (C : List Bool → ℝ) : ℝ :=
  (∑ y ∈ KS t, min (C y+C (rho rev y)) (C (fz y)+C (fz (rho rev y))))/2

/-- The law of the types gives the share of a law. -/
noncomputable def G (rev : Bool) (t : ℕ) (μ : Measure (ℤ → Bool)) : ℝ :=
  gm rev t fun y => μ.real {x | kz t x = y}

lemma cpl_type (μ : Measure (ℤ → Bool)) (n : ℕ) (y : List Bool) :
    (μ.map cpl).real {x | kz n x = y} = μ.real {x | kz n x = fz y} := by
  rw [map_measureReal_apply measurable_cpl (measurableSet_kz_eq n y)]
  congr 1; ext x
  simp only [mem_preimage,mem_ofPred_eq,kz_fz]
  exact ⟨fun h => by rw [← h,fz_fz],fun h => by rw [h,fz_fz]⟩

/-- F_t(μ) is the share for complementation. -/
theorem G_false (t : ℕ) (μ : Measure (ℤ → Bool)) : G false t μ = F t μ := by
  rw [G,gm,F,ov,Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [cpl_type]
  simp only [show ∀ y, rho false y = y from fun _ => rfl]
  rw [← two_mul,← two_mul,← mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  exact mul_div_cancel_left₀ _ (by norm_num)

/-- F_t(μ*) is the share with reversal. -/
theorem G_true (t : ℕ) (hμ : μ ∈ MX) : G true t μ = F t (star μ) := by
  rw [G,gm,F,ov,Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [cpl_type,star_real hμ,star_real hμ,Kc.kz_map_rf hμ,Kc.kz_map_rf hμ]
  rw [min_div_div_right (by norm_num : (0:ℝ) ≤ 2)]
  simp only [rho,ite_true,fz_mi]

/-- Every word of a smooth row can be expanded with every list of colours. -/
theorem lift (hx : x ∈ Xs) (ts : List Bool) :
    ∃ z ∈ Xs, DD^[ts.length] z = x ∧ ps ts.length z = ts ∧ tl ts.length z = 0 := by
  induction ts using List.reverseRecOn with
  | nil => exact ⟨x,hx,rfl,rfl,rfl⟩
  | append_singleton us c ih =>
    obtain ⟨z,hz,a,b,e⟩ := ih
    have q := lf_mem hz c
    have s : st (lf c z) = 0 := by
      have := q.2.1
      unfold IsRS at this
      rw [zero_sub] at this
      exact ite_eq_right this
    have h : hd (lf c z) = lf c z := by rw [hd,s,zsh_zero]
    have d : DD (lf c z) = z := by rw [DD,h,Dz_lf hz]
    have l : tl (us.length+1) (lf c z) = 0 := by rw [tl,s,d,e,h,rs_zero]; rfl
    refine ⟨lf c z,q.1,?_,?_,?_⟩ <;> rw [List.length_append,List.length_singleton]
    · rw [Function.iterate_succ_apply,d,a]
    · rw [ps,d,b,FG.ph,l,q.2.2]
    · exact l

/-- The number of bottom sites of a type in a stretch of a row. -/
noncomputable def sites (t : ℕ) (z : ℤ → Bool) (I : Finset ℤ) (u : List Bool) : ℝ :=
  ∑ s ∈ I, ({y | kz t y = u}.indicator (fun _ => (1:ℝ)) (zsh s z))

lemma sites_sum (t : ℕ) (z : ℤ → Bool) (I : Finset ℤ) : ∑ u ∈ KS t, sites t z I u = I.card := by
  unfold sites
  rw [Finset.sum_comm,Finset.sum_congr rfl fun s _ => show _ = (1:ℝ) from ?_,Finset.sum_const,nsmul_eq_mul,
    mul_one]
  simp only [indicator,mem_ofPred_eq]
  rw [Finset.sum_ite_eq,ite_eq_left (kz_mem_KS _ _)]

lemma sites_nonneg (t : ℕ) (z : ℤ → Bool) (I : Finset ℤ) (u : List Bool) : 0 ≤ sites t z I u :=
  Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) _

lemma blk_mem (h : ts.length = t) : ∀ v ∈ blk x n ts, v ∈ KS t := fun v hv => by
  rw [mem_KS,Kc.mem_cut hv,h]

/-- The sites of a block, counted by types. -/
lemma sites_blk (hz : z ∈ Xs) (h : tl t z = 0) (n : ℕ) (u : List Bool) :
    sites t z (Finset.Ico 0 (Dk.En t z n)) u = (blk (DD^[t] z) n (ps t z)).count u*Lty u := by
  set X := DD^[t] z with hX
  have mono := Dk.En_mono t hz
  have e0 : Dk.En t z ((0:ℕ):ℤ) = 0 := (Dk.En_zero t z).trans h
  have k : ((blk X n (ps t z)).count u:ℝ) = ct val (wd X 0 n) (ps t z) u := by
    rw [blk,cut_ty,ct,List.count,List.countP_map,List.countP_eq_length_filter]
    norm_cast
    change ((List.range _).filter _).length = ((List.range _).filter _).length
    congr 1
    refine List.filter_congr fun i _ => ?_
    simp only [beq_eq_decide,Function.comp_apply]
  rw [k,ct_real,length_wd,Finset.sum_mul]
  have q := sum_Ico_cells (fun s => ({y | kz t y = u}.indicator (fun _ => (1:ℝ)) (zsh s z)))
    (fun l => Dk.En t z l) (fun l => (mono (show (l:ℤ) < (l+1 : ℕ) by push_cast; omega)).le) n
  simp only [e0] at q
  rw [sites,q]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl := Finset.mem_range.1 hl
  have c : ∀ s ∈ Finset.Ico (Dk.En t z l) (Dk.En t z ((l+1 : ℕ):ℤ)), kz t (zsh s z) =
      Es.ty val (wd X 0 n) (ps t z) l := by
    intro s hs
    have hs := Finset.mem_Ico.1 hs
    push_cast at hs
    obtain ⟨a,b⟩ := cross t hz hs
    rw [show kz t (zsh s z) = DD^[t] (zsh s z) 0 :: ps t (zsh s z) from rfl,a,b,← hX]
    unfold Es.ty
    change (zsh l X 0 :: _) = (wd X 0 n).getD l false :: _
    rw [wd_get X hl,wd_take X hl.le,zsh_apply,zero_add]
  rw [Finset.sum_congr rfl fun s hs => show _ = if Es.ty val (wd X 0 n) (ps t z) l = u then (1:ℝ) else 0 by
    simp only [indicator,mem_ofPred_eq,c s hs],Finset.sum_const,Int.card_Ico,nsmul_eq_mul]
  split_ifs with k
  · rw [mul_one,one_mul]
    have lt := mono (lt_add_one (l:ℤ))
    have r := c (Dk.En t z l) (Finset.left_mem_Ico.2 (by push_cast; exact lt))
    have g := ln_int t (zsh_mem_Xs hz (Dk.En t z l))
    have i := Dk.En_zsh t hz (z := Dk.En t z l) (i := l) ⟨le_rfl,lt⟩
    have i0 := i 0
    have i1 := i 1
    rw [Dk.En_zero] at i0; rw [Dk.En_one] at i1; rw [add_zero] at i0
    rw [r,k,i0,i1] at g
    push_cast
    have : (Dk.En t z (l+1)-Dk.En t z l).toNat = Lty u := by omega
    exact_mod_cast this
  · simp

/-- The bottom length of a block. -/
lemma len_blk (hz : z ∈ Xs) (h : tl t z = 0) (n : ℕ) :
    ((((blk (DD^[t] z) n (ps t z)).map Lty).sum:ℕ):ℝ) = (Dk.En t z n).toNat := by
  have a := sites_sum t z (Finset.Ico 0 (Dk.En t z n))
  rw [Finset.sum_congr rfl fun u _ => sites_blk hz h n u,Int.card_Ico,sub_zero] at a
  rw [← a,← sum_count (KS t) (fun u => (Lty u:ℝ)) _ (blk_mem (length_ps t z))]
  induction blk (DD^[t] z) n (ps t z) with
  | nil => simp
  | cons b l ih => rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Nat.cast_add,ih]

/-- **The share of a block** is the share for the numbers of sites, up to `18·3^t` sites. -/
theorem shr_bounds (rev : Bool) (hz : z ∈ Xs) (h : tl t z = 0) (n : ℕ) :
    shr rev (DD^[t] z) n (ps t z)*(Dk.En t z n).toNat ≤ gm rev t (sites t z (Finset.Ico 0 (Dk.En t z n))) ∧
    gm rev t (sites t z (Finset.Ico 0 (Dk.En t z n))) ≤
      shr rev (DD^[t] z) n (ps t z)*(Dk.En t z n).toNat+18*3^t := by
  set l := blk (DD^[t] z) n (ps t z) with hl
  have b := best_bounds' (l := l) (sy rev t) (blk_mem (length_ps t z)) inferInstance
  have g : 2*gm rev t (sites t z (Finset.Ico 0 (Dk.En t z n))) = ((∑ y ∈ KS t, Lty y*
      min (l.count y+l.count (rho rev y)) (l.count (fz y)+l.count (fz (rho rev y))) : ℕ):ℝ) := by
    rw [gm,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),Nat.cast_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [sites_blk hz h,sites_blk hz h,sites_blk hz h,sites_blk hz h,(sy rev t).wJ,(sy rev t).wJ,(sy rev t).wr,
      ← add_mul,← add_mul,← min_mul_of_nonneg _ _ (Nat.cast_nonneg _)]
    push_cast; ring
  have s : shr rev (DD^[t] z) n (ps t z)*(Dk.En t z n).toNat = best fz (rho rev) Lty l := by
    rw [shr,share,← hl]
    have e := len_blk hz h n
    rw [← hl] at e
    rw [e]
    by_cases q : ((Dk.En t z n).toNat:ℝ) = 0
    · rw [q,mul_zero]
      have w : best fz (rho rev) Lty l ≤ (l.map Lty).sum := by
        classical
        refine Finset.sup_le fun σ _ => ?_
        rw [mlen,← Fin.sum_univ_fun_getElem l Lty]
        exact Finset.sum_le_sum fun i _ => by split_ifs <;> simp
      rw [q] at e
      have e' : (l.map Lty).sum = 0 := by exact_mod_cast e
      rw [e'] at w
      exact_mod_cast (Nat.le_zero.1 w).symm
    · exact div_mul_cancel₀ _ q
  have k : ∑ u ∈ KS t, (Lty u:ℝ) = 2*3^t := Xb.sum_L t
  have b1 := (Nat.cast_le (α := ℝ)).2 b.1
  have b2 := (Nat.cast_le (α := ℝ)).2 b.2
  rw [← g] at b1 b2
  push_cast at b1 b2
  rw [k] at b2
  rw [s]
  constructor <;> linarith

lemma gm_mono (rev : Bool) (t : ℕ) {C D E : List Bool → ℝ} (hD : ∀ y, 0 ≤ D y)
    (h : ∀ y, C y ≤ E y+D y) : gm rev t C ≤ gm rev t E+2*∑ y ∈ KS t, D y := by
  have r : ∑ y ∈ KS t, D (rho rev y) = ∑ y ∈ KS t, D y :=
    Finset.sum_nbij' (rho rev) (rho rev) (sy rev t).Kr (sy rev t).Kr (fun y _ => (sy rev t).rr y)
      (fun y _ => (sy rev t).rr y) fun _ _ => rfl
  have f : ∑ y ∈ KS t, D (fz y) = ∑ y ∈ KS t, D y :=
    Finset.sum_nbij' fz fz (sy rev t).KJ (sy rev t).KJ (fun y _ => (sy rev t).JJ y)
      (fun y _ => (sy rev t).JJ y) fun _ _ => rfl
  have f' : ∑ y ∈ KS t, D (fz (rho rev y)) = ∑ y ∈ KS t, D y := by
    rw [← r]
    exact Finset.sum_nbij' fz fz (sy rev t).KJ (sy rev t).KJ (fun y _ => (sy rev t).JJ y)
      (fun y _ => (sy rev t).JJ y) fun y _ => by rw [(sy rev t).comm]
  have a : ∑ y ∈ KS t, min (C y+C (rho rev y)) (C (fz y)+C (fz (rho rev y))) ≤
      ∑ y ∈ KS t, (min (E y+E (rho rev y)) (E (fz y)+E (fz (rho rev y)))+
        ((D y+D (rho rev y))+(D (fz y)+D (fz (rho rev y))))) := by
    refine Finset.sum_le_sum fun y _ => ?_
    have h1 := h y; have h2 := h (rho rev y); have h3 := h (fz y); have h4 := h (fz (rho rev y))
    have d1 := hD y; have d2 := hD (rho rev y); have d3 := hD (fz y); have d4 := hD (fz (rho rev y))
    rcases min_cases (E y+E (rho rev y)) (E (fz y)+E (fz (rho rev y))) with ⟨e,_⟩ | ⟨e,_⟩ <;> rw [e]
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,r,f,f'] at a
  unfold gm; linarith

end Kol.Mh
