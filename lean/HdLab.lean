import HdChg
import CpRare
import UqLate
import DkLate

/-!
# measures/history-density, Appendix D: the h-address as a label

* `ad h x`: the h-address of site 0 (the type of its h-cell with its place in the cell), written as a word.
* `ad_iff`: the later sites with this address are the sites in the same place of the later cells of the same type.
* `next_letter`: two cells of the same h-type have the same letter number h+1 iff their distance is even.
* `share`: the (h+1)-share at the row Δ^h x is the h-share times the even share of the distances.
-/

namespace Kol.Hd
open Set Filter Topology Kol.Uq
open Dk hiding pt
open FG hiding Q
open TT hiding rs
open TZ hiding lt
open DZ.Ray (R Agr Cy)
open Kol.Fx (gw Le gw_digit)

variable {x y : ℤ → Bool}

/-- The h-address of site 0. -/
def ad (h : ℕ) (x : ℤ → Bool) : List Bool := kz h x++List.replicate (-tl h x).toNat true

lemma len_kz (h : ℕ) (x : ℤ → Bool) : (kz h x).length = h+1 := by
  rw [kz,List.length_cons,length_ps]

lemma ad_eq (h : ℕ) (hx : x ∈ Xs) (hy : y ∈ Xs) : ad h y = ad h x ↔ kz h y = kz h x ∧ tl h y = tl h x := by
  have a := (tl_nonpos_th_pos h hx).1
  have b := (tl_nonpos_th_pos h hy).1
  constructor
  · intro e
    have := List.append_inj e (by rw [len_kz,len_kz])
    refine ⟨this.1,?_⟩
    have := congrArg List.length this.2
    rw [List.length_replicate,List.length_replicate] at this
    omega
  · rintro ⟨e,f⟩; rw [ad,ad,e,f]

lemma len_cell (h : ℕ) (hx : x ∈ Xs) (hy : y ∈ Xs) (e : kz h y = kz h x) : th h y-tl h y = th h x-tl h x := by
  have a := congrArg List.length (wd_tile h hx)
  have b := congrArg List.length (wd_tile h hy)
  rw [length_wd] at a b
  rw [e,← a] at b
  have := tl_nonpos_th_pos h hx
  have := tl_nonpos_th_pos h hy
  omega

/-- The distance of the starts of cell 0 and cell k. -/
def ds (h : ℕ) (x : ℤ → Bool) (k : ℕ) : ℕ := (Dk.En h x k-Dk.En h x 0).toNat

lemma ds_cast (h : ℕ) (hx : x ∈ Xs) (k : ℕ) : (ds h x k:ℤ) = Dk.En h x k-Dk.En h x 0 := by
  have := (Dk.En_mono h hx).monotone (show (0:ℤ) ≤ k by omega)
  exact Int.toNat_of_nonneg (by omega)
lemma ds_mono (h : ℕ) (hx : x ∈ Xs) : StrictMono (ds h x) := fun i j ij => by
  have := Dk.En_mono h hx (show (i:ℤ) < j by exact_mod_cast ij)
  have a := ds_cast h hx i
  have b := ds_cast h hx j
  omega

theorem ad_iff (h : ℕ) (hx : x ∈ Xs) (j : ℕ) :
    ad h (zsh j x) = ad h x ↔ ∃ k : ℕ, j = ds h x k ∧ kz h (zsh (Dk.En h x k) x) = kz h x := by
  rw [ad_eq h hx (zsh_mem_Xs hx _)]
  have p := tl_nonpos_th_pos h hx
  have e0 := Dk.En_zero h x
  have e1 := Dk.En_one h x
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨i,hi⟩ := Dk.exists_tile h hx j
    have t := (Dk.tile_start h hx hi).1
    have i0 : 0 ≤ i := by
      by_contra c
      have := (Dk.En_mono h hx).monotone (show i+1 ≤ 0 by omega)
      omega
    obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le i0
    refine ⟨k,?_,(Dk.kz_start h hx hi).trans a⟩
    have := ds_cast h hx k
    omega
  · rintro ⟨k,rfl,e⟩
    have c := ds_cast h hx k
    have m := Dk.En_mono h hx (show (k:ℤ) < k+1 by omega)
    have l := len_cell h hx (zsh_mem_Xs hx _) e
    have t := Dk.tile_start h hx (i := k) (z := Dk.En h x k) ⟨le_rfl,m⟩
    have hi : Dk.En h x k ≤ (ds h x k:ℤ) ∧ (ds h x k:ℤ) < Dk.En h x (k+1) := by omega
    refine ⟨(Dk.kz_start h hx hi).symm.trans e,?_⟩
    rw [(Dk.tile_start h hx hi).1]; omega

/-! ### The next letter -/

lemma first_digit (z : Z) (n : ℕ) : (mv n z).2 0 = (z.2 0 ^^ n.bodd) := by
  show gw (wd z.1 0 n) z.2 0 = _
  rw [gw_digit,Fx.Le_zero,length_wd]

theorem next_letter (h : ℕ) {z : Z} (hx : z.1 ∈ Xs) (k : ℕ) :
    (k:ℤ) ∈ Sm (h+1) (Uq.up^[h] z) ↔ (k:ℤ) ∈ Sm h (Uq.up^[h] z) ∧ (ds h z.1 k).bodd = false := by
  have e := congrArg (fun w : Z => w.2 h) (up_En h z hx k)
  have a := col_far h z hx 0
  have b := col_far h (mv (Dk.En h z.1 k) z) (zsh_mem_Xs hx _) 0
  have t : tl h (mv (Dk.En h z.1 k) z).1 = 0 := by
    have m := Dk.En_mono h hx (show (k:ℤ) < k+1 by omega)
    have := (Dk.tile_start h hx (i := k) (z := Dk.En h z.1 k) ⟨le_rfl,m⟩).1
    rw [sub_self] at this; exact this
  rw [add_zero] at a b
  rw [t,mv_zero,show Dk.En h z.1 k = tl h z.1+(ds h z.1 k:ℤ) by rw [ds_cast h hx,Dk.En_zero]; ring,← mv_mv,
    first_digit,← a] at b
  have c : (cr (Uq.up^[h] z).1 k (Uq.up^[h] z).2) h = ((Uq.up^[h] z).2 h ^^ (ds h z.1 k).bodd) := by
    rw [← b]; refine Eq.trans e.symm ?_
    rw [mv_mv,ds_cast h hx,Dk.En_zero,add_sub_cancel]
  constructor
  · rintro ⟨p,q⟩
    have q := agr_last.1 q
    refine ⟨⟨p,q.1⟩,?_⟩
    have := q.2
    rw [c] at this
    revert this
    cases (Uq.up^[h] z).2 h <;> cases (ds h z.1 k).bodd <;> simp
  · rintro ⟨⟨p,q⟩,r⟩
    exact ⟨p,agr_last.2 ⟨q,by rw [c,r,Bool.xor_false]⟩⟩

/-! ### Counting -/

open Classical in
/-- Sums over the first copies are sums over the first cells. -/
lemma sum_nth {p S : ℕ → Prop} {e : ℕ → ℕ} (m : StrictMono e) (h : ∀ j, p j ↔ ∃ k, j = e k ∧ S k) (g : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ Finset.range ((Finset.range N).filter S).card, g (Nat.nth p i) = ∑ k ∈ (Finset.range N).filter S, g (e k) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.range_add_one,Finset.filter_insert]
    split_ifs with s
    · have n : N ∉ (Finset.range N).filter S := by simp
      rw [Finset.card_insert_of_notMem n,Finset.sum_range_succ,ih,Finset.sum_insert n,add_comm]
      congr 2
      have c : Nat.count p (e N) = ((Finset.range N).filter S).card := by
        rw [Nat.count_eq_card_filter_range,← Finset.card_image_of_injective ((Finset.range N).filter S) m.injective]
        congr 1
        ext j
        simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_image,h]
        constructor
        · rintro ⟨a,k,rfl,b⟩; exact ⟨k,⟨m.lt_iff_lt.1 a,b⟩,rfl⟩
        · rintro ⟨k,⟨a,b⟩,rfl⟩; exact ⟨m a,k,rfl,b⟩
      rw [← c]
      exact Nat.nth_count ((h _).2 ⟨N,rfl,s⟩)
    · exact ih

theorem count_even (h : ℕ) {z : Z} (hx : z.1 ∈ Xs) (N : ℕ) :
    ∑ i ∈ Finset.range (cn 1 (Sm h (Uq.up^[h] z)) N), FL.sg (Cp.lb Cp.pI (Cp.tm (ad h) i z.1) z.1) =
      2*(cn 1 (Sm (h+1) (Uq.up^[h] z)) N:ℝ)-cn 1 (Sm h (Uq.up^[h] z)) N := by
  classical
  have q (j : ℕ) : ad h (zsh j z.1) = ad h z.1 ↔ ∃ k : ℕ, j = ds h z.1 k ∧ 1*(k:ℤ) ∈ Sm h (Uq.up^[h] z) := by
    rw [ad_iff h hx]
    exact exists_congr fun k => and_congr Iff.rfl (by rw [one_mul]; exact kz_Sm h hx k)
  simp only [Cp.lb_index]
  have := sum_nth (ds_mono h hx) q (fun n => FL.sg n.bodd) N
  refine this.trans ?_
  have e : (Finset.range N).filter (fun k : ℕ => 1*(k:ℤ) ∈ Sm (h+1) (Uq.up^[h] z)) =
      ((Finset.range N).filter fun k : ℕ => 1*(k:ℤ) ∈ Sm h (Uq.up^[h] z)).filter fun k => (ds h z.1 k).bodd = false := by
    rw [Finset.filter_filter]
    refine Finset.filter_congr fun k _ => ?_
    rw [one_mul]; exact next_letter h hx k
  have c1 : cn 1 (Sm (h+1) (Uq.up^[h] z)) N = _ := congrArg Finset.card e
  rw [c1]
  show _ = 2*(_:ℝ)-(((Finset.range N).filter fun k : ℕ => 1*(k:ℤ) ∈ Sm h (Uq.up^[h] z)).card:ℝ)
  generalize (Finset.range N).filter (fun k : ℕ => 1*(k:ℤ) ∈ Sm h (Uq.up^[h] z)) = T
  rw [Finset.card_filter,Finset.card_eq_sum_ones]; push_cast
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  cases (ds h z.1 k).bodd <;> simp [FL.sg]; norm_num

/-- **The share of the (h+1)-type inside the h-type.** -/
theorem share (h : ℕ) {z : Z} (hx : z.1 ∈ Xs) {a b : ℝ}
    (ha : Tendsto (fun N : ℕ => (cn 1 (Sm h (Uq.up^[h] z)) N:ℝ)/N) atTop (𝓝 a))
    (hb : Tendsto (fun N : ℕ => (cn 1 (Sm (h+1) (Uq.up^[h] z)) N:ℝ)/N) atTop (𝓝 b)) (a0 : 0 < a)
    (l : Tendsto (fun K => Cp.ms Cp.pI (ad h) K z.1) atTop (𝓝 (Cp.dl (ad h) z.1))) :
    1-b/a = Cp.ra (ad h) z.1/2 := by
  have t : Tendsto (fun N : ℕ => (cn 1 (Sm h (Uq.up^[h] z)) N:ℝ)) atTop atTop := by
    refine (ha.pos_mul_atTop a0 tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact div_mul_cancel₀ _ (by positivity)
  have t' := tendsto_natCast_atTop_iff.1 t
  have u := l.comp t'
  have v : Tendsto (fun N : ℕ => 2*(((cn 1 (Sm (h+1) (Uq.up^[h] z)) N:ℝ)/N)/((cn 1 (Sm h (Uq.up^[h] z)) N:ℝ)/N))-1)
      atTop (𝓝 (2*(b/a)-1)) := ((hb.div ha a0.ne').const_mul 2).sub_const 1
  have w : Cp.dl (ad h) z.1 = 2*(b/a)-1 := by
    refine tendsto_nhds_unique u (v.congr' ?_)
    filter_upwards [eventually_gt_atTop 0,t.eventually_gt_atTop 0] with N hN hc
    have hN : (0:ℝ) < N := by exact_mod_cast hN
    show _ = (∑ k ∈ Finset.range _,_)/_
    rw [count_even h hx]
    field_simp
  rw [Cp.ra,w]; ring

end Kol.Hd
