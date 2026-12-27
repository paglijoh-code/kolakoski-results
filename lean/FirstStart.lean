import ReturnGaps
import KolakoskiCore.DekkingField

/-! First-start deficits. Retain a finite disagreement throughout paired descent. -/
namespace Kol.FirstStart
open Kol.SecondStart Kol.ReturnGaps Kol.PR Kol.MR Kol.FC Kol.RO

def Witness (t a b : ℕ) : Prop :=
  a ≤ b ∧ ∃ c d, a < c ∧ c ≤ d ∧ seg a b = seg c d ∧ phs t a = phs t c ∧ ¬ ceq a c

lemma all_bits {a c : ℕ} : ceq a c ↔ ∀ j, phs j a = phs j c := by
  refine ⟨fun h => ceq_col h,fun h i => ?_⟩
  exact (col_eq_iff _ _ _).mp (h (i+1)) i (by omega)

/-- Crossing the common pad preserves equality in both directions at every precision. -/
lemma lift_iff {a c x y l : ℕ} (hl : l ≤ 1) (hx : P a = x+l) (hy : P c = y+l)
    (bit : a.bodd = c.bodd) (letter : k x = k y) (m : ℕ) :
    phs (m+1) a = phs (m+1) c ↔ phs m x = phs m y := by
  rw [phs_succ, phs_succ, bit, List.cons.injEq, hx, hy]
  simp only [true_and]
  rcases Nat.eq_zero_or_pos l with h | h
  · simp [h]
  rw [show l = 1 by omega]
  exact Dek.phs_step_iff letter

theorem unequal_child {a c x y l : ℕ} (hl : l ≤ 1) (hx : P a = x+l) (hy : P c = y+l)
    (bit : a.bodd = c.bodd) (letter : k x = k y) :
    ¬ ceq a c ↔ ¬ ceq x y := by
  rw [all_bits, all_bits]
  apply not_congr
  constructor
  · exact fun h m => (lift_iff hl hx hy bit letter m).mp (h _)
  · intro h m
    cases m with
    | zero => rfl
    | succ m => exact (lift_iff hl hx hy bit letter m).mpr (h m)

lemma split_descent (n : ℕ) {x y J : ℕ} (order : x < y)
    (same : seg x (x+n) = seg y (y+n)) (bits : phs J x = phs J y) (diff : ¬ ceq x y) :
    ∃ a b t, Witness (J+t) a b ∧ b ≤ a+1 ∧ left^[t] a ≤ x ∧ x ≤ P^[t] a ∧
      x+n ≤ right^[t] b := by
  induction n using Nat.strong_induction_on generalizing x y J with
  | ind n ih =>
    by_cases hn : 2 ≤ n
    · obtain ⟨u,v,r,l,s,hl,hs,hu,hv,hr,_,huv,eq,bit,lt⟩ := decode_finite hn same bits
      have ur : u < r := P_lt_iff.mp (by omega)
      have first := MR.letters_eq same (i := 0) (by omega)
      simp only [Nat.add_zero] at first
      have par : u.bodd = r.bodd := by
        unfold MR.col at bit
        rw [phs_succ,phs_succ] at bit
        exact (List.cons.inj bit).1
      have dif := (unequal_child hl hu hr par first).mpr diff
      rw [show v = u + (v-u) by omega] at eq
      simp only [Nat.add_sub_cancel_left] at eq
      obtain ⟨a,b,t,h,w,lo,up,hi⟩ := ih (v-u) lt ur eq bit dif
      refine ⟨a,b,t+1,by rwa [show J+(t+1) = J+1+t by omega],w,?_,?_,?_⟩
      · rw [Function.iterate_succ_apply']
        exact (lm lo).trans (by unfold left; omega)
      · rw [iter_succ]
        exact le_trans (by omega : x ≤ P u) (P_mono up)
      · rw [Function.iterate_succ_apply']
        exact le_trans (by unfold right; omega : x+n ≤ right v)
          (rm (show v ≤ right^[t] b by omega))
    exact ⟨x,x+n,0,⟨by omega,y,y+n,order,by omega,same,bits,diff⟩,
      by omega,le_rfl,le_rfl,le_rfl⟩

lemma left_grows {a : ℕ} (ha : 3 ≤ a) : a+1 ≤ left a := by
  have h := SQ.P_add_ge ha
  rw [show P 3 = 5 by decide] at h
  unfold left
  omega

lemma grows {a : ℕ} (ha : 3 ≤ a) (t : ℕ) : a+t ≤ left^[t] a := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have := left_grows (show 3 ≤ left^[t] a by omega)
    omega


lemma pad_once {t a b : ℕ} (ha : 1 ≤ a) (h : Witness (t+1) a b) :
    Witness t (left a) (right b) := by
  obtain ⟨hab,c,d,ord,hcd,eq,bits,diff⟩ := h
  rw [phs_succ,phs_succ,List.cons.injEq] at bits
  have p := bits.1
  have q := bits.2
  have endbit : b.bodd = d.bodd := by
    have len := congrArg List.length eq
    rw [length_seg,length_seg] at len
    rw [← Nat.add_sub_of_le hab,← Nat.add_sub_of_le hcd, Nat.bodd_add,Nat.bodd_add,p,len]
  have ac := P_lt_iff.mpr ord
  have pa := ha.trans (le_P a)
  have pc : 1 ≤ P c := by omega
  have e : k (left a) = k (left c) := by
    unfold left
    rw [SQ.k_pred_P ha,SQ.k_pred_P (by omega),p]
  have la : left a + 1 = P a := by unfold left; omega
  have lc : left c + 1 = P c := by unfold left; omega
  have lab : left a ≤ P b := by have := P_mono hab; omega
  have lcd : left c ≤ P d := by have := P_mono hcd; omega
  refine ⟨lab.trans (Nat.le_succ _),left c,right d,by omega,lcd.trans (Nat.le_succ _),?_,?_,?_⟩
  · have inner : seg (P a) (P b) = seg (P c) (P d) := by
      rw [← E_seg hab,← E_seg hcd,eq,p]
    have wrap (i j : ℕ) (hij : i+1 ≤ j) :
        seg i (j+1) = [k i] ++ seg (i+1) j ++ [k j] := by
      rw [← seg_single,← seg_single,seg_append (by omega) hij,seg_append (by omega) (by omega)]
    unfold right
    rw [wrap _ _ (by rw [la]; exact P_mono hab),wrap (left c) _ (by rw [lc]; exact P_mono hcd),
      la,lc,e,inner,k_P,k_P,endbit]
  · apply (Dek.phs_step_iff e).mp
    rwa [la,lc]
  · exact (unequal_child le_rfl la.symm lc.symm p e).mp diff

lemma pad_many {t a b : ℕ} (ha : 3 ≤ a) (s : ℕ) (hs : s ≤ t) (h : Witness t a b) :
    Witness (t-s) (left^[s] a) (right^[s] b) := by
  induction s with
  | zero => exact h
  | succ s ih =>
    have prev := ih (by omega)
    rw [show t-s = t-(s+1)+1 by omega] at prev
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact pad_once (by have := grows ha s; omega) prev

def Excludes (H : ℕ) : Prop :=
  ∀ x z, H ≤ x → Witness 0 x z → z+12 < P x

lemma forget {a b t : ℕ} (h : Witness t a b) : Witness 0 a b := by
  obtain ⟨e,c,d,o,l,s,_,f⟩ := h
  exact ⟨e,c,d,o,l,s,rfl,f⟩

/-- Taking the same height H for every small seed makes the list finite. -/
lemma forced_gap {H t a b : ℕ} (he : Excludes H) (ha : 3 ≤ a)
    (ht : H ≤ t) (h : Witness t a b) :
    right^[H] b + 12 ≤ left (left^[H] a) := by
  have := he _ _ (by have := grows ha H; omega : H ≤ left^[H] a)
    (forget (pad_many ha H ht h))
  unfold left at *
  omega

lemma seed_two {H t b : ℕ} (he : Excludes H) (ht : H+2 ≤ t)
    (h : Witness t 2 b) : False := by
  obtain ⟨_,c,_,ord,_,_,bits,diff⟩ := h
  rw [show t = t-1+1 by omega,phs_succ,phs_succ,List.cons.injEq,P_two] at bits
  have h3 : Witness (t-1) 3 3 := by
    have p : 3 < P c := by rw [← P_two]; exact P_lt_iff.mpr ord
    refine ⟨le_rfl,P c,P c,p,le_rfl,?_,bits.2,?_⟩
    · have empty (i : ℕ) : seg i i = [] := List.length_eq_zero_iff.mp (by rw [length_seg]; omega)
      rw [empty,empty]
    · intro bad
      apply diff
      apply ceq_of_P bits.1
      rwa [P_two]
  have meet (i : ℕ) : P (left^[i+1] 3) ≤ right^[i+1] 3 := by
    induction i with
    | zero => decide +kernel
    | succ i ih =>
      rw [Function.iterate_succ_apply' left,Function.iterate_succ_apply' right]
      exact (P_mono ((Nat.sub_le _ 1).trans ih)).trans (Nat.le_succ _)
  have late := grows (le_refl 3) (H+1)
  have := he _ _ (by omega : H ≤ left^[H+1] 3)
    (forget (pad_many (le_refl 3) (H+1) (by omega) h3))
  have := meet H
  omega


def limitCut (H : ℕ) := right^[H] 60 + left 60 + 4

theorem seed_list {H x z : ℕ} (he : Excludes H)
    (late : P^[H+2] 60 < x) (h : Witness 0 x z) :
    ∃ u k : ℕ, 3 ≤ u ∧ u ≤ limitCut H ∧ x ≤ P^[k] u ∧
      z + 1 + gap u k ≤ P x := by
  obtain ⟨xz,c,d,order,hcd,eq,bits,diff⟩ := h
  have len := congrArg List.length eq
  rw [length_seg,length_seg] at len
  have same : seg x (x+(z-x)) = seg c (c+(z-x)) := by
    rw [Nat.add_sub_of_le xz,len,Nat.add_sub_of_le hcd,eq]
  obtain ⟨a,b,t,w,width,l,up,r⟩ := split_descent _ order same bits diff
  rw [Nat.zero_add] at w
  rw [Nat.add_sub_of_le xz] at r
  by_cases big : 60 ≤ a
  · obtain ⟨v,j,hv,hc,lo,hi⟩ := enlarge (by decide : 41 ≤ 60) big
    have hl : left^[t+j] v ≤ x := by
      rw [Function.iterate_add_apply]
      exact ((lm.iterate t) lo).trans l
    have hr : z ≤ right^[t+j] (v+1) := by
      rw [Function.iterate_add_apply]
      exact r.trans ((rm.iterate t) (width.trans hi))
    have bound : v+4+6 ≤ left v := by unfold left; have := P_four v; omega
    obtain ⟨hu,hg⟩ := triple (by omega : v+1+3 ≤ v+4) bound hl hr
    exact ⟨v+4,t+j,by omega,by unfold limitCut; omega,xz.trans hu,hg⟩
  have deep : H+2 ≤ t := by
    by_contra! ht
    have mono : Monotone (fun i => P^[i] 60) := by
      apply monotone_nat_of_le_succ
      intro i
      rw [iter_succ]
      exact le_P _
    exact (not_le_of_gt late) (up.trans ((iter_mono t (by omega : a ≤ 60)).trans (mono ht.le)))
  have start : 3 ≤ a := by
    by_contra! small
    by_cases two : a = 2
    · subst a; exact seed_two he deep w
    have one := up.trans (iter_mono t (show a ≤ 1 by omega))
    rw [Function.iterate_fixed (by decide : P 1 = 1)] at one
    have high : 60 ≤ P^[H+2] 60 := by
      have mon : Monotone (fun i => P^[i] 60) := monotone_nat_of_le_succ (fun i => by rw [iter_succ]; exact le_P _)
      exact mon (Nat.zero_le (H+2))
    omega
  have g := forced_gap he start (by omega) w
  set u := right^[H] b + 3
  have upper : u ≤ limitCut H := by
    have := (rm.iterate H) (show b ≤ 60 by omega)
    unfold limitCut
    omega
  have h1 : left^[t-H] (left^[H] a) ≤ x := by
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel (by omega)]
    exact l
  have h2 : z ≤ right^[t-H] (right^[H] b) := by
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel (by omega)]
    exact r
  obtain ⟨hu,hg⟩ := triple (le_refl u) (by omega) h1 h2
  exact ⟨u,t-H,by omega,upper,xz.trans hu,hg⟩

lemma uniform3 (m : ℕ) (all : ∀ u, 3 ≤ u → u ≤ m → thick u) :
    ∃ C K : ℕ, ∀ u, 3 ≤ u → u ≤ m → ∀ k ≥ K, P^[k] 2 ≤ C * gap u k := by
  induction m with
  | zero => exact ⟨0,0,fun u hu hm => by omega⟩
  | succ m ih =>
    obtain ⟨C,K,h⟩ := ih (fun u l r => all u l (by omega))
    by_cases big : 3 ≤ m+1
    · obtain ⟨D,L,g⟩ := all _ big le_rfl
      refine ⟨max C D,max K L,fun u l r k hk => ?_⟩
      rcases Nat.eq_or_lt_of_le r with rfl | lt
      · exact (g k (by omega)).trans (Nat.mul_le_mul_right _ (le_max_right _ _))
      · exact (h u l (by omega) k (by omega)).trans (Nat.mul_le_mul_right _ (le_max_left _ _))
    · exact ⟨0,0,fun u l r => by omega⟩


lemma scale {u m : ℕ} (hu : u ≤ m) (k : ℕ) :
    P^[k] u ≤ 2^m * P^[k] 2 := by
  have reach (j : ℕ) : j+2 ≤ P^[j] 2 := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      rw [iter_succ]
      have := SQ.P_add_ge (show 2 ≤ P^[j] 2 by omega)
      rw [P_two] at this
      omega
  have grow (a j : ℕ) : P^[j] a ≤ 2^j * a := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [iter_succ, pow_succ, mul_comm (2^j), mul_assoc]
      exact (P_le_two _).trans (Nat.mul_le_mul_left 2 ih)
  have h := iter_mono k (hu.trans (show m ≤ P^[m] 2 by have := reach m; omega))
  rw [← Function.iterate_add_apply, Nat.add_comm k, Function.iterate_add_apply] at h
  exact h.trans (grow _ _)

def Margin : Prop := ∃ C X : ℕ, 0 < C ∧ ∀ x z, X ≤ x → Witness 0 x z →
  x ≤ C * (P x - z)

theorem margin_of_thick {H : ℕ} (he : Excludes H)
    (all : ∀ u, 3 ≤ u → u ≤ limitCut H → thick u) : Margin := by
  obtain ⟨C,K,h⟩ := uniform3 _ all
  refine ⟨2^(limitCut H)*C+1,P^[H+2] 60 + 1 + P^[K] (limitCut H),by omega,
    fun x z late repeatWord => ?_⟩
  obtain ⟨u,k,lo,hi,hx,hgap⟩ := seed_list he (by omega) repeatWord
  have hk : K ≤ k := by
    by_contra! bad
    have mono : Monotone (fun j => P^[j] (limitCut H)) := by
      apply monotone_nat_of_le_succ
      intro j
      rw [iter_succ]
      exact le_P _
    have : x ≤ P^[K] (limitCut H) := hx.trans ((iter_mono k hi).trans (mono bad.le))
    omega
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
  rw [mul_assoc]
  exact (hx.trans (scale hi k)).trans (Nat.mul_le_mul_left _
    ((h u lo hi k hk).trans (Nat.mul_le_mul_left C (by omega))))

open Filter Topology

theorem collapse {H : ℕ} (he : Excludes H) (fail : ¬ Margin) :
    ∃ (u : ℕ) (f : ℕ → ℕ), 3 ≤ u ∧ u ≤ limitCut H ∧ Tendsto f atTop atTop ∧
      Tendsto (fun i => (gap u (f i) : ℝ) / P^[f i] 2) atTop (𝓝 0) := by
  have h := mt (margin_of_thick he) fail
  unfold thick at h
  push Not at h
  obtain ⟨u,lo,hi,g⟩ := h
  choose f hf using fun i => g (i+1) i
  refine ⟨u,f,lo,hi,tendsto_atTop_mono (fun i => (hf i).1) tendsto_id,?_⟩
  refine squeeze_zero (fun i => by positivity) ?_ tendsto_one_div_add_atTop_nhds_zero_nat
  intro i
  have hp : 0 < (P^[f i] 2 : ℝ) := by
    exact_mod_cast (show 0 < P^[f i] 2 by have := (hf i).2; omega)
  rw [div_le_div_iff₀ hp (by positivity), one_mul, mul_comm]
  exact_mod_cast (hf i).2.le

/-- The signed earlier-start deficit tends to zero relative to x.
The bounded-deficit exclusion makes the subtraction positive eventually. -/
theorem first_start {H : ℕ} (he : Excludes H) {x z : ℕ → ℕ}
    (late : Tendsto x atTop atTop) (rep : ∀ i, Witness 0 (x i) (z i))
    (small : Tendsto (fun i => ((P (x i) : ℝ) - z i) / x i) atTop (𝓝 0)) :
    ∃ (u : ℕ) (f : ℕ → ℕ), 3 ≤ u ∧ u ≤ limitCut H ∧ Tendsto f atTop atTop ∧
      Tendsto (fun i => (gap u (f i) : ℝ) / P^[f i] 2) atTop (𝓝 0) := by
  apply collapse he
  rintro ⟨C,X,hC,h⟩
  have cp : (0:ℝ) < C := by exact_mod_cast hC
  obtain ⟨i,hx,hs⟩ := ((late.eventually (eventually_ge_atTop (X+H+1))).and
    (small.eventually (gt_mem_nhds (by positivity : (0:ℝ) < 1/C)))).exists
  change X+H+1 ≤ x i at hx
  change ((P (x i) : ℝ) - z i) / x i < 1/C at hs
  have pos : (0:ℝ) < x i := by exact_mod_cast (show 0 < x i by omega)
  rw [div_lt_div_iff₀ pos cp] at hs
  have hz := he _ _ (by omega : H ≤ x i) (rep i)
  have hl : (x i : ℝ) ≤ C * ((P (x i) : ℝ) - z i) := by
    rw [← Nat.cast_sub (by omega : z i ≤ P (x i))]
    exact_mod_cast h _ _ (by omega : X ≤ x i) (rep i)
  linarith


/-- The first eligible marker argument. 'next' is the first eligible cut
in the next row for residue u−1. 'eligible' already incorporates the current
residue. The dynamical inputs about eligible markers are explicit. -/
theorem marker_window {x n L G row stop f next : ℕ} {eligible marker : ℕ → Prop}
    (loc : row ≤ x) (inside : x < stop) (step : stop = P row)
    (sentinel : f ≤ stop) (nextEnd : next ≤ P stop)
    (first : ∀ z, row ≤ z → z < stop → eligible z → f ≤ z)
    (realMarker : f < stop → row ≤ f ∧ eligible f)
    (cover : ∃ z, x ≤ z ∧ z+L ≤ x+G ∧ eligible z)
    (wholly : ∀ z, x ≤ z → z+L ≤ x+n → marker z → eligible z)
    (image : ∀ z, row ≤ z → eligible z → marker (P z) ∧ ¬ eligible (P z))
    (advance : ∀ z, row ≤ z → z < stop → eligible z → next ≤ P z) :
    f ≤ x+G ∧ x+n < P f + L + 2*G ∧ next ≤ P f := by
  have conflict (z : ℕ) (l : row ≤ z) (e : eligible z) : x+n < P z + L := by
    by_contra! endpt
    obtain ⟨m,no⟩ := image z l e
    exact no (wholly _ (by have := P_mono l; omega) endpt m)
  obtain ⟨z,lo,hi,good⟩ := cover
  have le : f ≤ z := by
    by_cases small : z < stop
    · exact first z (by omega) small good
    omega
  refine ⟨by omega,?_⟩
  rcases Nat.eq_or_lt_of_le sentinel with eq | lt
  · have bad := conflict z (by omega) good
    have s := FC.run_sum f (z-f)
    rw [Nat.add_sub_of_le le] at s
    have := P_mono le
    exact ⟨by omega,by rwa [eq]⟩
  · obtain ⟨l,e⟩ := realMarker lt
    have := conflict f l e
    exact ⟨by omega,advance f l lt e⟩

theorem deficit_window {x n f L G b : ℕ}
    (lo : f ≤ x+G) (hi : x+n < P f + L + 2*G)
    (deficit : P x ≤ x+n+b) :
    f-G ≤ x ∧ x ≤ f+b+L+2*G := by
  by_cases h : f ≤ x
  · have := SQ.P_add_ge h
    omega
  omega

#print axioms seed_list
#print axioms margin_of_thick
#print axioms first_start
#print axioms marker_window
end Kol.FirstStart
