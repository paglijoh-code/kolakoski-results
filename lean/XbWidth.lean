import XbWord
import XbRun

/-! exact-birth, inequality (1): what the runs of the program mean. -/
namespace Kol.Xb
open Kol.FG List

/-- A common factor of the tile and a tile of height 11 has length l. -/
def Common (v : List Bool) (l : ℕ) : Prop := ∃ u, u <:+: Wty v ∧ Oc 11 u ∧ u.length = l

open Classical in
/-- The number k(U) of the note, for the tile U of type v. -/
noncomputable def kk (v : List Bool) : ℕ := Nat.findGreatest (Common v) (Lty v)

open Classical in
lemma kk_common (v : List Bool) : Common v (kk v) :=
  Nat.findGreatest_spec (P := Common v) (Nat.zero_le _)
    ⟨[],nil_infix,⟨[false]++replicate 11 false,by rw [mem_KS]; simp,nil_infix⟩,rfl⟩

lemma kk_cm (v : List Bool) : Cm (Wty v) (kk v) := by
  classical
  exact fun u h o => Nat.le_findGreatest h.length_le ⟨u,h,o,rfl⟩

/-- M(U) -/
noncomputable def MM (v : List Bool) : ℕ := min (Lty v) (kk v+8)

/-- |U|·F(U), with the natural logarithm. -/
noncomputable def Fw (v : List Bool) : ℝ :=
  Lty v*Real.log (Lty v)-2*Real.log 2*((Lty v:ℝ)-MM v)

/-! ### The program -/
lemma ex_eq (b : Bool) (w : List Bool) : XbP.ex b w = E b w := by
  induction w generalizing b with
  | nil => rfl
  | cons x w ih => cases x <;> simp [XbP.ex,E,ih,val,replicate_succ]

lemma rows_eq (w ts : List Bool) : XbP.rows w ts = Wf w ts := by
  induction ts generalizing w with
  | nil => rfl
  | cons t ts ih => rw [XbP.rows,ih,ex_eq]; rfl

lemma tile_eq (y : List Bool) : XbP.tile y = Wty y := by
  cases y with
  | nil => rfl
  | cons c s => exact rows_eq _ _

lemma mem_al {n : ℕ} {y : List Bool} : y ∈ XbP.al n ↔ y.length = n := by
  induction n generalizing y with
  | zero => simp [XbP.al]
  | succ n ih =>
    rw [XbP.al,mem_flatMap]
    constructor
    · rintro ⟨w,hw,h⟩
      rw [ih] at hw
      simp only [mem_cons,not_mem_nil,or_false] at h
      rcases h with rfl | rfl <;> simp [hw]
    · intro h
      rcases y with _ | ⟨c,s⟩
      · simp at h
      · refine ⟨s,ih.2 (by simpa using h),?_⟩
        cases c <;> simp

lemma nodup_al (n : ℕ) : (XbP.al n).Nodup := by
  induction n with
  | zero => simp [XbP.al]
  | succ n ih =>
    rw [XbP.al,nodup_flatMap]
    refine ⟨fun w _ => by simp,ih.imp fun {a b} h => ?_⟩
    rw [Function.onFun,List.disjoint_left]
    intro x hx hy
    simp only [mem_cons,not_mem_nil,or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with e | e <;> simp_all

lemma sum_al (n : ℕ) (f : List Bool → ℕ) : ((XbP.al (n+1)).map f).sum = ∑ y ∈ KS n, f y := by
  have e : KS n = (XbP.al (n+1)).toFinset := by ext y; rw [mem_KS,mem_toFinset,mem_al]
  rw [e,List.sum_toFinset f (nodup_al _)]

lemma enc_go (b : List Bool) (s : ℕ) :
    b.foldl (fun a b => 2*a+b.toNat) s = s*2^b.length+XbP.enc b := by
  induction b generalizing s with
  | nil => simp [XbP.enc]
  | cons c b ih =>
    have e : XbP.enc (c::b) = c.toNat*2^b.length+XbP.enc b := by
      rw [XbP.enc,foldl_cons,ih]; simp
    rw [foldl_cons,ih,e,length_cons,pow_succ]; ring

lemma enc_append (a b : List Bool) : XbP.enc (a++b) = XbP.enc a*2^b.length+XbP.enc b := by
  rw [XbP.enc,foldl_append,enc_go]; rfl

lemma enc_lt (b : List Bool) : XbP.enc b < 2^b.length := by
  induction b using reverseRecOn with
  | nil => simp [XbP.enc]
  | append_singleton b c ih =>
    rw [enc_append,length_append,length_singleton,pow_succ]
    have : XbP.enc [c] < 2 := by cases c <;> simp [XbP.enc]
    omega

lemma mem_wins {w u : List Bool} (h : u <:+: w) :
    XbP.enc u ∈ XbP.wins u.length (XbP.enc w,w.length) := by
  obtain ⟨s,t,rfl⟩ := h
  rw [XbP.wins,ite_eq_left (by simp; omega),mem_map]
  refine ⟨t.length,mem_range.2 (by simp; omega),?_⟩
  change (XbP.enc (s++u++t) >>> t.length) % 2^u.length = _
  rw [Nat.shiftRight_eq_div_pow,enc_append,enc_append,mul_comm _ (2^t.length),
    Nat.mul_add_div (by positivity),Nat.div_eq_of_lt (enc_lt t),add_zero,mul_comm _ (2^u.length),
    Nat.mul_add_mod,Nat.mod_eq_of_lt (enc_lt u)]

/-- The test of the program for one U. -/
def ps' (A : List (ℕ × ℕ)) (l : ℕ) (q : ℕ × ℕ) : Bool :=
  decide (l+7 < q.2) && (XbP.wins l q).all fun u =>
    !(Std.HashSet.ofList (A.flatMap (XbP.wins l))).contains u

lemma test_kk {v : List Bool} {l : ℕ} (h : ps' ((XbP.al 12).map XbP.code) l (XbP.code v) = true) :
    kk v < l ∧ l+7 < Lty v := by
  rw [ps',Bool.and_eq_true,decide_eq_true_eq,all_eq_true] at h
  obtain ⟨h1,h2⟩ := h
  have c : XbP.code v = (XbP.enc (Wty v),(Wty v).length) := by rw [XbP.code,tile_eq]
  rw [c] at h1 h2
  refine ⟨?_,h1⟩
  by_contra g
  obtain ⟨u,hu,⟨t,ht,i⟩,e⟩ := kk_common v
  have tl : (u.take l).length = l := by rw [length_take]; omega
  have a := mem_wins ((take_prefix l u).isInfix.trans hu)
  have b := mem_wins ((take_prefix l u).isInfix.trans i)
  rw [tl] at a b
  have z := h2 _ a
  rw [Bool.not_eq_true',Std.HashSet.contains_ofList] at z
  have m : XbP.enc (u.take l) ∈ ((XbP.al 12).map XbP.code).flatMap (XbP.wins l) := by
    refine mem_flatMap.2 ⟨XbP.code t,mem_map_of_mem (mem_al.2 (mem_KS.1 ht)),?_⟩
    rwa [XbP.code,tile_eq]
  rw [← contains_iff_mem,z] at m
  exact Bool.false_ne_true m

lemma total_le : (126736:ℕ) ≤ ∑ v ∈ KS 12, (Lty v-MM v) := by
  refine XbP.run_total.trans ?_
  have e : ∀ l, XbP.cnt ((XbP.al 12).map XbP.code) ((XbP.al (12+1)).map XbP.code) l =
      ∑ v ∈ KS 12, if ps' ((XbP.al 12).map XbP.code) l (XbP.code v) then 1 else 0 := fun l => by
    rw [← sum_al,XbP.cnt]
    change (filter (ps' ((XbP.al 12).map XbP.code) l) ((XbP.al (12+1)).map XbP.code)).length = _
    generalize ps' ((XbP.al 12).map XbP.code) l = p
    rw [filter_map,length_map]
    induction XbP.al (12+1) with
    | nil => rfl
    | cons a s ih =>
      rw [filter_cons,map_cons,sum_cons,← ih]
      by_cases h : p (XbP.code a) = true
      · simp [h]; ring
      · simp [h]
  have s : ∀ (f : ℕ → ℕ) k, ((List.range k).map f).sum = ∑ i ∈ Finset.range k, f i := fun f k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.range_succ,map_append,sum_append,ih,Finset.sum_range_succ]; simp
  rw [XbP.total]
  change ((List.range 113).map fun i => XbP.cnt ((XbP.al 12).map XbP.code)
    ((XbP.al (12+1)).map XbP.code) (143+i)).sum ≤ _
  rw [s,Finset.sum_congr rfl fun i _ => e (143+i),Finset.sum_comm]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [← Finset.card_filter]
  have c : (Finset.Ico (kk v+1) (Lty v-7)).card = Lty v-7-(kk v+1) := Nat.card_Ico _ _
  refine (Finset.card_le_card_of_injOn (fun i => 143+i) (fun i hi => ?_)
    (fun i _ j _ h => by simpa using h)).trans (c.le.trans (by unfold MM; omega))
  have := test_kk (Finset.mem_filter.1 hi).2
  change 143+i ∈ _
  exact Finset.mem_coe.2 (Finset.mem_Ico.2 ⟨by omega,by omega⟩)

lemma MM_le (v : List Bool) : MM v ≤ Lty v := min_le_left ..

lemma log_le (n : ℕ) : (n:ℝ)*Real.log n ≤ Real.log 2/1024*((n*(Nat.log2 (n^1024)+1) : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp
  have a : (n:ℝ)^1024 ≤ 2^(Nat.log2 (n^1024)+1) := by exact_mod_cast (Nat.lt_log2_self (n := n^1024)).le
  have b := Real.log_le_log (by positivity) a
  rw [Real.log_pow,Real.log_pow] at b
  have c : (0:ℝ) < n := by exact_mod_cast h
  have d : Real.log n ≤ Real.log 2/1024*((Nat.log2 (n^1024)+1 : ℕ) : ℝ) := by
    generalize Nat.log2 (n^1024)+1 = r at b ⊢
    push_cast at b ⊢
    linarith
  refine (mul_le_mul_of_nonneg_left d c.le).trans (le_of_eq ?_)
  push_cast; ring

lemma logs_gen (n K : ℕ) :
    ((XbP.al n).map fun y => (XbP.code y).2*(Nat.log2 ((XbP.code y).2^K)+1)).sum =
      ((XbP.al n).map fun v => Lty v*(Nat.log2 (Lty v^K)+1)).sum := by
  have g : ∀ v, (XbP.code v).2 = Lty v := fun v => by rw [XbP.code,tile_eq]; rfl
  simp only [g]

set_option exponentiation.threshold 1100 in
lemma logs_eq :
    ((XbP.al (12+1)).map fun v => Lty v*(Nat.log2 (Lty v^1024)+1)).sum = 7874778282 := by
  have h := XbP.run_logs
  unfold XbP.logs at h
  exact (logs_gen 13 1024).symm.trans h

/-- **Inequality (1)**, for natural logarithms and multiplied by 2·3¹². -/
theorem width : ∑ v ∈ KS 12, Fw v ≤ 2*3^12*(12*Real.log (3/2)-Real.log 2/50) := by
  have t : (126736:ℝ) ≤ ∑ v ∈ KS 12, ((Lty v:ℝ)-MM v) := by
    have := total_le
    have e : ((∑ v ∈ KS 12, (Lty v-MM v) : ℕ) : ℝ) = ∑ v ∈ KS 12, ((Lty v:ℝ)-MM v) := by
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun v _ => Nat.cast_sub (MM_le v)
    rw [← e]; exact_mod_cast this
  have l : ∑ v ∈ KS 12, (Lty v:ℝ)*Real.log (Lty v) ≤ Real.log 2/1024*7874778282 := by
    refine (Finset.sum_le_sum fun v _ => log_le (Lty v)).trans ?_
    rw [← Finset.mul_sum,← Nat.cast_sum,← sum_al 12 fun v => Lty v*(Nat.log2 (Lty v^1024)+1)]
    rw [logs_eq]; norm_num
  have a := Real.log_two_gt_d9; have b := Real.log_two_lt_d9
  have c := Real.log_three_gt_d9
  have p := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  unfold Fw
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,Real.log_div (by norm_num) (by norm_num)]
  have := mul_le_mul_of_nonneg_left t (show 0 ≤ 2*Real.log 2 by positivity)
  norm_num at *
  linarith

end Kol.Xb
#print axioms Kol.Xb.width
