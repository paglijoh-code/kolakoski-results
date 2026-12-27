import ChInst

/-! finitely-many-subsystems, Corollary 5: finitely many minimal subsystems. -/
namespace Kol.CH
open List Set TT TZ OM FG DZ Function Filter Topology
open Kol.ReturnGaps Kol.CX Kol.FS

section two
variable {A B : Set (List Bool)} {n : ℕ} {Y : Set (ℤ → Bool)}

/-- The number of words of length n that both letters can follow. -/
noncomputable def two (A : Set (List Bool)) (n : ℕ) : ℕ := (wn {w | ∀ y, w ++ [y] ∈ A} n).card

lemma two_mono (h : A ⊆ B) (n : ℕ) : two A n ≤ two B n := 
  wn_mono (A := {w | ∀ y, w ++ [y] ∈ A}) (B := {w | ∀ y, w ++ [y] ∈ B}) (fun _ hw y => h (hw y)) n

lemma diff_eq (pre : ∀ w y, w ++ [y] ∈ A → w ∈ A) (ext : ∀ w ∈ A, ∃ y, w ++ [y] ∈ A) (n : ℕ) :
    (wn A (n+1)).card = (wn A n).card+two A n := by
  classical
  let T (y : Bool) := wn {w | w ++ [y] ∈ A} n
  have e : wn A (n+1) = (T true).image (· ++ [true]) ∪ (T false).image (· ++ [false]) := by
    ext z
    simp only [Finset.mem_union,Finset.mem_image]
    constructor
    · intro h
      obtain ⟨l,m⟩ := mem_wn.1 h
      obtain rfl | ⟨u,y,rfl⟩ := eq_nil_or_concat' z
      · simp at l
      · have : u.length = n := by simpa using l
        cases y
        · exact Or.inr ⟨u,mem_wn.2 ⟨this,m⟩,rfl⟩
        · exact Or.inl ⟨u,mem_wn.2 ⟨this,m⟩,rfl⟩
    · rintro (⟨u,h,rfl⟩ | ⟨u,h,rfl⟩)
      · obtain ⟨l,m⟩ := mem_wn.1 h; exact mem_wn.2 ⟨by simp [l],m⟩
      · obtain ⟨l,m⟩ := mem_wn.1 h; exact mem_wn.2 ⟨by simp [l],m⟩
  have d : Disjoint ((T true).image (· ++ [true])) ((T false).image (· ++ [false])) :=
    Finset.disjoint_left.2 fun z h h' => by
      obtain ⟨u,-,rfl⟩ := Finset.mem_image.1 h
      obtain ⟨v,-,q⟩ := Finset.mem_image.1 h'
      simpa using (append_inj' q rfl).2
  have inj (y : Bool) : ((T y).image (· ++ [y])).card = (T y).card :=
    Finset.card_image_of_injective _ (append_left_injective _)
  have un : T true ∪ T false = wn A n := by
    ext w
    simp only [T,Finset.mem_union,mem_wn]
    constructor
    · rintro (h | h)
      · exact ⟨h.1,pre _ _ h.2⟩
      · exact ⟨h.1,pre _ _ h.2⟩
    · rintro ⟨l,m⟩
      obtain ⟨y,hy⟩ := ext w m
      cases y
      · exact Or.inr ⟨l,hy⟩
      · exact Or.inl ⟨l,hy⟩
  have it : T true ∩ T false = wn {w | ∀ y, w ++ [y] ∈ A} n := by
    ext w
    simp only [T,Finset.mem_inter,mem_wn]
    exact ⟨fun h => ⟨h.1.1,fun y => by cases y; exacts [h.2.2,h.1.2]⟩,
      fun h => ⟨⟨h.1,h.2 _⟩,h.1,h.2 _⟩⟩
  rw [e,Finset.card_union_of_disjoint d,inj,inj,← un,two,← it,Finset.card_union_add_card_inter]

lemma cx_diff (n : ℕ) : cx Y (n+1) = cx Y n+two (Lg Y) n :=
  diff_eq (fun _ _ h => Lg_infix (prefix_append _ _).isInfix h) (fun w hw => by
    obtain ⟨a,b,h⟩ := extends_both hw
    exact ⟨b,Lg_infix (suffix_cons a _).isInfix h⟩) n

lemma pc_diff (n : ℕ) : CX.pc (n+1) = CX.pc n+two LK n :=
  diff_eq (A := LK) (fun u v h => by
    obtain ⟨x,h⟩ := h
    obtain ⟨y,h⟩ := h.infix (prefix_append u [v]).isInfix
    exact ⟨_,h⟩) (fun _ => LK_ext) n

lemma pp_diff (n : ℕ) : pp (n+1) = pp n+two LP n :=
  diff_eq (fun _ _ h => lt_of_lt_of_le (show 0 < BD _ from h) (BD_infix (prefix_append _ _).isInfix))
    (fun w hw => by
      obtain ⟨x,l,h,a,b,e,a0⟩ := window (l := 0) (N := w.length+1) hw (by omega)
      obtain rfl := length_eq_zero_iff.1 a0
      rw [nil_append] at e
      subst e
      obtain ⟨y,rfl⟩ := length_eq_one_iff.1 (show b.length = 1 by simpa using l)
      exact ⟨y,h⟩) n
end two

variable (fin : Finite (Ms FC.Yh)) {Y : Ms FC.Yh} {p i n : ℕ}

/-- The languages of Y, Y⁺, Y⁺⁺, … -/
noncomputable def lang (Y : Ms FC.Yh) (i : ℕ) : Set (List Bool) := Lg (later fin Y i)

/-- The cycle of Y has a free step. -/
def Loose (Y : Ms FC.Yh) : Prop :=
  ∃ i, flip ((der (dc_base BY))^[i] Y).1 = ((der (dc_base BY))^[i] Y).1

lemma back_one {α : Type*} {f : α → α} {x : α} (p0 : 0 < p) (q : IsPeriodicPt f p x) (i : ℕ) :
    f^[(p-1)*i] x = f (f^[(p-1)*(i+1)] x) := by
  rw [← iterate_succ_apply' f,show ((p-1)*(i+1)).succ = (p-1)*i+p by
    rw [Nat.mul_succ]; omega,iterate_add_apply,q.eq]

lemma plus_iter (p0 : 0 < p) (q : IsPeriodicPt (der (dc_base BY)) p Y) (i : ℕ) :
    (plus fin)^[i] Y = (der (dc_base BY))^[(p-1)*i] Y := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iterate_succ_apply',ih]
    exact ((step fin).symm_apply_eq).2 (back_one p0 q i)

lemma lang_turn (p0 : 0 < p) (q : IsPeriodicPt (der (dc_base BY)) p Y) :
    lang fin Y = fun i => Lg (turn (dc_base BY) Y p i) := by
  funext i; unfold lang later turn; rw [plus_iter fin p0 q]

include fin in
lemma period (Y : Ms FC.Yh) : ∃ p, 0 < p ∧ IsPeriodicPt (der (dc_base BY)) p Y :=
  have : Finite (Ms BY.Z) := fin
  per_of_finite BY Y

/-- f(p) counts the free steps for every period p. -/
lemma lang_free (p0 : 0 < p) (q : IsPeriodicPt (der (dc_base BY)) p Y) :
    fr (lang fin Y) 0 p = free Y p := by rw [lang_turn fin p0 q,turn_free p0 q]

lemma loose_iff : Loose Y ↔ HasFree (lang fin) Y := by
  obtain ⟨p,p0,q⟩ := period fin Y
  have c := turn_cyc (dc_base BY) Y p0 q
  unfold HasFree
  rw [lang_turn fin p0 q]
  constructor
  · rintro ⟨i,h⟩
    have m := Nat.mod_lt i p0
    refine ⟨p-1-i%p,(c.free _).2 ?_⟩
    rwa [show p-1-i%p+1 = p-i%p by omega,← turn_all p0 q]
  · rintro ⟨j,h⟩
    exact ⟨_,(c.free j).1 h⟩

lemma loose_free (p0 : 0 < p) (q : IsPeriodicPt (der (dc_base BY)) p Y) : Loose Y ↔ 1 ≤ free Y p := by
  constructor
  · rintro ⟨i,h⟩
    rw [← q.iterate_mod_apply i] at h
    exact Finset.card_pos.2 ⟨i%p,Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.mod_lt _ p0),h⟩⟩
  · intro h
    obtain ⟨i,hi⟩ := Finset.card_pos.1 h
    exact ⟨i,(Finset.mem_filter.1 hi).2⟩

lemma lang_chain (Y : Ms FC.Yh) : ∃ L, Chain (lang fin Y) (turns fin) L := (later_cyc fin Y).chain

/-- The number a of Theorem 4 for the cycle of Y. -/
noncomputable def rt (Y : Ms FC.Yh) : ℝ := ex (lang_chain fin Y).choose_spec.dict

lemma lang_zero (Y : Ms FC.Yh) (n : ℕ) : (wn (lang fin Y 0) n).card = cx Y.1 n := rfl

include fin in
/-- If K has no parity lock, some cycle has a free step. -/
theorem some_loose (c : ¬ CondII) : ∃ Y : Ms FC.Yh, flip Y.1 = Y.1 ∧ Loose Y := by
  obtain ⟨A,h1,h2,h3⟩ := lemma32 (condI_iff.2 c)
  have t := per_neg (dc_base BY) ⟨A,h1,h2⟩ h3 (period fin _) (period fin _)
  exact ⟨⟨A,h1,h2⟩,t,0,t⟩

/-- Bounds for the a of a cycle, with the ratio f/p of any period. -/
theorem rt_size (p0 : 0 < p) (q : IsPeriodicPt (der (dc_base BY)) p Y) :
    (free Y p : ℝ)/p*(Real.log 2/Real.log (5/3)) ≤ rt fin Y ∧
    rt fin Y ≤ (free Y p : ℝ)/p*(Real.log 2/Real.log (4/3)) := by
  obtain ⟨L,H⟩ := (turn_cyc (dc_base BY) Y p0 q).chain
  have e := lang_turn fin p0 q
  have H' : Chain (lang fin Y) p L := e ▸ H
  have := H'.size
  rwa [lang_free fin p0 q] at this

lemma rt_pos (h : Loose Y) : 0 < rt fin Y := by
  obtain ⟨p,p0,q⟩ := period fin Y
  have f : (0 : ℝ) < free Y p := Nat.cast_pos.2 ((loose_free p0 q).1 h)
  have p1 : (0 : ℝ) < p := Nat.cast_pos.2 p0
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l5 : 0 < Real.log (5/3) := Real.log_pos (by norm_num)
  exact lt_of_lt_of_le (by positivity) (rt_size fin p0 q).1

lemma lang_occ {w : List Bool} (h : w ∈ lang fin Y i) : ∃ a, Occ w a :=
  Lg_Yh (Lg_mono ((plus fin)^[i] Y).2.1 h)

lemma rt_le (Y : Ms FC.Yh) : rt fin Y ≤ dK :=
  ex_mono _ _ fun _ ⟨_,h⟩ => lang_occ fin h

/-- (5.9), upper half, with the count of records. -/
lemma bn_upper {s : ℝ} (h : rt fin Y < s) (i : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    (bn (lang fin Y) i n : ℝ) ≤ C*(n : ℝ)^s := by
  obtain ⟨L,H⟩ := lang_chain fin Y
  obtain ⟨C,C0,hC⟩ := short_le H.dict h
  have s0 : 0 ≤ s := (ex_spec H.dict).1.trans h.le
  refine ⟨4*(C*5^s),by positivity,fun n hn => ?_⟩
  have a := H.diff_ge i n
  have b := H.diff_le hn i
  have c : (bn (lang fin Y) i n : ℝ) ≤ 4*(short (Rs (lang fin Y)) n).card := by
    exact_mod_cast (show bn (lang fin Y) i n ≤ 4*(short (Rs (lang fin Y)) n).card by omega)
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have d : ((n : ℝ)+4)^s ≤ 5^s*(n : ℝ)^s := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (by linarith) s0
  have := mul_le_mul_of_nonneg_left d C0.le
  have := hC n
  calc _ ≤ _ := c
    _ ≤ 4*(C*(5^s*(n : ℝ)^s)) := by linarith
    _ = _ := by ring

lemma log_two_n (hn : 1 ≤ n) {s : ℝ} (s0 : 0 < s) :
    1+Real.log (2*n)/Real.log (4/3) ≤ (1+(Real.log 2+1/s)/Real.log (4/3))*(n : ℝ)^s := by
  have n0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have l : 0 < Real.log (4/3) := Real.log_pos (by norm_num)
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have o : (1 : ℝ) ≤ (n : ℝ)^s := Real.one_le_rpow (by exact_mod_cast hn) s0.le
  have a := Real.log_le_rpow_div n0.le s0
  have b : Real.log (2*n) ≤ (Real.log 2+1/s)*(n : ℝ)^s := by
    rw [Real.log_mul (by norm_num) n0.ne',add_mul,one_div_mul_eq_div]
    exact add_le_add (le_mul_of_one_le_right l2.le o) a
  have c := div_le_div_of_nonneg_right b l.le
  calc _ ≤ (n : ℝ)^s+(Real.log 2+1/s)*(n : ℝ)^s/Real.log (4/3) := add_le_add o c
    _ = _ := by ring

lemma the_family : ∃ L, Fam (lang fin) (fun _ => turns fin) L := family fin

/-- The upper bound for d_K, from (5.11). -/
lemma dK_le {s : ℝ} (s0 : 0 < s) (h : ∀ Y, Loose Y → rt fin Y < s) : dK ≤ s := by
  classical
  have := @Fintype.ofFinite _ fin
  obtain ⟨L,F⟩ := the_family fin
  obtain ⟨C,hC⟩ := F.lengths
  have ch (Y : Ms FC.Yh) (i : ℕ) : ∃ k : ℝ, 0 ≤ k ∧ (HasFree (lang fin) Y → ∀ n : ℕ, 1 ≤ n →
      (bn (lang fin Y) i n : ℝ) ≤ k*(n : ℝ)^s) := by
    by_cases q : HasFree (lang fin) Y
    · obtain ⟨k,k0,hk⟩ := bn_upper fin (h Y ((loose_iff fin).2 q)) i
      exact ⟨k,k0.le,fun _ => hk⟩
    · exact ⟨0,le_rfl,fun t => absurd t q⟩
  choose k k0 hk using ch
  set R := ∑ Y, ∑ i ∈ Finset.range (turns fin), k Y i
  have R0 : 0 ≤ R := Finset.sum_nonneg fun Y _ => Finset.sum_nonneg fun i _ => k0 Y i
  have B (n : ℕ) (hn : 1 ≤ n) : (Bsum (lang fin) (fun _ => turns fin) n : ℝ) ≤ R*(n : ℝ)^s := by
    unfold Bsum
    rw [Nat.cast_sum,Finset.sum_mul]
    refine Finset.sum_le_sum fun Y _ => ?_
    split_ifs with q
    · rw [Nat.cast_sum,Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => hk Y i q n hn
    · rw [Nat.cast_zero]
      exact mul_nonneg (Finset.sum_nonneg fun i _ => k0 Y i) (by positivity)
  set K := 1+(Real.log 2+1/s)/Real.log (4/3)
  have l : 0 < Real.log (4/3) := Real.log_pos (by norm_num)
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have K0 : 0 < K := by positivity
  obtain ⟨C',C0,up⟩ := sum_upper (f := CX.pc) (K := 4*((C+1)*(K+R))) s0.le (by positivity) fun n hn => by
    have a : (CX.pc (n+1) : ℝ) ≤ CX.pc n+4*(short RK n).card := by exact_mod_cast right_special hn
    have ns : (0 : ℝ) ≤ (n : ℝ)^s := by positivity
    have b : ((short RK n).card : ℝ) ≤ C*((K+R)*(n : ℝ)^s) := (hC n hn).trans
      (mul_le_mul_of_nonneg_left (by rw [add_mul]; exact add_le_add (log_two_n hn s0) (B n hn))
        (Nat.cast_nonneg C))
    have c : (0 : ℝ) ≤ (K+R)*(n : ℝ)^s := by positivity
    calc _ ≤ _ := a
      _ ≤ (CX.pc n : ℝ)+4*(C*((K+R)*(n : ℝ)^s)+(K+R)*(n : ℝ)^s) := by linarith
      _ = _ := by ring
  have := exponent_le C0 (eventually_atTop.2 ⟨1,up⟩)
  linarith

include fin in
/-- First part of Corollary 5: without a free step, p_K(n) = O(n log 2n) and d_K = 0. -/
theorem tight (h : ∀ Y : Ms FC.Yh, ¬ Loose Y) : dK = 0 ∧
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (CX.pc n : ℝ) ≤ C*(n*Real.log (2*n)) := by
  classical
  have := @Fintype.ofFinite _ fin
  refine ⟨le_antisymm (le_of_forall_pos_le_add fun s s0 => ?_) dK_bounds.1,?_⟩
  · rw [zero_add]; exact dK_le fin s0 fun Y q => absurd q (h Y)
  obtain ⟨L,F⟩ := the_family fin
  obtain ⟨C,hC⟩ := F.lengths
  have B (n : ℕ) : Bsum (lang fin) (fun _ => turns fin) n = 0 :=
    Finset.sum_eq_zero fun Y _ => ite_eq_right fun q => h Y ((loose_iff fin).2 q)
  have l : 0 < Real.log (4/3) := Real.log_pos (by norm_num)
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set D := (4*C*(1/Real.log 2+1/Real.log (4/3))+CX.pc 1/Real.log 2 : ℝ)+1
  have D1 : (CX.pc 1 : ℝ) ≤ D*Real.log 2 := by
    have : (0 : ℝ) ≤ (4*C*(1/Real.log 2+1/Real.log (4/3))+1)*Real.log 2 := by positivity
    calc (CX.pc 1 : ℝ) = CX.pc 1/Real.log 2*Real.log 2 := (div_mul_cancel₀ _ l2.ne').symm
      _ ≤ _ := by simp only [D]; linarith
  have D2 : 4*C*(1/Real.log 2+1/Real.log (4/3)) ≤ D := by
    have : (0 : ℝ) ≤ CX.pc 1/Real.log 2 := by positivity
    simp only [D]; linarith
  refine ⟨D,by positivity,fun n hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => simpa using D1
  | succ n hn ih =>
    have n0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have a : (CX.pc (n+1) : ℝ) ≤ CX.pc n+4*(short RK n).card := by exact_mod_cast right_special hn
    have b := hC n hn
    rw [B,Nat.cast_zero,add_zero] at b
    have g : Real.log 2 ≤ Real.log (2*n) := Real.log_le_log (by norm_num) (by linarith)
    have g' : Real.log (2*n) ≤ Real.log (2*(n+1 : ℕ)) :=
      Real.log_le_log (by positivity) (by push_cast; linarith)
    have m : 1+Real.log (2*n)/Real.log (4/3) ≤
        (1/Real.log 2+1/Real.log (4/3))*Real.log (2*n) := by
      rw [add_mul,one_div_mul_eq_div,one_div_mul_eq_div]
      exact add_le_add ((one_le_div l2).2 g) le_rfl
    have e := mul_le_mul_of_nonneg_left m (show (0 : ℝ) ≤ 4*C by positivity)
    have f := mul_le_mul_of_nonneg_right D2 (l2.le.trans g)
    have t := mul_le_mul_of_nonneg_left g' (show 0 ≤ D*(n+1) by positivity)
    calc (CX.pc (n+1) : ℝ) ≤ D*(n*Real.log (2*n))+D*Real.log (2*n) := by linarith
      _ = D*(n+1)*Real.log (2*n) := by ring
      _ ≤ _ := t
      _ = _ := by push_cast; ring

end Kol.CH
#print axioms Kol.CH.diff_eq
#print axioms Kol.CH.pp_diff
#print axioms Kol.CH.some_loose
#print axioms Kol.CH.dK_le
#print axioms Kol.CH.tight
