import DkSum
import KolakoskiCore.DZRate

/-! dekking-law, proof of Theorem B, Step 1: the trees of bispecial words against the expansions of a 2. -/
namespace Kol.Dk
open Kol.CX Kol.DZ.Ray Filter Topology Finset
variable {φ : ℕ → ℝ} {t : ℝ} {k n : ℕ}

lemma Sw_bool (n : ℕ) (f : List Bool → ℝ) :
    Sw (n+1) f = Sw n (fun w => f (true :: w))+Sw n fun w => f (false :: w) := Fintype.sum_bool _
lemma Sw_end (n : ℕ) (f : List Bool → ℝ) :
    Sw (n+1) f = Sw n (fun w => f (w ++ [true]))+Sw n fun w => f (w ++ [false]) := by
  rw [Sw_snoc,← Sw_add]; exact Sw_congr n fun w _ => Fintype.sum_bool _
lemma Jt_end (s : List Bool) (e : Bool) : ∀ p, Jt s (p ++ [e]) = Jt (Pd e s) p
  | [] => rfl
  | a :: p => by rw [List.cons_append,Jt,Jt,Jt_end s e p]

lemma sum_turn (F G : Bool → ℝ) (b : Bool) (h : ∀ e, F (e ^^ b) ≤ G e) : F true+F false ≤ G true+G false := by
  have h1 := h true; have h2 := h false
  cases b <;> simp at h1 h2 <;> linarith
lemma sum_turn' (F G : Bool → ℝ) (b : Bool) (h : ∀ e, G e ≤ F (e ^^ b)) : G true+G false ≤ F true+F false := by
  have h1 := h true; have h2 := h false
  cases b <;> simp at h1 h2 <;> linarith

/-- Lower bound: the descendants of a marked piece lie inside the words of the tree. -/
theorem tree_low (hφ : Monotone φ) : ∀ (k : ℕ) (A w B : List Bool),
    Sw k (fun p => φ (Wf w p).length) ≤ Sw k fun p => φ (Jt (A ++ w ++ B) p).length
  | 0,A,w,B => hφ (by simp only [Wf,Jt,List.length_append]; omega)
  | k+1,A,w,B => by
    rw [Sw_bool,Sw_end]
    simp only [Jt_end]
    refine sum_turn (fun c => Sw k fun p => φ (Wf (E c w) p).length) (fun e => Sw k fun p => φ (Jt (Pd e (A ++ w ++ B)) p).length)
      (!((A ++ w ++ B).length.bodd) ^^ (false :: A).length.bodd) fun e => ?_
    have s : Pd e (A ++ w ++ B) = E (!(e ^^ (A ++ w ++ B).length.bodd)) (false :: A) ++
        E (e ^^ (!((A ++ w ++ B).length.bodd) ^^ (false :: A).length.bodd)) w ++
        E (!(e ^^ (A ++ w ++ B).length.bodd) ^^ (false :: A ++ w).length.bodd) (B ++ [false]) := by
      rw [Pd,show false :: (A ++ w ++ B ++ [false]) = (false :: A ++ w) ++ (B ++ [false]) by simp,E_append,E_append]
      congr 3
      generalize (A ++ w ++ B).length.bodd = x
      generalize (false :: A).length.bodd = y
      cases e <;> cases x <;> cases y <;> rfl
    rw [s]
    exact tree_low hφ k _ _ _

lemma head_E (b x : Bool) (w : List Bool) : ∃ r, E b (x :: w) = b :: r := by
  cases x
  · exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩
lemma last_E (b x : Bool) (w : List Bool) : ∃ r, E b (w ++ [x]) = r ++ [b ^^ w.length.bodd] := by
  rw [E_append]
  cases x
  · exact ⟨E b w,rfl⟩
  · exact ⟨E b w ++ [b ^^ w.length.bodd],by rw [List.append_assoc]; rfl⟩

/-- One step: with three letters to spare on both sides, the padded expansion sits inside the expansion. -/
lemma pad_step {A s B : List Bool} (h : DB.Smooth (A ++ s ++ B)) (a : 3 ≤ A.length) (b : 3 ≤ B.length) (e : Bool) :
    ∃ r1 r2, 3 ≤ r1.length ∧ 3 ≤ r2.length ∧
      E (e ^^ (A.length.bodd ^^ s.length.bodd)) (A ++ s ++ B) = r1 ++ Pd e s ++ r2 ∧
      DB.Smooth (r1 ++ Pd e s ++ r2) := by
  have hA := Kol.DZ.two_mem (DB.smooth_infix ⟨[],s ++ B,by simp⟩ h) a
  have hB := Kol.DZ.two_mem (DB.smooth_infix ⟨A ++ s,[],by simp⟩ h) b
  set c := e ^^ (A.length.bodd ^^ s.length.bodd) with hc
  obtain ⟨A0,x,rfl⟩ := (List.eq_nil_or_concat' A).resolve_left (by rintro rfl; simp at a)
  obtain ⟨y,B0,rfl⟩ := List.exists_cons_of_ne_nil (show B ≠ [] by rintro rfl; simp at b)
  obtain ⟨r1,e1⟩ := last_E c x A0
  obtain ⟨r2,e2⟩ := head_E e y B0
  have l1 := congrArg List.length e1
  have l2 := congrArg List.length e2
  rw [length_E,valsum_eq] at l1 l2
  simp only [List.length_append,List.length_cons,List.length_nil] at l1 l2 a b
  have g : E c (A0 ++ [x] ++ s ++ y :: B0) = r1 ++ Pd e s ++ r2 := by
    rw [E_append,E_append,e1,Pd_eq]
    have q1 : (c ^^ (A0 ++ [x]).length.bodd) = (e ^^ s.length.bodd) := by
      rw [hc]; generalize (A0 ++ [x]).length.bodd = u; generalize s.length.bodd = v
      cases e <;> cases u <;> cases v <;> rfl
    have q2 : (c ^^ (A0 ++ [x] ++ s).length.bodd) = e := by
      rw [hc,List.length_append (as := A0 ++ [x]),Nat.bodd_add]
      generalize (A0 ++ [x]).length.bodd = u; generalize s.length.bodd = v
      cases e <;> cases u <;> cases v <;> rfl
    have q3 : (c ^^ A0.length.bodd) = !(e ^^ s.length.bodd) := by
      rw [hc,List.length_append,List.length_singleton,Nat.bodd_succ]
      generalize A0.length.bodd = u; generalize s.length.bodd = v
      cases e <;> cases u <;> cases v <;> rfl
    rw [q1,q2,q3,e2]; simp
  exact ⟨r1,r2,by omega,by omega,g,g ▸ DB.smooth_E h c⟩

/-- Upper bound: with three letters to spare on both sides the words of the tree stay inside an expansion. -/
theorem tree_up (hφ : Monotone φ) : ∀ (k : ℕ) (A s B : List Bool), DB.Smooth (A ++ s ++ B) →
    3 ≤ A.length → 3 ≤ B.length →
    Sw k (fun p => φ ((Jt s p).length+4)) ≤ Sw k fun p => φ (Wf (A ++ s ++ B) p).length
  | 0,A,s,B,_,a,b => hφ (by simp only [Wf,Jt,List.length_append]; omega)
  | k+1,A,s,B,h,a,b => by
    rw [Sw_end,Sw_bool]
    simp only [Jt_end]
    refine sum_turn' (fun c => Sw k fun p => φ (Wf (E c (A ++ s ++ B)) p).length) (fun e => Sw k fun p => φ ((Jt (Pd e s) p).length+4))
      (A.length.bodd ^^ s.length.bodd) fun e => ?_
    obtain ⟨r1,r2,a1,b1,g,sm⟩ := pad_step h a b e
    show Sw k (fun p => φ ((Jt (Pd e s) p).length+4)) ≤ Sw k fun p => φ (Wf (E _ _) p).length
    rw [g]
    exact tree_up hφ k r1 _ r2 sm a1 b1

/-- M_k(t): the power sum over the k-fold expansions of a 2. (The last letter does not matter for the length,
so this is twice the M_k of the note.) -/
noncomputable def MM (k : ℕ) (t : ℝ) : ℝ := Sw k fun p => ((W true p).length:ℝ)^t
lemma pow_mono (ht : 0 ≤ t) : Monotone fun n : ℕ => (n:ℝ)^t := fun _ _ h =>
  Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast h) ht
lemma one_le_W (p : List Bool) : (1:ℝ) ≤ (W true p).length := by exact_mod_cast (one_le_lm _).trans (lm_le p)
lemma Sw_one : ∀ k, Sw k (fun _ : List Bool => (1:ℝ)) = 2^k
  | 0 => by simp [Sw]
  | k+1 => by rw [Sw_bool,Sw_one k,pow_succ]; ring
lemma MM_ge (ht : 0 ≤ t) (k : ℕ) : 1 ≤ MM k t := by
  refine le_trans ?_ (Sw_mono k fun p _ => Real.one_le_rpow (one_le_W p) ht)
  rw [Sw_one]; exact one_le_pow₀ (by norm_num)
lemma MM_pos (ht : 0 ≤ t) (k : ℕ) : 0 < MM k t := one_pos.trans_le (MM_ge ht k)

lemma MM_step (ht : 0 ≤ t) (k : ℕ) : MM (k+1) t ≤ 2*2^t*MM k t := by
  have b (c : Bool) : Sw k (fun w => ((W true (w ++ [c])).length:ℝ)^t) ≤ 2^t*MM k t := by
    rw [MM,← Sw_mul]
    refine Sw_mono k fun p _ => ?_
    rw [← Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
    refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ ht
    rw [W,Wf_snoc,length_E,valsum_eq]
    have : (Wf [true] p).count true ≤ (Wf [true] p).length := List.count_le_length
    push_cast
    have : ((Wf [true] p).count true:ℝ) ≤ (Wf [true] p).length := by exact_mod_cast this
    rw [W]; linarith
  rw [MM,Sw_end]; linarith [b true,b false]
lemma MM_steps (ht : 0 ≤ t) (k : ℕ) : ∀ j, MM (k+j) t ≤ (2*2^t)^j*MM k t
  | 0 => by simp
  | j+1 => by
    have h := mul_le_mul_of_nonneg_left (MM_steps ht k j) (show 0 ≤ 2*(2:ℝ)^t by positivity)
    exact (MM_step ht (k+j)).trans (h.trans (le_of_eq (by ring)))

/-- Y_k^a(t). -/
noncomputable def YY (a : Option Bool) (k : ℕ) (t : ℝ) : ℝ := Sw k fun p => ((Jt (rt a) p).length+4:ℝ)^t

theorem YY_ge (ht : 0 ≤ t) (k : ℕ) : MM k t ≤ YY (some true) k t := by
  refine (tree_low (pow_mono ht) k [] [true] []).trans (Sw_mono k fun p _ => ?_)
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by change ((Jt [true] p).length:ℝ) ≤ (Jt [true] p).length+4; linarith) ht

/-- Every seed word lies inside a 4-fold expansion of the letter 2. -/
lemma seeds (a : Option Bool) : ∃ s A B : List Bool, s.length = 4 ∧ 3 ≤ A.length ∧ 3 ≤ B.length ∧
    W true s = A ++ rt a ++ B := by
  rcases a with _ | _ | _
  · exact ⟨[true,true,false,false],[false,true,false],[false,true,true,false,true,true],by decide⟩
  · exact ⟨[true,true,false,false],[false,true,false],[true,true,false,true,true],by decide⟩
  · exact ⟨[true,true,false,true],[true,false,true],[false,false,true,false,false],by decide⟩

lemma part_le (s : List Bool) {f : List Bool → ℝ} (hf : ∀ w, 0 ≤ f w) (k : ℕ) :
    Sw k (fun p => f (s ++ p)) ≤ Sw (k+s.length) f := by
  induction s generalizing f with
  | nil => exact le_rfl
  | cons a s ih =>
    rw [List.length_cons,← add_assoc,Sw_bool]
    have h := ih (f := fun w => f (a :: w)) fun w => hf _
    have h1 := Sw_nonneg (f := fun w => f (true :: w)) (fun w => hf _) (k+s.length)
    have h2 := Sw_nonneg (f := fun w => f (false :: w)) (fun w => hf _) (k+s.length)
    cases a
    · exact h.trans (by linarith)
    · exact h.trans (by linarith)

theorem YY_le (ht : 0 ≤ t) (a : Option Bool) (k : ℕ) : YY a k t ≤ (2*2^t)^4*MM k t := by
  obtain ⟨s,A,B,l,hA,hB,e⟩ := seeds a
  have u := tree_up (pow_mono ht) k A (rt a) B (e ▸ Kol.DZ.smooth_W true s) hA hB
  rw [← e] at u
  have v := part_le s (f := fun p => ((W true p).length:ℝ)^t) (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) k
  rw [l] at v
  refine le_trans (le_of_eq ?_) ((u.trans (le_of_eq ?_)).trans (v.trans (MM_steps ht k 4)))
  · exact Sw_congr k fun p _ => by push_cast; rfl
  · exact Sw_congr k fun p _ => by simp only [W,Wf_app]

lemma Sw_Bf (f : List Bool → ℝ) : ∀ (k : ℕ) (w : List Bool), Sw k (fun p => f (Bf w p)) = Sw k f
  | 0,w => rfl
  | k+1,w => by
    rw [Sw_bool,Sw_bool]
    simp only [Bf_cons]
    rw [Sw_Bf (fun q => f ((true ^^ w.length.bodd) :: q)) k,Sw_Bf (fun q => f ((false ^^ w.length.bodd) :: q)) k]
    cases w.length.bodd
    · rfl
    · exact add_comm _ _

lemma W_false_le (p : List Bool) : (W false p).length ≤ (W true p).length := by
  cases p with
  | nil => exact le_rfl
  | cons c p =>
    change (Wf [c] p).length ≤ (Wf ([c] ++ [c]) p).length
    rw [Wf_append,List.length_append]; omega

/-- The expansions of a word of L letters, for t ≥ 1. -/
lemma word_pow (ht : 1 ≤ t) (k : ℕ) : ∀ w : List Bool,
    Sw k (fun p => ((Wf w p).length:ℝ)^t) ≤ (w.length:ℝ)^t*MM k t
  | [] => by
    have : ∀ p, Wf [] p = [] := fun p => by induction p with
      | nil => rfl
      | cons a p ih => exact ih
    simp only [this,List.length_nil,Nat.cast_zero,Real.zero_rpow (by linarith : t ≠ 0),zero_mul]
    exact (Sw_congr k fun _ _ => (mul_zero (0:ℝ)).symm).trans (Sw_mul 0 (fun _ => 0) k) |>.trans (zero_mul _) |>.le
  | a :: w => by
    have t0 : 0 ≤ t := by linarith
    have one : Sw k (fun p => ((W a p).length:ℝ)^t) ≤ MM k t := Sw_mono k fun p _ => pow_mono t0 (by
      cases a
      · exact W_false_le p
      · exact le_rfl)
    have ih := word_pow ht k w
    rcases w.eq_nil_or_concat' with rfl | ⟨w0,z,hw⟩
    · simpa [W] using one
    have L : (0:ℝ) < w.length := by rw [hw]; simp; positivity
    set l : ℝ := (w.length:ℝ) with hl
    have pt (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : (x+y)^t ≤ (l+1)^(t-1)*x^t+(l+1)^(t-1)*l*(l^t)⁻¹*y^t := by
      have c := (convexOn_rpow ht).2 (show x ∈ Set.Ici 0 from hx) (show y/l ∈ Set.Ici 0 from div_nonneg hy L.le)
        (show 0 ≤ 1/(l+1) by positivity) (show 0 ≤ l/(l+1) by positivity) (by field_simp; ring)
      simp only [smul_eq_mul] at c
      rw [show 1/(l+1)*x+l/(l+1)*(y/l) = (x+y)/(l+1) by field_simp,Real.div_rpow (by positivity) (by positivity),
        Real.div_rpow hy L.le,div_le_iff₀ (by positivity)] at c
      refine c.trans (le_of_eq ?_)
      rw [Real.rpow_sub_one (by positivity)]; field_simp
    have e (p : List Bool) : ((Wf (a :: w) p).length:ℝ) = (W a p).length+(Wf w (Bf [a] p)).length := by
      rw [← List.singleton_append,Wf_append,List.length_append]; push_cast; rfl
    simp only [e]
    refine (Sw_mono k fun p _ => pt _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans ?_
    rw [Sw_add,Sw_mul,Sw_mul,Sw_Bf (fun q => ((Wf w q).length:ℝ)^t) k [a]]
    have m0 := MM_pos t0 k
    calc _ ≤ (l+1)^(t-1)*MM k t+(l+1)^(t-1)*l*(l^t)⁻¹*(l^t*MM k t) :=
          add_le_add (mul_le_mul_of_nonneg_left one (by positivity)) (mul_le_mul_of_nonneg_left ih (by positivity))
      _ = _ := by
        rw [Real.rpow_sub_one (by positivity),List.length_cons]; push_cast
        change _ = (l+1)^t*_
        field_simp; ring

lemma Sw_app (f : List Bool → ℝ) (m : ℕ) : ∀ n, Sw (n+m) f = Sw n fun u => Sw m fun v => f (u ++ v)
  | 0 => by rw [zero_add]; rfl
  | n+1 => by
    rw [show n+1+m = n+m+1 by omega,Sw_bool,Sw_bool,Sw_app _ m n,Sw_app _ m n]; rfl

/-- M_k(t) is submultiplicative for t ≥ 1. -/
theorem MM_mul (ht : 1 ≤ t) (n m : ℕ) : MM (n+m) t ≤ MM n t*MM m t := by
  rw [MM,Sw_app,mul_comm,MM,MM,← Sw_mul]
  refine Sw_mono n fun u _ => ?_
  simp only [W,Wf_app]
  exact (word_pow ht m _).trans (le_of_eq (mul_comm _ _))

end Kol.Dk
#print axioms Kol.Dk.MM_mul
#print axioms Kol.Dk.YY_le
#print axioms Kol.Dk.YY_ge
#print axioms Kol.DZ.Ray.rate_bounds
