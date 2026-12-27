import MixCut

/-! mixed-alphabets, §4: smooth sequences with given first letters of all derivatives, their
two-sided extensions, the sequence κ, the fixed point ζ, and Lemma 2(b). -/
namespace Kol.MA
open Finset
variable {b k n m a d D : ℕ} {p q i j : ℤ} {s : ℕ → ℕ}

lemma ex_prefix (a : ℕ) {w w' : List ℕ} (h : w <+: w') (pos : ∀ n ∈ w', 0 < n) :
    ex b a w <+: ex b a w' := by
  induction w generalizing a w' with
  | nil =>
    cases w' with
    | nil => exact List.prefix_rfl
    | cons n w' =>
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (pos n List.mem_cons_self).ne'
      exact ⟨List.replicate m a ++ ex b (bar b a) w',rfl⟩
  | cons n w ih =>
    obtain ⟨t,rfl⟩ := h
    exact (List.prefix_append_right_inj _).mpr
      (ih _ (List.prefix_append w t) fun x hx => pos x (List.mem_cons_of_mem _ hx))

/-- The first D terms of a sequence. -/
def fst' (s : ℕ → ℕ) (D : ℕ) : List ℕ := (List.range D).map s

lemma fst_succ (s : ℕ → ℕ) (D : ℕ) : fst' s (D+1) = s 0 :: fst' (fun i => s (i+1)) D := by
  unfold fst'; rw [List.range_succ_eq_map,List.map_cons,List.map_map]; rfl

lemma fst_let (h : ∀ i, Let b (s i)) (D : ℕ) : ∀ d ∈ fst' s D, Let b d := fun d hd => by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hd; exact h i

lemma fst_const (c D : ℕ) : fst' (fun _ => c) D = List.replicate D c := by
  unfold fst'; rw [List.map_const',List.length_range]

lemma Wd_pos (b1 : 1 < b) (h : ∀ i, Let b (s i)) (D : ℕ) : ∀ n ∈ Wd b (fst' s D), 0 < n :=
  fun n hn => (Wd_let _ (fst_let h D) n hn).pos (by omega)

lemma Wd_prefix (b1 : 1 < b) (D : ℕ) : ∀ {s : ℕ → ℕ}, (∀ i, Let b (s i)) →
    Wd b (fst' s D) <+: Wd b (fst' s (D+1)) := by
  induction D with
  | zero => intro s _; exact List.nil_prefix
  | succ D ih =>
    intro s h
    rw [fst_succ,fst_succ s (D+1)]
    exact ex_prefix _ (ih fun _ => h _) (Wd_pos b1 (fun _ => h _) _)

lemma len_le_sum {w : List ℕ} (pos : ∀ n ∈ w, 0 < n) : w.length ≤ w.sum := by
  induction w with
  | nil => exact le_rfl
  | cons n w ih =>
    have := pos n List.mem_cons_self
    have := ih fun x hx => pos x (List.mem_cons_of_mem _ hx)
    rw [List.length_cons,List.sum_cons]; omega

lemma Wd_long (b1 : 1 < b) (D : ℕ) : ∀ {s : ℕ → ℕ}, (∀ i, Let b (s i)) →
    D ≤ (Wd b (fst' s D)).length := by
  induction D with
  | zero => intro s _; exact Nat.zero_le _
  | succ D ih =>
    intro s h
    rw [fst_succ]
    show D+1 ≤ (ex b _ _).length
    rw [length_ex]
    have := ih (s := fun i => s (i+1)) fun _ => h _
    have := len_le_sum (Wd_pos b1 (s := fun i => s (i+1)) (fun _ => h _) D)
    omega

/-- The words get longer with every step. -/
lemma Wd_grow (b1 : 1 < b) (D : ℕ) : ∀ {s : ℕ → ℕ}, (∀ i, Let b (s i)) →
    (Wd b (fst' s D)).length < (Wd b (fst' s (D+1))).length := by
  induction D with
  | zero =>
    intro s h
    exact Nat.lt_of_lt_of_le Nat.zero_lt_one (Wd_long b1 1 h)
  | succ D ih =>
    intro s h
    rw [fst_succ,fst_succ s (D+1)]
    show (ex b _ _).length < (ex b _ _).length
    rw [length_ex,length_ex]
    have h' : ∀ i, Let b (s (i+1)) := fun _ => h _
    obtain ⟨t,ht⟩ := Wd_prefix b1 D (s := fun i => s (i+1)) h'
    have l := ih (s := fun i => s (i+1)) h'
    have po := Wd_pos b1 (s := fun i => s (i+1)) h' (D+1)
    rw [← ht] at l po ⊢
    rw [List.length_append] at l
    rw [List.sum_append]
    have := len_le_sum fun n hn => po n (List.mem_append_right _ hn)
    omega

/-- The sequence whose derivatives have the first letters s(0), s(1), …. -/
def G (b : ℕ) (s : ℕ → ℕ) : ℕ → ℕ := chainSeq fun D => Wd b (fst' s (D+1))

lemma pre_G (b1 : 1 < b) (h : ∀ i, Let b (s i)) (D : ℕ) : Pre (Wd b (fst' s D)) (G b s) := by
  have := pre_chainSeq (c := fun D => Wd b (fst' s (D+1)))
    (fun D => Wd_prefix b1 (D+1) h) (fun D => Wd_long b1 (D+1) h) D
  intro i hi
  have w := Wd_grow b1 D h
  exact ((Wd_prefix b1 D h).getElem hi).trans (this i (hi.trans w))

lemma G_let (b1 : 1 < b) (h : ∀ i, Let b (s i)) (n : ℕ) : Let b (G b s n) := by
  have l : n < (Wd b (fst' s (n+1))).length := Wd_long b1 (n+1) h
  rw [← pre_G b1 h (n+1) n l]
  exact Wd_let _ (fst_let h _) _ (List.getElem_mem l)

/-- A sequence is given by its beginnings. -/
lemma eq_G (b1 : 1 < b) (h : ∀ i, Let b (s i)) {x : ℕ → ℕ}
    (H : ∀ D, Pre (Wd b (fst' s D)) x) : x = G b s := by
  funext n
  have l : n < (Wd b (fst' s (n+1))).length := Wd_long b1 (n+1) h
  rw [← pre_G b1 h (n+1) n l,H (n+1) n l]

lemma Su_strict {y : ℕ → ℕ} (h : ∀ n, 0 < y n) : StrictMono (Su y) :=
  strictMono_nat_of_lt_succ fun n => by have := h n; rw [Su_succ]; omega

/-- Every sequence of letters is the derivative of one that starts with a given letter. -/
lemma integ (b1 : 1 < b) {y : ℕ → ℕ} (pos : ∀ n, 0 < y n) (ha : Let b a) :
    ∃ x, IsD x y ∧ x 0 = a ∧ ∀ n, Let b (x n) := by
  choose R J lt eq using Su_ex pos
  have uni (n j : ℕ) (hj : j < y n) : R (Su y n+j) = n := by
    have e := eq (Su y n+j)
    have l := lt (Su y n+j)
    have s1 := Su_succ y (R (Su y n+j))
    have s2 := Su_succ y n
    have a : R (Su y n+j) < n+1 := (Su_strict pos).lt_iff_lt.mp (by omega)
    have c : n < R (Su y n+j)+1 := (Su_strict pos).lt_iff_lt.mp (by omega)
    omega
  let x (m : ℕ) : ℕ := if R m%2 = 0 then a else bar b a
  have val (n j : ℕ) (hj : j < y n) : x (Su y n+j) = if n%2 = 0 then a else bar b a := by
    show (if R _%2 = 0 then a else bar b a) = _
    rw [uni n j hj]
  have val0 (n : ℕ) := val n 0 (pos n)
  simp only [Nat.add_zero] at val0
  refine ⟨x,fun n => ⟨pos n,fun j hj => by rw [val n j hj,val0],?_⟩,val0 0,fun n => ?_⟩
  · rw [val0,val0]
    have ne := bar_ne (b := b) (by omega) ha
    rcases Nat.mod_two_eq_zero_or_one n with e | e
    · simp only [e,show (n+1)%2 = 1 by omega,ite_true,one_ne_zero,ite_false]; exact ne
    · simp only [e,show (n+1)%2 = 0 by omega,ite_true,one_ne_zero,ite_false]; exact ne.symm
  · show Let b (if R n%2 = 0 then a else bar b a)
    split
    · exact ha
    · exact let_bar a

/-- The derivative of G(s) is G of the shifted sequence. -/
theorem G_D (b1 : 1 < b) (h : ∀ i, Let b (s i)) :
    IsD (G b s) (G b fun i => s (i+1)) ∧ G b s 0 = s 0 := by
  have h' : ∀ i, Let b (s (i+1)) := fun _ => h _
  obtain ⟨x,dx,x0,two⟩ := integ b1 (y := G b fun i => s (i+1))
    (fun n => (G_let b1 h' n).pos (by omega)) (h 0)
  have e : x = G b s := eq_G b1 h fun D => by
    cases D with
    | zero => exact pre_nil _
    | succ D =>
      rw [fst_succ]
      exact (pre_ex (by omega) _ (Wd_pos b1 h' D) dx two).mpr ⟨x0,pre_G b1 h' D⟩
  rw [← e]
  exact ⟨dx,x0⟩

/-- Every smooth sequence is given by the first letters of its derivatives. -/
theorem smooth_G (b1 : 1 < b) {r : ℕ → ℕ → ℕ} (two : ∀ i n, Let b (r i n))
    (der : ∀ i, IsD (r i) (r (i+1))) : r 0 = G b fun i => r i 0 := by
  refine eq_G b1 (fun i => two i 0) fun D => ?_
  induction D generalizing r with
  | zero => exact pre_nil _
  | succ D ih =>
    rw [fst_succ]
    exact (pre_ex (by omega) _ (Wd_pos b1 (fun i => two (i+1) 0) D) (der 0) (two 0)).mpr
      ⟨rfl,ih (r := fun i => r (i+1)) (fun _ => two _) fun _ => der _⟩

/-! Two halves. -/

/-- The two-sided sequence with the right half x and the left half x', read outwards. -/
def gl (x' x : ℕ → ℕ) (m : ℤ) : ℕ := if 0 ≤ m then x m.toNat else x' (-1-m).toNat

lemma gl_nat (x' x : ℕ → ℕ) (n : ℕ) : gl x' x n = x n := by
  unfold gl; rw [ite_eq_left (Int.natCast_nonneg n),Int.toNat_natCast]

lemma gl_neg (x' x : ℕ → ℕ) (n : ℕ) : gl x' x (-1-n) = x' n := by
  unfold gl
  rw [ite_eq_right (by omega),show (-1-(-1-(n:ℤ))) = n by ring,Int.toNat_natCast]

lemma split_int (i : ℤ) : ∃ n : ℕ, i = n ∨ i = -1-n := by
  rcases le_or_gt 0 i with h | h
  · exact ⟨i.toNat,Or.inl (by omega)⟩
  · exact ⟨(-1-i).toNat,Or.inr (by omega)⟩

/-- The places between the runs. -/
def gc (y' y : ℕ → ℕ) (i : ℤ) : ℤ := if 0 ≤ i then Su y i.toNat else -Su y' (-i).toNat

lemma gc_nat (y' y : ℕ → ℕ) (n : ℕ) : gc y' y n = Su y n := by
  unfold gc; rw [ite_eq_left (Int.natCast_nonneg n),Int.toNat_natCast]

lemma gc_neg (y' y : ℕ → ℕ) (n : ℕ) : gc y' y (-n) = -Su y' n := by
  unfold gc
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp [Su]
  · rw [ite_eq_right (by omega),neg_neg,Int.toNat_natCast]

theorem glue {x x' y y' : ℕ → ℕ} (h : IsD x y) (h' : IsD x' y') (ne : x' 0 ≠ x 0) :
    ZD (gl x' x) (gl y' y) (gc y' y) := by
  have c1 (n : ℕ) : gc y' y (-1-n) = -Su y' (n+1) := by
    rw [← gc_neg y' y]; congr 1; push_cast; ring
  have at0 (n : ℕ) : gl x' x (gc y' y n) = x (Su y n) := by rw [gc_nat,gl_nat]
  have at1 (n j : ℕ) (hj : j < y' n) : gl x' x (gc y' y (-1-n)+j) = x' (Su y' n) := by
    have s := Su_succ y' n
    rw [c1,show -((Su y' (n+1) : ℕ):ℤ)+j = -1-((Su y' n+(y' n-1-j) : ℕ):ℤ) by omega,gl_neg]
    exact (h' n).2.1 _ (by omega)
  have at1' (n : ℕ) : gl x' x (gc y' y (-1-n)) = x' (Su y' n) := by
    have := at1 n 0 (h' n).1
    rwa [Nat.cast_zero,add_zero] at this
  constructor
  · intro i
    obtain ⟨n,rfl | rfl⟩ := split_int i
    · rw [gl_nat]; exact (h n).1
    · rw [gl_neg]; exact (h' n).1
  · intro i
    obtain ⟨n,rfl | rfl⟩ := split_int i
    · rw [gl_nat,gc_nat,show (n:ℤ)+1 = (n+1 : ℕ) by push_cast; rfl,gc_nat,Su_succ]; push_cast; rfl
    · rw [gl_neg,c1,show -1-(n:ℤ)+1 = -n by ring,gc_neg,Su_succ]; push_cast; ring
  · intro i j hj
    obtain ⟨n,rfl | rfl⟩ := split_int i
    · rw [gl_nat] at hj
      rw [at0,gc_nat,← Nat.cast_add,gl_nat]; exact (h n).2.1 j hj
    · rw [gl_neg] at hj
      rw [at1 n j hj,at1']
  · intro i
    obtain ⟨n,rfl | rfl⟩ := split_int i
    · rw [show (n:ℤ)+1 = (n+1 : ℕ) by push_cast; rfl,at0,at0]; exact (h n).2.2
    · rw [at1']
      cases n with
      | zero =>
        have := at0 0
        rw [show -1-((0:ℕ):ℤ)+1 = ((0:ℕ):ℤ) by simp,this]
        exact ne.symm
      | succ n =>
        rw [show -1-((n+1 : ℕ):ℤ)+1 = -1-n by push_cast; ring,at1']
        exact (h' n).2.2.symm

/-- Every smooth sequence is the right half of a two-sided one, and so are all its derivatives. -/
theorem embed (b1 : 1 < b) {r : ℕ → ℕ → ℕ} (two : ∀ i n, Let b (r i n))
    (der : ∀ i, IsD (r i) (r (i+1))) : ∃ R c, Rows b R c ∧ (∀ i (n : ℕ), R i n = r i n) ∧
      ∀ i (n : ℕ), c i n = Su (r (i+1)) n := by
  have t (i j : ℕ) : Let b (bar b (r (i+j) 0)) := let_bar _
  let l (i : ℕ) : ℕ → ℕ := G b fun j => bar b (r (i+j) 0)
  have dl (i : ℕ) : IsD (l i) (l (i+1)) := by
    have := (G_D b1 (t i)).1
    have e : (fun j => bar b (r (i+(j+1)) 0)) = fun j => bar b (r (i+1+j) 0) := by
      funext j; rw [show i+(j+1) = i+1+j by ring]
    rw [e] at this
    exact this
  have l0 (i : ℕ) : l i 0 = bar b (r i 0) := (G_D b1 (t i)).2
  refine ⟨fun i => gl (l i) (r i),fun i => gc (l (i+1)) (r (i+1)),⟨fun i m => ?_,fun i =>
    glue (der i) (dl i) (by rw [l0]; exact bar_ne (by omega) (two i 0))⟩,
    fun i n => gl_nat _ _ n,fun i n => gc_nat _ _ n⟩
  obtain ⟨n,rfl | rfl⟩ := split_int m
  · rw [gl_nat]; exact two i n
  · rw [gl_neg]; exact G_let b1 (t i) n

/-! The sequence κ and the fixed point. -/

/-- The sequence κ over {1,b} that starts with 1 and equals its derivative. -/
def kap (b : ℕ) : ℕ → ℕ := G b fun _ => 1

theorem kap_spec (b1 : 1 < b) : (∀ n, Let b (kap b n)) ∧ IsD (kap b) (kap b) ∧ kap b 0 = 1 ∧
    ∀ x : ℕ → ℕ, (∀ n, Let b (x n)) → IsD x x → x 0 = 1 → x = kap b := by
  have h : ∀ _ : ℕ, Let b 1 := fun _ => Or.inl rfl
  obtain ⟨u,v⟩ := G_D b1 h
  exact ⟨G_let b1 h,u,v,fun x two dx x0 => by
    have := smooth_G b1 (r := fun _ => x) (fun _ => two) fun _ => dx
    rw [x0] at this; exact this⟩

/-- κ₁κ₂… is the sequence that starts with b and equals its derivative. -/
lemma kap_tail (b1 : 1 < b) : (fun n => kap b (n+1)) = G b fun _ => b := by
  obtain ⟨two,dk,k0,-⟩ := kap_spec b1
  have t := dk.tail
  rw [k0] at t
  have e : (fun n => kap b (1+n)) = fun n => kap b (n+1) := by funext n; rw [Nat.add_comm]
  rw [e] at t
  have k1 : kap b 1 = b := by
    have := (dk 0).2.2
    have s1 : Su (kap b) 1 = 1 := by unfold Su; rw [sum_range_one,k0]
    rw [Nat.zero_add,s1] at this
    change kap b 1 ≠ kap b 0 at this
    rw [k0] at this
    exact (two 1).resolve_left this
  have := smooth_G b1 (r := fun _ n => kap b (n+1)) (fun _ n => two _) fun _ => t
  rw [k1] at this
  exact this

/-- Lemma 2(b). -/
theorem lemma_two_b (b1 : 1 < b) (D : ℕ) : Pre (LL b D) (kap b) ∧
    Pre (RR b D) (fun n => kap b (n+1)) ∧ (LL b D).length < (LL b (D+1)).length ∧
    (RR b D).length < (RR b (D+1)).length := by
  have h : ∀ _ : ℕ, Let b 1 := fun _ => Or.inl rfl
  have g : ∀ _ : ℕ, Let b b := fun _ => Or.inr rfl
  rw [kap_tail b1]
  unfold LL RR
  simp only [← fst_const]
  exact ⟨pre_G b1 h D,pre_G b1 g D,Wd_grow b1 D h,Wd_grow b1 D g⟩

/-- The two-sided sequence ζ. -/
def zeta (b : ℕ) : ℤ → ℕ := gl (kap b) fun n => kap b (n+1)

/-- ζ equals its derivative, and all words B_D stand around its middle. -/
theorem zeta_spec (b1 : 1 < b) : ∃ c, Rows b (fun _ => zeta b) (fun _ => c) ∧
    ∀ D, Occ (BB b D) (zeta b) (-(LL b D).length) := by
  obtain ⟨two,dk,k0,-⟩ := kap_spec b1
  have g : ∀ _ : ℕ, Let b b := fun _ => Or.inr rfl
  have dt : IsD (fun n => kap b (n+1)) fun n => kap b (n+1) := by
    rw [kap_tail b1]; exact (G_D b1 g).1
  have t0 : kap b (0+1) = b := by
    have := (G_D b1 g).2
    rwa [← kap_tail b1] at this
  refine ⟨_,⟨fun _ m => ?_,fun _ => glue dt dk (by
    rw [k0]; show 1 ≠ kap b (0+1); rw [t0]; omega)⟩,fun D => ?_⟩
  · obtain ⟨n,rfl | rfl⟩ := split_int m
    · unfold zeta; rw [gl_nat]; exact two _
    · unfold zeta; rw [gl_neg]; exact two _
  · obtain ⟨u,v,-⟩ := lemma_two_b b1 D
    rw [← zero_sub]
    refine occ_around.mpr ⟨fun i hi => ?_,fun i hi => ?_⟩
    · unfold lf zeta; rw [zero_sub,gl_neg]; exact u i hi
    · unfold rt zeta; rw [zero_add,gl_nat]; exact v i hi

lemma zeta_mem (b1 : 1 < b) : zeta b ∈ XX b := by
  obtain ⟨c,h,-⟩ := zeta_spec b1; exact ⟨_,_,h,rfl⟩

#print axioms smooth_G
#print axioms embed
#print axioms kap_spec
#print axioms lemma_two_b
#print axioms zeta_spec
end Kol.MA
