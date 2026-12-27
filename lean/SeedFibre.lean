import SeedCommon

/-! Exact size of each cylinder and the completion test on a fixed path. -/
namespace Kol.Seeds

variable {n j x : ℕ} {u v : Word}

lemma cross_take (w z : Word) (i : ℕ) :
    (Bf w z).take i = Bf w (z.take i) := by
  induction z generalizing w i with
  | nil => simp
  | cons b z ih => cases i <;> simp [ih]

lemma inv_take (w z : Word) (i : ℕ) :
    (Binvf w z).take i = Binvf w (z.take i) := by
  induction z generalizing w i with
  | nil => simp
  | cons b z ih => cases i <;> simp [ih]

lemma inv_len (w z : Word) : (Binvf w z).length = z.length := by
  rw [← Bf_length w (Binvf w z), Bf_Binvf]

def out (n j x : ℕ) (u : Word) := (label x (n-j) (encode n u)).take n

lemma output (h : j ≤ n) :
    out n j x u = phs (n-j) x ++ Bf (pre (P^[n-j] x)) (encode n (u.take j)) := by
  unfold out
  rw [label_eq]
  have t : n = (phs (n-j) x).length + j := by rw [length_phs]; omega
  conv => lhs; arg 1; rw [t]
  rw [List.take_length_add_append,cross_take,encode,inv_take]; rfl

lemma forced (h : j ≤ n) : (out n j x u).take (n-j) = phs (n-j) x := by
  rw [output h,List.take_append_of_le_length (by rw [length_phs]),
      List.take_of_length_le (by rw [length_phs])]

theorem same_output (h : j ≤ n) :
    out n j x u = out n j x v ↔ u.take j = v.take j := by
  rw [output h,output h,List.append_cancel_left_eq]
  constructor
  · intro e
    have a := congrArg (Binvf (pre (P^[n-j] x))) e
    rw [Binvf_Bf,Binvf_Bf] at a
    have b := congrArg (Bf (pre (P^[n] 9))) a
    simpa [encode,Bf_Binvf] using b
  · intro e; rw [e]

theorem suffix_bijection (n j x : ℕ) :
    Function.Bijective (fun z => Bf (pre (P^[n-j] x)) (encode n z)) := by
  have cross (w : Word) : Function.Bijective (Bf w) :=
    ⟨Function.LeftInverse.injective (Binvf_Bf w), Function.RightInverse.surjective (Bf_Binvf w)⟩
  have inv (w : Word) : Function.Bijective (Binvf w) :=
    ⟨Function.LeftInverse.injective (Bf_Binvf w), Function.RightInverse.surjective (Binvf_Bf w)⟩
  exact (cross _).comp (inv _)

def truth (n : ℕ) := phs n (P^[n] 9)

lemma actual_label (x n : ℕ) : label x n [] = phs n x := by simp [label_eq]

lemma true_output (h : j ≤ n) : out n j x (truth n) = phs n x := by
  have base (a b y : ℕ) : phs (a+b) y = phs a y ++ phs b (P^[a] y) := by
    induction a generalizing y with
    | zero => simp [phs]
    | succ a ih =>
      rw [Nat.succ_add,phs_succ,phs_succ,ih,Function.iterate_succ_apply,List.cons_append]
  have zeros (i y : ℕ) : Bf (pre y) (List.replicate i false) = phs i y := by
    simpa [label] using actual_label y i
  rw [output h,truth,take_phs h,encode,← zeros j (P^[n] 9),Binvf_Bf,zeros,← base,Nat.sub_add_cancel h]

def cube : ℕ → Finset Word
  | 0 => {[]}
  | n+1 => (cube n).image (false :: ·) ∪ (cube n).image (true :: ·)

@[simp] lemma mem_cube : u ∈ cube n ↔ u.length = n := by
  induction n generalizing u with
  | zero => simp [cube]
  | succ n ih =>
    cases u with
    | nil => simp [cube]
    | cons b u => cases b <;> simp [cube,ih]

@[simp] lemma cube_size (n : ℕ) : (cube n).card = 2^n := by
  induction n with
  | zero => simp [cube]
  | succ n ih =>
    rw [cube,Finset.card_union_of_disjoint,Finset.card_image_of_injective,
        Finset.card_image_of_injective,ih,pow_succ]
    · omega
    · exact fun _ _ h => (List.cons.inj h).2
    · exact fun _ _ h => (List.cons.inj h).2
    · simp [Finset.disjoint_left]

def cylinder (n j : ℕ) (u : Word) := (cube n).filter fun v => v.take j = u.take j

theorem cylinder_size (h : j ≤ n) (hu : u.length = n) :
    (cylinder n j u).card = 2^(n-j) := by
  have len : (u.take j).length = j := by simp [hu,h]
  have eq : cylinder n j u = (cube (n-j)).image (u.take j ++ ·) := by
    ext v
    simp only [cylinder,Finset.mem_filter,mem_cube,Finset.mem_image]
    constructor
    · rintro ⟨hv,e⟩
      exact ⟨v.drop j,by simp [hv],by rw [← e,List.take_append_drop]⟩
    · rintro ⟨w,hw,rfl⟩
      rw [List.length_append,len,hw]
      exact ⟨by omega,by simpa only [len] using (List.take_left (l₁ := u.take j) (l₂ := w))⟩
  rw [eq,Finset.card_image_of_injective,cube_size]
  exact fun _ _ h => List.append_cancel_left h

def fibre (n j x : ℕ) (target : Word) := (cube n).filter fun v => out n j x v = target

theorem fibre_bound (h : j ≤ n) (t : Word) : (fibre n j x t).card ≤ 2^(n-j) := by
  by_cases he : (fibre n j x t).Nonempty
  · obtain ⟨u,hu⟩ := he
    obtain ⟨m,rfl⟩ := Finset.mem_filter.mp hu
    simp only [fibre,same_output h]
    exact (cylinder_size h (mem_cube.mp m)).le
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]

#print axioms same_output
#print axioms fibre_bound
#print axioms true_output
end Kol.Seeds
