import WeCode
import Mathlib.Analysis.SpecificLimits.Normed

/-! entropy/window-entropy, the remark in section 3: a coding of the fixed point of a substitution all of
whose letters grow exponentially. -/
namespace Kol.We
open Finset
variable {α β : Type*} {n N h k S : ℕ} {a b p : α} {σ : α → List α} {τ : α → List β}

/-- The k-th image of a letter. -/
def img (σ : α → List α) : ℕ → α → List α
  | 0, b => [b]
  | k+1, b => (σ b).flatMap (img σ k)

/-- The length of its image under a coding τ of the letters by words. -/
def ln (σ : α → List α) (τ : α → List β) (k : ℕ) (b : α) : ℕ := ((img σ k b).flatMap τ).length

lemma img_add (i j : ℕ) (b : α) : img σ (i+j) b = (img σ i b).flatMap (img σ j) := by
  induction i generalizing b with
  | zero => simp [img]
  | succ i ih =>
    rw [show i+1+j = i+j+1 by omega]
    simp only [img,List.flatMap_assoc]
    exact congrArg (fun f => (σ b).flatMap f) (funext ih)

lemma ln_pos (ne : ∀ b, σ b ≠ []) (nt : ∀ b, τ b ≠ []) (k : ℕ) (b : α) : 0 < ln σ τ k b := by
  induction k generalizing b with
  | zero => simpa [ln,img] using List.length_pos_iff.2 (nt b)
  | succ k ih =>
    obtain ⟨x,l,e⟩ := List.exists_cons_of_ne_nil (ne b)
    unfold ln img
    rw [e,List.flatMap_cons,List.flatMap_append,List.length_append]
    have := ih x
    unfold ln at this
    omega

lemma ln_sum (i j : ℕ) (b : α) : ln σ τ (i+j) b = ((img σ i b).map (ln σ τ j)).sum := by
  unfold ln
  rw [img_add,List.flatMap_assoc,List.length_flatMap]

/-- The least h with an h-th image longer than n. -/
noncomputable def hp (σ : α → List α) (τ : α → List β) (n : ℕ) (b : α) : ℕ := sInf {h | n < ln σ τ h b}

lemma hp_le (h1 : n < ln σ τ h b) : hp σ τ n b ≤ h := Nat.sInf_le h1

/-- The word with the label (p, k, b): b is a child of p, h_p + k levels above the last level. -/
noncomputable def word (σ : α → List α) (τ : α → List β) (n : ℕ) (u : α × ℕ × α) : List β :=
  (img σ (hp σ τ n u.1+u.2.1-1) u.2.2).flatMap τ

/-- The labels of the blocks below b, h levels above the last level: on every path stop at the first
vertex whose image has at most n letters. -/
noncomputable def stp (σ : α → List α) (τ : α → List β) (n : ℕ) : ℕ → α → List (α × ℕ × α)
  | 0, _ => []
  | h+1, b => (σ b).flatMap fun x => if ln σ τ h x ≤ n then [(b,h+1-hp σ τ n b,x)] else stp σ τ n h x

lemma stp_word (ht : ∀ b, (τ b).length ≤ n) (h : ℕ) (b : α) (l : n < ln σ τ h b) :
    ((stp σ τ n h b).map (word σ τ n)).flatten = (img σ h b).flatMap τ := by
  induction h generalizing b with
  | zero => simp [ln,img] at l; have := ht b; omega
  | succ h ih =>
    rw [stp,img,List.map_flatMap,List.flatten_eq_flatMap,List.flatMap_assoc,List.flatMap_assoc]
    refine congrArg (fun f => (σ b).flatMap f) (funext fun x => ?_)
    split_ifs with c
    · have := hp_le l
      simp [word,show hp σ τ n b+(h+1-hp σ τ n b)-1 = h by omega]
    · rw [← List.flatten_eq_flatMap]
      exact ih x (by omega)

lemma stp_len (h : ℕ) (b : α) (l : n < ln σ τ h b) (u : α × ℕ × α) (hu : u ∈ stp σ τ n h b) :
    (word σ τ n u).length ≤ n := by
  induction h generalizing b with
  | zero => simp [stp] at hu
  | succ h ih =>
    rw [stp,List.mem_flatMap] at hu
    obtain ⟨x,_,hu⟩ := hu
    split_ifs at hu with c
    · rw [List.mem_singleton] at hu
      have := hp_le l
      subst hu
      simp only [word]
      rwa [show hp σ τ n b+(h+1-hp σ τ n b)-1 = h by omega]
    · exact ih x (by omega) hu

/-- The sum of a cost f(k) over the blocks, grouped by the parents. -/
lemma stp_sum [Fintype α] [DecidableEq α] {d : ℕ} (hd : ∀ b, (σ b).length ≤ d) {f : ℕ → ℝ}
    (f0 : ∀ k, 0 ≤ f k) (h : ℕ) (b : α) (l : n < ln σ τ h b) :
    ((stp σ τ n h b).map fun u => f u.2.1).sum ≤ ∑ i ∈ range (h+1), ∑ p,
      ((img σ (h-i) b).count p:ℝ)*(if hp σ τ n p ≤ i then d*f (i-hp σ τ n p) else 0) := by
  have nn : ∀ i p, 0 ≤ (if hp σ τ n p ≤ i then (d:ℝ)*f (i-hp σ τ n p) else 0) := fun i p => by
    split_ifs
    · exact mul_nonneg (Nat.cast_nonneg _) (f0 _)
    · rfl
  induction h generalizing b with
  | zero =>
    exact sum_nonneg fun i _ => sum_nonneg fun p _ => mul_nonneg (Nat.cast_nonneg _) (nn _ _)
  | succ h ih =>
    have hb := hp_le l
    rw [sum_range_succ]
    have last : ∑ p, ((img σ (h+1-(h+1)) b).count p:ℝ)*(if hp σ τ n p ≤ h+1 then
        d*f (h+1-hp σ τ n p) else 0) = d*f (h+1-hp σ τ n b) := by
      rw [Nat.sub_self,sum_eq_single b]
      · simp [img,hb]
      · intro p _ np
        simp [img,Ne.symm np]
      · simp
    rw [last]
    have R : ∑ i ∈ range (h+1), ∑ p, ((img σ (h+1-i) b).count p:ℝ)*(if hp σ τ n p ≤ i then
        d*f (i-hp σ τ n p) else 0) = ((σ b).map fun x => ∑ i ∈ range (h+1), ∑ p,
        ((img σ (h-i) x).count p:ℝ)*(if hp σ τ n p ≤ i then d*f (i-hp σ τ n p) else 0)).sum := by
      have e : ∀ i ∈ range (h+1), ∑ p, ((img σ (h+1-i) b).count p:ℝ)*(if hp σ τ n p ≤ i then
          d*f (i-hp σ τ n p) else 0) = ∑ p, (((σ b).map fun x => (img σ (h-i) x).count p).sum:ℝ)*
          (if hp σ τ n p ≤ i then d*f (i-hp σ τ n p) else 0) := fun i hi => by
        have := mem_range.1 hi
        refine sum_congr rfl fun p _ => ?_
        rw [show h+1-i = h-i+1 by omega,img,List.count_flatMap]
        rfl
      rw [sum_congr rfl e]
      generalize σ b = w
      induction w with
      | nil => simp
      | cons x w iw =>
        simp only [List.map_cons,List.sum_cons,Nat.cast_add,add_mul,sum_add_distrib]
        rw [iw]
    rw [R]
    have main (w : List α) : ((w.flatMap fun x => if ln σ τ h x ≤ n then [(b,h+1-hp σ τ n b,x)] else
        stp σ τ n h x).map fun u => f u.2.1).sum ≤ (w.map fun x => ∑ i ∈ range (h+1), ∑ p,
        ((img σ (h-i) x).count p:ℝ)*(if hp σ τ n p ≤ i then d*f (i-hp σ τ n p) else 0)).sum+
        w.length*f (h+1-hp σ τ n b) := by
      induction w with
      | nil => simp
      | cons x w iw =>
        simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
          List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
        have : ((if ln σ τ h x ≤ n then [(b,h+1-hp σ τ n b,x)] else stp σ τ n h x).map
            fun u => f u.2.1).sum ≤ (∑ i ∈ range (h+1), ∑ p, ((img σ (h-i) x).count p:ℝ)*
            (if hp σ τ n p ≤ i then d*f (i-hp σ τ n p) else 0))+f (h+1-hp σ τ n b) := by
          split_ifs with c
          · have : 0 ≤ ∑ i ∈ range (h+1), ∑ p, ((img σ (h-i) x).count p:ℝ)*
                (if hp σ τ n p ≤ i then d*f (i-hp σ τ n p) else 0) :=
              sum_nonneg fun i _ => sum_nonneg fun p _ => mul_nonneg (Nat.cast_nonneg _) (nn _ _)
            simpa using this
          · linarith [ih x (by omega),f0 (h+1-hp σ τ n b)]
        linarith
    refine (main (σ b)).trans ?_
    have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 (hd b)) (f0 (h+1-hp σ τ n b))
    linarith

/-- The sum of the costs over the blocks, when all letters that occur grow. -/
lemma stp_total [Fintype α] {d : ℕ} (hd : ∀ b, (σ b).length ≤ d) {c q : ℝ} (c0 : 0 < c) (q1 : 1 < q)
    (gr : ∀ m, ∀ b ∈ img σ m a, ∀ k, c*q^k ≤ ln σ τ k b) {f : ℕ → ℝ} (f0 : ∀ k, 0 ≤ f k)
    {t : ℕ} (ht : ∀ b, (τ b).length ≤ t) (sf : Summable fun k => f k*(q⁻¹)^k) (l : n < ln σ τ S a) :
    n*((stp σ τ n S a).map fun u => f u.2.1).sum ≤
      Fintype.card α*(d*t/c*∑' k, f k*(q⁻¹)^k)*ln σ τ S a := by
  classical
  have q0 : 0 < q := by linarith
  refine (mul_le_mul_of_nonneg_left (stp_sum hd f0 S a l) (Nat.cast_nonneg n)).trans ?_
  rw [sum_comm,mul_sum]
  have F0 (k : ℕ) : 0 ≤ f k*(q⁻¹)^k := mul_nonneg (f0 k) (by positivity)
  have one (p : α) : n*∑ i ∈ range (S+1), ((img σ (S-i) a).count p:ℝ)*
      (if hp σ τ n p ≤ i then d*f (i-hp σ τ n p) else 0) ≤ d*t/c*(∑' k, f k*(q⁻¹)^k)*ln σ τ S a := by
    have one' (i : ℕ) (hi : i ∈ range (S+1)) : n*(((img σ (S-i) a).count p:ℝ)*
        (if hp σ τ n p ≤ i then d*f (i-hp σ τ n p) else 0)) ≤
        d*t/c*ln σ τ S a*(if hp σ τ n p ≤ i then f (i-hp σ τ n p)*(q⁻¹)^(i-hp σ τ n p) else 0) := by
      have hi := mem_range.1 hi
      split_ifs with g
      · by_cases m0 : p ∈ img σ (S-i) a
        · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le g
          rw [Nat.add_sub_cancel_left]
          have ex : ∃ h, n < ln σ τ h p := by
            obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (n/c) q1
            refine ⟨k,?_⟩
            have := gr _ p m0 k
            rw [div_lt_iff₀ c0] at hk
            have : (n:ℝ) < ln σ τ k p := by linarith
            exact_mod_cast this
          have big : n < ln σ τ (hp σ τ n p) p := Nat.sInf_mem (s := {h | n < ln σ τ h p}) ex
          have b1 : c*q^k*n ≤ t*ln σ τ (hp σ τ n p+k) p := by
            rw [ln_sum]
            have g2 : ∀ b ∈ img σ (hp σ τ n p) p, c*q^k ≤ ln σ τ k b := fun b hb => by
              refine gr (S-(hp σ τ n p+k)+hp σ τ n p) b ?_ k
              rw [img_add]
              exact List.mem_flatMap.2 ⟨p,m0,hb⟩
            have g3 : (img σ (hp σ τ n p) p).length*(c*q^k) ≤
                (((img σ (hp σ τ n p) p).map (ln σ τ k)).sum:ℕ) := by
              generalize img σ (hp σ τ n p) p = w at g2
              induction w with
              | nil => simp
              | cons x w iw =>
                simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
                have := g2 x (by simp)
                have := iw fun b hb => g2 b (by simp [hb])
                linarith
            have : (n:ℝ) ≤ t*(img σ (hp σ τ n p) p).length := by
              have g4 : ln σ τ (hp σ τ n p) p ≤ t*(img σ (hp σ τ n p) p).length := by
                unfold ln
                generalize img σ (hp σ τ n p) p = w
                induction w with
                | nil => simp
                | cons x w iw =>
                  have := ht x
                  rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
                  omega
              exact_mod_cast big.le.trans g4
            have cq : 0 < c*q^k := by positivity
            calc c*q^k*n ≤ c*q^k*(t*(img σ (hp σ τ n p) p).length) :=
                  mul_le_mul_of_nonneg_left this cq.le
              _ = t*((img σ (hp σ τ n p) p).length*(c*q^k)) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left g3 (Nat.cast_nonneg _)
          have b2 : ((img σ (S-(hp σ τ n p+k)) a).count p:ℝ)*ln σ τ (hp σ τ n p+k) p ≤ ln σ τ S a := by
            have e : ln σ τ S a = ((img σ (S-(hp σ τ n p+k)) a).map (ln σ τ (hp σ τ n p+k))).sum := by
              rw [← ln_sum]; congr 1; omega
            rw [e]
            generalize img σ (S-(hp σ τ n p+k)) a = w
            generalize ln σ τ (hp σ τ n p+k) = L
            have : w.count p*L p ≤ (w.map L).sum := by
              induction w with
              | nil => simp
              | cons x w iw =>
                rw [List.count_cons,List.map_cons,List.sum_cons]
                by_cases c : x = p
                · subst c; simp only [beq_self_eq_true,ite_true]; linarith
                · simp only [beq_iff_eq,c,ite_false,Nat.add_zero]; omega
            exact_mod_cast this
          have cn : (0:ℝ) ≤ ((img σ (S-(hp σ τ n p+k)) a).count p:ℝ) := Nat.cast_nonneg _
          have b3 : ((img σ (S-(hp σ τ n p+k)) a).count p:ℝ)*n ≤ t*ln σ τ S a/c*(q⁻¹)^k := by
            rw [inv_pow,← div_eq_mul_inv,div_div,le_div_iff₀ (by positivity)]
            have := mul_le_mul_of_nonneg_left b1 cn
            have := mul_le_mul_of_nonneg_left b2 (Nat.cast_nonneg (α := ℝ) t)
            linarith
          have := mul_le_mul_of_nonneg_left b3 (mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (f0 k))
          calc _ = d*f k*(((img σ (S-(hp σ τ n p+k)) a).count p:ℝ)*n) := by ring
            _ ≤ _ := this
            _ = _ := by ring
        · rw [List.count_eq_zero_of_not_mem m0]
          have := F0 (i-hp σ τ n p)
          simp only [Nat.cast_zero,zero_mul,mul_zero]
          positivity
      · simp
    rw [mul_sum]
    refine (sum_le_sum one').trans ?_
    rw [← mul_sum,mul_right_comm]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (Nat.cast_nonneg _)
    have inj : ∑ i ∈ range (S+1), (if hp σ τ n p ≤ i then f (i-hp σ τ n p)*(q⁻¹)^(i-hp σ τ n p) else 0) ≤
        ∑ k ∈ range (S+1), f k*(q⁻¹)^k := by
      rw [← sum_filter]
      refine (sum_image (f := fun k => f k*(q⁻¹)^k) (g := fun i => i-hp σ τ n p) ?_).symm.trans_le
        (sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => F0 k)
      · intro i hi j hj e
        have hi := (mem_filter.1 hi).2
        have hj := (mem_filter.1 hj).2
        dsimp only at e
        omega
      · intro k hk
        obtain ⟨i,hi,rfl⟩ := mem_image.1 hk
        have := mem_range.1 (mem_filter.1 hi).1
        exact mem_range.2 (by omega)
    exact inj.trans (sf.sum_le_tsum _ fun k _ => F0 k)
  refine (sum_le_sum fun p _ => one p).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ]
  linarith

/-- **The entropy of a window, words as codes.** All letters that occur in the images of a grow at least like
c·q^k; the images are coded by nonempty words of at most t letters and are the beginning of z, after at most
one other letter. Then the entropy of the window of n ≥ t letters at a uniform place among the first N is
at most log n + O(1). -/
theorem remark_words [Finite α] (ne : ∀ b, σ b ≠ []) (nt : ∀ b, τ b ≠ []) {t : ℕ}
    (ht : ∀ b, (τ b).length ≤ t) {c q : ℝ} (c0 : 0 < c) (q1 : 1 < q)
    (gr' : ∀ m, ∀ b ∈ img σ m a, ∀ k, c*q^k ≤ ln σ τ k b) (z : ℕ → β) {e : ℕ} (he : e ≤ 1)
    (hz : ∀ k, (img σ k a).flatMap τ = wn z e (ln σ τ k a)) :
    ∃ C, ∀ n N : ℕ, 1 ≤ n → t ≤ n → 1 ≤ N → Hw z n N ≤ Real.log n+C := by
  classical
  have := Fintype.ofFinite α
  obtain ⟨d,hd⟩ : ∃ d, ∀ b, (σ b).length ≤ d :=
    ⟨univ.sup fun b => (σ b).length,fun b => le_sup (f := fun b => (σ b).length) (mem_univ b)⟩
  have q0 : 0 < q := by linarith
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ca : 0 < (Fintype.card α:ℝ) := by
    have := Fintype.card_pos_iff.2 ⟨a⟩; exact_mod_cast this
  have la : 0 ≤ Real.log (Fintype.card α) := Real.log_natCast_nonneg _
  let w : α × ℕ × α → ℝ := fun u => 1/(Fintype.card α:ℝ)*((1/2)^(u.2.1+1)*(1/(Fintype.card α:ℝ)))
  have un : Sub fun _ : α => 1/(Fintype.card α:ℝ) := ⟨fun _ => by positivity,fun T => by
    rw [sum_const,nsmul_eq_mul,mul_one_div,div_le_one ca]
    exact_mod_cast card_le_univ T⟩
  have ge : Sub fun k : ℕ => (1/2:ℝ)^(k+1) := ⟨fun _ => by positivity,fun T => by
    have s : HasSum (fun k : ℕ => (1/2:ℝ)^(k+1)) 1 := by
      have := hasSum_geometric_two.mul_left (1/2:ℝ)
      convert this using 1
      · ext k; ring
      · norm_num
    exact sum_le_hasSum T (fun k _ => by positivity) s⟩
  have sw : Sub w := sub_mul un fun _ => sub_mul ge fun _ => un
  have pw (u) : 0 < w u := by positivity
  let f : ℕ → ℝ := fun k => 2*Real.log (Fintype.card α)+(k+2)*Real.log 2
  have f0 (k : ℕ) : 0 ≤ f k := by positivity
  have lw (u : α × ℕ × α) : -Real.log (w u)+Real.log 2 = f u.2.1 := by
    simp only [w,f]
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_pow,one_div,one_div,Real.log_inv,Real.log_inv]
    push_cast; ring
  have sf : Summable fun k => f k*(q⁻¹)^k := by
    have r : ‖q⁻¹‖ < 1 := by
      rw [Real.norm_of_nonneg (by positivity)]; exact inv_lt_one_of_one_lt₀ q1
    have s1 := (summable_geometric_of_norm_lt_one r).mul_left
      (2*Real.log (Fintype.card α)+2*Real.log 2)
    have s2 := (summable_pow_mul_geometric_of_norm_lt_one 1 r).mul_left (Real.log 2)
    refine (s1.add s2).congr fun k => ?_
    simp only [f]; ring
  let K := Fintype.card α*(d*t/c*∑' k, f k*(q⁻¹)^k)
  have K0 : 0 ≤ K := by
    have : 0 ≤ ∑' k, f k*(q⁻¹)^k := tsum_nonneg fun k => mul_nonneg (f0 k) (by positivity)
    positivity
  refine ⟨2*Real.log 2+2*K*(2*(d*t)),fun n N hn tn hN => ?_⟩
  have ln0 : 0 ≤ Real.log n := Real.log_natCast_nonneg _
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  rcases lt_or_ge N n with lt | lt
  · refine (ent_le_log _ hN).trans ?_
    have := Real.log_le_log N0 (Nat.cast_le.2 lt.le)
    have : 0 ≤ 2*K*(2*(d*t)) := by positivity
    linarith
  have ex : ∃ S, N+n ≤ ln σ τ S a := by
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((N+n:ℕ)/c) q1
    refine ⟨k,?_⟩
    have := gr' 0 a (by simp [img]) k
    rw [div_lt_iff₀ c0] at hk
    have : ((N+n:ℕ):ℝ) < ln σ τ k a := by linarith
    exact_mod_cast this.le
  let S := Nat.find ex
  have hS : N+n ≤ ln σ τ S a := Nat.find_spec ex
  have S0 : S ≠ 0 := fun e => by
    have : ln σ τ 0 a = (τ a).length := by simp [ln,img]
    have := ht a
    rw [e] at hS; omega
  have up : ln σ τ S a ≤ d*t*(2*N) := by
    have h1 : ln σ τ (S-1) a < N+n := not_le.1 (Nat.find_min ex (by omega))
    have h2 : ln σ τ S a ≤ d*t*ln σ τ (S-1) a := by
      conv_lhs => rw [show S = S-1+1 by omega,ln_sum]
      have h3 : ln σ τ (S-1) a = ((img σ (S-1) a).map fun x => (τ x).length).sum := by
        unfold ln; rw [List.length_flatMap]
      rw [h3]
      generalize img σ (S-1) a = v
      induction v with
      | nil => simp
      | cons x v iv =>
        have p := List.length_pos_iff.2 (nt x)
        have one : ln σ τ 1 x ≤ d*t := by
          have : ln σ τ 1 x = ((σ x).map fun y => (τ y).length).sum := by simp [ln,img]
          rw [this]
          have : ((σ x).map fun y => (τ y).length).sum ≤ (σ x).length*t := by
            generalize σ x = w
            induction w with
            | nil => simp
            | cons y w iw =>
              have := ht y
              rw [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul]
              omega
          exact this.trans (Nat.mul_le_mul_right _ (hd x))
        have := Nat.mul_le_mul_left (d*t) p
        simp only [List.map_cons,List.sum_cons,Nat.mul_add]
        omega
    exact h2.trans (Nat.mul_le_mul_left _ (by omega))
  have l : n < ln σ τ S a := by omega
  have tn' : ∀ b, (τ b).length ≤ n := fun b => (ht b).trans tn
  have fl : ((stp σ τ n S a).map (word σ τ n)).flatten = wn z e (ln σ τ S a) := by
    rw [stp_word tn' S a l,hz]
  have r := list_bound z (word σ τ n) (stp σ τ n S a) (fun h0 => by
      have := congrArg List.length fl
      rw [h0,length_wn] at this
      have p := ln_pos ne nt S a
      simp at this
      omega) he hn hN (by rw [fl,length_wn])
    (by rw [fl,length_wn]; omega) (fun u _ => by
      have := ln_pos ne nt (hp σ τ n u.1+u.2.1-1) u.2.2
      unfold ln at this
      exact List.length_pos_iff.1 this) sw sw (fun u _ => pw u) (fun u _ => pw u)
    (B := Real.log n) ln0 (G := fun u => f u.2.1) (J := fun u => f u.2.1) (fun u _ => f0 _)
    (fun u _ => f0 _) (fun u hu => by
      have h1 := stp_len S a l u hu
      have h2 : Real.log (word σ τ n u).length ≤ Real.log n := by
        have := ln_pos ne nt (hp σ τ n u.1+u.2.1-1) u.2.2
        exact Real.log_le_log (Nat.cast_pos.2 this) (Nat.cast_le.2 h1)
      linarith [lw u]) (fun u _ => (lw u).le)
  have g : ((stp σ τ n S a).map fun u => ((word σ τ n u).length:ℝ)*f u.2.1).sum ≤
      n*((stp σ τ n S a).map fun u => f u.2.1).sum := by
    rw [← List.sum_map_mul_left]
    refine List.sum_le_sum fun u hu => mul_le_mul_of_nonneg_right ?_ (f0 _)
    exact Nat.cast_le.2 (stp_len S a l u hu)
  have tt := stp_total hd c0 q1 gr' f0 ht sf l
  have up' : (ln σ τ S a:ℝ) ≤ d*t*(2*N) := by exact_mod_cast up
  have t' := tt.trans (mul_le_mul_of_nonneg_left up' K0)
  refine le_of_mul_le_mul_left ?_ N0
  linarith

/-- **window-entropy, the remark in section 3.** Let y be the fixed point of the substitution σ below the
letter a, let all letters that occur in it grow at least like c·q^k, and let z be the image of y under a
letter coding. Then the entropy of the window of n letters at a uniform place among the first N is at most
log n + O(1). -/
theorem remark [Finite α] (ne : ∀ b, σ b ≠ []) (y : ℕ → α)
    (hy : ∀ k, img σ k a = wn y 0 (img σ k a).length) {c q : ℝ} (c0 : 0 < c) (q1 : 1 < q)
    (gr : ∀ i k, c*q^k ≤ (img σ k (y i)).length) (κ : α → β) :
    ∃ C, ∀ n N : ℕ, 1 ≤ n → 1 ≤ N → Hw (fun i => κ (y i)) n N ≤ Real.log n+C := by
  have ls (w : List α) : (w.flatMap fun b => [κ b]) = w.map κ := by
    induction w with
    | nil => rfl
    | cons x w iw => rw [List.flatMap_cons,iw]; rfl
  have e (k : ℕ) (b : α) : ln σ (fun b => [κ b]) k b = (img σ k b).length := by
    unfold ln; rw [ls,List.length_map]
  obtain ⟨C,hC⟩ := remark_words (σ := σ) (τ := fun b => [κ b]) (a := a) (t := 1) ne (fun b => by simp)
    (fun b => by simp) c0 q1 (fun m b hb k => by
      rw [hy m] at hb
      obtain ⟨i,_,rfl⟩ := List.mem_map.1 hb
      rw [e]; exact gr _ k) (fun i => κ (y i)) (e := 0) (by omega) (fun k => by
      rw [ls,e]
      conv_lhs => rw [hy k]
      unfold wn
      rw [List.map_map]
      rfl)
  exact ⟨C,fun n N hn hN => hC n N hn hn hN⟩

end Kol.We
