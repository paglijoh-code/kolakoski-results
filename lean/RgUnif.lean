import RgSets

/-!
# structure/decoding-group-random-elements, §9.3: the corollary of Theorem L

The exact fourth factorial moment of F_n, and E C(F_n,k) = (2n)^{k−1}(1 + O_k(1/n)) for every k.
-/

namespace Kol.Rg
open Finset
open Kol.Fx

variable {n : ℕ}

/-! ### Short vectors -/

lemma Dbl_len {s : List ℕ} (h : Dbl s) : 3 ≤ s.length := by
  induction h with
  | here _ _ ml mr =>
    have := List.length_pos_of_mem ml
    have := List.length_pos_of_mem mr
    simp only [List.length_append,List.length_cons]; omega
  | left _ _ _ ih => simp only [List.length_append,List.length_cons]; omega
  | right _ _ _ ih => simp only [List.length_append,List.length_cons]; omega
lemma Adm_split {s : List ℕ} (h : Adm s) (h0 : s ≠ []) : ∃ (l r : List ℕ) (e : ℕ), s = l++e::r ∧
    (∀ x ∈ l, e < x) ∧ (∀ x ∈ r, e < x) ∧ Adm l ∧ Adm r := by
  cases h with
  | nil => exact absurd rfl h0
  | mk hl hr al ar => exact ⟨_,_,_,rfl,hl,hr,al,ar⟩
lemma Adm_one (a : ℕ) : Adm [a] := Adm.mk (l := []) (r := []) (by simp) (by simp) Adm.nil Adm.nil
lemma Adm_two (a b : ℕ) : Adm [a,b] ↔ a ≠ b := by
  constructor
  · intro h
    obtain ⟨l,r,e,q,hl,hr,-,-⟩ := Adm_split h (by simp)
    rcases l with - | ⟨x,l⟩
    · simp only [List.nil_append,List.cons.injEq] at q
      obtain ⟨rfl,rfl⟩ := q
      exact (hr b (by simp)).ne
    · simp only [List.cons_append,List.cons.injEq] at q
      obtain ⟨rfl,q⟩ := q
      rcases l with - | ⟨y,l⟩
      · simp only [List.nil_append,List.cons.injEq] at q
        obtain ⟨rfl,-⟩ := q
        exact (hl a (by simp)).ne'
      · have := congrArg List.length q
        simp at this
  · intro h
    rcases lt_or_gt_of_ne h with h | h
    · exact Adm.mk (l := []) (r := [b]) (by simp) (by simpa using h) Adm.nil (Adm_one b)
    · exact Adm.mk (l := [a]) (r := []) (by simpa using h) (by simp) (Adm_one a) Adm.nil
lemma Adm_three (a b c : ℕ) : Adm [a,b,c] ↔
    (a < b ∧ a < c ∧ b ≠ c) ∨ (b < a ∧ b < c) ∨ (c < a ∧ c < b ∧ a ≠ b) := by
  constructor
  · intro h
    obtain ⟨l,r,e,q,hl,hr,al,ar⟩ := Adm_split h (by simp)
    rcases l with - | ⟨x,l⟩
    · simp only [List.nil_append,List.cons.injEq] at q
      obtain ⟨rfl,rfl⟩ := q
      exact .inl ⟨hr b (by simp),hr c (by simp),(Adm_two b c).1 ar⟩
    · simp only [List.cons_append,List.cons.injEq] at q
      obtain ⟨rfl,q⟩ := q
      rcases l with - | ⟨y,l⟩
      · simp only [List.nil_append,List.cons.injEq] at q
        obtain ⟨rfl,rfl⟩ := q
        exact .inr (.inl ⟨hl a (by simp),hr c (by simp)⟩)
      · simp only [List.cons_append,List.cons.injEq] at q
        obtain ⟨rfl,q⟩ := q
        rcases l with - | ⟨z,l⟩
        · simp only [List.nil_append,List.cons.injEq] at q
          obtain ⟨rfl,-⟩ := q
          exact .inr (.inr ⟨hl a (by simp),hl b (by simp),(Adm_two a b).1 al⟩)
        · have := congrArg List.length q
          simp at this
  · rintro (⟨h,h',q⟩ | ⟨h,h'⟩ | ⟨h,h',q⟩)
    · exact Adm.mk (l := []) (r := [b,c]) (by simp) (by simp [h,h']) Adm.nil ((Adm_two b c).2 q)
    · exact Adm.mk (l := [a]) (r := [c]) (by simp [h]) (by simp [h']) (Adm_one a) (Adm_one c)
    · exact Adm.mk (l := [a,b]) (r := []) (by simp [h,h']) (by simp) ((Adm_two a b).2 q) Adm.nil
lemma Dbl_three {a b c : ℕ} (h : Dbl [a,b,c]) : a = b+1 ∧ c = b+1 := by
  generalize hs : [a,b,c] = s at h
  have len := congrArg List.length hs
  cases h with
  | @here l r e _ _ ml mr =>
    have p := List.length_pos_of_mem ml
    have p' := List.length_pos_of_mem mr
    simp only [List.length_append,List.length_cons,List.length_nil] at len
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.1 (show l.length = 1 by omega)
    obtain ⟨y,rfl⟩ := List.length_eq_one_iff.1 (show r.length = 1 by omega)
    simp only [List.cons_append,List.nil_append,List.cons.injEq,and_true] at hs
    simp only [List.mem_singleton] at ml mr
    omega
  | left _ _ h =>
    have := Dbl_len h
    simp only [List.length_append,List.length_cons,List.length_nil] at len; omega
  | right _ _ h =>
    have := Dbl_len h
    simp only [List.length_append,List.length_cons,List.length_nil] at len; omega

/-! ### Means at level r + 3 -/

/-- E N_{n,e} at level n = r + 3. -/
noncomputable def mv (n : ℕ) (e : List ℕ) : ℝ := Ex n (Rn n e)
lemma mv_nonneg (n : ℕ) (e : List ℕ) : 0 ≤ mv n e := Ex_nonneg fun g _ => Rn_nonneg e g
lemma mv_a {N : ℕ} {e : List ℕ} (h : Adm e) (hd : ¬Dbl e) (hb : ∀ x ∈ e, x+3 ≤ N) (h1 : 1 ≤ N) :
    mv N e = 2^e.length := by
  obtain ⟨n,rfl⟩ : ∃ n, N = n+1 := ⟨N-1,by omega⟩
  exact theorem_L_a n e h hd hb
lemma mv_b {N : ℕ} {e : List ℕ} (hb : ∀ x ∈ e, x+4 ≤ N) (h1 : 3 ≤ N) : mv N e ≤ 2^(4*e.length+1) := by
  obtain ⟨n,rfl⟩ : ∃ n, N = n+3 := ⟨N-3,by omega⟩
  by_cases h : Adm e
  · exact theorem_L_b n e h hb
  · unfold mv; rw [mean_off h]; positivity
/-- The sum of the means over all vectors of length m with entries < r = n − 3. -/
noncomputable def Su (r m : ℕ) : ℝ := Sv r m (mv (3+r))

lemma S_zero (r : ℕ) : Su r 0 = 1 := by
  show mv (3+r) [] = 1
  rw [mv_a Adm.nil (fun h => by have := Dbl_len h; simp at this) (by simp) (by omega)]; rfl
lemma S_one (r : ℕ) : Su r 1 = 2*r := by
  show ∑ a ∈ range r, mv (3+r) [a] = _
  rw [sum_congr rfl fun a ha => mv_a (Adm_one a) (fun h => by have := Dbl_len h; simp at this)
    (by simp at ha ⊢; omega) (by omega)]
  simp [mul_comm]
lemma S_two (r : ℕ) : Su r 2 = 4*r*(r-1) := by
  show ∑ a ∈ range r, ∑ b ∈ range r, mv (3+r) [a,b] = _
  have e : ∀ a ∈ range r, ∀ b ∈ range r, mv (3+r) [a,b] = 4-if a = b then (4:ℝ) else 0 :=
    fun a ha b hb => by
      by_cases q : a = b
      · rw [ite_eq_left q]; unfold mv
        rw [mean_off fun h => (Adm_two a b).1 h q,sub_self]
      · rw [ite_eq_right q,mv_a ((Adm_two a b).2 q) (fun h => by have := Dbl_len h; simp at this)
          (by simp at ha hb ⊢; omega) (by omega)]
        norm_num
  have e' : ∀ a ∈ range r, ∑ b ∈ range r, mv (3+r) [a,b] = 4*(r:ℝ)-4 := fun a ha => by
    rw [sum_congr rfl (e a ha),sum_sub_distrib,sum_ite_eq,ite_eq_left ha]; simp [mul_comm]
  rw [sum_congr rfl e']; simp; ring

/-- The values for four marks. -/
lemma mv_three {r a b c : ℕ} (ha : a < r) (hb : b < r) (hc : c < r) : mv (3+r) [a,b,c] =
    (1-if a = b then (1:ℝ) else 0)*(8-(if b = c then 8 else 0)-(if a < b then 1 else 0)*
      (if a = c then 8 else 0)+(if b+1 = a then 1 else 0)*(if a = c then 8 else 0)) := by
  have B : ∀ x ∈ [a,b,c], x+3 ≤ 3+r := by simp; omega
  by_cases h : Adm [a,b,c]
  · by_cases d : a = b+1 ∧ c = b+1
    · obtain ⟨rfl,rfl⟩ := d
      have : mv (3+r) [b+1,b,b+1] = 16 := by
        obtain ⟨m,rfl⟩ : ∃ m, r = m+2+b := ⟨r-2-b,by omega⟩
        have := theorem_L_c m b
        unfold mv
        rwa [show 3+(m+2+b) = m+5+b by omega]
      rw [this]; simp; norm_num
    · rw [mv_a h (fun q => d (Dbl_three q)) B (by omega)]
      have := (Adm_three a b c).1 h
      rw [ite_eq_right (show a ≠ b by omega),ite_eq_right (show b ≠ c by omega)]
      by_cases q : a = c
      · rw [ite_eq_right (show ¬a < b by omega),ite_eq_right (show ¬b+1 = a by omega)]; norm_num
      · rw [ite_eq_right q]; norm_num
  · unfold mv
    rw [mean_off h]
    have := mt (Adm_three a b c).2 h
    by_cases q : a = b
    · rw [ite_eq_left q]; ring
    · by_cases q' : b = c
      · rw [ite_eq_left q',ite_eq_right (show ¬a = c by omega)]; ring
      · rw [ite_eq_right q',ite_eq_left (show a = c by omega),ite_eq_left (show a < b by omega),
          ite_eq_right (show ¬b+1 = a by omega)]; ring
lemma cnt_lt (a : ℕ) : ∀ r, a < r → ∑ b ∈ range r, (if a < b then (1:ℝ) else 0) = r-1-a
  | 0,h => absurd h (Nat.not_lt_zero _)
  | r+1,h => by
    rw [sum_range_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · rw [cnt_lt a r h,ite_eq_left h]; push_cast; ring
    · rw [ite_eq_right (lt_irrefl a),sum_eq_zero fun b hb =>
        ite_eq_right (Nat.lt_asymm (mem_range.1 hb))]
      push_cast; ring
lemma S_three {r : ℕ} (h : 1 ≤ r) : Su r 3 = 8*r*(r-1)*(r-2)+4*r*(r-1)+8*(r-1) := by
  show ∑ a ∈ range r, ∑ b ∈ range r, ∑ c ∈ range r, mv (3+r) [a,b,c] = _
  have e1 : ∀ a ∈ range r, ∀ b ∈ range r, ∑ c ∈ range r, mv (3+r) [a,b,c] =
      (8*(r:ℝ)-8)-(if a = b then 8*(r:ℝ)-8 else 0)-8*(if a < b then 1 else 0)+
        8*(if b+1 = a then 1 else 0) := fun a ha b hb => by
    rw [sum_congr rfl fun c hc => mv_three (mem_range.1 ha) (mem_range.1 hb) (mem_range.1 hc),
      ← mul_sum,sum_add_distrib,sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,sum_ite_eq,
      sum_ite_eq,ite_eq_left ha,ite_eq_left hb,sum_const,card_range,nsmul_eq_mul]
    by_cases q : a = b
    · rw [ite_eq_left q,ite_eq_left q,ite_eq_right (show ¬a < b by omega),
        ite_eq_right (show ¬b+1 = a by omega)]; ring
    · rw [ite_eq_right q,ite_eq_right q]; ring
  have e2 : ∀ a ∈ range r, ∑ b ∈ range r, ∑ c ∈ range r, mv (3+r) [a,b,c] =
      (8*(r:ℝ)-8)*(r-1)-8*(r-1)+8*(a:ℝ)+8-8*(if 0 = a then 1 else 0) := fun a ha => by
    have : ∑ b ∈ range r, (if b+1 = a then (1:ℝ) else 0) = 1-if 0 = a then (1:ℝ) else 0 := by
      rcases a with - | a
      · simp
      · rw [ite_eq_right (Nat.succ_ne_zero a).symm,sum_congr rfl fun b _ => by
          rw [show (if b+1 = a+1 then (1:ℝ) else 0) = if a = b then 1 else 0 by
            congr 1; exact propext ⟨fun h => by omega,fun h => by omega⟩],sum_ite_eq,
          ite_eq_left (mem_range.2 (by have := mem_range.1 ha; omega))]
        ring
    rw [sum_congr rfl (e1 a ha),sum_add_distrib,sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,
      this,cnt_lt a r (mem_range.1 ha),sum_ite_eq,ite_eq_left ha,sum_const,card_range,nsmul_eq_mul]
    ring
  rw [sum_congr rfl e2,sum_sub_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_ite_eq,
    ite_eq_left (mem_range.2 h),sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul]
  have : ∀ r : ℕ, ∑ a ∈ range r, (a:ℝ) = r*(r-1)/2 := fun r => by
    induction r with
    | zero => simp
    | succ r ih => rw [sum_range_succ,ih]; push_cast; ring
  rw [this]; ring

/-! ### From vectors to moments -/

lemma Sv_map {M M' : Type*} [AddCommMonoid M] [AddCommMonoid M'] (φ : M →+ M') (r : ℕ) :
    ∀ (m : ℕ) (f : List ℕ → M), Sv r m (fun s => φ (f s)) = φ (Sv r m f)
  | 0,_ => rfl
  | m+1,f => by
    unfold Sv
    rw [map_sum]
    exact sum_congr rfl fun a _ => Sv_map φ r m fun s => f (a::s)
lemma Sv_mv (n r m : ℕ) : Sv r m (mv n) = Ex n fun g => (Ts g r m:ℝ) := by
  unfold mv Ex
  have a : ∀ s : List ℕ, (∑ g ∈ Gf n, Rn n s g)/#(Gf n) = AddMonoidHom.mulRight (#(Gf n):ℝ)⁻¹
      (∑ g ∈ Gf n, Rn n s g) := fun s => by rw [AddMonoidHom.mulRight_apply,div_eq_mul_inv]
  simp only [a]
  rw [Sv_map,Sv_sum,AddMonoidHom.mulRight_apply,div_eq_mul_inv]
  congr 1
  exact sum_congr rfl fun g _ => Sv_map (Nat.castAddMonoidHom ℝ) r m fun s => Nv n s g
/-- E C(F_n, m+1) is the sum over all vectors. -/
theorem Sv_full (n m : ℕ) : Sv n m (mv n) = Ex n fun g => ((fx n g).choose (m+1):ℝ) := by
  rw [Sv_mv]
  exact Ex_congr fun g hg => by rw [Ts_full hg]

lemma chR (B k : ℕ) : (B.choose (k+1):ℝ)*(k+1) = B.choose k*(B-k) := by
  rcases le_or_gt k B with h | h
  · have := Nat.choose_succ_right_eq B k
    have := congrArg (Nat.cast (R := ℝ)) this
    push_cast [Nat.cast_sub h] at this; exact this
  · rw [Nat.choose_eq_zero_of_lt h,Nat.choose_eq_zero_of_lt (by omega)]; simp

/-- **Corollary (fourth factorial moment)**: with r = n − 3 ≥ 1,
E F(F−1)(F−2)(F−3) = 192r³ + 528r² + 732r + 18. -/
theorem corollary_L {r : ℕ} (h : 1 ≤ r) :
    Ex (3+r) (fun g => (fx (3+r) g:ℝ)*(fx (3+r) g-1)*(fx (3+r) g-2)*(fx (3+r) g-3)) =
      192*r^3+528*r^2+732*r+18 := by
  have p : ∀ g ∈ Ga (3+r), (fx (3+r) g:ℝ)*(fx (3+r) g-1)*(fx (3+r) g-2)*(fx (3+r) g-3) =
      24*(Ts g r 3:ℝ)+252*(Ts g r 2:ℝ)+630*(Ts g r 1:ℝ)+210*(Ts g r 0:ℝ) := fun g hg => by
    obtain ⟨B,b,t⟩ := Ts_oct hg
    rw [b,t,t,t,t]
    have c1 := chR B 0
    have c2 := chR B 1
    have c3 := chR B 2
    have c4 := chR B 3
    simp only [Nat.choose_zero_right] at c1
    push_cast at c1 c2 c3 c4 ⊢
    have d1 : (B.choose (0+1):ℝ) = B := by linear_combination c1
    have d2 : (B.choose (1+1):ℝ) = B*(B-1)/2 := by rw [d1] at c2; linear_combination c2/2
    have d3 : (B.choose (2+1):ℝ) = B*(B-1)*(B-2)/6 := by rw [d2] at c3; linear_combination c3/3
    have d4 : (B.choose (3+1):ℝ) = B*(B-1)*(B-2)*(B-3)/24 := by
      rw [d3] at c4; linear_combination c4/4
    rw [d1,d2,d3,d4]; ring
  have s := fun m => Sv_mv (3+r) r m
  have s0 := (s 0).symm.trans (S_zero r)
  have s1 := (s 1).symm.trans (S_one r)
  have s2 := (s 2).symm.trans (S_two r)
  have s3 := (s 3).symm.trans (S_three h)
  rw [Ex_congr p,Ex_add,Ex_add,Ex_add,Ex_mul,Ex_mul,Ex_mul,Ex_mul,s0,s1,s2,s3]
  ring
/-- For n = 3 the value is 210. -/
theorem corollary_L_three :
    Ex 3 (fun g => (fx 3 g:ℝ)*(fx 3 g-1)*(fx 3 g-2)*(fx 3 g-3)) = 210 := by
  have p : ∀ g ∈ Ga 3, (fx 3 g:ℝ)*(fx 3 g-1)*(fx 3 g-2)*(fx 3 g-3) = 210*(Ts g 0 0:ℝ) := fun g hg => by
    obtain ⟨B,b,t⟩ := Ts_oct (r := 0) hg
    rw [t]
    rcases fx_three hg with h | h
    · have : B = 0 := by have := b.symm.trans h; omega
      rw [h,this]; simp
    · have : B = 1 := by have := b.symm.trans h; omega
      rw [h,this]; norm_num
  rw [Ex_congr p,Ex_mul,show Ex 3 (fun g => (Ts g 0 0:ℝ)) = 1 from
    (Sv_mv 3 0 0).symm.trans (S_zero 0)]
  norm_num

/-! ### Vectors with distant entries -/

/-- Any two entries differ by at least 2. -/
def Far (s : List ℕ) : Prop := s.Pairwise fun a b => a+1 < b ∨ b+1 < a

lemma Far_nd {l r : List ℕ} {e : ℕ} (h : Far (l++e::r)) :
    Far l ∧ Far r ∧ (∀ x ∈ l, x+1 < e ∨ e+1 < x) ∧ ∀ x ∈ r, x+1 < e ∨ e+1 < x := by
  obtain ⟨a,b,c⟩ := List.pairwise_append.1 h
  obtain ⟨d,b⟩ := List.pairwise_cons.1 b
  exact ⟨a,b,fun x hx => c x hx e List.mem_cons_self,fun x hx => (d x hx).symm⟩
lemma Far_adm : ∀ (k : ℕ) (s : List ℕ), s.length = k → Far s → Adm s := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro s hs h
    by_cases q : s = []
    · rw [q]; exact Adm.nil
    · obtain ⟨e,he,hm⟩ := exists_min_image s.toFinset id ⟨s.head q,by simp⟩
      obtain ⟨l,r,rfl⟩ := List.append_of_mem (List.mem_toFinset.1 he)
      obtain ⟨a,b,c,d⟩ := Far_nd h
      simp only [List.length_append,List.length_cons] at hs
      refine Adm.mk (fun x hx => ?_) (fun x hx => ?_) (ih _ (by omega) l rfl a) (ih _ (by omega) r rfl b)
      · have : e ≤ x := hm x (by simp [hx])
        have := c x hx; omega
      · have : e ≤ x := hm x (by simp [hx])
        have := d x hx; omega
lemma Far_dbl {s : List ℕ} (h : Dbl s) : ¬Far s := by
  induction h with
  | here _ _ ml _ => intro f; have := (Far_nd f).2.2.1 _ ml; omega
  | left _ _ _ ih => exact fun f => ih (Far_nd f).1
  | right _ _ _ ih => exact fun f => ih (Far_nd f).2.1
lemma mv_far {N : ℕ} {e : List ℕ} (h : Far e) (hb : ∀ x ∈ e, x+3 ≤ N) (h1 : 1 ≤ N) :
    mv N e = 2^e.length := mv_a (Far_adm _ e rfl h) (fun d => Far_dbl d h) hb h1

lemma Sv_mono {r : ℕ} : ∀ (m : ℕ) {f f' : List ℕ → ℝ},
    (∀ s : List ℕ, s.length = m → (∀ x ∈ s, x < r) → f s ≤ f' s) → Sv r m f ≤ Sv r m f'
  | 0,_,_,h => h [] rfl fun _ q => absurd q List.not_mem_nil
  | m+1,_,_,h => sum_le_sum fun a ha => Sv_mono m fun s hs hx =>
      h (a::s) (by simp [hs]) fun x q => by
        rcases List.mem_cons.1 q with rfl | q
        · exact mem_range.1 ha
        · exact hx x q
lemma Sv_add (r m : ℕ) (f f' : List ℕ → ℝ) : Sv r m (fun s => f s+f' s) = Sv r m f+Sv r m f' := by
  rw [Sv_fin,Sv_fin,Sv_fin,sum_add_distrib]
lemma Sv_mvl (r m : ℕ) (c : ℝ) (f : List ℕ → ℝ) : Sv r m (fun s => c*f s) = c*Sv r m f := by
  rw [Sv_fin,Sv_fin,mul_sum]
lemma Sv_const (r m : ℕ) (c : ℝ) : Sv r m (fun _ => c) = r^m*c := by
  rw [Sv_fin]; simp

open Classical in
/-- The number of vectors that are not far. -/
noncomputable def NF (r m : ℕ) : ℝ := Sv r m fun s => if Far s then 0 else 1
lemma near_le (r x : ℕ) : ∑ a ∈ range r, (if a+1 < x ∨ x+1 < a then (0:ℝ) else 1) ≤ 3 := by
  rw [show ∑ a ∈ range r, (if a+1 < x ∨ x+1 < a then (0:ℝ) else 1) =
    ∑ a ∈ range r, if ¬(a+1 < x ∨ x+1 < a) then (1:ℝ) else 0 from
      sum_congr rfl fun a _ => (ite_not _ _ _).symm,sum_boole]
  have : #{a ∈ range r | ¬(a+1 < x ∨ x+1 < a)} ≤ #(Finset.Icc (x-1) (x+1)) := card_le_card fun a ha => by
    simp only [mem_filter,mem_Icc] at ha ⊢; omega
  rw [Nat.card_Icc] at this
  exact_mod_cast this.trans (by omega)
lemma NF_bound (r : ℕ) : ∀ m, r*NF r m ≤ 3*m^2*r^m
  | 0 => by
    classical
    have : NF r 0 = 0 := ite_eq_left (show Far [] from List.Pairwise.nil)
    rw [this]; simp
  | m+1 => by
    classical
    have a : NF r (m+1) ≤ r*NF r m+3*m*r^m := by
      have e : ∀ (a : ℕ) (s : List ℕ), (if Far (a::s) then (0:ℝ) else 1) ≤ (if Far s then 0 else 1)+
          (s.map fun x => if a+1 < x ∨ x+1 < a then (0:ℝ) else 1).sum := fun a s => by
        have pos : ∀ x ∈ s.map fun x => if a+1 < x ∨ x+1 < a then (0:ℝ) else 1, 0 ≤ x := fun x hx => by
          obtain ⟨y,_,rfl⟩ := List.mem_map.1 hx
          split_ifs <;> norm_num
        have p := List.sum_nonneg pos
        by_cases h : Far (a::s)
        · rw [ite_eq_left h]; split_ifs <;> linarith
        · rw [ite_eq_right h]
          by_cases h' : Far s
          · rw [ite_eq_left h',zero_add]
            have : ¬∀ x ∈ s, a+1 < x ∨ x+1 < a := fun q => h (List.pairwise_cons.2 ⟨q,h'⟩)
            push Not at this
            obtain ⟨x,hx,q⟩ := this
            refine le_trans (le_of_eq ?_) (List.single_le_sum pos _ (List.mem_map_of_mem hx))
            rw [ite_eq_right]; omega
          · rw [ite_eq_right h']; linarith
      calc NF r (m+1) ≤ ∑ a ∈ range r, Sv r m fun s => (if Far s then (0:ℝ) else 1)+
              (s.map fun x => if a+1 < x ∨ x+1 < a then (0:ℝ) else 1).sum :=
            by
              show ∑ a ∈ range r, Sv r m (fun s => if Far (a::s) then (0:ℝ) else 1) ≤ _
              exact sum_le_sum fun a _ => Sv_mono m fun s _ _ => e a s
        _ = r*NF r m+Sv r m fun s => ∑ a ∈ range r,
              (s.map fun x => if a+1 < x ∨ x+1 < a then (0:ℝ) else 1).sum := by
            simp only [Sv_add]
            rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Sv_sum]; rfl
        _ ≤ r*NF r m+Sv r m fun _ => 3*(m:ℝ) := by
            refine add_le_add_right (Sv_mono m fun s hs hx => ?_) _
            rw [← hs]
            clear hs hx
            induction s with
            | nil => simp
            | cons x s ih =>
              simp only [List.map_cons,List.sum_cons,List.length_cons]
              rw [sum_add_distrib]
              have := near_le r x
              push_cast; linarith
        _ = _ := by rw [Sv_const]; ring
    have r0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
    have b := mul_le_mul_of_nonneg_left a r0
    have c := mul_le_mul_of_nonneg_left (NF_bound r m) r0
    have d : (0:ℝ) ≤ m*r^(m+1) := by positivity
    have q : (r:ℝ)^(m+1) = r^m*r := pow_succ _ _
    rw [q] at d ⊢
    have d0 : (0:ℝ) ≤ r^m*r := by positivity
    push_cast; nlinarith [d,d0]

/-- The sums are (2r)^m up to a relative error O(1/r). -/
theorem S_bound (r m : ℕ) : r*|Su r m-(2*r)^m| ≤ 2^(4*m+1)*(3*m^2)*r^m := by
  classical
  have r0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
  have key : ∀ s : List ℕ, s.length = m → (∀ x ∈ s, x < r) →
      |mv (3+r) s-2^m| ≤ 2^(4*m+1)*if Far s then (0:ℝ) else 1 := fun s hs hx => by
    by_cases f : Far s
    · rw [mv_far f (fun x q => by have := hx x q; omega) (by omega),hs,sub_self,abs_zero]; positivity
    · rw [ite_eq_right f,mul_one,abs_le]
      have a := mv_b (N := 3+r) (fun x q => by have := hx x q; omega) (by omega)
      rw [hs] at a
      have b := mv_nonneg (3+r) s
      have c : (2:ℝ)^m ≤ 2^(4*m+1) := pow_le_pow_right₀ one_le_two (by omega)
      have d : (0:ℝ) < 2^m := by positivity
      constructor <;> linarith
  have e : |Su r m-(2*r)^m| ≤ 2^(4*m+1)*NF r m := by
    have h1 : (2*(r:ℝ))^m = Sv r m fun _ => (2:ℝ)^m := by rw [Sv_const,mul_pow,mul_comm]
    unfold Su NF
    rw [h1,abs_le,← Sv_mvl]
    constructor
    · have := Sv_mono (r := r) m fun s hs hx =>
        (show (2:ℝ)^m ≤ mv (3+r) s+2^(4*m+1)*if Far s then (0:ℝ) else 1 by
          have := (abs_le.1 (key s hs hx)).1; linarith)
      rw [Sv_add] at this; linarith
    · have := Sv_mono (r := r) m fun s hs hx =>
        (show mv (3+r) s ≤ 2^m+2^(4*m+1)*if Far s then (0:ℝ) else 1 by
          have := (abs_le.1 (key s hs hx)).2; linarith)
      rw [Sv_add] at this; linarith
  have := NF_bound r m
  calc _ ≤ r*(2^(4*m+1)*NF r m) := mul_le_mul_of_nonneg_left e r0
    _ = 2^(4*m+1)*(r*NF r m) := by ring
    _ ≤ 2^(4*m+1)*(3*m^2*r^m) := mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring

#print axioms corollary_L
#print axioms S_bound
end Kol.Rg
