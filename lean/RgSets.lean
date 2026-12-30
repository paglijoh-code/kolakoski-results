import RgDbl

/-!
# structure/decoding-group-random-elements, §9.3: sets of fixed leaves and their split depths

Summing N_{n,e} over all vectors e with entries < r gives the number of k-sets of fixed leaves whose
split depths are all < r. The generating function of these numbers is multiplicative in the two
sections. This gives (1+X)^F for r = n and (1+8X)^(F/8) for r = n − 3, the count by octets of the note.
-/

namespace Kol.Rg
open Finset
open Kol.Fx

variable {n : ℕ}

/-- The sum of f over the vectors of length m with entries < r. -/
def Sv {M : Type*} [AddCommMonoid M] (r : ℕ) : ℕ → (List ℕ → M) → M
  | 0,f => f []
  | m+1,f => ∑ a ∈ range r, Sv r m fun s => f (a::s)

section
variable {M : Type*} [AddCommMonoid M]
theorem Sv_fin (r : ℕ) : ∀ (m : ℕ) (f : List ℕ → M),
    Sv r m f = ∑ e : Fin m → Fin r, f (List.ofFn fun i => (e i).val)
  | 0,f => by simp [Sv]
  | m+1,f => by
    unfold Sv
    rw [← (Fin.consEquiv fun _ : Fin (m+1) => Fin r).sum_comp,Fintype.sum_prod_type,
      ← Fin.sum_univ_eq_sum_range (fun a => Sv r m fun s => f (a::s))]
    refine sum_congr rfl fun a _ => ?_
    rw [Sv_fin r m]
    refine sum_congr rfl fun e _ => ?_
    rw [List.ofFn_succ]
    rfl
lemma Sv_congr {r : ℕ} : ∀ (m : ℕ) {f f' : List ℕ → M},
    (∀ s : List ℕ, s.length = m → (∀ x ∈ s, x < r) → f s = f' s) → Sv r m f = Sv r m f'
  | 0,_,_,h => h [] rfl fun _ q => absurd q List.not_mem_nil
  | m+1,_,_,h => sum_congr rfl fun a ha => Sv_congr m fun s hs hx =>
      h (a::s) (by simp [hs]) fun x q => by
        rcases List.mem_cons.1 q with rfl | q
        · exact mem_range.1 ha
        · exact hx x q
lemma Sv_sum {ι : Type*} (I : Finset ι) (r : ℕ) : ∀ (m : ℕ) (f : ι → List ℕ → M),
    Sv r m (fun s => ∑ i ∈ I, f i s) = ∑ i ∈ I, Sv r m (f i)
  | 0,_ => rfl
  | m+1,f => by
    unfold Sv
    rw [sum_comm]
    exact sum_congr rfl fun a _ => Sv_sum I r m fun i s => f i (a::s)
lemma Sv_ite (P : Prop) [Decidable P] (r m : ℕ) (f : List ℕ → M) (h : ∀ m, Sv r m (fun _ => (0:M)) = 0) :
    Sv r m (fun s => if P then f s else 0) = if P then Sv r m f else 0 := by
  by_cases p : P
  · simp only [ite_eq_left p]
  · simp only [ite_eq_right p]; exact h m
lemma Sv_zero (r : ℕ) : ∀ m, Sv r m (fun _ => (0:M)) = 0
  | 0 => rfl
  | m+1 => sum_eq_zero fun _ _ => Sv_zero r m
end

/-! ### The generating function -/

/-- The chains of m further fixed strings from x, with all split depths < r. -/
noncomputable def cv (g : Pn n) (r m : ℕ) (x : St n) : ℕ := Sv r m fun e => ch g e x
/-- The (m+1)-sets of fixed strings with all split depths < r. -/
noncomputable def Ts (g : Pn n) (r m : ℕ) : ℕ := Sv r m fun e => Nv n e g

open Classical in
lemma cv_succ (g : Pn n) (r m : ℕ) (x : St n) :
    cv g r (m+1) x = ∑ a ∈ range r, ∑ y : St n, if g y = y ∧ Sl a x y then cv g r m y else 0 := by
  unfold cv
  refine sum_congr rfl fun a _ => ?_
  rw [show (fun s => ch g (a::s) x) = fun s => ∑ y : St n, if g y = y ∧ Sl a x y then ch g s y else 0
    from funext fun s => by rw [ch],Sv_sum]
  exact sum_congr rfl fun y _ => Sv_ite _ r m _ (Sv_zero r)
open Classical in
lemma Ts_eq (g : Pn n) (r m : ℕ) : Ts g r m = ∑ x : St n, if g x = x then cv g r m x else 0 := by
  unfold Ts Nv
  rw [Sv_sum]
  exact sum_congr rfl fun y _ => Sv_ite _ r m _ (Sv_zero r)

open PowerSeries in
/-- The series of the chains from x. -/
noncomputable def Gx (g : Pn n) (r : ℕ) (x : St n) : PowerSeries ℕ := PowerSeries.mk fun m => cv g r m x
open Classical PowerSeries in
/-- **The generating function** 1 + Σ T_m X^{m+1}. -/
noncomputable def Ag (g : Pn n) (r : ℕ) : PowerSeries ℕ :=
  1+PowerSeries.X*∑ x : St n, if g x = x then Gx g r x else 0

open PowerSeries in
lemma coeff_Ag (g : Pn n) (r m : ℕ) : coeff (m+1) (Ag g r) = Ts g r m := by
  classical
  unfold Ag
  rw [map_add,coeff_succ_X_mul,coeff_one,ite_eq_right (Nat.succ_ne_zero m),zero_add,map_sum,Ts_eq]
  refine sum_congr rfl fun x _ => ?_
  split_ifs
  · exact coeff_mk _ _
  · exact map_zero _

open Classical PowerSeries in
lemma Gx_eq (g : Pn n) (r : ℕ) (x : St n) : Gx g r x =
    1+PowerSeries.X*∑ a ∈ range r, ∑ y : St n, if g y = y ∧ Sl a x y then Gx g r y else 0 := by
  ext m
  rcases m with - | m
  · rw [map_add,coeff_zero_X_mul,add_zero,coeff_zero_one]
    exact coeff_mk _ _
  · rw [map_add,coeff_succ_X_mul,coeff_one,ite_eq_right (Nat.succ_ne_zero m),zero_add,map_sum]
    have c : ∀ y k, coeff k (Gx g r y) = cv g r k y := fun y k => coeff_mk _ _
    rw [c,cv_succ]
    refine sum_congr rfl fun a _ => ?_
    rw [map_sum]
    refine sum_congr rfl fun y _ => ?_
    split_ifs
    · exact (c y m).symm
    · exact (map_zero _).symm

open Classical in
lemma step_J (p : Pn n×Pn n) (r : ℕ) (c : Bool) (z : St n) {M : Type*} [AddCommMonoid M]
    (f : St (n+1) → M) :
    (∑ a ∈ range (r+1), ∑ y : St (n+1), if Jn n p y = y ∧ Sl a (Fin.cons c z) y then f y else 0) =
      (∑ a ∈ range r, ∑ w : St n, if (if c then p.2 else p.1) w = w ∧ Sl a z w
        then f (Fin.cons c w) else 0)+
      if c then 0 else ∑ w : St n, if p.2 w = w then f (Fin.cons true w) else 0 := by
  rw [sum_range_succ']
  congr 1
  · refine sum_congr rfl fun a _ => ?_
    rw [sum_cons]
    simp only [Jn_eq,Sl_cons]
    cases c <;> simp
  · rw [sum_cons]
    simp only [Jn_eq,Sl_zero]
    cases c <;> simp

open PowerSeries in
lemma Gx_true (p : Pn n×Pn n) (r : ℕ) (z : St n) :
    Gx (Jn n p) (r+1) (Fin.cons true z) = Gx p.2 r z := by
  classical
  ext m
  induction m using Nat.strong_induction_on generalizing z with
  | _ m ih =>
    rw [Gx_eq,Gx_eq p.2,step_J]
    rcases m with - | m
    · simp only [map_add,coeff_zero_X_mul]
    · simp only [map_add,coeff_succ_X_mul,map_sum,ite_true,add_zero]
      congr 1
      refine sum_congr rfl fun a _ => sum_congr rfl fun w _ => ?_
      split_ifs
      · exact ih m (Nat.lt_succ_self m) w
      · rfl
open PowerSeries in
lemma Gx_false (p : Pn n×Pn n) (r : ℕ) (z : St n) :
    Gx (Jn n p) (r+1) (Fin.cons false z) = Gx p.1 r z*Ag p.2 r := by
  classical
  have e : ∀ z, Gx p.1 r z*Ag p.2 r = Ag p.2 r+PowerSeries.X*∑ a ∈ range r, ∑ y : St n,
      if p.1 y = y ∧ Sl a z y then Gx p.1 r y*Ag p.2 r else 0 := fun z => by
    conv_lhs => rw [Gx_eq]
    rw [add_mul,one_mul,mul_assoc,sum_mul]
    simp only [sum_mul,ite_mul,zero_mul]
  ext m
  induction m using Nat.strong_induction_on generalizing z with
  | _ m ih =>
    rw [Gx_eq,e,step_J]
    simp only [Gx_true]
    unfold Ag
    rcases m with - | m
    · simp only [map_add,coeff_zero_X_mul]; simp
    · rw [map_add,map_add,map_add,coeff_succ_X_mul,coeff_succ_X_mul,coeff_succ_X_mul,map_add]
      have : coeff m (∑ a ∈ range r, ∑ w : St n, if (if false = true then p.2 else p.1) w = w ∧ Sl a z w
          then Gx (Jn n p) (r+1) (Fin.cons false w) else 0) = coeff m (∑ a ∈ range r, ∑ w : St n,
            if p.1 w = w ∧ Sl a z w then Gx p.1 r w*Ag p.2 r else 0) := by
        simp only [map_sum]
        refine sum_congr rfl fun a _ => sum_congr rfl fun w _ => ?_
        simp only [Bool.false_eq_true,ite_false]
        split_ifs
        · exact ih m (Nat.lt_succ_self m) w
        · rfl
      rw [this]
      simp only [Bool.false_eq_true,ite_false]
      unfold Ag
      ring

/-- **The generating function is multiplicative.** -/
theorem Ag_J (p : Pn n×Pn n) (r : ℕ) : Ag (Jn n p) (r+1) = Ag p.1 r*Ag p.2 r := by
  classical
  conv_lhs => unfold Ag
  rw [sum_cons]
  simp only [Jn_eq,Gx_true,Gx_false,Bool.false_eq_true,ite_false,ite_true]
  conv_rhs => rw [show Ag p.1 r = 1+PowerSeries.X*∑ x : St n, if p.1 x = x then Gx p.1 r x else 0
    from rfl]
  rw [add_mul,one_mul,mul_assoc,sum_mul]
  simp only [ite_mul,zero_mul]
  conv_rhs => rw [show Ag p.2 r = 1+PowerSeries.X*∑ x : St n, if p.2 x = x then Gx p.2 r x else 0
    from rfl]
  rw [mul_add]
  unfold Ag
  ring
lemma Ag_off {g : Pn n} (h : fx n g = 0) (r : ℕ) : Ag g r = 1 := by
  classical
  unfold fx at h
  unfold Ag
  rw [sum_eq_zero fun z _ => ite_eq_right fun e => ?_,mul_zero,add_zero]
  have := (sum_eq_zero_iff.1 h) z (mem_univ _)
  rw [ite_eq_left e] at this
  exact one_ne_zero this
open PowerSeries in
lemma Ag_zero (g : Pn n) : Ag g 0 = 1+C (fx n g)*PowerSeries.X := by
  classical
  have e : ∀ x, Gx g 0 x = 1 := fun x => by rw [Gx_eq]; simp
  unfold Ag fx
  simp only [e]
  rw [mul_comm,map_sum]
  congr 2
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

/-- **All k-sets**: the generating function is (1+X)^F. -/
theorem Ag_full : ∀ (n : ℕ) (g : Pn n), g ∈ Ga n → Ag g n = (1+PowerSeries.X)^fx n g
  | 0,g,_ => by
    have : fx 0 g = 1 := by
      classical
      unfold fx
      rw [Fintype.sum_unique,ite_eq_left (Subsingleton.elim _ _)]
    rw [Ag_zero,this]; simp
  | n+1,g,hg => by
    by_cases h : g ∈ Lk (n+1)
    · obtain ⟨p,hp,rfl⟩ := mem_Lg.1 h
      rw [Ag_J,Ag_full n _ (Gp.lam_fst hp),Ag_full n p.2 (Gp.lam_fst (Gp.lam_swap hp)),fx_J,pow_add]
    · rw [fx_off hg h,Ag_off (fx_off hg h),pow_zero]

lemma fx_three {g : Pn 3} (hg : g ∈ Ga 3) : fx 3 g = 0 ∨ fx 3 g = 8 := by
  by_cases h : g ∈ Lk 3
  · obtain ⟨⟨u,v⟩,hp,rfl⟩ := mem_Lg.1 h
    have hu : u ∈ Ga 2 := Gp.lam_fst hp
    have hv : v ∈ Ga 2 := Gp.lam_fst (Gp.lam_swap hp)
    have e := Ei_pair hp
    rw [fx_J]
    show fx 2 u+fx 2 v = 0 ∨ fx 2 u+fx 2 v = 8
    rcases Ei_01 u with a | a
    · exact .inl (by rw [fx_Ei hu a,fx_Ei hv (e.symm.trans a)])
    · exact .inr (by rw [fx_two hu a,fx_two hv (e.symm.trans a)])
  · exact .inl (fx_off hg h)
/-- **Octets**: the fixed leaves form blocks of 8, and the k-sets with split depths ≤ n − 4 meet every
block at most once. -/
theorem Ag_oct : ∀ (r : ℕ) (g : Pn (3+r)), g ∈ Ga (3+r) →
    ∃ B, fx (3+r) g = 8*B ∧ Ag g r = (1+PowerSeries.C 8*PowerSeries.X)^B
  | 0,g,hg => by
    rcases fx_three hg with h | h
    · exact ⟨0,h,by rw [Ag_off h,pow_zero]⟩
    · refine ⟨1,h,?_⟩
      rw [Ag_zero,pow_one]
      congr 3
  | r+1,g,hg => by
    by_cases h : g ∈ Lk (3+r+1)
    · obtain ⟨p,hp,rfl⟩ := mem_Lg.1 h
      obtain ⟨B,b,b'⟩ := Ag_oct r _ (Gp.lam_fst hp)
      obtain ⟨B',c,c'⟩ := Ag_oct r p.2 (Gp.lam_fst (Gp.lam_swap hp))
      refine ⟨B+B',?_,?_⟩
      · rw [show fx (3+(r+1)) (Jn (3+r) p) = _ from fx_J p,b,c]; ring
      · rw [show Ag (Jn (3+r) p) (r+1) = _ from Ag_J p r,b',c',pow_add]
    · exact ⟨0,fx_off hg h,by rw [pow_zero]; exact Ag_off (fx_off hg h) _⟩

lemma coeff_pw (c B k : ℕ) :
    PowerSeries.coeff k ((1+PowerSeries.C c*PowerSeries.X)^B : PowerSeries ℕ) = c^k*B.choose k := by
  have : ((1+PowerSeries.C c*PowerSeries.X)^B : PowerSeries ℕ) =
      (((1+Polynomial.C c*Polynomial.X)^B : Polynomial ℕ) : PowerSeries ℕ) := by
    rw [Polynomial.coe_pow,Polynomial.coe_add,Polynomial.coe_one,Polynomial.coe_mul,Polynomial.coe_C,
      Polynomial.coe_X]
  rw [this,Polynomial.coeff_coe,add_comm,add_pow]
  simp only [one_pow,mul_one,mul_pow,← Polynomial.C_pow,Polynomial.finsetSum_coeff]
  have e : ∀ x, (Polynomial.C (c^x)*Polynomial.X^x*((B.choose x:ℕ):Polynomial ℕ)).coeff k =
      if k = x then c^k*B.choose k else 0 := fun x => by
    rw [← Polynomial.C_eq_natCast,Polynomial.coeff_mul_C,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow]
    split_ifs with q
    · rw [q]; simp
    · simp
  simp only [e]
  rw [sum_ite_eq]
  split_ifs with q
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by simpa using q),mul_zero]

/-- **The k-sets of fixed leaves are sorted by their split depths**: Σ_e N_{n,e} = C(F_n, k). -/
theorem Ts_full {g : Pn n} (hg : g ∈ Ga n) (m : ℕ) : Ts g n m = (fx n g).choose (m+1) := by
  rw [← coeff_Ag,Ag_full n g hg]
  have := coeff_pw 1 (fx n g) (m+1)
  rw [map_one,one_mul,one_pow,one_mul] at this
  exact this
/-- **By octets**: Σ_{e ≤ n−4} N_{n,e} = 8^k C(F_n/8, k). -/
theorem Ts_oct {r : ℕ} {g : Pn (3+r)} (hg : g ∈ Ga (3+r)) :
    ∃ B, fx (3+r) g = 8*B ∧ ∀ m, Ts g r m = 8^(m+1)*B.choose (m+1) := by
  obtain ⟨B,b,h⟩ := Ag_oct r g hg
  exact ⟨B,b,fun m => by rw [← coeff_Ag,h,coeff_pw]⟩

/-! ### Vectors that do not occur -/

lemma ch_ne {g : Pn n} {a : ℕ} {s : List ℕ} {x : St n} (h : ch g (a::s) x ≠ 0) :
    ∃ y, g y = y ∧ Sl a x y ∧ ch g s y ≠ 0 := by
  classical
  unfold ch at h
  obtain ⟨y,-,q⟩ := exists_ne_zero_of_sum_ne_zero h
  by_cases c : g y = y ∧ Sl a x y
  · rw [ite_eq_left c] at q; exact ⟨y,c.1,c.2,q⟩
  · rw [ite_eq_right c] at q; exact absurd rfl q
lemma no_zero (g : Pn (n+1)) : ∀ (s : List ℕ) (z : St n), ch g s (Fin.cons true z) ≠ 0 → ∀ x ∈ s, 0 < x
  | [],_,_ => fun _ q => absurd q List.not_mem_nil
  | a::s,z,h => fun x hx => by
    obtain ⟨y,-,b,c⟩ := ch_ne h
    rw [← Fin.cons_self_tail y] at b c
    rcases a with - | a
    · exact absurd ((Sl_zero _ _ _ _).1 b).1 (by simp)
    · rw [← ((Sl_cons _ _ _ _ _).1 b).1] at c
      rcases List.mem_cons.1 hx with rfl | hx
      · exact Nat.succ_pos a
      · exact no_zero g s _ c x hx
lemma ch_form (g : Pn (n+1)) : ∀ (s : List ℕ) (c : Bool) (z : St n), ch g s (Fin.cons c z) ≠ 0 →
    (∃ t : List ℕ, s = t.map (·+1)) ∨ ∃ l r : List ℕ, s = l.map (·+1)++0::r.map (·+1)
  | [],_,_,_ => .inl ⟨[],rfl⟩
  | a::s,c,z,h => by
    obtain ⟨y,-,b,q⟩ := ch_ne h
    rw [← Fin.cons_self_tail y] at b q
    rcases a with - | a
    · rw [((Sl_zero _ _ _ _).1 b).2] at q
      obtain ⟨t,ht⟩ := down 1 s fun x hx => no_zero g s _ q x hx
      exact .inr ⟨[],t,by rw [ht]; rfl⟩
    · rcases ch_form g s _ _ q with ⟨t,rfl⟩ | ⟨l,r,rfl⟩
      · exact .inl ⟨(a::t),rfl⟩
      · exact .inr ⟨a::l,r,rfl⟩
/-- **A vector that is not admissible does not occur.** -/
theorem Nv_adm : ∀ (n : ℕ) (g : Pn n) (_ : g ∈ Ga n) (s : List ℕ), Nv n s g ≠ 0 → Adm s
  | 0,g,_,[],_ => Adm.nil
  | 0,g,_,a::s,h => by
    classical
    unfold Nv at h
    obtain ⟨x,-,q⟩ := exists_ne_zero_of_sum_ne_zero h
    have c : ch g (a::s) x ≠ 0 := fun r => q (by rw [r]; simp)
    obtain ⟨y,-,⟨i,_⟩,-⟩ := ch_ne c
    exact i.elim0
  | n+1,g,hg,s,h => by
    classical
    by_cases q : g ∈ Lk (n+1)
    · obtain ⟨p,hp,rfl⟩ := mem_Lg.1 q
      have h' := h
      unfold Nv at h'
      obtain ⟨x,-,q'⟩ := exists_ne_zero_of_sum_ne_zero h'
      have c : ch (Jn n p) s x ≠ 0 := fun r => q' (by rw [r]; simp)
      rw [← Fin.cons_self_tail x] at c
      rcases ch_form _ s _ _ c with ⟨t,rfl⟩ | ⟨l,r,rfl⟩
      · rw [Nv_up] at h
        by_cases z : Nv n t p.1 = 0
        · rw [z,zero_add] at h
          exact Adm_up (Nv_adm n p.2 (Gp.lam_fst (Gp.lam_swap hp)) t h) 1
        · exact Adm_up (Nv_adm n _ (Gp.lam_fst hp) t z) 1
      · rw [Nv_join] at h
        have pos : ∀ t : List ℕ, ∀ x ∈ t.map (·+1), 0 < x := fun t x hx => by
          obtain ⟨y,_,rfl⟩ := List.mem_map.1 hx; exact Nat.succ_pos y
        exact Adm.mk (pos l) (pos r) (Adm_up (Nv_adm n _ (Gp.lam_fst hp) l (left_ne_zero_of_mul h)) 1)
          (Adm_up (Nv_adm n p.2 (Gp.lam_fst (Gp.lam_swap hp)) r (right_ne_zero_of_mul h)) 1)
    · exact absurd (Nv_off s (fx_off hg q)) h
lemma mean_off {s : List ℕ} (h : ¬Adm s) : Ex n (Rn n s) = 0 := by
  unfold Ex
  rw [sum_eq_zero fun g hg => ?_,zero_div]
  unfold Rn
  rw [by_contra fun q => h (Nv_adm n g (mem_Gf.1 hg) s q),Nat.cast_zero]

#print axioms Ts_full
#print axioms Ts_oct
#print axioms Nv_adm
end Kol.Rg
