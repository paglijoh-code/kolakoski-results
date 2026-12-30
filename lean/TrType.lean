import TrSix

/-! mean-square-gaps, Theorem 6: finitely many types carry most of the mass, and finitely many columns
most of the cuts, if the density is not 1/2. -/
namespace Kol.Tr
open List Function Filter Topology Kol.Hist Kol.Fr
variable {a b c h i j m n s x y : ℕ} {u v w : ℕ × ℕ}

/-- The set in which types live. -/
abbrev Ty := List Bool × (ℕ → Bool)

/-- Equal words at cuts of different parity have complementary expansions. -/
lemma expand_not (e : seg a (a+n) = seg b (b+n)) (p : a.bodd ≠ b.bodd) :
    ∃ m, P (a+n) = P a+m ∧ P (b+n) = P b+m ∧
      seg (P a) (P a+m) = (seg (P b) (P b+m)).map (!·) := by
  have q : a.bodd = !b.bodd := by revert p; cases a.bodd <;> cases b.bodd <;> simp
  have hE : seg (P a) (P (a+n)) = (seg (P b) (P (b+n))).map (!·) := by
    rw [← E_seg (by omega),← E_seg (by omega),q,e,DZ.Ray.E_not']
  have ma := P_mono (show a ≤ a+n by omega)
  have mb := P_mono (show b ≤ b+n by omega)
  have len := congrArg List.length hE
  rw [length_map,length_seg,length_seg] at len
  refine ⟨P (a+n)-P a,by omega,by omega,?_⟩
  rw [show P a+(P (a+n)-P a) = P (a+n) by omega,show P b+(P (a+n)-P a) = P (b+n) by omega,hE]

lemma opposite (hv : Pc v) (hw : Pc w) (e : seg v.1 v.2 = seg w.1 w.2)
    (c : ∀ i < h, Col v.1 i = Col w.1 i) (ne : Col v.1 h ≠ Col w.1 h) :
    D (h+1) v = -D (h+1) w := by
  have l : v.2-v.1 = w.2-w.1 := by simpa only [length_seg] using congrArg List.length e
  have v2 : v.2 = v.1+(v.2-v.1) := by have := hv.lt; omega
  have w2 : w.2 = w.1+(v.2-v.1) := by have := hw.lt; omega
  have e' : seg v.1 (v.1+(v.2-v.1)) = seg w.1 (w.1+(v.2-v.1)) := by rw [← v2,← w2]; exact e
  obtain ⟨m,m1,m2,g⟩ := images e' h c
  obtain ⟨m',x1,x2,g'⟩ := expand_not g ne
  rw [← v2] at m1; rw [← w2] at m2
  unfold D
  rw [iterate_succ_apply',iterate_succ_apply',iterate_succ_apply',iterate_succ_apply',m1,m2,x1,x2,
    dd_seg (by omega),dd_seg (by omega),g',DZ.Ray.d_not]
  push_cast; ring

/-- Signs fix the type (mean-square-gaps, section 2). -/
theorem sign_fix {H : ℕ} {σ : ℝ} (hv : Pc v) (hw : Pc w) (e : seg v.1 v.2 = seg w.1 w.2)
    (c : ∀ i < H-1, Col v.1 i = Col w.1 i) (s1 : ∀ h ≥ H, 0 < σ*F h v)
    (s2 : ∀ h ≥ H, 0 < σ*F h w) : ty v = ty w := by
  have : Col v.1 = Col w.1 := by
    funext h
    induction h using Nat.strong_induction_on with
    | _ h ih =>
      by_cases l : h < H-1
      · exact c h l
      by_contra ne
      have o := opposite hv hw e ih ne
      have a := s1 (h+1) (by omega)
      have b := s2 (h+1) (by omega)
      have p := L_pos hv (h+1)
      have q := L_pos hw (h+1)
      rw [F,mul_div_assoc',lt_div_iff₀ (by linarith),zero_mul] at a b
      rw [o] at a
      linarith
  exact Prod.ext e this

/-- The types whose biases have the sign of σ from height H on. -/
def Good (H : ℕ) (σ : ℝ) : Set Ty := {t | ∃ v, Pc v ∧ ty v = t ∧ ∀ h ≥ H, 0 < σ*F h v}

/-- The four words. -/
def words : Finset (List Bool) := {[true],[false,false],[false,true],[true,false]}

lemma word_mem (hv : Pc v) : seg v.1 v.2 ∈ words := by
  obtain ⟨p,q⟩ := v
  rcases hv with ⟨h,l⟩ | ⟨h,l⟩ <;> dsimp only at h l ⊢ <;> subst h
  · rw [seg_single,l]; decide
  · rw [seg_cons (by omega),seg_single]
    revert l
    cases k p <;> cases k (p+1) <;> decide

lemma good_inj (H : ℕ) (σ : ℝ) :
    Set.InjOn (fun t : Ty => (t.1,fun i : Fin (H-1) => t.2 i)) (Good H σ) := by
  rintro _ ⟨v,hv,rfl,s1⟩ _ ⟨w,hw,rfl,s2⟩ e
  exact sign_fix hv hw (congrArg Prod.fst e) (fun i hi => congrFun (congrArg Prod.snd e) ⟨i,hi⟩) s1 s2

lemma good_maps (H : ℕ) (σ : ℝ) : ∀ t ∈ Good H σ, (fun t : Ty => (t.1,fun i : Fin (H-1) => t.2 i)) t ∈
    ((words ×ˢ (Finset.univ : Finset (Fin (H-1) → Bool)) : Finset _) : Set _) := by
  rintro _ ⟨v,hv,rfl,-⟩
  exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨word_mem hv,Finset.mem_univ _⟩)

lemma good_finite (H : ℕ) (σ : ℝ) : (Good H σ).Finite :=
  Set.Finite.of_injOn (good_maps H σ) (good_inj H σ) (Finset.finite_toSet _)

/-- At most 4·2^{H-1} types for each sign. -/
theorem good_card (H : ℕ) (σ : ℝ) : (Good H σ).ncard ≤ 4*2^(H-1) := by
  have := Set.ncard_le_ncard_of_injOn _ (good_maps H σ) (good_inj H σ) (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset,Finset.card_product,Finset.card_univ] at this
  simpa [words] using this

/-! ### Types of descendants -/

lemma col_in (e : seg a (a+n) = seg b (b+n)) (c : Col a = Col b) (hi : i ≤ n) :
    Col (a+i) = Col (b+i) := by
  induction i with
  | zero => exact c
  | succ i ih => exact (cross (win_iff.1 e i (by omega))).2 (ih (by omega))

lemma ty_in (e : seg a (a+n) = seg b (b+n)) (c : Col a = Col b) (hi : i ≤ j) (hj : j ≤ n) :
    ty (a+i,a+j) = ty (b+i,b+j) := by
  refine Prod.ext ?_ (col_in e c (hi.trans hj))
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hi
  change seg (a+i) (a+(i+t)) = seg (b+i) (b+(i+t))
  rw [← Nat.add_assoc,← Nat.add_assoc,win_iff]
  intro r hr
  have := win_iff.1 e (i+r) (by omega)
  rwa [← Nat.add_assoc,← Nat.add_assoc] at this

/-- Vertices of one type: the images in one frame. -/
lemma frame (hv : Pc v) (hw : Pc w) (e : ty v = ty w) (h : ℕ) :
    ∃ m, P^[h] v.2 = P^[h] v.1+m ∧ P^[h] w.2 = P^[h] w.1+m ∧
      seg (P^[h] v.1) (P^[h] v.1+m) = seg (P^[h] w.1) (P^[h] w.1+m) ∧
      Col (P^[h] v.1) = Col (P^[h] w.1) := by
  obtain ⟨g1,g2⟩ := ty_images hv hw e h
  have a := (it_le h).2 hv.lt.le
  have b := (it_le h).2 hw.lt.le
  refine ⟨P^[h] v.2-P^[h] v.1,by omega,by omega,?_,col_iter (congrArg Prod.snd e) h⟩
  rwa [Nat.add_sub_cancel' a,g1,Nat.add_sub_cancel' b]

lemma mid_off (e : seg a (a+m) = seg b (b+m)) (hm : 1 ≤ m) :
    ∃ μ, mid a (a+m) = a+μ ∧ mid b (b+m) = b+μ := by
  have e0 := win_iff.1 e 0 (by omega)
  rw [Nat.add_zero,Nat.add_zero] at e0
  unfold mid
  rw [e0]
  split_ifs with p q r r
  · exact ⟨2,rfl,rfl⟩
  · exact ⟨m,rfl,rfl⟩
  · exact (r ⟨by omega,by rw [← win_iff.1 e 1 (by omega)]; exact q.2⟩).elim
  · exact (q ⟨by omega,by rw [win_iff.1 e 1 (by omega)]; exact r.2⟩).elim
  · exact ⟨1,rfl,rfl⟩

lemma ty_kids (hv : Pc v) (hw : Pc w) (e : ty v = ty w) (hx : u ∈ kids v) :
    ∃ y ∈ kids w, ty y = ty u := by
  obtain ⟨m,m1,m2,g,c⟩ := frame hv hw e 1
  simp only [iterate_one] at m1 m2 g c
  have l := RO.P_lt_iff.2 hv.lt
  obtain ⟨μ,x1,x2⟩ := mid_off g (by omega)
  have o := (mid_spec hv).2.1
  have hx' := mem_kids.1 hx
  rw [m1] at hx' o
  rw [x1] at hx' o
  rcases hx' with ⟨l,rfl | rfl⟩ | ⟨l,rfl⟩
  · exact ⟨(P w.1,P w.1+μ),mem_kids.2 (Or.inl ⟨by rw [m2,x2]; omega,Or.inl (by rw [m2,x2])⟩),
      (ty_in g c (Nat.zero_le μ) (by omega)).symm⟩
  · exact ⟨(P w.1+μ,P w.1+m),mem_kids.2 (Or.inl ⟨by rw [m2,x2]; omega,Or.inr (by rw [m2,x2])⟩),
      (ty_in g c (show μ ≤ m by omega) le_rfl).symm⟩
  · exact ⟨(P w.1,P w.1+m),mem_kids.2 (Or.inr ⟨by rw [m2,x2]; omega,by rw [m2]⟩),
      (ty_in g c (Nat.zero_le m) le_rfl).symm⟩

lemma ty_desc (hv : Pc v) (hw : Pc w) (e : ty v = ty w) (hx : u ∈ desc h v) :
    ∃ y ∈ desc h w, ty y = ty u := by
  induction h generalizing u with
  | zero => obtain rfl := Finset.mem_singleton.1 hx; exact ⟨w,Finset.mem_singleton_self w,e.symm⟩
  | succ h ih =>
    obtain ⟨z,hz,hx⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨z',hz',e'⟩ := ih hz
    obtain ⟨y,hy,g⟩ := ty_kids (desc_pc hv hz).1 (desc_pc hw hz').1 e'.symm hx
    exact ⟨y,Finset.mem_biUnion.2 ⟨z',hz',hy⟩,g⟩

/-- The types h levels below a type of T. -/
def below (h : ℕ) (T : Set Ty) : Set Ty := {t | ∃ v, Pc v ∧ ty v ∈ T ∧ ∃ u ∈ desc h v, ty u = t}

lemma below_finite (h : ℕ) {T : Set Ty} (hT : T.Finite) : (below h T).Finite := by
  classical
  have : ∀ t : Ty, {s | ∃ v, Pc v ∧ ty v = t ∧ ∃ u ∈ desc h v, ty u = s}.Finite := fun t => by
    by_cases c : ∃ v, Pc v ∧ ty v = t
    · obtain ⟨w,hw,ew⟩ := c
      refine ((desc h w).finite_toSet.image ty).subset ?_
      rintro _ ⟨v,hv,ev,u,hu,rfl⟩
      obtain ⟨y,hy,e⟩ := ty_desc hv hw (ev.trans ew.symm) hu
      exact ⟨y,hy,e⟩
    · refine Set.finite_empty.subset ?_
      rintro s ⟨v,hv,ev,-⟩; exact (c ⟨v,hv,ev⟩).elim
  refine (hT.biUnion fun t _ => this t).subset ?_
  rintro s ⟨v,hv,ev,u,hu,e⟩
  exact Set.mem_biUnion ev ⟨v,hv,rfl,u,hu,e⟩

lemma Pr_desc {X Y : Set (ℕ × ℕ)} (l : ∀ v ∈ row j, v ∈ X → ∀ u ∈ desc i v, u ∈ Y) (h : ℕ) :
    Pr j (i+h) X ≤ Pr (j+i) h Y := by
  classical
  unfold Pr
  have dj : Set.PairwiseDisjoint (row j : Set (ℕ × ℕ)) (desc i) := desc_disjoint root_pc j i
  rw [Finset.sum_filter,Finset.sum_filter,row_add,Finset.sum_biUnion dj]
  refine Finset.sum_le_sum fun v hv => ?_
  have nn : ∀ u ∈ desc i v, 0 ≤ q (j+i) h u := fun u hu => q_nonneg h (by
    rw [row_add]; exact Finset.mem_biUnion.2 ⟨v,hv,hu⟩)
  split_ifs with c
  · refine le_of_eq ?_
    rw [Finset.sum_congr rfl fun u hu => ite_eq_left (l v hv c u hu)]
    unfold q
    rw [← Finset.sum_div,L_desc (row_pc hv),Nat.add_assoc]
  · exact Finset.sum_nonneg fun u hu => by split_ifs; exacts [nn u hu,le_rfl]

/-- Condition (F) of first-conflict: finitely many types carry most of the mass, uniformly. -/
def FF : Prop := ∀ ε > 0, ∃ T : Set Ty, T.Finite ∧ ∀ j h, 1-ε ≤ Pr j h {v | ty v ∈ T}

/-- mean-square-gaps, Theorem 6: if the limit of the biases is not 0, then (F). -/
theorem six_types (hs : Summable Dl) {m : ℝ} (hm : Tendsto M atTop (𝓝 m)) (m0 : m ≠ 0) : FF := by
  classical
  intro ε hε
  have dp : 0 < |m| := abs_pos.2 m0
  obtain ⟨H1,h1⟩ := Metric.tendsto_atTop.1 hm (|m|/4) (by linarith)
  have cp : 0 < 1/4+1/(|m|/2) := by positivity
  obtain ⟨H2,h2⟩ := Metric.tendsto_atTop.1 (tendsto_sum_nat_add Dl) (ε/(1/4+1/(|m|/2))) (div_pos hε cp)
  set H := max H1 H2 with hH
  have g2 := h2 H (le_max_right _ _)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (tsum_nonneg fun i => Dl_nonneg _),lt_div_iff₀ cp] at g2
  have main : ∀ j h, H ≤ h → 1-ε ≤ Pr j h {v | ty v ∈ Good H m} := by
    intro j h hh
    have a := follow hs j H (j+h) (show 0 < |m|/2 by linarith) (by omega)
    rw [Nat.add_sub_cancel_left] at a
    have b := Pr_compl j h {v | ∃ h ≥ H, |m|/2 < |F h v-M (j+h)|}
    have c := Pr_mono (j := j) (X := {v | ∃ h ≥ H, |m|/2 < |F h v-M (j+h)|}ᶜ)
      (Y := {v | ty v ∈ Good H m}) (fun v hv nb => by
        refine ⟨v,row_pc hv,rfl,fun i hi => ?_⟩
        have x1 : |F i v-M (j+i)| ≤ |m|/2 := by
          by_contra c; exact nb ⟨i,hi,not_le.1 c⟩
        have x2 := h1 (j+i) (by omega)
        rw [Real.dist_eq] at x2
        have x3 : |F i v-m| < |m| := by
          have := abs_add_le (F i v-M (j+i)) (M (j+i)-m)
          rw [sub_add_sub_cancel] at this; linarith
        rcases lt_or_gt_of_ne m0 with s | s
        · rw [abs_of_neg s] at x3
          exact mul_pos_of_neg_of_neg s (by linarith [(abs_lt.1 x3).2])
        · rw [abs_of_pos s] at x3
          exact mul_pos s (by linarith [(abs_lt.1 x3).1])) h
    have e : ∑' i, Dl (H+i) = ∑' i, Dl (i+H) := by simp only [Nat.add_comm]
    rw [e,mul_comm] at a
    linarith
  refine ⟨Good H m ∪ below H (Good H m) ∪ ty '' ((Finset.range H).biUnion row : Finset _),
    ((good_finite H m).union (below_finite H (good_finite H m))).union ((Finset.finite_toSet _).image _),
    fun j h => ?_⟩
  by_cases hh : H ≤ h
  · exact (main j h hh).trans (Pr_mono (fun v _ hv => Or.inl (Or.inl hv)) h)
  by_cases hj : H ≤ j
  · obtain ⟨i,rfl⟩ : ∃ i, j = i+H := ⟨j-H,by omega⟩
    exact (main i (H+h) (by omega)).trans (Pr_desc (fun v hv g u hu =>
      Or.inl (Or.inr ⟨v,row_pc hv,g,u,hu,rfl⟩)) h)
  · have := Pr_mono (j := j) (X := Set.univ) (Y := {v | ty v ∈ Good H m ∪ below H (Good H m) ∪
      ty '' ((Finset.range H).biUnion row : Finset _)}) (fun v hv _ => Or.inr ⟨v,Finset.mem_coe.2
        (Finset.mem_biUnion.2 ⟨j,Finset.mem_range.2 (by omega),hv⟩),rfl⟩) h
    rw [Pr_univ] at this
    linarith

/-! ### Columns -/

/-- The columns of the cuts in vertices with a type in T. -/
def cols (T : Set Ty) : Set (ℕ → Bool) := {c | ∃ v, Pc v ∧ ty v ∈ T ∧ ∃ s, v.1 ≤ s ∧ s < v.2 ∧ Col s = c}

lemma cols_finite {T : Set Ty} (hT : T.Finite) : (cols T).Finite := by
  classical
  have : ∀ t : Ty, {c | ∃ v, Pc v ∧ ty v = t ∧ ∃ s, v.1 ≤ s ∧ s < v.2 ∧ Col s = c}.Finite := fun t => by
    by_cases c : ∃ v, Pc v ∧ ty v = t
    · obtain ⟨w,hw,ew⟩ := c
      refine ((Finset.Ico w.1 w.2).finite_toSet.image Col).subset ?_
      rintro _ ⟨v,hv,ev,s,s1,s2,rfl⟩
      obtain ⟨m,m1,m2,g,c⟩ := frame hv hw (ev.trans ew.symm) 0
      simp only [iterate_zero,id] at m1 m2 g c
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le s1
      exact ⟨w.1+i,Finset.mem_coe.2 (Finset.mem_Ico.2 ⟨by omega,by omega⟩),
        (col_in g c (by omega)).symm⟩
    · refine Set.finite_empty.subset ?_
      rintro s ⟨v,hv,ev,-⟩; exact (c ⟨v,hv,ev⟩).elim
  refine (hT.biUnion fun t _ => this t).subset ?_
  rintro s ⟨v,hv,ev,u⟩
  exact Set.mem_biUnion ev ⟨v,hv,rfl,u⟩

open Classical in
lemma cols_row {T : Set Ty} {ε : ℝ} (hT : ∀ j, 1-ε ≤ Pr j 0 {v | ty v ∈ T}) (j : ℕ) :
    (((Finset.Ico 1 (N j)).filter fun x => Col x ∉ cols T).card:ℝ) ≤ ε*A j := by
  have sub : (Finset.Ico 1 (N j)).filter (fun x => Col x ∉ cols T) ⊆
      ((row j).filter fun v => ty v ∉ T).biUnion fun v => Finset.Ico v.1 v.2 := by
    intro x hx
    obtain ⟨hx,nx⟩ := Finset.mem_filter.1 hx
    obtain ⟨x1,x2⟩ := Finset.mem_Ico.1 hx
    obtain ⟨v,hv,v1,v2⟩ := desc_cover (v := root) (h := j) (s := x) (by rw [root,it_one]; exact x1) x2
    exact Finset.mem_biUnion.2 ⟨v,Finset.mem_filter.2 ⟨hv,fun g => nx ⟨v,row_pc hv,g,x,v1,v2,rfl⟩⟩,
      Finset.mem_Ico.2 ⟨v1,v2⟩⟩
  have c := (Finset.card_le_card sub).trans Finset.card_biUnion_le
  have c' : (((Finset.Ico 1 (N j)).filter fun x => Col x ∉ cols T).card:ℝ) ≤
      ∑ v ∈ row j with ty v ∉ T, L 0 v := by
    refine (Nat.cast_le.2 c).trans (le_of_eq ?_)
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    have := (row_pc (Finset.mem_filter.1 hv).1).lt
    rw [Nat.card_Ico,Nat.cast_sub this.le]; rfl
  refine c'.trans ?_
  have p := A_pos j
  have a := hT j
  have b := Pr_compl j 0 {v | ty v ∈ T}
  have e : Pr j 0 {v | ty v ∈ T}ᶜ = (∑ v ∈ row j with ty v ∉ T, L 0 v)/A j := by
    rw [Finset.sum_div]; unfold Pr q
    refine Finset.sum_congr (by ext; simp) fun v _ => rfl
  rw [← div_le_iff₀ (by linarith),← e]
  linarith

/-- Finitely many types carry most of the letters of every row. -/
def FO : Prop := ∀ ε > 0, ∃ T : Set Ty, T.Finite ∧ ∀ j, 1-ε ≤ Pr j 0 {v | ty v ∈ T}

lemma FF.zero (hF : FF) : FO := fun ε hε => by
  obtain ⟨T,hT,g⟩ := hF ε hε
  exact ⟨T,hT,fun j => g j 0⟩

open Classical in
/-- Finitely many columns carry most of the cuts. -/
theorem columns_zero (hF : FO) {ε : ℝ} (hε : 0 < ε) : ∃ S : Set (ℕ → Bool), S.Finite ∧
    ∀ᶠ X : ℕ in atTop, (((Finset.Icc 1 X).filter fun x => Col x ∉ S).card:ℝ) ≤ ε*X := by
  obtain ⟨T,hT,g⟩ := hF (ε/2) (by linarith)
  refine ⟨cols T,cols_finite hT,?_⟩
  filter_upwards [eventually_ge_atTop 2] with X hX
  obtain ⟨r,r1,r2⟩ := row_of (show 3 ≤ X+1 by omega)
  have a := cols_row g (r+1)
  have s : (Finset.Icc 1 X).filter (fun x => Col x ∉ cols T) ⊆
      (Finset.Ico 1 (N (r+1))).filter fun x => Col x ∉ cols T := by
    refine Finset.filter_subset_filter _ fun x hx => ?_
    have := Finset.mem_Icc.1 hx
    exact Finset.mem_Ico.2 ⟨this.1,by omega⟩
  have b : (((Finset.Icc 1 X).filter fun x => Col x ∉ cols T).card:ℝ) ≤ _ :=
    Nat.cast_le.2 (Finset.card_le_card s)
  refine b.trans (a.trans ?_)
  have := A_double r
  have e := A_eq r
  have : (N r:ℝ) ≤ X := by exact_mod_cast Nat.lt_succ_iff.1 r2
  nlinarith

open Classical in
/-- The paragraph "Columns" after Theorem 6. -/
theorem columns (hF : FF) {ε : ℝ} (hε : 0 < ε) : ∃ S : Set (ℕ → Bool), S.Finite ∧
    ∀ᶠ X : ℕ in atTop, (((Finset.Icc 1 X).filter fun x => Col x ∉ S).card:ℝ) ≤ ε*X :=
  columns_zero hF.zero hε

end Kol.Tr
