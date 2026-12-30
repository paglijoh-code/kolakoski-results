import OpTree
import WeMor
import KolakoskiCore.ParityLockAppendix

/-! structure/one-path, Section 6: under the condition (A) the letter 2 has a density in K, and the density
is 1/2 if and only if K is not morphic (Theorem 1). -/
namespace Kol.Op
open Finset Filter Topology Kol.Tr
open Kol.Hist (Col cross)
variable {h i j l n r w H : ℕ} {u v c w' : ℕ × ℕ} {m : ℝ}

/-- The condition (A). -/
def CondA : Prop := Tendsto (fun h => AA h xs) atTop (𝓝 0)

lemma CondA.real (hA : CondA) : Tendsto (fun h => aa xs h) atTop (𝓝 0) := by
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hA
  rwa [ENNReal.toReal_zero] at this

lemma CondA.start (hA : CondA) : ∃ H, 1 ≤ H ∧ ∀ h, H ≤ h → AA h xs ≤ 1 := by
  obtain ⟨H,g⟩ := eventually_atTop.1 (hA.eventually (ge_mem_nhds one_pos))
  exact ⟨H+1,by omega,fun h hh => g h (by omega)⟩

/-- √a·(C+D·log(1/a)) → 0 as a → 0, for a ≥ 0. -/
lemma root_log (C D : ℝ) {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun h => √(a h)*(C+D*Real.log (1/a h))) atTop (𝓝 0) := by
  have c : Continuous fun s : ℝ => √s*Real.log √s :=
    Real.continuous_mul_log.comp Real.continuous_sqrt
  have t1 := (Real.continuous_sqrt.tendsto 0).comp ha
  have t2 := (c.tendsto 0).comp ha
  have t := (t1.const_mul C).add (t2.const_mul (-(2*D)))
  simp only [Real.sqrt_zero,zero_mul,mul_zero,add_zero] at t
  refine t.congr fun h => ?_
  dsimp only [Function.comp]
  rcases le_or_gt (a h) 0 with g | g
  · simp [Real.sqrt_eq_zero_of_nonpos g]
  · rw [Real.log_sqrt g.le,one_div,Real.log_inv]; ring

lemma CondA.del (hA : CondA) : Tendsto del atTop (𝓝 0) := root_log 2622 110 hA.real

lemma CondA.blk (hA : CondA) : Blk := by
  obtain ⟨H,-,g⟩ := hA.start
  have t := (Real.continuous_sqrt.tendsto 0).comp hA.real
  rw [Real.sqrt_zero] at t
  refine squeeze_zero' (Eventually.of_forall fun h => Xs_nonneg _ _) ?_ t
  filter_upwards [eventually_ge_atTop H] with h hh
  exact first_block (bd_self (ne_top_of_le_ne_top ENNReal.one_ne_top (g h hh)))

lemma xs_zero (ha : Blk) : Tendsto xs atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall xs_nonneg) ?_ ha
  filter_upwards [eventually_ge_atTop 1] with h hh
  exact single_le_sum (f := xs) (fun i _ => xs_nonneg i) (mem_Ico.2 ⟨le_rfl,by omega⟩)

/-! ### 6.1. The biases of the root converge -/

/-- A sequence with small steps that is below a and above b again and again comes near every value
between them. -/
lemma pass {f : ℕ → ℝ} {a b y η : ℝ} (hb : ∃ᶠ n in atTop, b < f n) (ha : ∃ᶠ n in atTop, f n < a)
    (h1 : a ≤ y) (h2 : y ≤ b) (J : ℕ) (st : ∀ n, J ≤ n → |f (n+1)-f n| ≤ η) : ∃ j, J ≤ j ∧ |f j-y| ≤ η := by
  obtain ⟨p,hp,fp⟩ := frequently_atTop.1 ha J
  obtain ⟨q,hq,fq⟩ := frequently_atTop.1 hb p
  classical
  have ex : ∃ n, p ≤ n ∧ y < f n := ⟨q,hq,by linarith⟩
  obtain ⟨g1,g2⟩ := Nat.find_spec ex
  have ne : Nat.find ex ≠ p := fun e => by rw [e] at g2; linarith
  obtain ⟨s,hs⟩ : ∃ s, Nat.find ex = s+1 := ⟨Nat.find ex-1,by omega⟩
  have mi := Nat.find_min ex (m := s) (by omega)
  rw [hs] at g1 g2
  have ps : p ≤ s := by omega
  have g3 : f s ≤ y := not_lt.1 fun e => mi ⟨ps,e⟩
  have := abs_le.1 (st s (by omega))
  exact ⟨s,by omega,abs_le.2 ⟨by linarith,by linarith [abs_nonneg (f (s+1)-f s),st s (by omega)]⟩⟩

lemma stay {f : ℕ → ℝ} {η : ℝ} {j : ℕ} (st : ∀ n, j ≤ n → |f (n+1)-f n| ≤ η) (h : ℕ) : |f (h+j)-f j| ≤ h*η := by
  induction h with
  | zero => simp
  | succ h ih =>
    have a := st (h+j) (by omega)
    have b := abs_add_le (f (h+j+1)-f (h+j)) (f (h+j)-f j)
    rw [sub_add_sub_cancel] at b
    rw [show h+1+j = h+j+1 by omega]
    push_cast; linarith

/-- The argument of Lemma 9 up to a height T: signs at the heights H..T-1 fix the image at height T. -/
lemma sign_to {T : ℕ} {σ : ℝ} (hv : Pc v) (hw : Pc w') (e : seg v.1 v.2 = seg w'.1 w'.2)
    (c : ∀ i < H-1, Col v.1 i = Col w'.1 i) (s1 : ∀ h, H ≤ h → h ≤ T → 0 < σ*F h v)
    (s2 : ∀ h, H ≤ h → h ≤ T → 0 < σ*F h w') : F T v = F T w' := by
  have cc : ∀ i < T, Col v.1 i = Col w'.1 i := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro iT
      by_cases l : i < H-1
      · exact c i l
      by_contra ne
      have o := opposite hv hw e (fun i' hi => ih i' hi (hi.trans iT)) ne
      have a := s1 (i+1) (by omega) iT
      have b := s2 (i+1) (by omega) iT
      have p := L_pos hv (i+1)
      have q := L_pos hw (i+1)
      rw [F,mul_div_assoc',lt_div_iff₀ (by linarith),zero_mul] at a b
      rw [o] at a
      linarith
  have l : v.2-v.1 = w'.2-w'.1 := by simpa only [length_seg] using congrArg List.length e
  have v2 : v.2 = v.1+(v.2-v.1) := by have := hv.lt; omega
  have w2 : w'.2 = w'.1+(v.2-v.1) := by have := hw.lt; omega
  have e' : seg v.1 (v.1+(v.2-v.1)) = seg w'.1 (w'.1+(v.2-v.1)) := by rw [← v2,← w2]; exact e
  obtain ⟨m,m1,m2,g⟩ := images e' T cc
  rw [← v2] at m1; rw [← w2] at m2
  rw [F,F,D,D,L,L,m1,m2,dd_seg (by omega),dd_seg (by omega),g]
  push_cast; ring

/-- No interval on one side of 0 is crossed infinitely often. -/
lemma no_cross (hA : CondA) {σ κ a b : ℝ} (hσ : |σ| = 1) (κ0 : 0 < κ) (ab : a < b)
    (hs : ∀ y, a ≤ y → y ≤ b → κ ≤ σ*y) : ¬ ((∃ᶠ n in atTop, M n < a) ∧ ∃ᶠ n in atTop, b < M n) := by
  rintro ⟨fa,fb⟩
  obtain ⟨H,H0,hH⟩ := hA.start
  obtain ⟨h1,g1⟩ := eventually_atTop.1 (hA.del.eventually (gt_mem_nhds (show 0 < κ/4 by linarith)))
  set h0 := max H h1 with hh0
  -- more points than codes
  let C := words ×ˢ (univ : Finset (Fin (h0-1) → Bool))
  let n := C.card+1
  let s := (b-a)/n
  have n0 : (0:ℝ) < n := by positivity
  have s0 : 0 < s := div_pos (by linarith) n0
  obtain ⟨T1,g2⟩ := eventually_atTop.1 (hA.del.eventually (gt_mem_nhds (show 0 < s/4 by linarith)))
  set T := max h0 T1 with hT
  let η := min (κ/4) (s/4)/(T+1)
  have η0 : 0 < η := by positivity
  have st0 : Tendsto (fun n => |M (n+1)-M n|) atTop (𝓝 0) :=
    squeeze_zero (fun _ => abs_nonneg _) M_step (xs_zero hA.blk)
  obtain ⟨J,g3⟩ := eventually_atTop.1 (st0.eventually (ge_mem_nhds η0))
  have pt (i : ℕ) (hi : i < n) : a ≤ a+i*s ∧ a+i*s ≤ b := by
    refine ⟨by have : 0 ≤ (i:ℝ)*s := by positivity
               linarith,?_⟩
    have e : b = a+n*s := by simp only [s]; field_simp; ring
    have : (i:ℝ) ≤ n := by exact_mod_cast hi.le
    have := mul_le_mul_of_nonneg_right this s0.le
    linarith
  have vert (i : ℕ) (hi : i < n) : ∃ v, Pc v ∧ (∀ h, h0 ≤ h → h ≤ T → 0 < σ*F h v) ∧
      |F T v-(a+i*s)| < s/2 := by
    obtain ⟨p1,p2⟩ := pt i hi
    obtain ⟨j,hj,near⟩ := pass fb fa p1 p2 J g3
    obtain ⟨v,hv,f⟩ := prop_eight H0 hH (root_row 0) j
    have all (h : ℕ) (hh : h ≤ T) : |M (h+j)-(a+i*s)| ≤ min (κ/4) (s/4) := by
      have e := stay (fun n hn => g3 n (hj.trans hn)) h
      have t := abs_add_le (M (h+j)-M j) (M j-(a+i*s))
      rw [sub_add_sub_cancel] at t
      have hc : (h:ℝ) ≤ T := by exact_mod_cast hh
      have e2 : (T+1)*η = min (κ/4) (s/4) := by simp only [η]; field_simp
      have := mul_le_mul_of_nonneg_right hc η0.le
      linarith
    refine ⟨v,(desc_pc root_pc hv).1,fun h h2 h3 => ?_,?_⟩
    · have c1 := f h (by omega)
      have c2 := g1 h (by omega)
      have c3 := all h h3
      have c4 := min_le_left (κ/4) (s/4)
      have t := abs_add_le (F h v-F (h+j) root) (M (h+j)-(a+i*s))
      have t1 : F h v-F (h+j) root+(M (h+j)-(a+i*s)) = F h v-(a+i*s) := by unfold M; ring
      rw [t1] at t
      have k1 := hs _ p1 p2
      have k2 : |σ*(F h v-(a+i*s))| < κ := by rw [abs_mul,hσ,one_mul]; linarith
      have := (abs_lt.1 k2).1
      linarith
    · have c1 := f T (by omega)
      have c2 := g2 T (by omega)
      have c3 := all T le_rfl
      have c4 := min_le_right (κ/4) (s/4)
      have t := abs_add_le (F T v-F (T+j) root) (M (T+j)-(a+i*s))
      have t1 : F T v-F (T+j) root+(M (T+j)-(a+i*s)) = F T v-(a+i*s) := by unfold M; ring
      rw [t1] at t
      linarith
  choose! V hV using vert
  obtain ⟨i,hi,i',hi',ne,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (s := range n) (t := C)
    (f := fun i => (seg (V i).1 (V i).2,fun r : Fin (h0-1) => Col (V i).1 r)) (by simp [n])
    (fun i hi => mem_product.2 ⟨word_mem (hV i (mem_range.1 hi)).1,mem_univ _⟩)
  have hi := hV i (mem_range.1 hi)
  have hi' := hV i' (mem_range.1 hi')
  have q := sign_to hi.1 hi'.1 (congrArg Prod.fst e) (fun r hr => congrFun (congrArg Prod.snd e) ⟨r,hr⟩)
    hi.2.1 hi'.2.1
  have a1 := abs_lt.1 hi.2.2
  have a2 := abs_lt.1 hi'.2.2
  rw [q] at a1
  rcases lt_or_gt_of_ne ne with l | l
  · have : (i:ℝ)+1 ≤ i' := by exact_mod_cast l
    nlinarith
  · have : (i':ℝ)+1 ≤ i := by exact_mod_cast l
    nlinarith

/-- Section 6.1. -/
theorem root_converges (hA : CondA) : ∃ m, Tendsto M atTop (𝓝 m) := by
  refine tendsto_of_no_upcrossings (s := Set.univ) dense_univ (fun a _ b _ ab g => ?_)
    ⟨1,eventually_map.2 (Eventually.of_forall fun n => (abs_le.1 (M_abs n)).2)⟩
    ⟨-1,eventually_map.2 (Eventually.of_forall fun n => (abs_le.1 (M_abs n)).1)⟩
  rcases lt_or_ge 0 b with b0 | b0
  · refine no_cross hA (σ := 1) (κ := b/2) (a := max a (b/2)) (b := b) (by norm_num) (by linarith)
      (max_lt ab (by linarith)) (fun y h1 _ => ?_) ⟨g.1.mono fun n h => h.trans_le (le_max_left _ _),g.2⟩
    rw [one_mul]; exact (le_max_right _ _).trans h1
  · have a0 : a < 0 := by linarith
    refine no_cross hA (σ := -1) (κ := -a/2) (a := a) (b := min b (a/2)) (by norm_num) (by linarith)
      (lt_min ab (by linarith)) (fun y _ h2 => ?_) ⟨g.1,g.2.mono fun n h => (min_le_left _ _).trans_lt h⟩
    have := h2.trans (min_le_right _ _)
    linarith

/-! ### 6.3. If m ≠ 0, K has finitely many columns -/

lemma col_up {S : Set (ℕ → Bool)} (hS : S.Finite) : {d | ∃ y, Col y ∈ S ∧ Col (y+1) = d}.Finite := by
  have : {d | ∃ y, Col y ∈ S ∧ Col (y+1) = d} ⊆
      ⋃ c ∈ S, ⋃ b : Bool, {d | ∃ y, k y = b ∧ Col y = c ∧ Col (y+1) = d} := by
    rintro d ⟨y,hy,rfl⟩
    exact Set.mem_biUnion hy (Set.mem_iUnion.2 ⟨k y,y,rfl,rfl,rfl⟩)
  refine (hS.biUnion fun c _ => Set.finite_iUnion fun b => Set.Subsingleton.finite ?_).subset this
  rintro _ ⟨y,h1,h2,rfl⟩ _ ⟨z,h3,h4,rfl⟩
  exact (cross (h1.trans h3.symm)).2 (h2.trans h4.symm)

lemma col_down {S : Set (ℕ → Bool)} (hS : S.Finite) : {d | ∃ y, Col (y+1) ∈ S ∧ Col y = d}.Finite := by
  have : {d | ∃ y, Col (y+1) ∈ S ∧ Col y = d} ⊆
      ⋃ c ∈ S, ⋃ b : Bool, {d | ∃ y, k y = b ∧ Col (y+1) = c ∧ Col y = d} := by
    rintro d ⟨y,hy,rfl⟩
    exact Set.mem_biUnion hy (Set.mem_iUnion.2 ⟨k y,y,rfl,rfl,rfl⟩)
  refine (hS.biUnion fun c _ => Set.finite_iUnion fun b => Set.Subsingleton.finite ?_).subset this
  rintro _ ⟨y,h1,h2,rfl⟩ _ ⟨z,h3,h4,rfl⟩
  exact (cross (h1.trans h3.symm)).1 (h2.trans h4.symm)

/-- The columns of the cuts at distance at most B from a cut with a column of S. -/
lemma col_near {S : Set (ℕ → Bool)} (hS : S.Finite) (B : ℕ) :
    {d | ∃ y z, Col z ∈ S ∧ y ≤ z+B ∧ z ≤ y+B ∧ Col y = d}.Finite := by
  induction B with
  | zero =>
    refine hS.subset ?_
    rintro _ ⟨y,z,h,a,b,rfl⟩
    rwa [show y = z by omega]
  | succ B ih =>
    refine (ih.union ((col_up ih).union (col_down ih))).subset ?_
    rintro _ ⟨y,z,h,a,b,rfl⟩
    rcases lt_trichotomy y z with l | rfl | l
    · exact Or.inr (Or.inr ⟨y,⟨y+1,z,h,by omega,by omega,rfl⟩,rfl⟩)
    · exact Or.inl ⟨y,y,h,by omega,by omega,rfl⟩
    · obtain ⟨t,rfl⟩ : ∃ t, y = t+1 := ⟨y-1,by omega⟩
      exact Or.inr (Or.inl ⟨t,⟨t,z,h,by omega,by omega,rfl⟩,rfl⟩)

/-- Section 6.3. -/
theorem finite_columns (hA : CondA) (hm : Tendsto M atTop (𝓝 m)) (m0 : m ≠ 0) :
    (Set.range PL.col).Finite := by
  have d0 : 0 < |m| := abs_pos.2 m0
  set d := |m| with hd
  obtain ⟨H,H1,hH⟩ := hA.start
  have M1 := (Metric.tendsto_atTop.1 hm) (d/8) (by linarith)
  obtain ⟨a1,g1⟩ := eventually_atTop.1 (hA.del.eventually (ge_mem_nhds (show 0 < d/8 by linarith)))
  obtain ⟨a2,g2⟩ := M1
  let H0 := max H (max a1 a2)
  let σ : ℝ := m/d
  let Gv : ℕ × ℕ → Prop := fun v => (∃ j, v ∈ Tr.row j) ∧ ∀ h, H0 ≤ h → |F h v-m| ≤ d/2
  have mm : σ*m = d := by
    have : m*m = d*d := (abs_mul_abs_self m).symm
    simp only [σ]; field_simp; nlinarith
  have σ1 : |σ| = 1 := by simp only [σ]; rw [abs_div,abs_of_pos d0]; exact div_self d0.ne'
  have fin : {t | ∃ v, Gv v ∧ ty v = t}.Finite := by
    refine (good_finite H0 σ).subset ?_
    rintro _ ⟨v,⟨⟨j,hj⟩,hv⟩,rfl⟩
    refine ⟨v,row_pc hj,rfl,fun h hh => ?_⟩
    have : |σ*(F h v-m)| ≤ d/2 := by rw [abs_mul,σ1,one_mul]; exact hv h hh
    have := (abs_le.1 this).1
    rw [mul_sub,mm] at this
    linarith
  -- (5.3)
  have five (v : ℕ × ℕ) (hv : ∃ j, v ∈ Tr.row j) : ∃ h1, ∀ h, h1 ≤ h → |F h v-m| ≤ d/8 := by
    obtain ⟨j,hj⟩ := hv
    obtain ⟨b1,g3⟩ := eventually_atTop.1 (hA.blk.eventually (ge_mem_nhds (show 0 < d/16 by linarith)))
    obtain ⟨b2,g4⟩ := Metric.tendsto_atTop.1 hm (d/16) (by linarith)
    refine ⟨max j (max b1 b2),fun h hh => ?_⟩
    have p := path_dev (root_row 0) h j v hj
    have q := Xs_mono (le_refl h) (show h+j ≤ 2*h by omega)
    have r := g3 h (by omega)
    have s := g4 (h+j) (by omega)
    rw [Real.dist_eq] at s
    have t := abs_add_le (F h v-F (h+j) root) (M (h+j)-m)
    have t1 : F h v-F (h+j) root+(M (h+j)-m) = F h v-m := by unfold M; ring
    rw [t1] at t
    linarith
  obtain ⟨H2,uni⟩ : ∃ H2, ∀ v, Gv v → ∀ h, H2 ≤ h → |F h v-m| ≤ d/8 := by
    have each : ∀ t ∈ {t | ∃ v, Gv v ∧ ty v = t}, ∃ h1, ∀ v, Gv v → ty v = t → ∀ h, h1 ≤ h → |F h v-m| ≤ d/8 := by
      rintro _ ⟨v,hv,rfl⟩
      obtain ⟨h1,g⟩ := five v hv.1
      refine ⟨h1,fun w hw e h hh => ?_⟩
      rw [ty_F (row_pc hw.1.choose_spec) (row_pc hv.1.choose_spec) e]
      exact g h hh
    choose! f hf using each
    obtain ⟨B,hB⟩ := (fin.image f).bddAbove
    exact ⟨B,fun v hv h hh => hf (ty v) ⟨v,hv,rfl⟩ v hv rfl h ((hB ⟨ty v,⟨v,hv,rfl⟩,rfl⟩).trans hh)⟩
  obtain ⟨b1,g5⟩ := eventually_atTop.1 (hA.blk.eventually (ge_mem_nhds (show 0 < d/8 by linarith)))
  let w := max (max H0 H2) b1
  have rootG : Gv root := ⟨⟨0,root_row 0⟩,fun h hh => by
    have := g2 h (by omega)
    rw [Real.dist_eq] at this
    change |M h-m| ≤ _
    linarith⟩
  have next (l : ℕ) (u : ℕ × ℕ) (hu : u ∈ Tr.row l) (cl : ∀ h, w ≤ h → |F h u-m| ≤ 3*d/8) :
      ∃ c ∈ desc w u, Gv c := by
    obtain ⟨c,hc,f⟩ := prop_eight H1 hH hu w
    refine ⟨c,hc,⟨l+w,by rw [row_add]; exact mem_biUnion.2 ⟨u,hu,hc⟩⟩,fun h hh => ?_⟩
    have a := f h (by omega)
    have b := g1 h (by omega)
    have e := cl (h+w) (by omega)
    have t := abs_add_le (F h c-F (h+w) u) (F (h+w) u-m)
    rw [sub_add_sub_cancel] at t
    linarith
  have claim (j : ℕ) : ∀ v ∈ Tr.row (j*w), ∀ h, w ≤ h → |F h v-m| ≤ 3*d/8 := by
    induction j with
    | zero =>
      intro v hv h hh
      rw [Nat.zero_mul] at hv
      obtain rfl : v = root := mem_singleton.1 hv
      have := uni root rootG h (by omega)
      linarith
    | succ j ih =>
      intro v hv h hh
      rw [Nat.succ_mul,row_add] at hv
      obtain ⟨u,hu,hv⟩ := mem_biUnion.1 hv
      obtain ⟨c,hc,gc⟩ := next _ u hu (ih u hu)
      have p := path_dev hu h w v hv
      have q := path_dev hu h w c hc
      have r := Xs_mono (le_refl h) (show h+w ≤ 2*h by omega)
      have s := g5 h (by omega)
      have t := uni c gc h (by omega)
      rw [abs_le] at p q t ⊢
      constructor <;> linarith [p.1,p.2,q.1,q.2,t.1,t.2]
  have finS := (fin.image Prod.snd)
  refine ((col_near finS (2^(w+1))).insert (Col 0)).subset ?_
  rintro _ ⟨y,rfl⟩
  change Col y ∈ _
  rcases Nat.eq_zero_or_pos y with rfl | y1
  · exact Set.mem_insert _ _
  refine Set.mem_insert_of_mem _ ?_
  have w1 : 1 ≤ w := by omega
  have big : y < P^[(y+1)*w] root.2 := by
    have := N_big ((y+1)*w)
    have t : (y+1)*1 ≤ (y+1)*w := Nat.mul_le_mul_left _ w1
    exact lt_of_lt_of_le (by omega) this
  obtain ⟨v,hv,v1,v2⟩ := desc_cover (v := root) (h := (y+1)*w) (by
    change P^[(y+1)*w] 1 ≤ y; rw [it_one]; exact y1) big
  change v ∈ Tr.row ((y+1)*w) at hv
  rw [Nat.succ_mul,row_add] at hv
  obtain ⟨u,hu,hv⟩ := mem_biUnion.1 hv
  obtain ⟨c,hc,gc⟩ := next _ u hu (claim y u hu)
  obtain ⟨-,p1,p2⟩ := desc_pc (row_pc hu) hv
  obtain ⟨pc,q1,q2⟩ := desc_pc (row_pc hu) hc
  have ln : P^[w] u.2 ≤ P^[w] u.1+2^(w+1) := by
    have := L_le (row_pc hu) w
    unfold L at this
    have : (P^[w] u.2:ℝ) ≤ P^[w] u.1+2^(w+1) := by linarith
    exact_mod_cast this
  have := pc.lt
  exact ⟨y,c.1,⟨ty c,⟨c,gc,rfl⟩,rfl⟩,by omega,by omega,rfl⟩

/-! ### 6.4. A morphic K has no density 1/2 -/

open Classical in
/-- If K is morphic, the lengths of the rows are yᵀAʲc for an integer matrix A. -/
lemma rows_matrix (hK : PL.Morphic k) : ∃ (q : ℕ) (B : Matrix (Fin q) (Fin q) ℤ) (y c : Fin q → ℤ),
    ∀ j, ((y ⬝ᵥ (B^j).mulVec c : ℤ):ℝ) = A j := by
  have fin := Mor.columns_iff.1 hK
  have : Finite We.Ty := by
    refine Set.Finite.to_subtype (s := {t | ∃ v, Pc v ∧ ty v = t}) (((List.finite_length_le Bool 2).prod fin).subset ?_)
    rintro _ ⟨v,hv,rfl⟩
    refine ⟨?_,v.1,rfl⟩
    change (seg v.1 v.2).length ≤ 2
    rw [length_seg]
    have := hv.le; omega
  have := Fintype.ofFinite We.Ty
  let e := Fintype.equivFin We.Ty
  let ln (j : ℕ) (t : We.Ty) : ℕ := We.ln We.sb (fun t => t.1.1) j t
  have step (j : ℕ) (t : We.Ty) : ln (j+1) t = ∑ s, (We.sb t).count s*ln j s := by
    have g (l : List We.Ty) : ((l.flatMap (We.img We.sb j)).flatMap fun t => t.1.1).length =
        ∑ s, l.count s*ln j s := by
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.flatMap_cons,List.flatMap_append,List.length_append,ih]
        simp only [List.count_cons,add_mul,sum_add_distrib]
        rw [Nat.add_comm]
        congr 1
        rw [sum_eq_single a (fun b _ ne => by
          rw [beq_eq_false_iff_ne.2 ne.symm]; simp) fun h => (h (mem_univ a)).elim]
        simp only [beq_self_eq_true,ite_true,one_mul]
        rfl
    exact g _
  let B : Matrix (Fin (Fintype.card We.Ty)) (Fin (Fintype.card We.Ty)) ℤ := fun a b => (We.sb (e.symm a)).count (e.symm b)
  have pw (j : ℕ) : ∀ a, (B^j).mulVec (fun a => (ln 0 (e.symm a):ℤ)) a = ln j (e.symm a) := by
    induction j with
    | zero => intro a; simp
    | succ j ih =>
      intro a
      rw [pow_succ',← Matrix.mulVec_mulVec,step]
      simp only [Matrix.mulVec,dotProduct] at ih ⊢
      push_cast
      rw [← e.symm.sum_comp]
      exact sum_congr rfl fun b _ => by rw [ih b]
  refine ⟨_,B,Pi.single (e (We.tp root root_pc)) 1,fun a => ln 0 (e.symm a),fun j => ?_⟩
  rw [single_one_dotProduct,pw,Equiv.symm_apply_apply]
  have : ln j (We.tp root root_pc) = P^[j] root.2-P^[j] root.1 := by
    change ((We.img _ j _).flatMap _).length = _
    rw [We.img_ty,length_seg]
  rw [this,A,L]
  push_cast [((it_lt j).2 root_pc.lt).le]
  rfl

/-- If the density of the 2s exists and K is morphic, it is not 1/2. -/
theorem morphic_not_half (hK : PL.Morphic k) : ¬ Mean 0 := by
  intro h0
  obtain ⟨q,B,y,c,e⟩ := rows_matrix hK
  refine PL.appA_no_rational_density B y c (ρ := 1/2) (fun j z => ?_) (by norm_num) (by norm_num) ?_
  · have := e j
    rw [z,Int.cast_zero] at this
    linarith [A_pos j]
  · have t := ((rows_of h0).const_add 3).div_const 2
    have g : ((1+(1/2:ℚ):ℚ):ℝ) = (3+0)/2 := by norm_num
    rw [g]
    refine t.congr fun j => ?_
    rw [e,e]
    have l := L_growth root_pc j
    change A (j+1) = A j*(3+M j)/2 at l
    rw [l]
    have : A j ≠ 0 := by linarith [A_pos j]
    field_simp

/-! ### Theorem 1 -/

lemma share_iff {m : ℝ} : Tendsto DB.q atTop (𝓝 ((1+m)/2)) ↔ Mean m := by
  have e : ∀ᶠ N : ℕ in atTop, DB.q N = (1+dd N/N)/2 := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have : (0:ℝ) < N := by exact_mod_cast hN
    have p : pre N = seg 0 N := by simp [seg,pre]
    rw [DB.q,dd,← p]; field_simp
  rw [tendsto_congr' e]
  constructor
  · intro h
    have := (h.const_mul 2).sub_const 1
    rw [show 2*((1+m)/2)-1 = m by ring] at this
    exact this.congr fun N => by ring
  · exact fun h => (h.const_add 1).div_const 2

/-- **Theorem 1.** Under (A) the letter 2 has a density in K, and the density is 1/2 if and only if K is
not morphic. -/
theorem theorem_one (hA : CondA) :
    ∃ φ : ℝ, Tendsto DB.q atTop (𝓝 φ) ∧ (φ = 1/2 ↔ ¬ PL.Morphic k) := by
  obtain ⟨m,hm⟩ := root_converges hA
  have me := prefix_of hA.blk hm
  refine ⟨(1+m)/2,share_iff.2 me,fun h hK => ?_,fun h => ?_⟩
  · have : m = 0 := by linarith
    exact morphic_not_half hK (this ▸ me)
  · by_contra ne
    exact h (Mor.columns_iff.2 (finite_columns hA hm fun e => ne (by rw [e]; norm_num)))
end Kol.Op
