import EfRuns
import FrWords
import TrWin
import MsLevel

/-! early-forks, Section 6: complementary words at a fork, the comparison of a word with the root of
the expansion tree, and Theorem 4. -/
namespace Kol.Tr
open List Function Filter Topology Finset Kol.Hist
variable {h i j n p q r t x y S : ℕ} {u v : ℕ × ℕ} {m : ℝ}

/-! ### Lemma 7 -/

/-- W_j(p) = K(P^j(p), F^j(p)]. -/
def Wo (j p : ℕ) : List Bool := seg (P^[j] p) (Fr.F^[j] p)

lemma Wo_length (j p : ℕ) : (Wo j p).length = Fr.ell j p := length_seg _ _

/-- Digit j+1 and W_j give W_{j+1}. -/
lemma Wo_succ (j p : ℕ) : Wo (j+1) p =
    E (Col p j) (Wo j p)++[(Col p j).xor (Wo j p).length.bodd] := by
  have l := Fr.iter_le_F j p
  unfold Wo
  rw [iterate_succ_apply',iterate_succ_apply']
  change seg _ (P (Fr.F^[j] p)+1) = _
  rw [seg_snoc (P_mono l),← E_seg l,k_P,length_seg]
  congr 2
  change _ = (P^[j] p).bodd.xor _
  rw [← Nat.bodd_add]
  congr 1; omega

/-- W_j(p) is determined by the first j digits. -/
theorem Wo_eq (e : phs j p = phs j q) : Wo j p = Wo j q := by
  induction j with
  | zero => simp [Wo,seg_self]
  | succ j ih =>
    rw [Wo_succ,Wo_succ,ih (Fr.phs_le (Nat.le_succ j) e),(phs_iff _).1 e j (Nat.lt_succ_self j)]

/-- Lemma 7. -/
theorem seven_words : (∀ j p, (4/3:ℝ)^j-1 ≤ (Wo j p).length) ∧
    (∀ j p q, phs j p = phs j q → Wo j p = Wo j q) ∧
    ∀ t p q, Fr.Fork t p q → Wo (t+1) q = (Wo (t+1) p).map (!·) := by
  refine ⟨fun j p => ?_,fun j p q => Wo_eq,fun t p q f => ?_⟩
  · rw [Wo_length]; linarith [Fr.ell_four j p]
  · have ne : Col q t = !Col p t := by
      rw [Bool.eq_not_iff]
      intro c
      refine f.2 ((phs_iff _).2 fun j hj => ?_)
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with l | rfl
      · exact (phs_iff _).1 f.1 j l
      · exact c.symm
    rw [Wo_succ,Wo_succ,← Wo_eq f.1,ne,E_not_map,List.map_append,List.map_singleton,Bool.not_xor]

/-! ### Lemma 8 -/

/-- x_i: the supremum, over all cuts of the tree, of the difference of the biases of the two parts after
i more expansions (`gp v i` is 0 for a vertex that is not cut). -/
noncomputable def xs (i : ℕ) : ℝ := ⨆ v : {v : ℕ × ℕ // ∃ j, v ∈ row j}, gp v.1 i

lemma gp_xs (hv : v ∈ row j) (i : ℕ) : gp v i ≤ xs i :=
  le_ciSup (f := fun v : {v : ℕ × ℕ // ∃ j, v ∈ row j} => gp v.1 i)
    ⟨2,by rintro _ ⟨⟨u,l,hu⟩,rfl⟩; exact gp_le (row_pc hu) i⟩ ⟨v,j,hv⟩

lemma xs_nonneg (i : ℕ) : 0 ≤ xs i := (gp_nonneg root i).trans (gp_xs (root_row 0) i)

/-- The sum of the x_i, a ≤ i < b. -/
noncomputable def Xs (a b : ℕ) : ℝ := ∑ i ∈ Ico a b, xs i

lemma Xs_nonneg (a b : ℕ) : 0 ≤ Xs a b := sum_nonneg fun i _ => xs_nonneg i

lemma Xs_mono {a b c d : ℕ} (h1 : c ≤ a) (h2 : b ≤ d) : Xs a b ≤ Xs c d :=
  sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico h1 h2) fun i _ _ => xs_nonneg i

/-- |M_{h+1}-M_h| ≤ x_h. -/
lemma M_step (h : ℕ) : |M (h+1)-M h| ≤ xs h := by
  rw [abs_sub_comm]
  exact (kid_step root_pc root_kid h).trans (gp_xs (root_row 0) h)

lemma M_far {a b : ℕ} (h : a ≤ b) : |M b-M a| ≤ Xs a b := by
  induction b, h using Nat.le_induction with
  | base => simp [Xs]
  | succ b h ih =>
    have := abs_add_le (M (b+1)-M b) (M b-M a)
    rw [sub_add_sub_cancel] at this
    rw [Xs,Finset.sum_Ico_succ_top h]
    have := M_step b
    unfold Xs at ih; linarith

/-- The biases along a path from a vertex of the tree. -/
lemma path_dev {l : ℕ} (hu : u ∈ row l) (h : ℕ) : ∀ j, ∀ v ∈ desc j u, |F h v-F (h+j) u| ≤ Xs h (h+j) := by
  intro j
  induction j generalizing h with
  | zero =>
    intro v hv
    have : v = u := Finset.mem_singleton.1 hv
    rw [this,Nat.add_zero,sub_self,abs_zero]; exact Xs_nonneg _ _
  | succ j ih =>
    intro v hv
    obtain ⟨w,hw,hc⟩ := Finset.mem_biUnion.1 hv
    have a := ih (h+1) w hw
    have hw' : w ∈ row (l+j) := by rw [row_add]; exact Finset.mem_biUnion.2 ⟨u,hu,hw⟩
    have b := (kid_step (row_pc hw') hc h).trans (gp_xs hw' h)
    have c := abs_add_le (F h v-F (h+1) w) (F (h+1) w-F (h+1+j) u)
    rw [sub_add_sub_cancel] at c
    have e : Xs h (h+(j+1)) = xs h+Xs (h+1) (h+1+j) := by
      unfold Xs
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega),show h+1+j = h+(j+1) by ring]
    rw [e,show h+(j+1) = h+1+j by ring]; linarith

/-- The blocks inside a window have together at most as many letters as the window. -/
lemma blocks_le (h j x n : ℕ) :
    ∑ v ∈ row j, (if x ≤ P^[h] v.1 ∧ P^[h] v.2 ≤ x+n then L h v else 0) ≤ n := by
  let cl : ℕ → ℝ := fun t => (min (max t x) (x+n):ℕ)
  have T := desc_sum root_pc j (fun t => cl (P^[h] t))
  have a : ∀ t, cl t ≤ x+n := fun t => by
    have : min (max t x) (x+n) ≤ x+n := min_le_right _ _
    have c : cl t ≤ ((x+n:ℕ):ℝ) := Nat.cast_le.2 this
    rwa [Nat.cast_add] at c
  have b : ∀ t, (x:ℝ) ≤ cl t := fun t => by
    have : x ≤ min (max t x) (x+n) := by omega
    exact Nat.cast_le.2 this
  have s : ∑ v ∈ row j, (if x ≤ P^[h] v.1 ∧ P^[h] v.2 ≤ x+n then L h v else 0) ≤
      ∑ v ∈ row j, (cl (P^[h] v.2)-cl (P^[h] v.1)) := by
    refine Finset.sum_le_sum fun v hv => ?_
    have l := (it_lt h).2 (row_pc hv).lt
    split_ifs with c
    · have e1 : min (max (P^[h] v.2) x) (x+n) = P^[h] v.2 := by omega
      have e2 : min (max (P^[h] v.1) x) (x+n) = P^[h] v.1 := by omega
      simp only [cl,e1,e2]; exact le_rfl
    · have : min (max (P^[h] v.1) x) (x+n) ≤ min (max (P^[h] v.2) x) (x+n) := by omega
      exact sub_nonneg.2 (Nat.cast_le.2 this)
  change ∑ v ∈ row j, (cl (P^[h] v.2)-cl (P^[h] v.1)) = _ at T
  rw [T] at s
  have := a (P^[h] (P^[j] root.2))
  have := b (P^[h] (P^[j] root.1))
  linarith

/-- Lemma 8, (7). -/
theorem eight_words {k p q S : ℕ} (hk : k ≤ S) (hp : p ≤ q) (hq : q ≤ N S) :
    |(d (seg p q):ℝ)-M S*((q:ℝ)-p)| ≤ ((q:ℝ)-p)*Xs k S+10*2^k := by
  rcases hp.eq_or_lt with rfl | l
  · simp [seg_self,d]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hk
  have w := window k j (M_abs (j+k)) hq (by omega : 1 ≤ n)
  have s : ∑ v ∈ row j, (if p ≤ P^[k] v.1 ∧ P^[k] v.2 ≤ p+n then L k v*|F k v-M (j+k)| else 0) ≤
      n*Xs k (j+k) := by
    refine le_trans (Finset.sum_le_sum (g := fun v => (if p ≤ P^[k] v.1 ∧ P^[k] v.2 ≤ p+n then L k v else 0)*
      Xs k (j+k)) fun v hv => ?_) ?_
    · have a := path_dev (root_row 0) k j v hv
      rw [Nat.add_comm k j] at a
      split_ifs
      · exact mul_le_mul_of_nonneg_left a (by linarith [L_pos (row_pc hv) k])
      · rw [zero_mul]
    · rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (blocks_le k j p n) (Xs_nonneg _ _)
  have e : gg (M (j+k)) (p+n)-gg (M (j+k)) p = (d (seg p (p+n)):ℝ)-M (j+k)*(((p+n:ℕ):ℝ)-p) := by
    unfold gg; rw [← dd_seg hp]; push_cast; ring
  rw [e] at w
  have c : (if p = 0 then (2:ℝ) else 0) ≤ 2 := by split_ifs <;> norm_num
  have one : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  have : (2:ℝ)^(k+3) = 8*2^k := by ring
  push_cast at w ⊢
  rw [add_sub_cancel_left] at w ⊢
  linarith

/-! ### (5) -/

/-- D_i+3 ≤ N_{i+1} for i ≥ 1. -/
lemma Ds_N (hi : 1 ≤ i) : Ef.Ds i+3 ≤ N (i+1) := by
  induction i, hi using Nat.le_induction with
  | base => decide +kernel
  | succ i hi ih =>
    have a := SQ.P_add3 (Ef.Ds i)
    have b := P_mono ih
    have c : N (i+1+1) = P (N (i+1)) := iterate_succ_apply' _ _ _
    rw [Ef.Ds_succ,c]; unfold Fr.F; omega

lemma nine_tenths (t : ℕ) : 2^(t/4)*(3/4:ℝ)^t ≤ (9/10)^t := by
  have := root_pow t; push_cast at this; exact this

/-- (5). -/
theorem five_bound {j : ℕ} (ht : 4 ≤ t) (hJ : Ef.J t = j) :
    |M t| ≤ 2*Xs (t/4) (j+t+2)+10*(9/10)^t := by
  obtain ⟨p,q,hp,hq,f⟩ := Ef.J_iff.1 hJ.le
  have comp := seven_words.2.2 t p q f
  have len : (Wo (t+1) q).length = (Wo (t+1) p).length := by rw [comp,List.length_map]
  have inN : ∀ r ≤ Ef.Ds j, Fr.F^[t+1] r ≤ N (j+t+2) := by
    intro r hr
    have a : Fr.F^[t+1] r ≤ Ef.Ds (t+1+j) := by
      have e : Ef.Ds (t+1+j) = Fr.F^[t+1] (Ef.Ds j) := iterate_add_apply _ _ _ _
      rw [e]
      rcases hr.eq_or_lt with rfl | l
      · exact le_rfl
      · exact (Fr.F_iter_lt l _).le
    have b := Ds_N (i := t+1+j) (by omega)
    rw [show t+1+j+1 = j+t+2 by ring] at b
    omega
  have lq := Fr.iter_le_F (t+1) q
  have lp := Fr.iter_le_F (t+1) p
  have ap := eight_words (show t/4 ≤ j+t+2 by omega) lp (inN p hp)
  have aq := eight_words (show t/4 ≤ j+t+2 by omega) lq (inN q hq)
  have np : ((Fr.F^[t+1] p:ℕ):ℝ)-(P^[t+1] p:ℕ) = (Wo (t+1) p).length := by
    rw [Wo,length_seg,Nat.cast_sub lp]
  have nq : ((Fr.F^[t+1] q:ℕ):ℝ)-(P^[t+1] q:ℕ) = (Wo (t+1) p).length := by
    rw [← len,Wo,length_seg,Nat.cast_sub lq]
  have dq : d (seg (P^[t+1] q) (Fr.F^[t+1] q)) = -d (seg (P^[t+1] p) (Fr.F^[t+1] p)) := by
    change d (Wo (t+1) q) = -d (Wo (t+1) p)
    rw [comp]; exact DZ.Ray.d_not _
  rw [np] at ap
  rw [nq,dq] at aq
  have big := seven_words.1 (t+1) p
  generalize ((Wo (t+1) p).length:ℝ) = l at ap aq big
  have pw : (3:ℝ) ≤ (4/3)^t := (by norm_num : (3:ℝ) ≤ (4/3)^4).trans (pow_le_pow_right₀ (by norm_num) ht)
  have l1 : (4/3:ℝ)^t ≤ l := by rw [pow_succ] at big; linarith
  have l0 : 0 < l := by linarith
  have key : |M (j+t+2)| ≤ Xs (t/4) (j+t+2)+10*(9/10)^t := by
    have s : |M (j+t+2)| * l ≤ l*Xs (t/4) (j+t+2)+10*2^(t/4) := by
      rw [← abs_of_pos l0,← abs_mul,abs_of_pos l0]
      push_cast at aq
      rw [abs_le] at ap aq ⊢
      constructor <;> linarith [ap.1,ap.2,aq.1,aq.2]
    have g : (2:ℝ)^(t/4) ≤ (9/10)^t*l := by
      have a := nine_tenths t
      have b : (3/4:ℝ)^t*(4/3)^t = 1 := by rw [← mul_pow]; norm_num
      calc (2:ℝ)^(t/4) = 2^(t/4)*(3/4:ℝ)^t*(4/3)^t := by rw [mul_assoc,b,mul_one]
        _ ≤ (9/10)^t*(4/3)^t := mul_le_mul_of_nonneg_right a (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left l1 (by positivity)
    refine le_of_mul_le_mul_right (s.trans ?_) l0
    linarith
  have far := M_far (show t ≤ j+t+2 by omega)
  have mo := Xs_mono (show t/4 ≤ t by omega) (le_refl (j+t+2))
  have tri := abs_sub (M (j+t+2)) (M (j+t+2)-M t)
  rw [sub_sub_cancel] at tri
  linarith

/-! ### The density -/

/-- Hypothesis (a): the block sums of the x_i tend to 0. -/
def Blk : Prop := Tendsto (fun h => Xs h (2*h)) atTop (𝓝 0)

lemma wide (ha : Blk) (n : ℕ) : Tendsto (fun h => Xs h (2^n*h)) atTop (𝓝 0) := by
  induction n with
  | zero => simp [Xs]
  | succ n ih =>
    have t : Tendsto (fun h : ℕ => 2^n*h) atTop atTop :=
      tendsto_id.const_mul_atTop' (by positivity)
    have := ih.add (ha.comp t)
    rw [add_zero] at this
    refine this.congr fun h => ?_
    change Xs h (2^n*h)+Xs (2^n*h) (2*(2^n*h)) = _
    rw [show 2^(n+1)*h = 2*(2^n*h) by ring]
    have : h ≤ 2^n*h := Nat.le_mul_of_pos_left _ (by positivity)
    exact Finset.sum_Ico_consecutive _ this (by omega)

lemma A_big (h : ℕ) : (4/3:ℝ)^h ≤ A h := by
  induction h with
  | zero => rw [A_zero]; simp
  | succ h ih => have := A_four h; rw [pow_succ]; linarith

lemma quarter : Tendsto (fun h : ℕ => h/4) atTop atTop := Nat.tendsto_div_const_atTop (by norm_num)

lemma tenth : Tendsto (fun h : ℕ => 10*(9/10:ℝ)^h) atTop (𝓝 0) := by
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (9/10:ℝ)) (by norm_num) (by norm_num)).const_mul 10
  rwa [mul_zero] at this

/-- Under (a): if the biases of the rows tend to m, the biases of the prefixes do. -/
theorem prefix_of (ha : Blk) (hm : Tendsto M atTop (𝓝 m)) : Mean m := by
  have z : Tendsto (fun h => Xs (h/4) (2^3*(h/4))+10*(9/10:ℝ)^h) atTop (𝓝 0) := by
    have := ((wide ha 3).comp quarter).add tenth
    rwa [add_zero] at this
  rw [Mean,Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨H1,h1⟩ := Metric.tendsto_atTop.1 hm (ε/2) (by linarith)
  obtain ⟨H2,h2⟩ := Metric.tendsto_atTop.1 z (ε/2) (by linarith)
  refine ⟨N (H1+H2+5)+3,fun x hx => ?_⟩
  obtain ⟨h,a,b⟩ := row_of (show 3 ≤ x by omega)
  have hh : H1+H2+5 ≤ h := by
    by_contra! c
    have : N (h+1) ≤ N (H1+H2+5) := by
      have e : N (H1+H2+5) = P^[H1+H2+5-(h+1)] (N (h+1)) := by
        rw [N,N,← iterate_add_apply]; congr 1; omega
      rw [e]; exact le_P_iter _ _
    omega
  have g1 := h1 (h+1) (by omega)
  have g2 := h2 h (by omega)
  rw [Real.dist_eq] at g1 g2 ⊢
  rw [sub_zero] at g2
  have w := eight_words (k := h/4) (p := 0) (show h/4 ≤ h+1 by omega) (Nat.zero_le x) a
  have x0 : (4/3:ℝ)^h ≤ x := by
    have := A_big h
    rw [A_eq] at this
    have : (N h:ℝ) ≤ x := Nat.cast_le.2 b.le
    linarith
  have xp : (0:ℝ) < x := lt_of_lt_of_le (by positivity) x0
  have mo := Xs_mono (le_refl (h/4)) (show h+1 ≤ 2^3*(h/4) by omega)
  have g : (2:ℝ)^(h/4) ≤ (9/10)^h*x := by
    have a := nine_tenths h
    have b : (3/4:ℝ)^h*(4/3)^h = 1 := by rw [← mul_pow]; norm_num
    calc (2:ℝ)^(h/4) = 2^(h/4)*(3/4:ℝ)^h*(4/3)^h := by rw [mul_assoc,b,mul_one]
      _ ≤ (9/10)^h*(4/3)^h := mul_le_mul_of_nonneg_right a (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left x0 (by positivity)
  have e : |dd x/x-M (h+1)| ≤ Xs (h/4) (2^3*(h/4))+10*(9/10)^h := by
    have : dd x/x-M (h+1) = (dd x-M (h+1)*x)/x := by field_simp
    rw [this,abs_div,abs_of_pos xp,div_le_iff₀ xp]
    rw [Nat.cast_zero,sub_zero] at w
    change |dd x-_| ≤ _ at w
    refine w.trans ?_
    have := mul_le_mul_of_nonneg_left mo xp.le
    linarith
  have t1 := abs_add_le (dd x/x-M (h+1)) (M (h+1)-m)
  rw [sub_add_sub_cancel] at t1
  have := le_abs_self (Xs (h/4) (2^3*(h/4))+10*(9/10:ℝ)^h)
  linarith

/-- If the prefixes have a limit bias, the rows have the same. -/
lemma rows_of (hd : Mean m) : Tendsto M atTop (𝓝 m) := by
  have A2 : Tendsto (fun h => (N h:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun j => (Nat.le_add_right j 2).trans (N_big j)) tendsto_id)
  have a : Tendsto (fun h => dd (N h)/N h) atTop (𝓝 m) := hd.comp
    (tendsto_atTop_mono (fun j => (Nat.le_add_right j 2).trans (N_big j)) tendsto_id)
  have b := a.add ((tendsto_inv_atTop_zero.comp A2).const_mul 2)
  have b' := a.sub ((tendsto_inv_atTop_zero.comp A2).const_mul 2)
  rw [mul_zero] at b b'
  rw [add_zero] at b
  rw [sub_zero] at b'
  have near : ∀ h, |M h-dd (N h)/N h| ≤ 2*(N h:ℝ)⁻¹ := by
    intro h
    have e := A_eq h
    have p := A_pos h
    have n0 : (0:ℝ) < N h := by linarith
    have f : M h*A h = dd (N h)-dd 1 := by
      have := FL root_pc h
      change M h*A h = _ at this
      rw [this]; unfold D
      rw [show P^[h] root.1 = 1 from it_one h]; rfl
    have g := M_abs h
    have g1 := dd_abs 1
    have : M h-dd (N h)/N h = (M h-dd 1)/N h := by
      rw [eq_div_iff n0.ne',sub_mul,div_mul_cancel₀ _ n0.ne']; rw [e] at f; linarith
    rw [this,abs_div,abs_of_pos n0,div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [Nat.cast_one] at g1
    rw [abs_le] at g g1 ⊢
    constructor <;> linarith [g.1,g.2,g1.1,g1.2]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le b' b (fun h => ?_) (fun h => ?_)
  · have := (abs_le.1 (near h)).1
    change dd (N h)/N h-2*(N h:ℝ)⁻¹ ≤ _; linarith
  · have := (abs_le.1 (near h)).2
    change _ ≤ dd (N h)/N h+2*(N h:ℝ)⁻¹; linarith

/-- Forks at t_n → ∞ with J ≤ C·t_n: the biases of the rows t_n tend to 0. -/
theorem along (ha : Blk) {T : ℕ → ℕ} (hT : Tendsto T atTop atTop) {C : ℝ}
    (hJ : ∀ n, ∃ j : ℕ, Ef.J (T n) = j ∧ (j:ℝ) ≤ C*T n) : Tendsto (fun n => M (T n)) atTop (𝓝 0) := by
  obtain ⟨c,hc⟩ := exists_nat_ge C
  have z : Tendsto (fun t => 2*Xs (t/4) (2^(7*(c+1)+2)*(t/4))+10*(9/10:ℝ)^t) atTop (𝓝 0) := by
    have := (((wide ha (7*(c+1)+2)).comp quarter).const_mul 2).add tenth
    rwa [mul_zero,add_zero] at this
  refine squeeze_zero_norm' ?_ (z.comp hT)
  filter_upwards [hT.eventually_ge_atTop 4] with n hn
  obtain ⟨j,e,hj⟩ := hJ n
  have b := five_bound hn e
  have jc : j ≤ c*T n := by
    have : (j:ℝ) ≤ c*T n := hj.trans (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))
    exact_mod_cast this
  have le : j+T n+2 ≤ 2^(7*(c+1)+2)*(T n/4) := by
    set g := T n/4 with hg
    have g1 : 1 ≤ g := by omega
    have t7 : T n ≤ 7*g := by omega
    have a : c*T n ≤ c*(7*g) := Nat.mul_le_mul_left c t7
    have b : 7*(c+1)+2 ≤ 2^(7*(c+1)+2) := Nat.lt_two_pow_self.le
    have b' := Nat.mul_le_mul_right g b
    refine le_trans ?_ b'
    have : (7*(c+1)+2)*g = c*(7*g)+7*g+2*g := by ring
    omega
  have := Xs_mono (le_refl (T n/4)) le
  rw [Real.norm_eq_abs]
  change _ ≤ 2*Xs (T n/4) (2^(7*(c+1)+2)*(T n/4))+10*(9/10:ℝ)^T n
  linarith

/-- Theorem 4. -/
theorem theorem_four_forks (ha : Blk) {T : ℕ → ℕ} (hT : StrictMono T) {C Λ : ℝ}
    (hL : ∀ n, (T (n+1):ℝ) ≤ Λ*T n) (hJ : ∀ n, ∃ j : ℕ, Ef.J (T n) = j ∧ (j:ℝ) ≤ C*T n) : Mean 0 := by
  have a := along ha hT.tendsto_atTop hJ
  obtain ⟨c,hc⟩ := exists_nat_ge Λ
  have w := (wide ha c).comp hT.tendsto_atTop
  refine prefix_of ha ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n1,h1⟩ := Metric.tendsto_atTop.1 a (ε/2) (by linarith)
  obtain ⟨n2,h2⟩ := Metric.tendsto_atTop.1 w (ε/2) (by linarith)
  refine ⟨T (n1+n2),fun h hh => ?_⟩
  obtain ⟨n,hn,l1,l2⟩ : ∃ n, n1+n2 ≤ n ∧ T n ≤ h ∧ h < T (n+1) := by
    classical
    have ex : ∃ n, h < T n := ⟨h+1,lt_of_lt_of_le (Nat.lt_succ_self h) (hT.le_apply)⟩
    have g := Nat.find_spec ex
    have g' := fun i (hi : i < Nat.find ex) => Nat.find_min ex hi
    generalize Nat.find ex = i at g g'
    have : n1+n2 < i := hT.lt_iff_lt.1 (hh.trans_lt g)
    exact ⟨i-1,by omega,not_lt.1 (g' (i-1) (by omega)),by rwa [show i-1+1 = i by omega]⟩
  have g1 := h1 n (by omega)
  have g2 := h2 n (by omega)
  rw [Real.dist_eq,sub_zero] at g1 g2 ⊢
  change |Xs (T n) (2^c*T n)| < _ at g2
  have up : T (n+1) ≤ 2^c*T n := by
    have : (T (n+1):ℝ) ≤ c*T n := (hL n).trans (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))
    have : T (n+1) ≤ c*T n := by exact_mod_cast this
    exact this.trans (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)
  have f := (M_far l1).trans (Xs_mono (le_refl (T n)) (l2.le.trans up))
  have t := abs_add_le (M h-M (T n)) (M (T n))
  rw [sub_add_cancel] at t
  have := le_abs_self (Xs (T n) (2^c*T n))
  linarith

/-- log 2/log(4/3) ≤ 2.41. -/
lemma lam_num : Real.log 2/Real.log (4/3) ≤ 2.41 := by
  have l0 : 0 < Real.log (4/3) := Real.log_pos (by norm_num)
  rw [div_le_iff₀ l0]
  have : Real.log (2^100) ≤ Real.log ((4/3)^241) := Real.log_le_log (by positivity) (by norm_num)
  rw [Real.log_pow,Real.log_pow] at this
  push_cast at this; linarith

lemma Lt_num (t : ℕ) : (Ef.Lt t:ℝ) ≤ 2.41*t+1 := by
  have a : (Ef.Lt t:ℝ) ≤ ⌈t*Real.log 2/Real.log (4/3)⌉₊ := Nat.cast_le.2 (Ef.Lt_le t)
  have l2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have l0 : 0 < Real.log (4/3) := Real.log_pos (by norm_num)
  have b := (Nat.ceil_lt_add_one (show 0 ≤ t*Real.log 2/Real.log (4/3) by positivity)).le
  have c := mul_le_mul_of_nonneg_left lam_num (Nat.cast_nonneg (α := ℝ) t)
  rw [mul_div_assoc] at b a
  linarith

/-- Corollary 5. -/
theorem corollary_five_forks (ha : Blk) {T : ℕ → ℕ} (hT : StrictMono T) (h1 : ∀ n, 1 ≤ T n) {C Λ : ℝ}
    (hL : ∀ n, (T (n+1):ℝ) ≤ Λ*T n) (hf : ∀ n, ∃ x y, Fr.Fork (T n) x y)
    (hr : ∀ n, (Ef.rt (T n):ℝ) ≤ C*T n ∨ ((Fr.Bt (T n)).ncard:ℝ) ≤ C*T n) : Mean 0 := by
  refine theorem_four_forks ha hT hL (C := C+5) fun n => ?_
  obtain ⟨a,b,-⟩ := Ef.theorem_three (h1 n) (hf n)
  obtain ⟨j,hj⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top _) a)
  refine ⟨j,hj.symm,?_⟩
  rw [← hj] at a
  have a' : (j:ℝ) ≤ Ef.rt (T n)+Ef.Lt (T n) := by exact_mod_cast Nat.cast_le.1 a
  have b' : (Ef.rt (T n):ℝ) ≤ (Fr.Bt (T n)).ncard+1 := by exact_mod_cast b
  have c := Lt_num (T n)
  have t1 : (1:ℝ) ≤ T n := by exact_mod_cast h1 n
  rcases hr n with r | r <;> linarith

/-- The remark at the end of Section 6, first half: (a) and forks with J ≤ C·t_n at some t_n → ∞ give
density 1/2 if there is a density. -/
theorem remark_six (ha : Blk) {T : ℕ → ℕ} (hT : Tendsto T atTop atTop) {C : ℝ}
    (hJ : ∀ n, ∃ j : ℕ, Ef.J (T n) = j ∧ (j:ℝ) ≤ C*T n) (hd : Mean m) : m = 0 :=
  tendsto_nhds_unique ((rows_of hd).comp hT) (along ha hT hJ)

/-- Second half: if no two cuts have the same column, there is for each D ≥ 1 a t ≥ D with
J_t ≤ L_D ≤ 2.41·D+1 ≤ 3.41·t. -/
theorem remark_six_dc (dc : Fr.DC) {D : ℕ} (hD : 1 ≤ D) : ∃ t j : ℕ, D ≤ t ∧ Ef.J t = j ∧ j ≤ Ef.Lt D ∧
    (Ef.Lt D:ℝ) ≤ 2.41*D+1 ∧ (2.41*D+1:ℝ) ≤ 3.41*t := by
  obtain ⟨q,⟨p,l,e⟩,hq⟩ : ∃ q, (∃ p < q, phs D p = phs D q) ∧ q ≤ 2^D :=
    ⟨Fr.rho D,Fr.rho_spec D,Fr.rho_le_pow D⟩
  obtain ⟨t,f⟩ : ∃ t, Fr.Fork t p q := by
    by_contra! c
    exact l.ne (dc _ _ (Fr.of_no_fork c))
  have Dt : D ≤ t := by
    by_contra! c
    exact f.2 (Fr.phs_le c e)
  have a := Ef.Lt_spec D
  have b : Ef.J t ≤ (Ef.Lt D:ℕ) := Ef.J_iff.2 ⟨p,q,by omega,by omega,f⟩
  obtain ⟨j,hj⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top _) b)
  rw [← hj] at b
  have : (D:ℝ) ≤ t := Nat.cast_le.2 Dt
  have : (1:ℝ) ≤ D := by exact_mod_cast hD
  exact ⟨t,j,Dt,hj.symm,Nat.cast_le.1 b,Lt_num D,by linarith⟩
end Kol.Tr
