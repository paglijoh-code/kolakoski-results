import MsLevel
import FrFour
import FinFreqRun

/-! structure/mean-square-gaps §9: conflicts and averages (Theorem 8). -/
namespace Kol.Tr
open Finset Filter Topology Function
variable {a b h i j k n p q w x y : ℕ} {u v c W : ℕ × ℕ}

/-- b_k: the largest number of letters in the k-th image of a piece. -/
noncomputable def bl (k : ℕ) : ℝ := ⨆ v : {v // Pc v}, L k v.1
lemma le_bl (hv : Pc v) (k : ℕ) : L k v ≤ bl k :=
  le_ciSup (f := fun v : {v // Pc v} => L k v.1) ⟨2^(k+1),by rintro _ ⟨v,rfl⟩; exact L_le v.2 k⟩ ⟨v,hv⟩
lemma bl_pos (k : ℕ) : 1 ≤ bl k := (L_pos root_pc k).trans (le_bl root_pc k)

/-! ### An interval inside a row -/

lemma row_sq (hs : Summable fun a => nu a^2) (k j : ℕ) :
    ∑ v ∈ row j, L k v*|F k v-M (j+k)|^2 ≤ A (j+k)*(Gam k/4) := by
  have h := second sv_nu (hs.div_const 4) k j
  rw [tsum_div_const] at h
  change xi2 k j 0 ≤ Gam k/4 at h
  have e : xi2 k j 0 = (∑ v ∈ row j, L k v*|F k v-M (j+k)|^2)/A (j+k) := by
    have : row 0 = {root} := rfl
    rw [xi2,this,sum_singleton,Nat.zero_add]
    congr 1
    refine sum_congr rfl fun v _ => ?_
    rw [sq_abs,Nat.add_comm k j,M]
  rw [e,div_le_iff₀ (by linarith [A_pos (j+k)])] at h
  linarith

/-- A factor of row S = j+k against the bias of the row. -/
lemma inside (hs : Summable fun a => nu a^2) (k j : ℕ) (h1 : 1 ≤ p) (hpq : p ≤ q) (h2 : q ≤ N (j+k)) :
    |dd q-dd p-M (j+k)*((q:ℝ)-p)| ≤ √(((q:ℝ)-p)*A (j+k)*Gam k)/2+4*bl k := by
  classical
  set m := M (j+k) with hm
  let cl : ℕ → ℕ := fun t => max p (min t q)
  let g : ℕ → ℝ := fun t => dd (cl t)-m*(cl t : ℕ)
  have a2 : P^[k] (P^[j] root.2) = N (j+k) := it_add k j 2
  have a1 : P^[k] (P^[j] root.1) = 1 := by rw [it_add]; exact it_one _
  have c2 : cl (N (j+k)) = q := by simp only [cl]; omega
  have c1 : cl 1 = p := by simp only [cl]; omega
  have T := desc_sum root_pc j (g ∘ P^[k])
  have T' := desc_sum root_pc j ((fun t => (cl t:ℝ)) ∘ P^[k])
  simp only [comp_apply,a1,a2,c1,c2] at T'
  have e : (g ∘ P^[k]) (P^[j] root.2)-(g ∘ P^[k]) (P^[j] root.1) = dd q-dd p-m*((q:ℝ)-p) := by
    simp only [comp_apply,g,a1,a2,c1,c2]; ring
  rw [e] at T
  rw [← T]
  let In : ℕ × ℕ → Prop := fun v => p ≤ P^[k] v.1 ∧ P^[k] v.2 ≤ q
  let Cu : ℕ → ℕ × ℕ → Prop := fun x v => P^[k] v.1 ≤ x ∧ x < P^[k] v.2
  have b1 := bl_pos k
  have each : ∀ v ∈ row j, |(g ∘ P^[k]) v.2-(g ∘ P^[k]) v.1| ≤
      (if In v then L k v*|F k v-m| else 0)+((if Cu p v then 2*bl k else 0)+if Cu q v then 2*bl k else 0) := by
    intro v hv
    have pv := row_pc hv
    have l := (it_lt k).2 pv.lt
    have lp := L_pos pv k
    have lb := le_bl pv k
    have n1 : 0 ≤ if Cu p v then 2*bl k else 0 := by split_ifs <;> linarith
    have n2 : 0 ≤ if Cu q v then 2*bl k else 0 := by split_ifs <;> linarith
    by_cases hi : In v
    · rw [ite_eq_left hi]
      obtain ⟨i1,i2⟩ := hi
      have d1 : cl (P^[k] v.1) = P^[k] v.1 := by simp only [cl]; omega
      have d2 : cl (P^[k] v.2) = P^[k] v.2 := by simp only [cl]; omega
      have : |(g ∘ P^[k]) v.2-(g ∘ P^[k]) v.1| = L k v*|F k v-m| := by
        simp only [comp_apply,g,d1,d2]
        rw [← abs_of_nonneg (show 0 ≤ L k v by linarith),← abs_mul,mul_sub,mul_comm _ (F k v),FL pv]
        refine congrArg _ ?_
        unfold D L; ring
      linarith
    · rw [ite_eq_right hi,zero_add]
      have o : cl (P^[k] v.1) ≤ cl (P^[k] v.2) := by simp only [cl]; omega
      have s0 : cl (P^[k] v.2)-cl (P^[k] v.1) ≤ P^[k] v.2-P^[k] v.1 := by simp only [cl]; omega
      have s1 := dd_seg o
      have s2 := DZ.Ray.abs_dR (seg (cl (P^[k] v.1)) (cl (P^[k] v.2)))
      rw [← s1,length_seg] at s2
      have s3 : ((cl (P^[k] v.2)-cl (P^[k] v.1) : ℕ):ℝ) ≤ L k v := by
        have : ((cl (P^[k] v.2)-cl (P^[k] v.1) : ℕ):ℝ) ≤ (P^[k] v.2-P^[k] v.1 : ℕ) := by exact_mod_cast s0
        rwa [Nat.cast_sub l.le] at this
      have s4 : (0:ℝ) ≤ (cl (P^[k] v.2)-cl (P^[k] v.1) : ℕ) := Nat.cast_nonneg _
      have s5 : |m*((cl (P^[k] v.2)-cl (P^[k] v.1) : ℕ):ℝ)| ≤ (cl (P^[k] v.2)-cl (P^[k] v.1) : ℕ) := by
        rw [abs_mul,abs_of_nonneg s4]; nlinarith [M_abs (j+k)]
      have s6 := abs_sub (dd (cl (P^[k] v.2))-dd (cl (P^[k] v.1))) (m*((cl (P^[k] v.2)-cl (P^[k] v.1) : ℕ):ℝ))
      have s7 : (g ∘ P^[k]) v.2-(g ∘ P^[k]) v.1 = dd (cl (P^[k] v.2))-dd (cl (P^[k] v.1))-
          m*((cl (P^[k] v.2)-cl (P^[k] v.1) : ℕ):ℝ) := by
        simp only [comp_apply,g]; rw [Nat.cast_sub o]; ring
      rw [s7]
      by_cases u1 : Cu p v
      · rw [ite_eq_left u1]; linarith
      by_cases u2 : Cu q v
      · rw [ite_eq_left u2]; linarith
      have : cl (P^[k] v.2)-cl (P^[k] v.1) = 0 := by
        simp only [cl]; simp only [In,Cu] at hi u1 u2; omega
      rw [this,Nat.cast_zero] at s6 s5 s2
      rw [this,Nat.cast_zero]
      linarith
  refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum each)).trans ?_
  have one : ∀ x, ∑ v ∈ row j, (if Cu x v then 2*bl k else 0) ≤ 2*bl k := fun x => by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have : ((row j).filter fun v => Cu x v).card ≤ 1 := by
      refine card_le_one.2 fun u hu w hw => ?_
      obtain ⟨hu,u1,u2⟩ := mem_filter.1 hu
      obtain ⟨hw,w1,w2⟩ := mem_filter.1 hw
      exact img_one root_pc hu hw u1 u2 w1 w2
    have : (((row j).filter fun v => Cu x v).card:ℝ) ≤ 1 := by exact_mod_cast this
    nlinarith
  rw [sum_add_distrib,sum_add_distrib]
  have o1 := one p
  have o2 := one q
  have main : ∑ v ∈ row j, (if In v then L k v*|F k v-m| else 0) ≤ √(((q:ℝ)-p)*A (j+k)*Gam k)/2 := by
    rw [← sum_filter]
    have w0 : ∀ v ∈ (row j).filter In, 0 ≤ L k v := fun v hv => by
      linarith [L_pos (row_pc (mem_filter.1 hv).1) k]
    have cs := nm_cs (f := fun _ => 1) (g := fun v => |F k v-m|) w0
    simp only [one_mul,nm,one_pow,mul_one] at cs
    refine cs.trans ?_
    have t1 : ∑ v ∈ (row j).filter In, L k v ≤ (q:ℝ)-p := by
      rw [← T',sum_filter]
      refine sum_le_sum fun v hv => ?_
      have l := (it_lt k).2 (row_pc hv).lt
      split_ifs with hi
      · obtain ⟨i1,i2⟩ := hi
        have d1 : cl (P^[k] v.1) = P^[k] v.1 := by simp only [cl]; omega
        have d2 : cl (P^[k] v.2) = P^[k] v.2 := by simp only [cl]; omega
        rw [d1,d2]; exact le_of_eq rfl
      · have o : cl (P^[k] v.1) ≤ cl (P^[k] v.2) := by simp only [cl]; omega
        have : (cl (P^[k] v.1):ℝ) ≤ cl (P^[k] v.2) := by exact_mod_cast o
        linarith
    have t2 : ∑ v ∈ (row j).filter In, L k v*|F k v-m|^2 ≤ A (j+k)*(Gam k/4) :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun v hv _ =>
        mul_nonneg (by linarith [L_pos (row_pc hv) k]) (sq_nonneg _)).trans (row_sq hs k j)
    have qp : (0:ℝ) ≤ (q:ℝ)-p := by
      have : (p:ℝ) ≤ q := by exact_mod_cast hpq
      linarith
    refine (mul_le_mul (Real.sqrt_le_sqrt t1) (Real.sqrt_le_sqrt t2) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)).trans (le_of_eq ?_)
    rw [← Real.sqrt_mul qp,show ((q:ℝ)-p)*(A (j+k)*(Gam k/4)) = ((q:ℝ)-p)*A (j+k)*Gam k/2^2 by ring,
      Real.sqrt_div' _ (by positivity),Real.sqrt_sq (by norm_num)]
  linarith

/-- The same from any cut, with the letter K₁. -/
lemma inside_zero (hs : Summable fun a => nu a^2) (k j : ℕ) (hq : 1 ≤ q) (hpq : p ≤ q) (h2 : q ≤ N (j+k)) :
    |dd q-dd p-M (j+k)*((q:ℝ)-p)| ≤ √(((q:ℝ)-p)*A (j+k)*Gam k)/2+4*bl k+2 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have m := inside hs k j le_rfl hq h2
    have d0 : dd 0 = 0 := by
      have := dd_abs 0
      rw [Nat.cast_zero] at this
      exact abs_eq_zero.1 (le_antisymm this (abs_nonneg _))
    have d1 := dd_abs 1
    have ma := M_abs (j+k)
    have mono : √(((q:ℝ)-(1:ℕ))*A (j+k)*Gam k) ≤ √(((q:ℝ)-(0:ℕ))*A (j+k)*Gam k) := by
      refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ ?_) (Gam_nonneg k))
      · push_cast; linarith
      · linarith [A_pos (j+k)]
    rw [d0]
    rw [abs_le] at *
    push_cast at *
    constructor <;> linarith [m.1,m.2,d1.1,d1.2,ma.1,ma.2]
  · linarith [inside hs k j hp hpq h2]

/-- (9.2), with S the first row that holds both expansions. -/
theorem nine_two_ms (hs : Summable fun a => nu a^2) (hn : 1 ≤ n) {l : ℕ} (hl : Fr.L n = l) (k : ℕ) :
    ∃ S, n ≤ N S ∧ |M S| ≤ √(l*Gam k/n)+(4*bl k+2)/n := by
  classical
  obtain ⟨l',⟨x,y,hx,hy,g,ne⟩,e⟩ := Fr.least_finite (S := Fr.LS n) (by
    change Fr.L n ≠ ⊤; rw [hl]; exact ENat.natCast_ne_top l)
  have e' : Fr.L n = l' := e
  rw [hl,Nat.cast_inj] at e'
  subst e'
  obtain ⟨m,m1,m2,gm⟩ := expand_not g ne
  have nm' : n ≤ m := by have := PL.P_add_le x n; omega
  have Px := P_mono hx
  have Py := P_mono hy
  have P2 : P l ≤ 2*l := Fr.P_two l
  have Pl := le_P l
  have ex : ∃ S, P l ≤ N S := ⟨P l,by have := N_big (P l); omega⟩
  have g1 := Nat.find_spec ex
  have g2 := fun i (hi : i < Nat.find ex) => Nat.find_min ex hi
  generalize Nat.find ex = S at g1 g2
  have nr : (1:ℝ) ≤ n := by exact_mod_cast hn
  have G0 := Gam_nonneg k
  refine ⟨S,by omega,?_⟩
  have AS : A S = N S-1 := A_eq S
  have up : A S ≤ 4*l := by
    rcases S with _ | S
    · have : N 0 = 2 := rfl
      rw [AS,this]
      have : (1:ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by omega)
      push_cast; linarith
    · have h1 := g2 S (Nat.lt_succ_self S)
      have h2 := A_double S
      have h3 : A S = N S-1 := A_eq S
      have h4 : (N S:ℝ) ≤ 2*l := by exact_mod_cast (show N S ≤ 2*l by omega)
      linarith
  rcases Nat.lt_or_ge S k with lt | ge
  · have h1 := A_mono lt.le
    have h2 := le_bl root_pc k
    have h3 : (n:ℝ) ≤ N S := by exact_mod_cast (show n ≤ N S by omega)
    have h4 : A k = L k root := rfl
    have : 1 ≤ (4*bl k+2)/n := by rw [le_div_iff₀ (by linarith)]; linarith
    linarith [M_abs S,Real.sqrt_nonneg (l*Gam k/n)]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' ge
  have mr : (n:ℝ) ≤ m := by exact_mod_cast nm'
  have i1 := inside_zero hs k j (p := P x) (q := P x+m) (by omega) (by omega) (by omega)
  have i2 := inside_zero hs k j (p := P y) (q := P y+m) (by omega) (by omega) (by omega)
  have op : dd (P x+m)-dd (P x) = -(dd (P y+m)-dd (P y)) := by
    rw [dd_seg (by omega),dd_seg (by omega),gm,DZ.Ray.d_not]; push_cast; ring
  rw [op] at i1
  have c1 : (((P x+m : ℕ):ℝ)-P x) = m := by push_cast; ring
  have c2 : (((P y+m : ℕ):ℝ)-P y) = m := by push_cast; ring
  rw [c1] at i1
  rw [c2] at i2
  have key : |M (j+k)| * m ≤ √((m:ℝ)*A (j+k)*Gam k)/2+4*bl k+2 := by
    rw [← abs_of_nonneg (show (0:ℝ) ≤ m by linarith),← abs_mul,abs_of_nonneg (show (0:ℝ) ≤ m by linarith)]
    rw [abs_le] at *
    constructor <;> linarith [i1.1,i1.2,i2.1,i2.2]
  have m0 : (0:ℝ) < m := by linarith
  have b1 := bl_pos k
  have q1 : √((m:ℝ)*A (j+k)*Gam k)/2 ≤ m*√(l*Gam k/n) := by
    have : (m:ℝ)*A (j+k)*Gam k ≤ (2*m)^2*(l*Gam k/n) := by
      have h1 : (m:ℝ)*A (j+k)*Gam k ≤ m*(4*l)*Gam k :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left up m0.le) G0
      have h2 : (m:ℝ)*(4*l)*Gam k ≤ (2*m)^2*(l*Gam k/n) := by
        rw [← mul_div_assoc,le_div_iff₀ (by linarith)]
        have : 0 ≤ (4*m)*(l*Gam k) := by positivity
        nlinarith
      exact h1.trans h2
    have := Real.sqrt_le_sqrt this
    rw [Real.sqrt_mul (show (0:ℝ) ≤ (2*m)^2 by positivity),Real.sqrt_sq (by positivity)] at this
    linarith
  have q2 : 4*bl k+2 ≤ m*((4*bl k+2)/n) := by
    rw [← mul_div_assoc,le_div_iff₀ (by linarith)]; nlinarith
  refine le_of_mul_le_mul_right ?_ m0
  linarith

/-! ### Theorem 8(a) -/

/-- **Theorem 8(a)**: the density is 1/2. The existence of the density is `nu_mean`. -/
theorem eight_ms_a (hs : Summable nu) {I : Set ℕ} (hI : I.Infinite) (hL : ∀ n ∈ I, Fr.L n ≠ ⊤) (κ : ℕ → ℕ)
    (h1 : Tendsto (fun n : ℕ => bl (κ n)/n) (atTop ⊓ 𝓟 I) (𝓝 0))
    (h2 : Tendsto (fun n : ℕ => ((Fr.L n).toNat:ℝ)*Gam (κ n)/n) (atTop ⊓ 𝓟 I) (𝓝 0)) : Mean 0 := by
  obtain ⟨m,hm,hM⟩ := nu_mean hs
  suffices m = 0 by rwa [this] at hM
  have nb : (atTop ⊓ 𝓟 I).NeBot := by
    rw [inf_principal_neBot_iff]
    intro U hU
    obtain ⟨B,hB⟩ := mem_atTop_sets.1 hU
    obtain ⟨n,n1,n2⟩ := hI.exists_gt B
    exact ⟨n,hB n n2.le,n1⟩
  have s2 := nu_sq_sum hs
  have ex : ∀ n : ℕ, ∃ S, 1 ≤ n → n ∈ I → n ≤ N S ∧
      |M S| ≤ √(((Fr.L n).toNat:ℝ)*Gam (κ n)/n)+(4*bl (κ n)+2)/n := fun n => by
    by_cases c : 1 ≤ n ∧ n ∈ I
    · obtain ⟨S,hS⟩ := nine_two_ms s2 c.1 (ENat.natCast_toNat (hL n c.2)).symm (κ n)
      exact ⟨S,fun _ _ => hS⟩
    · exact ⟨0,fun a b => absurd ⟨a,b⟩ c⟩
  choose S hS using ex
  have eI : ∀ᶠ n in atTop ⊓ 𝓟 I, 1 ≤ n ∧ n ∈ I :=
    (Filter.Eventually.filter_mono inf_le_left (eventually_ge_atTop 1)).and
      (mem_inf_of_right (mem_principal_self I))
  have tS : Tendsto S (atTop ⊓ 𝓟 I) atTop := by
    refine tendsto_atTop.2 fun B => ?_
    filter_upwards [eI,Filter.Eventually.filter_mono inf_le_left (eventually_gt_atTop (N B))] with n hn hB
    by_contra c
    have := A_mono (not_le.1 c).le
    rw [A_eq,A_eq] at this
    have : N (S n) ≤ N B := by exact_mod_cast (show (N (S n):ℝ) ≤ N B by linarith)
    have := (hS n hn.1 hn.2).1
    omega
  have t1 := (hm.comp tS).abs
  have inv : Tendsto (fun n : ℕ => (2:ℝ)/n) (atTop ⊓ 𝓟 I) (𝓝 0) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).mono_left inf_le_left
  have t2 := ((Real.continuous_sqrt.tendsto _).comp h2).add ((h1.const_mul 4).add inv)
  rw [Real.sqrt_zero,mul_zero,add_zero,add_zero] at t2
  have := le_of_tendsto_of_tendsto t1 t2 (eI.mono fun n hn => by
    refine (hS n hn.1 hn.2).2.trans (le_of_eq ?_)
    simp only [comp_apply]; ring)
  exact abs_eq_zero.1 (le_antisymm this (abs_nonneg _))

/-- The form used below: infinitely many conflicts with L(n) ≤ φ(n). -/
theorem eight_freq (hs : Summable nu) {φ : ℕ → ℝ} (hf : ∃ᶠ n : ℕ in atTop, ∃ l : ℕ, Fr.L n = l ∧ (l:ℝ) ≤ φ n)
    (κ : ℕ → ℕ) (h1 : Tendsto (fun n : ℕ => bl (κ n)/n) atTop (𝓝 0))
    (h2 : Tendsto (fun n : ℕ => φ n*Gam (κ n)/n) atTop (𝓝 0)) : Mean 0 := by
  refine eight_ms_a hs (I := {n | ∃ l : ℕ, Fr.L n = l ∧ (l:ℝ) ≤ φ n}) (Nat.frequently_atTop_iff_infinite.1 hf)
    (fun n ⟨l,h,_⟩ => by rw [h]; exact ENat.natCast_ne_top l) κ (h1.mono_left inf_le_left) ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h2.mono_left inf_le_left)
    (Eventually.of_forall fun n => div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Gam_nonneg _)) (Nat.cast_nonneg _))
    (mem_of_superset (mem_inf_of_right (mem_principal_self _)) ?_)
  rintro n ⟨l,h,hl⟩
  change ((Fr.L n).toNat:ℝ)*Gam (κ n)/n ≤ φ n*Gam (κ n)/n
  rw [h,ENat.toNat_natCast]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hl (Gam_nonneg _)) (Nat.cast_nonneg _)

/-! ### Growth of the images -/

/-- Growth of factors: a factor of r letters has letter sum at most ρr + C. -/
def Grow (ρ C : ℝ) : Prop := ∀ x y : ℕ, x ≤ y → (P y:ℝ)-P x ≤ ρ*((y:ℝ)-x)+C

/-- No 222: the sum is at most (5r+2)/3. -/
lemma grow_hand : Grow (5/3) (2/3) := fun x y h => by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
  have : 3*P (x+n) ≤ 3*P x+5*n+2 := by
    clear h
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl | rfl | rfl | l
      · rw [Nat.add_zero]; omega
      · have := P_succ_le x
        omega
      · have := P_succ_le x
        have := P_succ_le (x+1)
        change 3*P (x+1+1) ≤ _
        omega
      · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' l
        have := ih m (by omega)
        have a := P_succ (x+m)
        have b := P_succ (x+m+1)
        have c := P_succ (x+m+2)
        have g := FC.no_222 (x+m)
        have s5 : val (k (x+m))+val (k (x+m+1))+val (k (x+m+2)) ≤ 5 := by
          revert g
          cases k (x+m) <;> cases k (x+m+1) <;> cases k (x+m+2) <;> decide
        rw [show x+(m+3) = x+m+2+1 by omega]
        have b' : P (x+m+2) = P (x+m+1)+val (k (x+m+1)) := b
        omega
  have : (3:ℝ)*P (x+n) ≤ 3*P x+5*n+2 := by exact_mod_cast this
  push_cast; linarith

/-- density-bound, Lemma 3(b), for every factor. -/
lemma grow_run : ∃ C, 0 ≤ C ∧ Grow 1.500075 C := by
  obtain ⟨C,h⟩ := FS.band_run
  refine ⟨|C|,abs_nonneg _,fun x y l => ?_⟩
  linarith [(h x y l).2,le_abs_self C]

lemma Grow.bl {ρ C : ℝ} (hg : Grow ρ C) (r1 : 1 < ρ) (C0 : 0 ≤ C) (k : ℕ) : bl k ≤ (2+C/(ρ-1))*ρ^k := by
  have r0 : 0 < ρ-1 := by linarith
  have e : C/(ρ-1)*(ρ-1) = C := div_mul_cancel₀ _ r0.ne'
  have D0 : 0 ≤ C/(ρ-1) := by positivity
  have : Nonempty {v // Pc v} := ⟨⟨root,root_pc⟩⟩
  refine ciSup_le fun ⟨v,hv⟩ => ?_
  have : L k v+C/(ρ-1) ≤ (2+C/(ρ-1))*ρ^k := by
    induction k with
    | zero =>
      have := L_le hv 0
      norm_num at this ⊢; linarith
    | succ k ih =>
      have := hg (P^[k] v.1) (P^[k] v.2) ((it_le k).2 hv.lt.le)
      have h1 : L (k+1) v ≤ ρ*L k v+C := by
        unfold L; rw [iterate_succ_apply',iterate_succ_apply']; exact this
      have h2 := mul_le_mul_of_nonneg_left ih (show 0 ≤ ρ by linarith)
      rw [pow_succ]; nlinarith
  linarith

/-- b_k ≤ 3(5/3)^k. -/
theorem bl_hand (k : ℕ) : bl k ≤ 3*(5/3)^k := by
  have := grow_hand.bl (by norm_num) (by norm_num) k
  norm_num at this ⊢; exact this

/-! ### The choice of k(n) -/

/-- k(n) = ⌊t·ln n/ln ρ⌋. -/
noncomputable def kk (ρ t : ℝ) (n : ℕ) : ℕ := ⌊t*Real.log n/Real.log ρ⌋₊

lemma kk_le {ρ t : ℝ} (r1 : 1 < ρ) (t0 : 0 ≤ t) (hn : 1 ≤ n) : ρ^(kk ρ t n) ≤ (n:ℝ)^t := by
  have nr : (1:ℝ) ≤ n := by exact_mod_cast hn
  have lr := Real.log_pos r1
  have := Nat.floor_le (show 0 ≤ t*Real.log n/Real.log ρ from
    div_nonneg (mul_nonneg t0 (Real.log_nonneg nr)) lr.le)
  rw [le_div_iff₀ lr] at this
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_rpow (by linarith)]
  exact this

lemma kk_gt {ρ t : ℝ} (r1 : 1 < ρ) (n : ℕ) : t*Real.log n < (1+(kk ρ t n:ℝ))*Real.log ρ := by
  have lr := Real.log_pos r1
  have := Nat.lt_floor_add_one (t*Real.log n/Real.log ρ)
  rw [div_lt_iff₀ lr] at this
  unfold kk; linarith

lemma kk_top {ρ t : ℝ} (r1 : 1 < ρ) (t0 : 0 < t) : Tendsto (kk ρ t) atTop atTop :=
  tendsto_nat_floor_atTop.comp (((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
    t0).atTop_div_const (Real.log_pos r1))

lemma pow_zero_lim {s : ℝ} (hs : s < 0) (K : ℝ) : Tendsto (fun n : ℕ => K*(n:ℝ)^s) atTop (𝓝 0) := by
  have := ((tendsto_rpow_neg_atTop (neg_pos.2 hs)).comp tendsto_natCast_atTop_atTop).const_mul K
  rw [neg_neg,mul_zero] at this
  exact this

lemma bl_kk {ρ C t : ℝ} (hg : Grow ρ C) (r1 : 1 < ρ) (C0 : 0 ≤ C) (t0 : 0 ≤ t) (t1 : t < 1) :
    Tendsto (fun n : ℕ => bl (kk ρ t n)/n) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun n => div_nonneg (by linarith [bl_pos (kk ρ t n)])
    (Nat.cast_nonneg _)) ?_ (pow_zero_lim (show t-1 < 0 by linarith) (2+C/(ρ-1)))
  filter_upwards [eventually_ge_atTop 1] with n hn
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have D0 : 0 ≤ C/(ρ-1) := div_nonneg C0 (by linarith)
  rw [div_le_iff₀ n0,mul_assoc]
  refine (hg.bl r1 C0 _).trans (mul_le_mul_of_nonneg_left ((kk_le r1 t0 hn).trans (le_of_eq ?_)) (by linarith))
  rw [Real.rpow_sub_one n0.ne',div_mul_cancel₀ _ n0.ne']

/-! ### Theorem 8(b) -/

/-- **Theorem 8(b)** for a growth rate ρ of factors. -/
theorem eight_ms_b {ρ C' θ C₀ C B : ℝ} (hg : Grow ρ C') (r1 : 1 < ρ) (h' : 0 ≤ C') (θ0 : 0 < θ) (θ1 : θ < 1)
    (hν : ∀ a, nu a^2 ≤ C₀*θ^a)
    (hf : ∃ᶠ n : ℕ in atTop, ∃ l : ℕ, Fr.L n = l ∧ (l:ℝ) ≤ C*(n:ℝ)^B)
    (hB : B < 1+Real.log (1/θ)/Real.log ρ) : Mean 0 := by
  have C00 : 0 ≤ C₀ := by have := (sq_nonneg _).trans (hν 0); simpa using this
  have lr := Real.log_pos r1
  have lt : 0 < Real.log (1/θ) := Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ θ0).2 θ1)
  set K := Real.log (1/θ)/Real.log ρ with hK
  have K0 : 0 < K := div_pos lt lr
  obtain ⟨t,t2,t1⟩ : ∃ t, max 0 ((B-1)/K) < t ∧ t < 1 :=
    exists_between (max_lt one_pos (by rw [div_lt_one K0]; linarith))
  have t0 : 0 < t := (le_max_left _ _).trans_lt t2
  have t3 : B-1-t*K < 0 := by
    have := (le_max_right _ _).trans_lt t2
    rw [div_lt_iff₀ K0] at this; linarith
  have sg := (summable_geometric_of_lt_one θ0.le θ1).mul_left C₀
  have s2 : Summable fun a => nu a^2 := sg.of_nonneg_of_le (fun a => sq_nonneg _) hν
  have sn : Summable nu := by
    have q1 : √θ < 1 := by rw [Real.sqrt_lt' one_pos]; linarith
    refine ((summable_geometric_of_lt_one (Real.sqrt_nonneg θ) q1).mul_left √C₀).of_nonneg_of_le nu_nonneg
      fun a => ?_
    have := Real.sqrt_le_sqrt (hν a)
    rwa [Real.sqrt_sq (nu_nonneg a),Real.sqrt_mul C00,show √(θ^a) = √θ^a by
      rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity),← mul_pow,
        Real.mul_self_sqrt θ0.le]] at this
  have gm : ∀ k, Gam k ≤ C₀*(1-θ)⁻¹*θ^k := fun k => by
    refine (((summable_nat_add_iff k).2 s2).tsum_le_tsum (fun a => hν (a+k))
      ((summable_nat_add_iff k).2 sg)).trans (le_of_eq ?_)
    rw [tsum_mul_left]
    simp_rw [pow_add]
    rw [tsum_mul_right,tsum_geometric_of_lt_one θ0.le θ1]; ring
  have hf' : ∃ᶠ n : ℕ in atTop, ∃ l : ℕ, Fr.L n = l ∧ (l:ℝ) ≤ |C| * (n:ℝ)^B :=
    hf.mono fun n ⟨l,h1,h2⟩ => ⟨l,h1,h2.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))⟩
  refine eight_freq sn hf' (kk ρ t) (bl_kk hg r1 h' t0.le t1) ?_
  have i0 : 0 ≤ (1-θ)⁻¹ := inv_nonneg.2 (by linarith)
  refine squeeze_zero' (Eventually.of_forall fun n => div_nonneg (mul_nonneg (by positivity) (Gam_nonneg _))
    (Nat.cast_nonneg _)) ?_ (pow_zero_lim t3 (|C| * (C₀*(1-θ)⁻¹)*θ⁻¹))
  filter_upwards [eventually_ge_atTop 1] with n hn
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have th : θ^(kk ρ t n) ≤ θ⁻¹*(n:ℝ)^(-(t*K)) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,
      Real.log_mul (by positivity) (by positivity),Real.log_inv,Real.log_rpow n0]
    have e : Real.log θ = -(K*Real.log ρ) := by
      rw [hK,div_mul_cancel₀ _ lr.ne',one_div,Real.log_inv,neg_neg]
    have := mul_le_mul_of_nonneg_left (kk_gt (t := t) r1 n).le K0.le
    rw [e]; linarith
  rw [div_le_iff₀ n0]
  have e : (n:ℝ)^(B-1-t*K)*n = (n:ℝ)^B*(n:ℝ)^(-(t*K)) := by
    rw [← Real.rpow_add n0,← Real.rpow_add_one n0.ne']; congr 1; ring
  rw [mul_assoc _ ((n:ℝ)^(B-1-t*K)),e]
  have := mul_le_mul_of_nonneg_left ((gm (kk ρ t n)).trans (mul_le_mul_of_nonneg_left th (by positivity)))
    (show 0 ≤ |C| * (n:ℝ)^B by positivity)
  exact this.trans (le_of_eq (by ring))

/-- Theorem 8(b) as printed, with 5/3. -/
theorem eight_ms_hand {θ C₀ C B : ℝ} (θ0 : 0 < θ) (θ1 : θ < 1) (hν : ∀ a, nu a^2 ≤ C₀*θ^a)
    (hf : ∃ᶠ n : ℕ in atTop, ∃ l : ℕ, Fr.L n = l ∧ (l:ℝ) ≤ C*(n:ℝ)^B)
    (hB : B < 1+Real.log (1/θ)/Real.log (5/3)) : Mean 0 :=
  eight_ms_b grow_hand (by norm_num) (by norm_num) θ0 θ1 hν hf hB

/-- Theorem 8(b) with 1.500075 (computer-assisted). -/
theorem eight_ms_run {θ C₀ C B : ℝ} (θ0 : 0 < θ) (θ1 : θ < 1) (hν : ∀ a, nu a^2 ≤ C₀*θ^a)
    (hf : ∃ᶠ n : ℕ in atTop, ∃ l : ℕ, Fr.L n = l ∧ (l:ℝ) ≤ C*(n:ℝ)^B)
    (hB : B < 1+Real.log (1/θ)/Real.log 1.500075) : Mean 0 := by
  obtain ⟨C',c0,h⟩ := grow_run
  exact eight_ms_b h (by norm_num) c0 θ0 θ1 hν hf hB

/-! ### Powers of the logarithm -/

lemma eight_log (hs : Summable nu) {c C : ℝ} (c0 : 0 ≤ c)
    (hG : Tendsto (fun h : ℕ => (1+(h:ℝ))^c*Gam h) atTop (𝓝 0))
    (hf : ∃ᶠ n : ℕ in atTop, ∃ l : ℕ, Fr.L n = l ∧ (l:ℝ) ≤ C*(n*Real.log n^c)) : Mean 0 := by
  have hf' : ∃ᶠ n : ℕ in atTop, ∃ l : ℕ, Fr.L n = l ∧ (l:ℝ) ≤ |C| * (n*Real.log n^c) :=
    hf.mono fun n ⟨l,h1,h2⟩ => ⟨l,h1,h2.trans (mul_le_mul_of_nonneg_right (le_abs_self C)
      (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Real.log_natCast_nonneg n) _)))⟩
  have r1 : (1:ℝ) < 5/3 := by norm_num
  have lr := Real.log_pos r1
  refine eight_freq hs hf' (kk (5/3) (1/2)) (bl_kk grow_hand r1 (by norm_num) (by norm_num) (by norm_num)) ?_
  have t := (hG.comp (kk_top r1 (show (0:ℝ) < 1/2 by norm_num))).const_mul (|C| * (2*Real.log (5/3))^c)
  rw [mul_zero] at t
  refine squeeze_zero' (Eventually.of_forall fun n => div_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Real.log_natCast_nonneg n) _))) (Gam_nonneg _))
    (Nat.cast_nonneg _)) ?_ t
  filter_upwards [eventually_ge_atTop 1] with n hn
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ n0,comp_apply]
  have l1 : Real.log n^c ≤ (2*Real.log (5/3))^c*(1+(kk (5/3) (1/2) n:ℝ))^c := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_rpow (Real.log_natCast_nonneg n) ?_ c0
    linarith [kk_gt (t := 1/2) r1 n]
  have := mul_le_mul_of_nonneg_left l1 (show 0 ≤ |C| * n*Gam (kk (5/3) (1/2) n) from
    mul_nonneg (by positivity) (Gam_nonneg _))
  linarith

/-- Under (D′) the density is 1/2 if L(n) ≤ Cn(log n)^{3/2} for infinitely many n. -/
theorem DD.half (hD : DD) {C : ℝ}
    (hf : ∃ᶠ n : ℕ in atTop, ∃ l : ℕ, Fr.L n = l ∧ (l:ℝ) ≤ C*(n*Real.log n^(3/2:ℝ))) : Mean 0 :=
  eight_log hD.nu (by norm_num) hD.gam hf

/-- Remark 1 of §9. -/
theorem remark_one {p c C : ℝ} (hp : 2 < p) (hc : c < p-1) (h : ∀ a : ℕ, nu a^2 ≤ C*(1+(a:ℝ))^(-p))
    (hf : ∃ᶠ n : ℕ in atTop, ∃ l : ℕ, Fr.L n = l ∧ (l:ℝ) ≤ n*Real.log n^c) : Mean 0 := by
  have m0 : 0 ≤ max c 0 := le_max_right _ _
  refine eight_log (nu_pow hp h) (C := 1) m0
    (Gam_small m0 (pow_sum (by rcases max_cases c 0 with q | q <;> linarith [q.1]) h)) ?_
  refine (hf.and_eventually (eventually_ge_atTop 3)).mono fun n ⟨⟨l,h1,h2⟩,h3⟩ => ⟨l,h1,h2.trans ?_⟩
  rw [one_mul]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ?_ (le_max_left _ _)) (Nat.cast_nonneg _)
  rw [Real.le_log_iff_exp_le (by positivity)]
  have : (3:ℝ) ≤ n := by exact_mod_cast h3
  linarith [Real.exp_one_lt_d9]

end Kol.Tr
