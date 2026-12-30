import MsNum
import TrType

/-! structure/mean-square-gaps, sections 1.1, 1.2 and 2: gaps, shares, the laws Q_n, and sums along the path
from the root to a random vertex. -/
namespace Kol.Tr
open Finset
variable {a b h i j n w x y : ℕ} {u v c W : ℕ × ℕ}

/-- The left part of the expansion of a piece. -/
def lc (v : ℕ × ℕ) : ℕ × ℕ := (P v.1,mid (P v.1) (P v.2))
/-- The right part. -/
def rc (v : ℕ × ℕ) : ℕ × ℕ := (mid (P v.1) (P v.2),P v.2)
/-- The vertex has two children. -/
def Sp (v : ℕ × ℕ) : Prop := mid (P v.1) (P v.2) < P v.2
instance (v : ℕ × ℕ) : Decidable (Sp v) := inferInstanceAs (Decidable (_ < _))
/-- G(v, a): the gap of the biases of the two parts after a more expansions; 0 for a vertex with one child. -/
noncomputable def gp (v : ℕ × ℕ) (a : ℕ) : ℝ := if Sp v then |F a (lc v)-F a (rc v)| else 0
/-- π_a(v): the share of the left part after a more expansions; 1 for a vertex with one child. -/
noncomputable def shr (v : ℕ × ℕ) (a : ℕ) : ℝ := if Sp v then L a (lc v)/(L a (lc v)+L a (rc v)) else 1

lemma gp_nonneg (v : ℕ × ℕ) (a : ℕ) : 0 ≤ gp v a := by unfold gp; split_ifs <;> positivity

lemma kids_sp (hv : Pc v) (s : Sp v) (f : ℕ × ℕ → ℝ) : ∑ c ∈ kids v, f c = f (lc v)+f (rc v) := by
  obtain ⟨m1,-⟩ := mid_spec hv
  have e : kids v = {(P v.1,mid (P v.1) (P v.2)),(mid (P v.1) (P v.2),P v.2)} := ite_eq_left s
  rw [e,sum_pair (fun e => by have := congrArg Prod.fst e; dsimp only at this; omega)]
  rfl
lemma kids_ns (s : ¬ Sp v) (f : ℕ × ℕ → ℝ) : ∑ c ∈ kids v, f c = f (P v.1,P v.2) := by
  have e : kids v = {(P v.1,P v.2)} := ite_eq_right s
  rw [e,sum_singleton]

lemma sp_pc (hv : Pc v) (s : Sp v) : Pc (lc v) ∧ Pc (rc v) := (mid_spec hv).2.2.1 s

lemma L_kids (hv : Pc v) (i : ℕ) : ∑ c ∈ kids v, L i c = L (i+1) v := by
  have := L_desc hv 1 i
  rw [Nat.add_comm 1 i] at this
  rw [← this]; simp [desc]
lemma D_kids (hv : Pc v) (i : ℕ) : ∑ c ∈ kids v, D i c = D (i+1) v := by
  have := D_desc hv 1 i
  rw [Nat.add_comm 1 i] at this
  rw [← this]; simp [desc]

lemma gp_le (hv : Pc v) (a : ℕ) : gp v a ≤ 2 := by
  unfold gp
  split_ifs with s
  · obtain ⟨l,r⟩ := sp_pc hv s
    have := abs_sub (F a (lc v)) (F a (rc v))
    linarith [F_abs l a,F_abs r a]
  · norm_num

/-- (2.2): one expansion changes the share of the left part by at most G/8. -/
theorem shr_step (hv : Pc v) (i : ℕ) : |shr v (i+1)-shr v i| ≤ gp v i/8 := by
  unfold shr gp
  split_ifs with s
  · obtain ⟨l,r⟩ := sp_pc hv s
    have l1 := L_pos l i
    have r1 := L_pos r i
    have fl := abs_le.1 (F_abs l i)
    have fr := abs_le.1 (F_abs r i)
    rw [L_growth l,L_growth r]
    generalize L i (lc v) = x at *
    generalize L i (rc v) = y at *
    generalize F i (lc v) = f at *
    generalize F i (rc v) = g at *
    have d1 : 0 < x*(3+f)+y*(3+g) := by nlinarith
    have e : x*(3+f)/2/(x*(3+f)/2+y*(3+g)/2)-x/(x+y) =
        (x*y/((x*(3+f)+y*(3+g))*(x+y)))*(f-g) := by
      have : x+y ≠ 0 := by positivity
      have : x*(3+f)/2+y*(3+g)/2 ≠ 0 := by linarith
      field_simp; ring
    rw [e,abs_mul,abs_of_nonneg (by positivity)]
    have : x*y/((x*(3+f)+y*(3+g))*(x+y)) ≤ 1/8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [sq_nonneg (x-y),mul_nonneg (show 0 ≤ x by linarith) (show 0 ≤ 1+f by linarith),
        mul_nonneg (show 0 ≤ y by linarith) (show 0 ≤ 1+g by linarith),
        mul_nonneg (mul_nonneg (show 0 ≤ x by linarith) (show 0 ≤ 1+f by linarith)) (show 0 ≤ x+y by linarith),
        mul_nonneg (mul_nonneg (show 0 ≤ y by linarith) (show 0 ≤ 1+g by linarith)) (show 0 ≤ x+y by linarith)]
    have := mul_le_mul_of_nonneg_right this (abs_nonneg (f-g))
    linarith
  · simp

lemma shr_up (hv : Pc v) (a n : ℕ) : |shr v (a+n)-shr v a| ≤ (∑ i ∈ Ico a (a+n), gp v i)/8 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := shr_step hv (a+n)
    have := abs_add_le (shr v (a+n+1)-shr v (a+n)) (shr v (a+n)-shr v a)
    rw [sub_add_sub_cancel] at this
    rw [← Nat.add_assoc,sum_Ico_succ_top (by omega)]
    linarith

lemma shr_far (hv : Pc v) (ha : x ≤ a) (hb : x ≤ b) (ha' : a ≤ y) (hb' : b ≤ y) :
    |shr v b-shr v a| ≤ (∑ i ∈ Ico x y, gp v i)/8 := by
  have key : ∀ p q, x ≤ p → p ≤ q → q ≤ y → |shr v q-shr v p| ≤ (∑ i ∈ Ico x y, gp v i)/8 := by
    intro p q h1 h2 h3
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h2
    refine (shr_up hv p m).trans ?_
    have := sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico h1 h3) fun i _ _ => gp_nonneg v i
    linarith
  rcases le_total a b with l | l
  · exact key a b ha l hb'
  · rw [abs_sub_comm]; exact key b a hb l ha'

/-- The mean of the change of the bias, read after a more steps, if the child is chosen with the shares
after b more steps. -/
noncomputable def dr (v : ℕ × ℕ) (a b : ℕ) : ℝ := (∑ c ∈ kids v, L b c*F a c)/L (b+1) v-F (a+1) v

/-- One step of the path: the drift, and the conditional variance. -/
theorem one_step (hv : Pc v) (a b : ℕ) : |dr v a b| ≤ |shr v b-shr v a| * gp v a ∧
    ∑ c ∈ kids v, L b c*(F a c-F (a+1) v-dr v a b) = 0 ∧
    ∑ c ∈ kids v, L b c*(F a c-F (a+1) v-dr v a b)^2 ≤ L (b+1) v*(gp v a^2/4) := by
  have p1 := L_pos hv (b+1)
  have zero : ∑ c ∈ kids v, L b c*(F a c-F (a+1) v-dr v a b) = 0 := by
    have e : ∑ c ∈ kids v, L b c*(F a c-F (a+1) v-dr v a b) =
        ∑ c ∈ kids v, L b c*F a c-(∑ c ∈ kids v, L b c)*(F (a+1) v+dr v a b) := by
      rw [sum_mul,← sum_sub_distrib]; exact sum_congr rfl fun c _ => by ring
    rw [e,L_kids hv]
    unfold dr
    have : L (b+1) v ≠ 0 := by linarith
    field_simp; ring
  by_cases s : Sp v
  · obtain ⟨l,r⟩ := sp_pc hv s
    have la := L_kids hv a
    have lb := L_kids hv b
    have da := D_kids hv a
    rw [kids_sp hv s] at la lb da
    have xa := L_pos l a
    have ya := L_pos r a
    have xb := L_pos l b
    have yb := L_pos r b
    have fa : F (a+1) v = (L a (lc v)*F a (lc v)+L a (rc v)*F a (rc v))/(L a (lc v)+L a (rc v)) := by
      rw [F,← da,← la,← FL l,← FL r]; ring_nf
    have e : dr v a b = (shr v b-shr v a)*(F a (lc v)-F a (rc v)) := by
      unfold dr shr
      rw [ite_eq_left s,ite_eq_left s,kids_sp hv s,fa,← lb]
      have : L a (lc v)+L a (rc v) ≠ 0 := by linarith
      have : L b (lc v)+L b (rc v) ≠ 0 := by linarith
      field_simp; ring
    refine ⟨?_,zero,?_⟩
    · rw [e,abs_mul,gp,ite_eq_left s]
    · rw [kids_sp hv s]
      have g2 : gp v a^2 = (F a (lc v)-F a (rc v))^2 := by rw [gp,ite_eq_left s,sq_abs]
      have fb : F (a+1) v+dr v a b = (L b (lc v)*F a (lc v)+L b (rc v)*F a (rc v))/(L b (lc v)+L b (rc v)) := by
        unfold dr; rw [kids_sp hv s,← lb]; ring
      have r1 (z : ℝ) : z-F (a+1) v-dr v a b = z-(F (a+1) v+dr v a b) := by ring
      rw [r1,r1,fb,g2,← lb]
      generalize L b (lc v) = x at *
      generalize L b (rc v) = y at *
      generalize F a (lc v) = f at *
      generalize F a (rc v) = g at *
      have : x+y ≠ 0 := by linarith
      have q : x*(f-(x*f+y*g)/(x+y))^2+y*(g-(x*f+y*g)/(x+y))^2 = x*y/(x+y)*(f-g)^2 := by
        field_simp; ring
      have t : x*y/(x+y) ≤ (x+y)/4 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        nlinarith [sq_nonneg (x-y)]
      rw [q]
      exact (mul_le_mul_of_nonneg_right t (sq_nonneg _)).trans (le_of_eq (by ring))
  · have la := L_kids hv a
    have lb := L_kids hv b
    have da := D_kids hv a
    rw [kids_ns s] at la lb da
    have fa : F a (P v.1,P v.2) = F (a+1) v := by rw [F,F,la,da]
    have d0 : dr v a b = 0 := by
      unfold dr
      rw [kids_ns s,lb,fa]
      have : L (b+1) v ≠ 0 := by linarith
      field_simp; ring
    refine ⟨?_,zero,?_⟩
    · rw [d0,abs_zero]; exact mul_nonneg (abs_nonneg (shr v b-shr v a)) (gp_nonneg v a)
    · rw [kids_ns s,fa,d0]
      have : 0 ≤ L (b+1) v*(gp v a^2/4) := by positivity
      simpa using this

/-! ### The laws -/

/-- The weight of a vertex of depth j under Q_n. -/
noncomputable def wq (n j : ℕ) (v : ℕ × ℕ) : ℝ := L (n-j) v/A n
/-- The mean of f(V_j) under Q_n. -/
noncomputable def En (n j : ℕ) (f : ℕ × ℕ → ℝ) : ℝ := ∑ v ∈ row j, wq n j v*f v

lemma wq_nonneg (n : ℕ) : ∀ v ∈ row j, 0 ≤ wq n j v := fun v hv =>
  div_nonneg (by linarith [L_pos (row_pc hv) (n-j)]) (by linarith [A_pos n])
lemma wq_sum (h : j ≤ n) : ∑ v ∈ row j, wq n j v = 1 := by
  unfold wq
  rw [← sum_div,L_row,Nat.add_sub_cancel' h,div_self (by linarith [A_pos n])]
lemma En_mono {f g : ℕ × ℕ → ℝ} (h : ∀ v ∈ row j, f v ≤ g v) : En n j f ≤ En n j g :=
  sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (h v hv) (wq_nonneg n v hv)
lemma En_add (f g : ℕ × ℕ → ℝ) : En n j (fun v => f v+g v) = En n j f+En n j g := by
  unfold En; rw [← sum_add_distrib]; exact sum_congr rfl fun v _ => by ring
lemma En_nonneg {f : ℕ × ℕ → ℝ} (h : ∀ v ∈ row j, 0 ≤ f v) : 0 ≤ En n j f :=
  sum_nonneg fun v hv => mul_nonneg (wq_nonneg n v hv) (h v hv)

lemma sum_succ (j : ℕ) (f : ℕ × ℕ → ℝ) : ∑ c ∈ row (j+1), f c = ∑ u ∈ row j, ∑ c ∈ kids u, f c :=
  sum_biUnion (kids_disjoint root_pc j)

open Classical in
/-- The parent at depth j. -/
noncomputable def par (j : ℕ) (c : ℕ × ℕ) : ℕ × ℕ :=
  if h : ∃ u ∈ row j, c ∈ kids u then h.choose else root

lemma par_eq (hu : u ∈ row j) (hc : c ∈ kids u) : par j c = u := by
  have h : ∃ u ∈ row j, c ∈ kids u := ⟨u,hu,hc⟩
  unfold par
  rw [dite_eq_left h]
  by_contra ne
  exact disjoint_left.1 (kids_disjoint root_pc j h.choose_spec.1 hu ne) h.choose_spec.2 hc

lemma par_mem (hc : c ∈ row (j+1)) : par j c ∈ row j ∧ c ∈ kids (par j c) := by
  obtain ⟨u,hu,h⟩ := mem_biUnion.1 hc
  rw [par_eq hu h]; exact ⟨hu,h⟩

lemma wq_kids (h : j < n) (hu : u ∈ row j) : ∑ c ∈ kids u, wq n (j+1) c = wq n j u := by
  unfold wq
  rw [← sum_div,L_kids (row_pc hu),show n-(j+1)+1 = n-j by omega]

lemma En_par (h : j < n) (f : ℕ × ℕ → ℝ) : En n (j+1) (fun c => f (par j c)) = En n j f := by
  unfold En
  rw [sum_succ]
  refine sum_congr rfl fun u hu => ?_
  rw [← wq_kids h hu,sum_mul]
  exact sum_congr rfl fun c hc => by dsimp only; rw [par_eq hu hc]

/-- The sum of y_j(V_j, V_{j+1}) over the path to a vertex of depth w. -/
noncomputable def pth (y : ℕ → ℕ × ℕ → ℕ × ℕ → ℝ) : ℕ → ℕ × ℕ → ℝ
  | 0, _ => 0
  | w+1, c => pth y w (par w c)+y w (par w c) c

lemma pth_tel (f : ℕ → ℕ × ℕ → ℝ) (hW : W ∈ row w) :
    pth (fun j u c => f (j+1) c-f j u) w W = f w W-f 0 root := by
  induction w generalizing W with
  | zero => rw [mem_singleton.1 hW]; simp [pth]
  | succ w ih => rw [pth,ih (par_mem hW).1]; ring

lemma pth_add (y z : ℕ → ℕ × ℕ → ℕ × ℕ → ℝ) (w : ℕ) (W : ℕ × ℕ) :
    pth (fun j u c => y j u c+z j u c) w W = pth y w W+pth z w W := by
  induction w generalizing W with
  | zero => simp [pth]
  | succ w ih => rw [pth,ih,pth,pth]; ring

lemma pth_nonneg {y : ℕ → ℕ × ℕ → ℕ × ℕ → ℝ} (h : ∀ j u c, 0 ≤ y j u c) (w : ℕ) (W : ℕ × ℕ) :
    0 ≤ pth y w W := by
  induction w generalizing W with
  | zero => exact le_rfl
  | succ w ih => exact add_nonneg (ih _) (h _ _ _)

lemma pth_mean (f : ℕ → ℕ × ℕ → ℝ) (h : w ≤ n) :
    En n w (pth (fun j u _ => f j u) w) = ∑ j ∈ range w, En n j (f j) := by
  induction w with
  | zero => simp [pth,En]
  | succ w ih =>
    rw [sum_range_succ,← ih (by omega),← En_par (by omega : w < n),← En_par (by omega : w < n) (f w),
      ← En_add]
    rfl

/-- Orthogonal increments. -/
theorem pth_var {z : ℕ → ℕ × ℕ → ℕ × ℕ → ℝ} {g : ℕ → ℕ × ℕ → ℝ} (h : w ≤ n)
    (h1 : ∀ j < w, ∀ u ∈ row j, ∑ c ∈ kids u, L (n-j-1) c*z j u c = 0)
    (h2 : ∀ j < w, ∀ u ∈ row j, ∑ c ∈ kids u, L (n-j-1) c*z j u c^2 ≤ L (n-j) u*g j u) :
    En n w (fun W => pth z w W^2) ≤ ∑ j ∈ range w, En n j (g j) := by
  induction w with
  | zero => simp [pth,En]
  | succ w ih =>
    rw [sum_range_succ]
    refine le_trans ?_ (add_le_add_left (ih (by omega) (fun j hj => h1 j (by omega))
      fun j hj => h2 j (by omega)) _)
    rw [← En_add]
    unfold En
    rw [sum_succ]
    refine sum_le_sum fun u hu => ?_
    have a := h1 w (Nat.lt_succ_self w) u hu
    have b := h2 w (Nat.lt_succ_self w) u hu
    have k := L_kids (row_pc hu) (n-w-1)
    rw [show n-w-1+1 = n-w by omega] at k
    have e : ∑ c ∈ kids u, wq n (w+1) c*pth z (w+1) c^2 = (L (n-w) u*pth z w u^2+
        2*pth z w u*∑ c ∈ kids u, L (n-w-1) c*z w u c+∑ c ∈ kids u, L (n-w-1) c*z w u c^2)/A n := by
      rw [← k,sum_mul,mul_sum,← sum_add_distrib,← sum_add_distrib,sum_div]
      refine sum_congr rfl fun c hc => ?_
      rw [pth,par_eq hu hc,wq,Nat.sub_add_eq]; ring
    rw [e,a,wq,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith [A_pos n])

/-- Minkowski's inequality along the path. -/
lemma pth_nm {s : Finset ℕ} {e : ℕ → ℝ} (he : ∀ h ∈ s, 0 ≤ e h)
    (y : ℕ → ℕ → ℕ × ℕ → ℕ × ℕ → ℝ) (w : ℕ) (W : ℕ × ℕ) :
    nm s e (fun h => pth (y h) w W) ≤ pth (fun j u c => nm s e fun h => y h j u c) w W := by
  induction w generalizing W with
  | zero => simp [pth,nm]
  | succ w ih => exact (nm_add he).trans (add_le_add_left (ih _) _)

lemma pth_mono {y z : ℕ → ℕ × ℕ → ℕ × ℕ → ℝ} (h : ∀ j < w, ∀ u ∈ row j, ∀ c, y j u c ≤ z j u c)
    (hW : W ∈ row w) : pth y w W ≤ pth z w W := by
  induction w generalizing W with
  | zero => exact le_rfl
  | succ w ih =>
    exact add_le_add (ih (fun j hj => h j (by omega)) (par_mem hW).1)
      (h w (Nat.lt_succ_self w) _ (par_mem hW).1 _)

/-- **window-entropy, Lemma 5 and mean-square-gaps, section 3**, in one form for all laws. Let γ_a² bound the
mean squares of the gaps on the path that are read at the level of V_w or above it. -/
theorem core {p e γ : ℕ → ℝ} (O : Wts p e) (g0 : ∀ a, 0 ≤ γ a) (hw : w ≤ n)
    (hg : ∀ j < w, ∀ a, w ≤ j+1+a → En n j (fun u => gp u a^2) ≤ γ a^2) {G Q : ℝ}
    (hG : ∀ N, ∑ a ∈ range N, (1+a)^2*p a*γ a^2 ≤ G) {D H : ℕ}
    (hQ : ∀ N, ∑ a ∈ Ico D N, (1+a)^2*p a*γ a^2 ≤ Q) :
    En n w (fun W => √(∑ h ∈ Ico D H, e h*(F h W-M (w+h))^2)) ≤ (1+√G)/2*√Q := by
  let s := Ico D H
  have hs : ∀ h ∈ s, 0 ≤ e h := fun h _ => O.nn h
  let R : ℕ → ℕ → ℕ × ℕ → ℕ × ℕ → ℝ := fun h j u _ => dr u (w+h-j-1) (n-j-1)
  let Z : ℕ → ℕ → ℕ × ℕ → ℕ × ℕ → ℝ := fun h j u c =>
    F (w+h-j-1) c-F (w+h-j) u-dr u (w+h-j-1) (n-j-1)
  let I := n+H
  let N := w+I
  let X : ℕ → ℕ × ℕ → ℝ := fun j u => ∑ i ∈ Ico (w-1-j) N, gp u i
  let B : ℕ → ℕ × ℕ → ℝ := fun j u => nm s e fun h => gp u (w-1-j+h)
  have id : ∀ W ∈ row w, ∀ h, F h W-M (w+h) = pth (Z h) w W+pth (R h) w W := fun W hW h => by
    rw [← pth_add]
    have := pth_tel (fun j v => F (w+h-j) v) hW
    rw [Nat.add_sub_cancel_left,Nat.sub_zero] at this
    change _ = F h W-F (w+h) root at this
    rw [M,← this]
    congr 1
    funext j u c
    simp only [Z,R,Nat.sub_add_eq]; ring
  obtain ⟨n1,n2⟩ := pairs O g0 w D H N (by omega) (hG N) (hQ (w+H))
  have zs (h : ℕ) : En n w (fun W => pth (Z h) w W^2) ≤ (∑ j ∈ range w, γ (w-1-j+h)^2)/4 := by
    refine (pth_var (g := fun j u => gp u (w+h-j-1)^2/4) hw (fun j hj u hu => ?_) fun j hj u hu => ?_).trans ?_
    · have := (one_step (row_pc hu) (w+h-j-1) (n-j-1)).2.1
      rw [show w+h-j-1+1 = w+h-j by omega] at this
      exact this
    · have := (one_step (row_pc hu) (w+h-j-1) (n-j-1)).2.2
      rw [show w+h-j-1+1 = w+h-j by omega,show n-j-1+1 = n-j by omega] at this
      exact this
    · rw [sum_div]
      refine sum_le_sum fun j hj => ?_
      have hj := mem_range.1 hj
      have := hg j hj (w-1-j+h) (by omega)
      rw [show w+h-j-1 = w-1-j+h by omega]
      refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right this (by norm_num))
      unfold En; rw [sum_div]; exact sum_congr rfl fun v _ => by ring
  have zz : En n w (fun W => nm s e fun h => pth (Z h) w W) ≤ √Q/2 := by
    refine (mean_sqrt (wq_nonneg n) (wq_sum hw) fun W _ => sum_nonneg fun h hh =>
      mul_nonneg (hs h hh) (sq_nonneg _)).trans ?_
    refine Real.sqrt_le_iff.2 ⟨by positivity,?_⟩
    have Q0 : 0 ≤ Q := le_trans (sum_nonneg fun a _ => by have := (O.pos a).le; positivity) (hQ 0)
    rw [div_pow,Real.sq_sqrt Q0]
    have sw : ∑ W ∈ row w, wq n w W*∑ h ∈ s, e h*pth (Z h) w W^2 =
        ∑ h ∈ s, e h*En n w fun W => pth (Z h) w W^2 := by
      unfold En
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun h _ => sum_congr rfl fun W _ => by ring
    rw [sw]
    refine (sum_le_sum fun h hh => mul_le_mul_of_nonneg_left (zs h) (hs h hh)).trans ?_
    have e1 : ∑ h ∈ s, e h*((∑ j ∈ range w, γ (w-1-j+h)^2)/4) =
        (∑ r ∈ range w, ∑ h ∈ s, e h*γ (r+h)^2)/4 := by
      rw [← sum_range_reflect (fun r => ∑ h ∈ s, e h*γ (r+h)^2),sum_comm,sum_div]
      refine sum_congr rfl fun h _ => ?_
      rw [← mul_sum]; ring
    rw [e1]
    norm_num
    linarith
  have rr : En n w (fun W => nm s e fun h => pth (R h) w W) ≤ √G*√Q/2 := by
    have pt : ∀ W ∈ row w, nm s e (fun h => pth (R h) w W) ≤ pth (fun j u _ => X j u/8*B j u) w W := by
      intro W hW
      refine (pth_nm hs R w W).trans (pth_mono (fun j hj u hu _ => ?_) hW)
      have X0 : 0 ≤ X j u/8 := div_nonneg (sum_nonneg fun i _ => gp_nonneg u i) (by norm_num)
      rw [← nm_const X0]
      refine nm_mono hs fun h hh => ?_
      have hh := mem_Ico.1 hh
      have := (one_step (row_pc hu) (w+h-j-1) (n-j-1)).1
      refine this.trans ?_
      rw [abs_of_nonneg (mul_nonneg X0 (gp_nonneg _ _)),show w+h-j-1 = w-1-j+h by omega]
      exact mul_le_mul_of_nonneg_right (shr_far (row_pc hu) (by omega) (by omega) (by omega) (by omega))
        (gp_nonneg _ _)
    refine (En_mono pt).trans ?_
    rw [pth_mean (fun j u => X j u/8*B j u) hw]
    have each : ∀ j ∈ range w, En n j (fun u => X j u/8*B j u) ≤
        (∑ a ∈ Ico (w-1-j) N, γ a)*√(∑ h ∈ s, e h*γ (w-1-j+h)^2)/8 := by
      intro j hj
      have hj := mem_range.1 hj
      have wn := wq_nonneg (j := j) n
      have c := nm_cs (f := X j) (g := B j) wn
      have g1 (a : ℕ) (ha : w ≤ j+1+a) : nm (row j) (wq n j) (fun u => gp u a) ≤ γ a :=
        Real.sqrt_le_iff.2 ⟨g0 a,hg j hj a ha⟩
      have x : nm (row j) (wq n j) (X j) ≤ ∑ a ∈ Ico (w-1-j) N, γ a :=
        (nm_sum wn _ fun i u => gp u i).trans (sum_le_sum fun a ha => g1 a (by have := mem_Ico.1 ha; omega))
      have b : nm (row j) (wq n j) (B j) ≤ √(∑ h ∈ s, e h*γ (w-1-j+h)^2) := by
        refine Real.sqrt_le_sqrt ?_
        have : ∑ u ∈ row j, wq n j u*B j u^2 = ∑ h ∈ s, e h*En n j fun u => gp u (w-1-j+h)^2 := by
          unfold En
          simp only [B,nm_sq hs,mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun h _ => sum_congr rfl fun W _ => by ring
        rw [this]
        exact sum_le_sum fun h hh => mul_le_mul_of_nonneg_left (hg j hj _ (by omega)) (hs h hh)
      have e1 : En n j (fun u => X j u/8*B j u) = (∑ u ∈ row j, wq n j u*(X j u*B j u))/8 := by
        unfold En; rw [sum_div]; exact sum_congr rfl fun v _ => by ring
      rw [e1]
      exact div_le_div_of_nonneg_right (c.trans (mul_le_mul x b nm_nonneg (sum_nonneg fun a _ => g0 a)))
        (by norm_num)
    refine (sum_le_sum each).trans ?_
    rw [← sum_div,sum_range_reflect (fun r => (∑ a ∈ Ico r N, γ a)*√(∑ h ∈ s, e h*γ (r+h)^2))]
    linarith
  have tot : En n w (fun W => √(∑ h ∈ Ico D H, e h*(F h W-M (w+h))^2)) ≤
      En n w (fun W => (nm s e fun h => pth (Z h) w W)+nm s e fun h => pth (R h) w W) := by
    refine En_mono fun W hW => ?_
    refine le_trans (le_of_eq ?_) (nm_add hs)
    unfold nm
    exact congrArg _ (sum_congr rfl fun h _ => by rw [id W hW h])
  rw [En_add] at tot
  linarith

end Kol.Tr
