import RgFour
import RgRate

/-!
# structure/decoding-group-random-elements, §8: Proposition 2(a), (b)

`Bl h k g` is the set of elements of G_{h+k+2} that act on level h+2 as g does, and `CE h k g` is the mean
over it: the mean given g_{h+2}, for the uniform law.
-/

namespace Kol.Rg
open Finset
open Kol.Fx

/-! ### The mean over a fibre and the tower property -/

/-- p acts on the first j digits as q does. -/
def Lw {n : ℕ} (j : ℕ) (q p : Pn n) : Prop := ∀ z (i : Fin n), i.val < j → p z i = q z i
/-- The elements of G_{h+k+2} that act on level h+2 as g does. -/
noncomputable def Bl (h k : ℕ) (g : GS.G) : Finset (Pn (h+k+2)) := by
  classical exact univ.filter fun p => p ∈ Ga (h+k+2) ∧ Lw (h+2) (lev (h+k+2) g) p
/-- **The mean given g_{h+2}** of a function of g_{h+k+2}. -/
noncomputable def CE (h k : ℕ) (g : GS.G) (F : Pn (h+k+2) → ℝ) : ℝ := (∑ p ∈ Bl h k g, F p)/#(Bl h k g)

lemma mem_Bl {h k : ℕ} {g : GS.G} {p : Pn (h+k+2)} :
    p ∈ Bl h k g ↔ p ∈ Ga (h+k+2) ∧ Lw (h+2) (lev (h+k+2) g) p := by
  classical
  rw [Bl,mem_filter,and_iff_right (mem_univ _)]
lemma self_Bl (h k : ℕ) (g : GS.G) : lev (h+k+2) g ∈ Bl h k g := mem_Bl.2 ⟨lev_Ga _ g,fun _ _ _ => rfl⟩
lemma Bl_pos (h k : ℕ) (g : GS.G) : (0:ℝ) < #(Bl h k g) := by exact_mod_cast card_pos.2 ⟨_,self_Bl h k g⟩
lemma Bl_zero (h : ℕ) (g : GS.G) : Bl h 0 g = {lev (h+2) g} := by
  ext p
  rw [mem_Bl,mem_singleton]
  constructor
  · exact fun a => Equiv.ext fun z => funext fun i => a.2 z i i.isLt
  · rintro rfl; exact ⟨lev_Ga _ g,fun _ _ _ => rfl⟩

open Classical in
/-- An element of G with the given action. -/
noncomputable def upG {n : ℕ} (p : Pn n) : GS.G := if h : p ∈ (lev n).range then h.choose else 1
lemma lev_upG {n : ℕ} {p : Pn n} (h : p ∈ Ga n) : lev n (upG p) = p := by
  have h' : p ∈ (lev n).range := lev_range n ▸ h
  rw [upG,dite_eq_left h']; exact h'.choose_spec

/-- The first n digits of the image. -/
lemma lev_init {n : ℕ} (g : GS.G) (z : St (n+1)) (i : Fin n) :
    lev (n+1) g z i.castSucc = lev n g (fun i => z i.castSucc) i := by
  obtain ⟨u,c,rfl⟩ := sn_eta z
  obtain ⟨d,e⟩ := lev_sn g u c
  have k : ∀ (u : St n) c, (fun i : Fin n => sn u c i.castSucc) = u := fun u c =>
    funext fun i => Fin.snoc_castSucc (α := fun _ => Bool) _ _ _
  rw [e,k]; exact congrFun (k _ _) i

lemma mem_Fib {n : ℕ} {g g' : GS.G} : lev (n+1) g' ∈ Fib (lev (n+1) g) ↔ lev n g' = lev n g := by
  classical
  rw [Fib,mem_filter,and_iff_right (mem_univ _)]
  constructor
  · rintro ⟨_,a⟩
    refine Equiv.ext fun u => funext fun i => ?_
    have := congrFun (a (sn u false)) i
    simp only [lev_init] at this
    have k : (fun i : Fin n => sn u false i.castSucc) = u :=
      funext fun i => Fin.snoc_castSucc (α := fun _ => Bool) _ _ _
    rwa [k] at this
  · intro e
    refine ⟨lev_Ga _ g',fun z => funext fun i => ?_⟩
    simp only [lev_init]; rw [e]

/-- The mean over the elements of level n+1 above a given element of level n. -/
noncomputable def Nx {n : ℕ} (F : Pn (n+1) → ℝ) (q : Pn n) : ℝ :=
  (∑ p ∈ Fib (lev (n+1) (upG q)), F p)/#(Ker n)
lemma card_Fib {n : ℕ} (g : GS.G) : (#(Fib (lev (n+1) g)):ℝ) = #(Ker n) := by
  have := fib_sum (lev_Ga (n+1) g) fun _ => 1
  simpa using this
lemma Ker_pos' (n : ℕ) : (0:ℝ) < #(Ker n) := by
  rw [← card_Fib (n := n) 1]
  exact_mod_cast card_pos.2 ⟨_,mem_Fib.2 rfl⟩

/-- Sums over a set of level n+1 that is a union of fibres. -/
lemma fibre_sum {n : ℕ} (A : Finset (Pn n)) (B : Finset (Pn (n+1))) (hA : ∀ q ∈ A, q ∈ Ga n)
    (hB : ∀ g : GS.G, lev (n+1) g ∈ B ↔ lev n g ∈ A) (hB' : ∀ p ∈ B, p ∈ Ga (n+1)) (F : Pn (n+1) → ℝ) :
    ∑ p ∈ B, F p = #(Ker n)*∑ q ∈ A, Nx F q := by
  classical
  have e : B = A.biUnion fun q => Fib (lev (n+1) (upG q)) := by
    ext p
    rw [mem_biUnion]
    constructor
    · intro hp
      obtain ⟨g,rfl⟩ : p ∈ (lev (n+1)).range := lev_range (n+1) ▸ hB' p hp
      have := (hB g).1 hp
      exact ⟨_,this,mem_Fib.2 (lev_upG (hA _ this)).symm⟩
    · rintro ⟨q,hq,hp⟩
      have pG : p ∈ Ga (n+1) := ((mem_filter.1 hp).2).1
      obtain ⟨g,rfl⟩ : p ∈ (lev (n+1)).range := lev_range (n+1) ▸ pG
      refine (hB g).2 ?_
      rw [mem_Fib.1 hp,lev_upG (hA q hq)]; exact hq
  rw [e,sum_biUnion,mul_sum]
  · refine sum_congr rfl fun q _ => ?_
    rw [Nx,mul_div_cancel₀ _ (Ker_pos' n).ne']
  · intro q hq r hr ne
    refine disjoint_left.2 fun p hp hp' => ne ?_
    have pG : p ∈ Ga (n+1) := ((mem_filter.1 hp).2).1
    obtain ⟨g,rfl⟩ : p ∈ (lev (n+1)).range := lev_range (n+1) ▸ pG
    rw [← lev_upG (hA q hq),← lev_upG (hA r hr),← mem_Fib.1 hp,← mem_Fib.1 hp']
lemma Nx_one {n : ℕ} (q : Pn n) : Nx (fun _ => 1) q = 1 := by
  rw [Nx,sum_const,nsmul_eq_mul,mul_one,card_Fib,div_self (Ker_pos' n).ne']
lemma fibre_mean {n : ℕ} (A : Finset (Pn n)) (B : Finset (Pn (n+1))) (hA : ∀ q ∈ A, q ∈ Ga n)
    (hB : ∀ g : GS.G, lev (n+1) g ∈ B ↔ lev n g ∈ A) (hB' : ∀ p ∈ B, p ∈ Ga (n+1)) (F : Pn (n+1) → ℝ) :
    (∑ p ∈ B, F p)/#B = (∑ q ∈ A, Nx F q)/#A := by
  have c := fibre_sum A B hA hB hB' fun _ => 1
  simp only [Nx_one,sum_const,nsmul_eq_mul,mul_one] at c
  rw [c,fibre_sum A B hA hB hB' F,mul_div_mul_left _ _ (Ker_pos' n).ne']

/-- **Tower property.** -/
lemma CE_succ (h k : ℕ) (g : GS.G) (F : Pn (h+(k+1)+2) → ℝ) :
    CE h (k+1) g F = CE h k g (Nx (n := h+k+2) F) := by
  refine fibre_mean (n := h+k+2) (Bl h k g) (Bl h (k+1) g) (fun q hq => (mem_Bl.1 hq).1) (fun g' => ?_)
    (fun p hp => (mem_Bl.1 hp).1) F
  rw [mem_Bl,mem_Bl]
  constructor
  · rintro ⟨_,b⟩
    refine ⟨lev_Ga _ g',fun u i l => ?_⟩
    have := b (sn u false) i.castSucc l
    have k' : (fun i : Fin (h+k+2) => sn u false i.castSucc) = u :=
      funext fun i => Fin.snoc_castSucc (α := fun _ => Bool) _ _ _
    have e1 := lev_init (n := h+k+2) g' (sn u false) i
    have e2 := lev_init (n := h+k+2) g (sn u false) i
    rw [k'] at e1 e2
    exact e1.symm.trans (this.trans e2)
  · rintro ⟨_,b⟩
    refine ⟨lev_Ga _ g',fun z i l => ?_⟩
    have li : i.val < h+k+2 := by omega
    have e1 := lev_init (n := h+k+2) g' z ⟨i.val,li⟩
    have e2 := lev_init (n := h+k+2) g z ⟨i.val,li⟩
    exact e1.trans ((b _ ⟨i.val,li⟩ l).trans e2.symm)
lemma Ex_succ (n : ℕ) (F : Pn (n+1) → ℝ) : Ex (n+1) F = Ex n (Nx F) := by
  refine fibre_mean (Gf n) (Gf (n+1)) (fun q hq => mem_Gf.1 hq) (fun g => ?_) (fun p hp => mem_Gf.1 hp) F
  exact ⟨fun _ => mem_Gf.2 (lev_Ga n g),fun _ => mem_Gf.2 (lev_Ga (n+1) g)⟩
/-- The uniform mean is the mean of the means given g_{h+2}. -/
lemma Ex_CE (h : ℕ) : ∀ (k : ℕ) (F : Pn (h+k+2) → ℝ), Ex (h+k+2) F = Ex (h+2) fun q => CE h k (upG q) F
  | 0, F => Ex_congr fun q hq => by
      rw [CE,Bl_zero,sum_singleton,card_singleton,Nat.cast_one,div_one]
      exact congrArg F (lev_upG hq).symm
  | k+1, F => by
      refine (Ex_succ (h+k+2) F).trans ((Ex_CE h k _).trans (Ex_congr fun q _ => ?_))
      exact (CE_succ h k _ F).symm

lemma CE_congr {h k : ℕ} {g : GS.G} {F F' : Pn (h+k+2) → ℝ} (H : ∀ p ∈ Bl h k g, F p = F' p) :
    CE h k g F = CE h k g F' := by rw [CE,CE,sum_congr rfl H]
lemma CE_mono {h k : ℕ} {g : GS.G} {F F' : Pn (h+k+2) → ℝ} (H : ∀ p ∈ Bl h k g, F p ≤ F' p) :
    CE h k g F ≤ CE h k g F' := div_le_div_of_nonneg_right (sum_le_sum H) (Bl_pos h k g).le
lemma CE_add (h k : ℕ) (g : GS.G) (F F' : Pn (h+k+2) → ℝ) :
    CE h k g (fun p => F p+F' p) = CE h k g F+CE h k g F' := by rw [CE,sum_add_distrib,add_div]; rfl
lemma CE_mul (h k : ℕ) (g : GS.G) (c : ℝ) (F : Pn (h+k+2) → ℝ) :
    CE h k g (fun p => c*F p) = c*CE h k g F := by rw [CE,← mul_sum,mul_div_assoc]; rfl
lemma CE_const (h k : ℕ) (g : GS.G) (c : ℝ) : CE h k g (fun _ => c) = c := by
  rw [CE,sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ (Bl_pos h k g).ne']

/-! ### Proposition 2(a) -/

/-- **Z_j = F_j/4**, at level n. -/
noncomputable def Zz (n : ℕ) (p : Pn n) : ℝ := (fx n p:ℝ)/4
lemma mom {α : Type} (L : (α → ℝ) → ℝ) (ad : ∀ F F', L (fun p => F p+F' p) = L F+L F')
    (mu : ∀ (c : ℝ) F, L (fun p => c*F p) = c*L F) (co : ∀ c : ℝ, L (fun _ => c) = c) (D : α → ℝ) (y t : ℝ)
    (m1 : L D = 0) (m2 : L (fun p => D p^2) = y) (m3 : L (fun p => D p^3) = 0)
    (m4 : L (fun p => D p^4) ≤ 3*y^2+4*y) :
    L (fun p => t+D p) = t ∧ L (fun p => (t+D p)^2) = t^2+y ∧ L (fun p => (t+D p)^3) = t^3+3*t*y ∧
    L (fun p => (t+D p)^4) ≤ t^4+6*t^2*y+3*y^2+4*y := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [ad,co,m1,add_zero]
  · rw [show (fun p => (t+D p)^2) = fun p => t^2+(2*t*D p+D p^2) from funext fun p => by ring,
      ad,ad,co,mu,m1,m2]; ring
  · rw [show (fun p => (t+D p)^3) = fun p => t^3+(3*t^2*D p+(3*t*D p^2+D p^3)) from
      funext fun p => by ring,ad,ad,ad,co,mu,mu,m1,m2,m3]; ring
  · rw [show (fun p => (t+D p)^4) = fun p => t^4+(4*t^3*D p+(6*t^2*D p^2+(4*t*D p^3+D p^4))) from
      funext fun p => by ring,ad,ad,ad,ad,co,mu,mu,mu,m1,m2,m3]
    linarith
/-- One step with powers upG to four. -/
lemma Nx_pow (m : ℕ) {q : Pn (m+2)} (hq : q ∈ Ga (m+2)) (z : ℝ) :
    Nx (fun p => Zz (m+3) p-z) q = Zz (m+2) q-z ∧
    Nx (fun p => (Zz (m+3) p-z)^2) q = (Zz (m+2) q-z)^2+Zz (m+2) q ∧
    Nx (fun p => (Zz (m+3) p-z)^3) q = (Zz (m+2) q-z)^3+3*(Zz (m+2) q-z)*Zz (m+2) q ∧
    Nx (fun p => (Zz (m+3) p-z)^4) q ≤ (Zz (m+2) q-z)^4+6*(Zz (m+2) q-z)^2*Zz (m+2) q+
      3*Zz (m+2) q^2+4*Zz (m+2) q := by
  obtain ⟨g,hg⟩ : ∃ g, g = upG q := ⟨_,rfl⟩
  have e : lev (m+2) g = q := hg ▸ lev_upG hq
  have c : ∀ F : Pn (m+3) → ℝ, Nx F q = Cm m g F := fun F => by rw [Nx,Cm,card_Fib,hg]
  obtain ⟨m1,m2,m3⟩ := theorem_I_moments m g
  have m4 := step_four m g
  rw [e] at m1 m2 m3 m4
  have d : ∀ p, Zz (m+3) p-z = (Zz (m+2) q-z)+((fx (m+3) p:ℝ)-fx (m+2) q)/4 := fun p => by
    unfold Zz; ring
  simp only [c,d]
  refine mom (Cm m g) (fun F F' => ?_) (fun c F => ?_) (fun c => ?_) _ (Zz (m+2) q) _ m1 m2 m3 m4
  · rw [Cm,sum_add_distrib,add_div]; rfl
  · rw [Cm,← mul_sum,mul_div_assoc]; rfl
  · rw [Cm,sum_const,nsmul_eq_mul,card_Fib,mul_div_cancel_left₀ _ (Ker_pos' _).ne']

/-- **Proposition 2(a)**: the first four moments of Δ = Z_{j+k} − Z_j given g_j, with j = h + 2. -/
theorem prop_two_a (h : ℕ) (g : GS.G) (k : ℕ) :
    let z := Zz (h+2) (lev (h+2) g)
    CE h k g (fun p => Zz (h+k+2) p-z) = 0 ∧ CE h k g (fun p => (Zz (h+k+2) p-z)^2) = k*z ∧
    CE h k g (fun p => (Zz (h+k+2) p-z)^3) = 3/2*k*(k-1)*z ∧
    CE h k g (fun p => (Zz (h+k+2) p-z)^4) ≤ 3*(k:ℝ)^2*z^2+4*(k:ℝ)^3*z := by
  intro z
  have z0 : 0 ≤ z := div_nonneg (Nat.cast_nonneg _) (by norm_num)
  induction k with
  | zero =>
    have : ∀ F : Pn (h+0+2) → ℝ, CE h 0 g F = F (lev (h+2) g) := fun F => by
      rw [CE,Bl_zero,sum_singleton,card_singleton,Nat.cast_one,div_one]
    simp only [this]
    have e : Zz (h+0+2) (lev (h+2) g)-z = 0 := sub_self _
    rw [e]; norm_num
  | succ k ih =>
    obtain ⟨m1,m2,m3,m4⟩ := ih
    have G : ∀ q ∈ Bl h k g, q ∈ Ga (h+k+2) := fun q hq => (mem_Bl.1 hq).1
    let D : Pn (h+k+2) → ℝ := fun q => Zz (h+k+2) q-z
    have y : ∀ q, Zz (h+k+2) q = z+D q := fun q => (add_sub_cancel _ _).symm
    change CE h k g D = 0 at m1
    change CE h k g (fun p => D p^2) = _ at m2
    change CE h k g (fun p => D p^3) = _ at m3
    change CE h k g (fun p => D p^4) ≤ _ at m4
    rw [CE_succ,CE_succ,CE_succ,CE_succ]
    have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
    push_cast
    refine ⟨?_,?_,?_,?_⟩
    · exact (CE_congr fun q hq => (Nx_pow (h+k) (G q hq) z).1).trans m1
    · refine (CE_congr fun q hq => (Nx_pow (h+k) (G q hq) z).2.1).trans ?_
      rw [show (fun q => (Zz (h+k+2) q-z)^2+Zz (h+k+2) q) = fun q => D q^2+(z+D q) from
        funext fun q => by rw [← y],CE_add,CE_add,CE_const,m1,m2]; ring
    · refine (CE_congr fun q hq => (Nx_pow (h+k) (G q hq) z).2.2.1).trans ?_
      rw [show (fun q => (Zz (h+k+2) q-z)^3+3*(Zz (h+k+2) q-z)*Zz (h+k+2) q) =
        fun q => D q^3+(3*z*D q+3*D q^2) from funext fun q => by rw [y q]; ring,
        CE_add,CE_add,CE_mul,CE_mul,m1,m2,m3]; ring
    · refine (CE_mono fun q hq => (Nx_pow (h+k) (G q hq) z).2.2.2).trans ?_
      rw [show (fun q => (Zz (h+k+2) q-z)^4+6*(Zz (h+k+2) q-z)^2*Zz (h+k+2) q+3*Zz (h+k+2) q^2+
        4*Zz (h+k+2) q) = fun q => D q^4+(6*D q^3+((6*z+3)*D q^2+((6*z+4)*D q+(3*z^2+4*z)))) from
        funext fun q => by rw [y q]; ring,CE_add,CE_add,CE_add,CE_add,CE_mul,CE_mul,CE_mul,CE_const,m1,m2,m3]
      have a := mul_nonneg k0 (sq_nonneg z)
      have b := mul_nonneg k0 z0
      have c := mul_nonneg (mul_nonneg k0 k0) z0
      nlinarith

/-! ### Proposition 2(b) -/

/-- The survival probability as a mean. -/
lemma sv_Ex (n : ℕ) : sv n = Ex n fun g => if 0 < fx n g then 1 else 0 :=
  Ex_congr fun g _ => by rw [wf_zero]

/-- **Proposition 2(b)**: Pr(F_n > 0) ≥ 1/(4(n−1)) for n ≥ 2. -/
theorem prop_two_b {n : ℕ} (hn : 2 ≤ n) : 1/(4*((n:ℝ)-1)) ≤ sv n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  have a := mean_F (m+1)
  have b := mean_F2 m
  have m0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  let l : ℝ := 1/(4*((m:ℝ)+1))
  have hl : l*(4*((m:ℝ)+1)) = 1 := one_div_mul_cancel (by positivity)
  have p : 0 ≤ Ex (m+2) fun g => (l*(fx (m+2) g:ℝ)-if 0 < fx (m+2) g then 1 else 0)^2 :=
    Ex_nonneg fun g _ => sq_nonneg _
  rw [show (fun g : Pn (m+2) => (l*(fx (m+2) g:ℝ)-if 0 < fx (m+2) g then 1 else 0)^2) = fun g =>
    l^2*(fx (m+2) g:ℝ)^2+((-2*l)*(fx (m+2) g:ℝ)+if 0 < fx (m+2) g then 1 else 0) from funext fun g => by
      by_cases h : 0 < fx (m+2) g
      · simp only [ite_eq_left h]; ring
      · have : fx (m+2) g = 0 := by omega
        simp [this],Ex_add,Ex_add,Ex_mul,Ex_mul,← sv_Ex,b] at p
  have a' : Ex (m+2) (fun g => (fx (m+2) g:ℝ)) = 1 := a
  rw [a'] at p
  have e : 1/(4*(((m+2:ℕ):ℝ)-1)) = l := by simp only [l]; push_cast; congr 2; ring
  rw [e]
  nlinarith

/-! ### Proposition 2(c) -/

lemma lev_drop {n : ℕ} {g g' : GS.G} (e : lev (n+1) g' = lev (n+1) g) : lev n g' = lev n g :=
  mem_Fib.1 (e ▸ mem_Fib.2 rfl)
lemma lev_le {i n : ℕ} (h : i ≤ n) {g g' : GS.G} (e : lev n g' = lev n g) : lev i g' = lev i g := by
  induction n, h using Nat.le_induction with
  | base => exact e
  | succ n _ ih => exact ih (lev_drop e)
/-- **F_i as a function of g_n**, for i ≤ n. -/
noncomputable def Fi (i : ℕ) {n : ℕ} (p : Pn n) : ℝ := fx i (lev i (upG p))
lemma Fi_lev {i n : ℕ} (h : i ≤ n) (g : GS.G) : Fi i (lev n g) = fx i (lev i g) := by
  rw [Fi,lev_le h (lev_upG (lev_Ga n g))]
/-- The first i levels of a uniform element of G_n are uniform. -/
lemma Ex_low {i n : ℕ} (h : i ≤ n) (F : Pn i → ℝ) : Ex n (fun p => F (lev i (upG p))) = Ex i F := by
  classical
  induction n, h using Nat.le_induction with
  | base => exact Ex_congr fun p hp => congrArg F (lev_upG hp)
  | succ n l ih =>
    rw [Ex_succ,← ih]
    refine Ex_congr fun q hq => ?_
    have : ∀ p ∈ Fib (lev (n+1) (upG q)), F (lev i (upG p)) = F (lev i (upG q)) := fun p hp => by
      have pG : p ∈ Ga (n+1) := ((mem_filter.1 hp).2).1
      refine congrArg F (lev_le l (mem_Fib.1 ?_))
      rw [lev_upG pG]; exact hp
    rw [Nx,sum_congr rfl this,sum_const,nsmul_eq_mul,card_Fib,mul_div_cancel_left₀ _ (Ker_pos' n).ne']

/-- **The mean under the survivor law** at level n: given F_n > 0. -/
noncomputable def Es' (n : ℕ) (W : Pn n → ℝ) : ℝ := Ex n (fun p => if 0 < fx n p then W p else 0)/sv n

lemma four_uniform {n h k : ℕ} (l : h+k+2 ≤ n) :
    Ex n (fun p => (Fi (h+k+2) p-Fi (h+2) p)^4) ≤ 256*(n*(k:ℝ)^2) := by
  have e : Ex n (fun p => (Fi (h+k+2) p-Fi (h+2) p)^4) =
      Ex (h+k+2) fun q => (Fi (h+k+2) q-Fi (h+2) q)^4 := by
    rw [← Ex_low l]
    refine Ex_congr fun p _ => ?_
    rw [Fi_lev le_rfl,Fi_lev (by omega : h+2 ≤ h+k+2)]; rfl
  rw [e,Ex_CE]
  have a : ∀ q ∈ Ga (h+2), CE h k (upG q) (fun q => (Fi (h+k+2) q-Fi (h+2) q)^4) ≤
      256*(3*(k:ℝ)^2)*(Zz (h+2) q)^2+256*(4*(k:ℝ)^3)*Zz (h+2) q := fun q hq => by
    have c := (prop_two_a h (upG q) k).2.2.2
    rw [show CE h k (upG q) (fun q => (Fi (h+k+2) q-Fi (h+2) q)^4) =
      CE h k (upG q) fun p => 256*(Zz (h+k+2) p-Zz (h+2) (lev (h+2) (upG q)))^4 from CE_congr fun p hp => by
        obtain ⟨pG,pl⟩ := mem_Bl.1 hp
        obtain ⟨g,rfl⟩ : p ∈ (lev (h+k+2)).range := lev_range (h+k+2) ▸ pG
        have low : lev (h+2) g = lev (h+2) (upG q) := by
          have := self_Bl h k g
          refine Equiv.ext fun z => funext fun i => ?_
          have st : ∀ (g : GS.G) (j : ℕ) (z : St (h+2+j)) (i : ℕ) (hi : i < h+2),
              lev (h+2+j) g z ⟨i,by omega⟩ = lev (h+2) g (fun i => z ⟨i,by omega⟩) ⟨i,hi⟩ := fun g j => by
            induction j with
            | zero => exact fun z i hi => rfl
            | succ j ih =>
              intro z i hi
              exact (lev_init (n := h+2+j) g z ⟨i,by omega⟩).trans (ih _ i hi)
          have co : ∀ (n m : ℕ) (e : n = m) (g : GS.G) (z : St n) (i : ℕ) (hi : i < n),
              lev n g z ⟨i,hi⟩ = lev m g (fun i => z ⟨i,by omega⟩) ⟨i,e ▸ hi⟩ := by
            rintro n _ rfl g z i hi; rfl
          let w : St (h+k+2) := fun j => if t : j.val < h+2 then z ⟨j,t⟩ else false
          have hw : ∀ g : GS.G, lev (h+k+2) g w ⟨i,by omega⟩ = lev (h+2) g z i := fun g => by
            rw [co (h+k+2) (h+2+k) (by omega),st g k _ i i.isLt]
            have wz : (fun j : Fin (h+2) => w ⟨j.val,by omega⟩) = z := funext fun j => by
              simp only [w]
              rw [dite_eq_left j.isLt]
            exact congrFun (congrArg (lev (h+2) g) wz) i
          rw [← hw g,← hw (upG q)]
          exact pl w ⟨i,by omega⟩ i.isLt
        rw [Fi_lev le_rfl,Fi_lev (by omega : h+2 ≤ h+k+2),low]
        unfold Zz; ring,CE_mul]
    rw [lev_upG hq] at c ⊢
    linarith
  refine (Ex_mono a).trans ?_
  have m1 : Ex (h+2) (Zz (h+2)) = 1/4 := by
    have : Ex (h+2) (fun g => (fx (h+2) g:ℝ)) = 1 := mean_F (h+1)
    rw [show Zz (h+2) = fun g => 1/4*(fx (h+2) g:ℝ) from funext fun g => by unfold Zz; ring,Ex_mul,this]
    norm_num
  have m2 : Ex (h+2) (fun g => Zz (h+2) g^2) = ((h:ℝ)+1)/4 := by
    rw [show (fun g => Zz (h+2) g^2) = fun g => 1/16*(fx (h+2) g:ℝ)^2 from
      funext fun g => by unfold Zz; ring,Ex_mul,mean_F2]
    ring
  rw [Ex_add,Ex_mul,Ex_mul,m1,m2]
  have ln : (h:ℝ)+k+2 ≤ n := by exact_mod_cast l
  have h0 : (0:ℝ) ≤ h := Nat.cast_nonneg h
  have := mul_le_mul_of_nonneg_right (show (3/4)*((h:ℝ)+1)+k ≤ n by linarith) (sq_nonneg (k:ℝ))
  linarith

/-- The survivors at level n survive at level i, and F_i ≤ 2^i. -/
lemma Fi_two {n i : ℕ} (hi : i ≤ 2) (l : i ≤ n) {p : Pn n} (hp : p ∈ Ga n) (s : 0 < fx n p) :
    1 ≤ Fi i p ∧ Fi i p ≤ 4 := by
  obtain ⟨g,rfl⟩ : p ∈ (lev n).range := lev_range n ▸ hp
  rw [Fi_lev l]
  have up1 : fx i (lev i g) ≤ 4 := by
    have : fx i (lev i g) ≤ ∑ _z : St i, 1 := sum_le_sum fun z _ => by split_ifs <;> omega
    rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,smul_eq_mul,mul_one] at this
    exact this.trans (Nat.pow_le_pow_right (by omega) hi)
  have fix : ∀ m, 0 < fx m (lev m g) ↔ ∃ z, lev m g z = z := fun m => by
    unfold fx
    rw [sum_pos_iff_of_nonneg fun _ _ => Nat.zero_le _]
    constructor
    · rintro ⟨z,_,h⟩
      by_contra q
      rw [ite_eq_right fun e => q ⟨z,e⟩] at h; exact lt_irrefl _ h
    · rintro ⟨z,h⟩; exact ⟨z,mem_univ _,by rw [ite_eq_left h]; exact zero_lt_one⟩
  have lo : 0 < fx i (lev i g) := by
    induction n, l using Nat.le_induction with
    | base => exact s
    | succ n _ ih =>
      refine ih (lev_Ga n g) ((fix n).2 ?_)
      obtain ⟨z,hz⟩ := (fix (n+1)).1 s
      exact ⟨fun i => z i.castSucc,funext fun i => by rw [← lev_init,hz]⟩
  exact ⟨by exact_mod_cast lo,by exact_mod_cast up1⟩

lemma Es'_mono {n : ℕ} {W W' : Pn n → ℝ} (H : ∀ p ∈ Ga n, 0 < fx n p → W p ≤ W' p) :
    Es' n W ≤ Es' n W' := by
  refine div_le_div_of_nonneg_right (Ex_mono fun p hp => ?_) (sv_nonneg n)
  by_cases h : 0 < fx n p
  · rw [ite_eq_left h,ite_eq_left h]; exact H p hp h
  · rw [ite_eq_right h,ite_eq_right h]
lemma Es'_const {n : ℕ} (hn : 2 ≤ n) (c : ℝ) : Es' n (fun _ => c) = c := by
  have p : 0 < sv n := by obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn; exact sv_pos m
  rw [Es',show (fun p : Pn n => if 0 < fx n p then c else 0) = fun p => c*if 0 < fx n p then 1 else 0 from
    funext fun p => by split_ifs <;> ring,Ex_mul,← sv_Ex,mul_div_cancel_right₀ _ p.ne']
lemma Es'_add (n : ℕ) (W W' : Pn n → ℝ) : Es' n (fun p => W p+W' p) = Es' n W+Es' n W' := by
  rw [Es',show (fun p : Pn n => if 0 < fx n p then W p+W' p else 0) = fun p =>
    (if 0 < fx n p then W p else 0)+if 0 < fx n p then W' p else 0 from
    funext fun p => by split_ifs <;> ring,Ex_add,add_div]; rfl
lemma Es'_mul (n : ℕ) (c : ℝ) (W : Pn n → ℝ) : Es' n (fun p => c*W p) = c*Es' n W := by
  rw [Es',show (fun p : Pn n => if 0 < fx n p then c*W p else 0) = fun p =>
    c*if 0 < fx n p then W p else 0 from funext fun p => by split_ifs <;> ring,Ex_mul,mul_div_assoc]; rfl

/-- The case 2 ≤ i. -/
lemma four_high {n h k : ℕ} (l : h+k+2 ≤ n) :
    Es' n (fun p => (Fi (h+k+2) p/n-Fi (h+2) p/n)^4) ≤ 1024*((k:ℝ)/n)^2 := by
  have n2 : (2:ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have n0 : (0:ℝ) < n := by linarith
  have s := prop_two_b (by omega : 2 ≤ n)
  have s4 : 1/(4*(n:ℝ)) ≤ sv n := (one_div_le_one_div_of_le (by linarith) (by linarith)).trans s
  have sp : 0 < sv n := lt_of_lt_of_le (by positivity) s4
  rw [show (fun p : Pn n => (Fi (h+k+2) p/n-Fi (h+2) p/n)^4) = fun p =>
    (1/(n:ℝ)^4)*(Fi (h+k+2) p-Fi (h+2) p)^4 from funext fun p => by field_simp,Es'_mul]
  have a : Ex n (fun p => if 0 < fx n p then (Fi (h+k+2) p-Fi (h+2) p)^4 else 0) ≤ 256*(n*(k:ℝ)^2) := by
    refine (Ex_mono fun p _ => ?_).trans (four_uniform l)
    split_ifs
    · exact le_rfl
    · positivity
  have b : Es' n (fun p => (Fi (h+k+2) p-Fi (h+2) p)^4) ≤ 1024*(n:ℝ)^2*(k:ℝ)^2 := by
    rw [Es',div_le_iff₀ sp]
    refine a.trans ?_
    have := mul_le_mul_of_nonneg_left s4 (show 0 ≤ 1024*(n:ℝ)^2*(k:ℝ)^2 by positivity)
    refine le_trans (le_of_eq ?_) this
    field_simp; ring
  refine (mul_le_mul_of_nonneg_left b (by positivity)).trans (le_of_eq ?_)
  field_simp

/-- The case i < i' ≤ 2. -/
lemma four_low {n i j : ℕ} (hn : 2 ≤ n) (ij : i < j) (hj : j ≤ 2) :
    Es' n (fun p => (Fi j p/n-Fi i p/n)^4) ≤ 81/4*(((j:ℝ)-i)/n)^2 := by
  have n2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0:ℝ) < n := by linarith
  have d1 : (1:ℝ) ≤ (j:ℝ)-i := by
    have : (i:ℝ)+1 ≤ j := by exact_mod_cast ij
    linarith
  refine (Es'_mono (W' := fun _ => 81/(n:ℝ)^4) fun p hp s => ?_).trans ?_
  · obtain ⟨a,b⟩ := Fi_two (by omega : i ≤ 2) (by omega) hp s
    obtain ⟨c,d⟩ := Fi_two hj (by omega) hp s
    rw [← sub_div,div_pow]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have : (Fi j p-Fi i p)^2 ≤ 9 := by nlinarith
    nlinarith [sq_nonneg (Fi j p-Fi i p)]
  · rw [Es'_const hn,div_pow,div_le_iff₀ (by positivity)]
    have : 81/4*(((j:ℝ)-i)^2/(n:ℝ)^2)*(n:ℝ)^4 = 81/4*(((j:ℝ)-i)^2*(n:ℝ)^2) := by field_simp
    rw [this]
    have a : (1:ℝ) ≤ ((j:ℝ)-i)^2 := one_le_pow₀ d1
    have b : (4:ℝ) ≤ (n:ℝ)^2 := by nlinarith
    nlinarith [mul_le_mul a b (by norm_num) (by positivity)]

/-- **Proposition 2(c)**: under the survivor law, for n ≥ 2 and 0 ≤ i ≤ j ≤ n,
E|F_j/n − F_i/n|⁴ ≤ 2¹⁴((j − i)/n)². -/
theorem prop_two_c {n i j : ℕ} (hn : 2 ≤ n) (ij : i ≤ j) (jn : j ≤ n) :
    Es' n (fun p => (Fi j p/n-Fi i p/n)^4) ≤ 2^14*(((j:ℝ)-i)/n)^2 := by
  have sq := sq_nonneg (((j:ℝ)-i)/n)
  rcases Nat.lt_or_eq_of_le ij with ij | rfl
  swap
  · rw [show (fun p : Pn n => (Fi i p/n-Fi i p/n)^4) = fun _ => 0 from funext fun p => by ring,Es'_const hn]
    positivity
  by_cases hj : j ≤ 2
  · exact (four_low hn ij hj).trans (mul_le_mul_of_nonneg_right (by norm_num) sq)
  by_cases hi : 2 ≤ i
  · obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le' hi
    obtain ⟨k,rfl⟩ : ∃ k, j = h+k+2 := ⟨j-(h+2),by omega⟩
    refine (four_high jn).trans ?_
    rw [show ((h+k+2:ℕ):ℝ)-(h+2:ℕ) = k by push_cast; ring] at sq ⊢
    exact mul_le_mul_of_nonneg_right (by norm_num) sq
  · obtain ⟨k,rfl⟩ : ∃ k, j = 0+k+2 := ⟨j-2,by omega⟩
    have a := four_low hn (by omega : i < 2) le_rfl
    have b := four_high (n := n) (h := 0) (k := k) jn
    refine (Es'_mono (W' := fun p => 8*(Fi (0+k+2) p/n-Fi (0+2) p/n)^4+8*(Fi 2 p/n-Fi i p/n)^4)
      fun p _ _ => ?_).trans ?_
    · have key : ∀ a b : ℝ, (a+b)^4 ≤ 8*a^4+8*b^4 := fun a b => by
        nlinarith [sq_nonneg (a^2-b^2),sq_nonneg (a-b),sq_nonneg (a+b),
          mul_nonneg (sq_nonneg (a-b)) (sq_nonneg (a-b)),mul_nonneg (sq_nonneg (a-b)) (sq_nonneg (a+b)),
          mul_nonneg (sq_nonneg (a-b)) (sq_nonneg a),mul_nonneg (sq_nonneg (a-b)) (sq_nonneg b)]
      refine le_trans (le_of_eq ?_) (key _ _)
      congr 1; show _ = _-Fi 2 p/n+(Fi 2 p/n-Fi i p/n); ring
    rw [Es'_add,Es'_mul,Es'_mul]
    have n0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have i2 : (i:ℝ) ≤ 2 := by exact_mod_cast (by omega : i ≤ 2)
    have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have c1 : ((k:ℝ)/n)^2 ≤ (((0+k+2:ℕ):ℝ)/n-(i:ℝ)/n)^2 := by
      rw [← sub_div]
      refine pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right ?_ n0.le) 2
      push_cast; linarith
    have c2 : (((2:ℕ):ℝ)-i)^2/(n:ℝ)^2 ≤ (((0+k+2:ℕ):ℝ)/n-(i:ℝ)/n)^2 := by
      rw [← sub_div,← div_pow]
      refine pow_le_pow_left₀ (div_nonneg (by push_cast; linarith) n0.le)
        (div_le_div_of_nonneg_right ?_ n0.le) 2
      push_cast; linarith
    rw [div_pow] at a
    rw [sub_div]
    linarith [sq_nonneg (((0+k+2:ℕ):ℝ)/n-(i:ℝ)/n)]

#print axioms prop_two_a
#print axioms prop_two_b
#print axioms prop_two_c
end Kol.Rg
