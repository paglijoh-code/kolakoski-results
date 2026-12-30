import EvHaar
import EvWord
import RgBase
import AerCr

/-!
# structure/even-spreading, §1 (real rows) and Theorem 3(a)

The section of A at a string v is the product of the maps of the letters of the row W_n(1; v). Under
even spreading (E) the last k colours and the parities of the k rows above the last one behave, on
average over the depth, as 2k independent fair bits.
-/

namespace Kol.Ev
open Fx Finset Filter Topology
open Kol.Rg (Ga Gf Ex mem_Gf)
open Kol.Aer (av av_shift)
open DZ.Ray (R tl Agr cons)
open scoped Kol.Ca

/-! ### Real rows -/

lemma gA_app (U V : List Bool) : gA (U++V) = gA V*gA U := Subtype.ext (gw_app U V)
lemma gA_one (c : Bool) : gA [c] = eA c := Subtype.ext (gw_one c)
lemma gA_rep (n : ℕ) (c : Bool) : gA (List.replicate n c) = eA c^n := Subtype.ext (gw_rep n c)

lemma eA_sec (c a : Bool) : p (eA c) = true ∧ sc a (eA c) = eA a^val c := by
  have h := of_app (e := eA c) (e' := eA a^val c) (c := a) (b := !a) fun u => eg_cons c a u
  refine ⟨?_,h.2⟩
  have := h.1
  revert this
  cases a <;> cases p (eA c) <;> decide

/-- The product of the maps of a word changes the first colour if and only if the length is odd. -/
lemma p_gA (V : List Bool) : p (gA V) = pb V := by
  induction V with
  | nil => rfl
  | cons c V ih =>
    rw [gA_cons,p_mul,ih,(eA_sec c c).1,show c::V = [c]++V from rfl,pb_app,Bool.xor_comm]
    simp [pb]

lemma sc_gA (c : Bool) (V : List Bool) : sc c (gA V) = gA (E c V) := by
  induction V generalizing c with
  | nil => exact sc_one c
  | cons a V ih =>
    rw [gA_cons,sc_mul,(eA_sec a c).1,(eA_sec a c).2,ih,E,gA_app,gA_rep,Bool.xor_true]

/-- **Real rows**: the section at v of the product of a word w is the product of the word
W_n(w; v). -/
theorem sv_gA (v : List Bool) (w : List Bool) : sv v (gA w) = gA (Wf w v) := by
  induction v generalizing w with
  | nil => rfl
  | cons c v ih => rw [sv,sc_gA,ih]; rfl

/-- A|_v changes the first colour if and only if the length of W_n(1; v) is odd. -/
theorem p_row (v : List Bool) : p (sv v (eA false)) = pb (W false v) := by
  rw [← gA_one,sv_gA,p_gA]; rfl

/-- The digit number j is changed by p of the section at the first j digits. -/
lemma digit_at (j : ℕ) (e : Au) (x : R) : e.1 x j = (x j ^^ p (sv (ρ j x) e)) := by
  induction j generalizing e x with
  | zero => exact p_app e x
  | succ j ih =>
    obtain ⟨c,y,rfl⟩ : ∃ c y, x = DZ.Ray.cons c y := ⟨x 0,tl x,by funext k; cases k <;> rfl⟩
    rw [app,pre_cons' j c y]
    exact ih _ y

lemma digit_act {k : ℕ} (e : Au) (z : St k) (j : Fin k) :
    act k e z j = (z j ^^ p (sv ((List.ofFn z).take j) e)) := by
  have h : ρ j (ex z) = (List.ofFn z).take j := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    have : i < k := by simp at h1; omega
    simp [DZ.Ray.pre,ex,this]
  have t : act k e z = rs k (e.1 (ex z)) := by rw [← act_rs,rs_ex]
  rw [t]
  show e.1 (ex z) j = _
  rw [digit_at,h]
  congr 1
  exact dite_eq_left j.2

/-! ### Transitivity -/

lemma act_Ga {k : ℕ} {e : Au} (h : e ∈ Gb) : act k e ∈ Ga k := by
  obtain ⟨g,hg⟩ := h k
  have : act k e = act k (ga g) := Equiv.ext fun z => by
    rw [← rs_ex z,act_rs,act_rs]; exact rs_agr.2 (hg _)
  rw [this]
  have : ∀ e : Equiv.Perm R, e ∈ GG → ∀ he : e ∈ Au, act k ⟨e,he⟩ ∈ Ga k := fun e h => by
    induction h using Subgroup.closure_induction with
    | mem g hg =>
      intro _
      rcases hg with ⟨c,rfl⟩
      cases c
      · exact Gp.a_mem
      · exact Gp.b_mem
    | one => intro _; exact (map_one (act k)).symm ▸ one_mem _
    | mul g h hg hh a b =>
      intro _
      have := mul_mem (a (GG_le hg)) (b (GG_le hh))
      rwa [← map_mul] at this
    | inv g hg a =>
      intro _
      have := inv_mem (a (GG_le hg))
      rwa [← map_inv] at this
  exact this _ (ac_GG g) _

lemma eA_Gb (c : Bool) : eA c ∈ Gb := GG_Gb (eg_GG c)

/-- G_k is transitive on the strings of length k. -/
lemma trans_Ga (k : ℕ) (z w : St k) : ∃ g ∈ Ga k, g z = w := by
  cases k with
  | zero => exact ⟨1,one_mem _,Subsingleton.elim _ _⟩
  | succ n =>
    have r : ∀ z : St (n+1), ex z 0 = z 0 := fun z => dite_eq_left (Nat.succ_pos n)
    have go : ∀ z : St (n+1), z 0 = w 0 → ∃ g ∈ Ga (n+1), g z = w := fun z h => by
      obtain ⟨g,hg,a⟩ := tran n (ex z) (ex w) (by rw [r,r]; exact h)
      have hG : g ∈ GG := by
        refine (Subgroup.closure_le GG).2 ?_ hg
        rintro _ (rfl | rfl)
        · exact mul_mem (inv_mem (eg_GG _)) (eg_GG _)
        · exact mul_mem (eg_GG _) (inv_mem (eg_GG _))
      refine ⟨_,act_Ga (k := n+1) (GG_Gb (e := ⟨g,GG_le hG⟩) hG),?_⟩
      rw [← rs_ex z,act_rs,← rs_ex w]
      exact rs_agr.2 a
    by_cases h : z 0 = w 0
    · exact go z h
    · obtain ⟨g,hg,e⟩ := go (act (n+1) (eA false) z) (by
        rw [act_zero]; revert h; cases z 0 <;> cases w 0 <;> decide)
      exact ⟨g*act (n+1) (eA false),mul_mem hg (act_Ga (eA_Gb _)),e⟩

/-- For a uniform g in G_k the image of a fixed string is uniform. -/
lemma img_unif (k : ℕ) (z w : St k) : Ex k (fun g => if g z = w then 1 else 0) = (1/2)^k := by
  have c : ∀ z', Ex k (fun g => if g z' = w then (1:ℝ) else 0) = Ex k fun g => if g z = w then 1 else 0 :=
    fun z' => by
      obtain ⟨m,hm,e⟩ := trans_Ga k z' z
      rw [← Rg.Ex_shift (fun g => if g z' = w then (1:ℝ) else 0) hm]
      refine congrArg _ (funext fun g => ?_)
      rw [Equiv.Perm.mul_apply,e]
  have s : ∑ z', Ex k (fun g => if g z' = w then (1:ℝ) else 0) = 1 := by
    unfold Rg.Ex
    rw [← sum_div,sum_comm]
    have : ∀ g ∈ Gf k, ∑ z' : St k, (if g z' = w then (1:ℝ) else 0) = 1 := fun g _ => by
      rw [Equiv.sum_comp g fun y => if y = w then (1:ℝ) else 0]; simp
    rw [sum_congr rfl this,sum_const,nsmul_eq_mul,mul_one,div_self (Rg.Gf_pos k).ne']
  simp only [c,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_ofNat] at s
  rw [one_div_pow,eq_div_iff (by positivity),mul_comm]; exact s

/-! ### Averages -/

lemma mn_app (m k : ℕ) (Φ : List Bool → ℝ) : mn (m+k) Φ = mn m fun u => mn k fun z => Φ (u++z) := by
  induction m generalizing Φ with
  | zero => rw [Nat.zero_add,mn_zero]; rfl
  | succ m ih =>
    rw [show m+1+k = m+k+1 by omega,mn_succ,mn_succ,ih,ih]; rfl

lemma mn_rev (n : ℕ) (Φ : List Bool → ℝ) : mn n (fun v => Φ v.reverse) = mn n Φ := by
  induction n generalizing Φ with
  | zero => rw [mn_zero,mn_zero]; rfl
  | succ n ih =>
    have a : ∀ c, mn n (fun V => Φ (c::V).reverse) = mn n fun V => Φ (V++[c]) := fun c => by
      rw [← ih fun V => Φ (V++[c])]
      exact mn_congr n fun V _ => by rw [List.reverse_cons]
    rw [mn_succ,a,a,mn_app n 1]
    have b : ∀ u, mn 1 (fun z => Φ (u++z)) = 1/2*Φ (u++[false])+1/2*Φ (u++[true]) := fun u => by
      rw [mn_succ,mn_zero,mn_zero]; ring
    simp only [b]
    have := mn_sum n univ fun (c : Bool) (u : List Bool) => 1/2*Φ (u++[c])
    simp only [Fintype.sum_bool,mn_mul] at this
    rw [show (fun u => 1/2*Φ (u++[false])+1/2*Φ (u++[true])) =
      fun u => 1/2*Φ (u++[true])+1/2*Φ (u++[false]) from funext fun u => add_comm _ _,this]
    ring

lemma av_shifts {g : ℕ → ℝ} (h0 : ∀ n, 0 ≤ g n) (h1 : ∀ n, g n ≤ 1) (k : ℕ) {a : ℝ} :
    Tendsto (av fun n => g (n+k)) atTop (𝓝 a) ↔ Tendsto (av g) atTop (𝓝 a) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← ih]
    have s := av_shift (g := fun n => g (n+k)) (fun n => h0 _) fun n => h1 _
    have e : (fun n => g (n+1+k)) = fun n => g (n+(k+1)) := by funext n; congr 1; omega
    simp only [e] at s
    constructor
    · intro t
      have := t.sub s
      simpa using this
    · intro t
      have := s.add t
      simpa using this

lemma av_sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (h : ∀ i ∈ s, Tendsto (av (f i)) atTop (𝓝 (a i))) :
    Tendsto (av fun n => ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  refine (tendsto_finsetSum s h).congr fun N => ?_
  unfold av
  rw [← mul_sum,sum_comm]

/-! ### Even spreading -/

/-- **(E), even spreading**: for every k the laws of the images of A|_v in G_k, |v| = n, averaged over
n ≤ N, tend to the uniform law. -/
def EvenSpread : Prop := ∀ k, ∀ g ∈ Ga k,
  Tendsto (av fun n => Sr.pr n fun v => act k (sv v (eA false)) = g) atTop (𝓝 (1/#(Gf k)))

/-- The last k colours of v, from the end, are b, and the parities of the lengths of
W_{n−1}(1; v), …, W_{n−k}(1; v) are q. -/
def RowEv (k : ℕ) (b q : St k) (v : List Bool) : Prop :=
  (∀ i : Fin k, v.reverse.getD i false = b i) ∧
    ∀ i : Fin k, (W false (v.take (v.length-1-i))).length.bodd = q i

lemma rowEv_iff {k : ℕ} (b q : St k) (u : List Bool) (z : St k) : RowEv k b q (u++List.ofFn z) ↔
    z = (fun j => b j.rev) ∧ act k (sv u (eA false)) (fun j => b j.rev) = fun j => (b j.rev ^^ q j.rev) := by
  have h1 : ∀ i : Fin k, (u++List.ofFn z).reverse.getD i false = z i.rev := fun i => by
    rw [List.reverse_append,List.getD_append _ _ _ _ (by simp),List.getD_eq_getElem _ _ (by simp),
      List.getElem_reverse,List.getElem_ofFn]
    congr 1
    apply Fin.ext
    simp [Fin.val_rev]; omega
  have h2 : ∀ i : Fin k, (u++List.ofFn z).take ((u++List.ofFn z).length-1-i) =
      u++(List.ofFn z).take i.rev := fun i => by
    have : (u++List.ofFn z).length-1-i = u.length+i.rev := by
      simp [Fin.val_rev]; omega
    rw [this,List.take_length_add_append]
  have h3 : (∀ i : Fin k, (u++List.ofFn z).reverse.getD i false = b i) ↔ z = fun j => b j.rev := by
    simp only [h1]
    constructor
    · intro h; funext j; rw [← h,Fin.rev_rev]
    · rintro rfl i; exact congrArg b (Fin.rev_rev i)
  unfold RowEv
  rw [h3]
  refine and_congr_right fun hz => ?_
  rw [← hz]
  simp only [h2]
  have h4 : ∀ j : Fin k, act k (sv u (eA false)) z j =
      (z j ^^ (W false (u++(List.ofFn z).take j)).length.bodd) := fun j => by
    rw [digit_act,← sv_append,p_row]; rfl
  constructor
  · intro h; funext j
    rw [h4,← h j.rev,Fin.rev_rev,congrFun hz j]
  · intro h i
    have := congrFun h i.rev
    rw [h4,← congrFun hz i.rev] at this
    have := Bool.xor_right_inj.1 this
    rw [this,Fin.rev_rev]

/-- The mass of the event at depth m + k. -/
lemma pr_rowEv {k : ℕ} (b q : St k) (m : ℕ) : Sr.pr (m+k) (RowEv k b q) =
    (1/2)^k*∑ g ∈ Gf k, (if g (fun j => b j.rev) = (fun j => (b j.rev ^^ q j.rev)) then 1 else 0)*
      Sr.pr m fun v => act k (sv v (eA false)) = g := by
  classical
  rw [pr_mn,mn_app]
  simp only [pr_mn,← mn_mul,← mn_sum]
  refine mn_congr m fun u _ => ?_
  have t : ∑ g ∈ Gf k, (if g (fun j => b j.rev) = (fun j => (b j.rev ^^ q j.rev)) then (1:ℝ) else 0)*
      (if act k (sv u (eA false)) = g then 1 else 0) =
      if act k (sv u (eA false)) (fun j => b j.rev) = (fun j => (b j.rev ^^ q j.rev)) then 1 else 0 := by
    rw [sum_eq_single (act k (sv u (eA false))) (fun g _ hg => by rw [ite_eq_right hg.symm,mul_zero])
      fun h => absurd (mem_Gf.2 (act_Ga (sv_mem (eA_Gb _) u))) h]
    rw [ite_eq_left rfl,mul_one]
  trans (1/2)^k*(if act k (sv u (eA false)) (fun j => b j.rev) = (fun j => (b j.rev ^^ q j.rev))
      then 1 else 0)
  swap
  · rw [← t]; congr!
  unfold mn
  simp only [rowEv_iff]
  rw [sum_eq_single (fun j => b j.rev) (fun z _ hz => ite_eq_right fun h => hz h.1)
    fun h => absurd (mem_univ _) h]
  simp only [true_and]
  rw [one_div_pow]; ring

/-- **Theorem 3(a).** Under (E) the last k colours of v and the parities of the lengths of
W_{n−1}(1; v), …, W_{n−k}(1; v) are, averaged over n, asymptotically 2k independent fair bits. -/
theorem theorem_three_a (h : EvenSpread) (k : ℕ) (b q : St k) :
    Tendsto (av fun n => Sr.pr n (RowEv k b q)) atTop (𝓝 ((1/2)^(2*k))) := by
  rw [← av_shifts (fun n => Sr.pr_nonneg _ _) (fun n => Sr.pr_le_one _ _) k]
  simp only [pr_rowEv]
  let c : Rg.Pn k → ℝ := fun g =>
    if g (fun j => b j.rev) = (fun j => (b j.rev ^^ q j.rev)) then 1 else 0
  have t := av_sum (Gf k) (f := fun g n => c g*Sr.pr n fun v => act k (sv v (eA false)) = g)
    (a := fun g => c g*(1/#(Gf k))) fun g hg => by
      refine ((h k g (mem_Gf.1 hg)).const_mul (c g)).congr fun N => ?_
      unfold av; simp only [← mul_sum]; ring
  have e : ∑ g ∈ Gf k, c g*(1/#(Gf k)) = (1/2)^k := by
    rw [← img_unif k (fun j => b j.rev) fun j => (b j.rev ^^ q j.rev),Ex,sum_div]
    exact sum_congr rfl fun g _ => mul_one_div _ _
  rw [e] at t
  have := t.const_mul ((1/2:ℝ)^k)
  rw [← pow_add,← two_mul] at this
  refine this.congr fun N => ?_
  unfold av; simp only [← mul_sum]; ring

end Kol.Ev
#print axioms Kol.Ev.theorem_three_a
