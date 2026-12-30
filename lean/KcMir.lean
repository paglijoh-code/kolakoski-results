import KcTile

/-! `results/measures/keane-criteria`, Section 2.3 and Appendix A.3: the mirror map on types,
Lemma A.2, and the two monotonicities of Proposition 10. -/
namespace Kol.Kc
open Finset Kol.FG
open Kol.DB (length_Bf)
open Kol.OM (Bf_injective)
variable {m n p q : ℕ} {u v w x y s t : List Bool}

/-- The mirror map `ρ_t = JB` on types: `B`, then the complement of every phase bit. -/
def mi (y : List Bool) : List Bool :=
  match nx y with
  | [] => []
  | c::t => c::J t

lemma mi_cons (c : Bool) (t : List Bool) : mi (c::t) = c::J (Bf [c] t) := rfl

@[simp] lemma length_mi (y : List Bool) : (mi y).length = y.length := by
  cases y with
  | nil => rfl
  | cons c t => simp [mi_cons,J]

lemma mi_KS (hy : y ∈ KS n) : mi y ∈ KS n := by rw [mem_KS] at *; simpa using hy

/-- `B` and `J`, one level at a time: the mirror image of the starting word. -/
lemma Bf_J (w s : List Bool) : Bf w.reverse (J (Bf w s)) = J s := by
  induction s generalizing w with
  | nil => rfl
  | cons t s ih =>
    have e : E (!(t ^^ w.length.bodd)) w.reverse = (E t w).reverse := by
      rw [E_reverse]; congr 1; cases t <;> cases w.length.bodd <;> rfl
    have h : Bf w.reverse (J (Bf w (t::s))) =
        ((!(t ^^ w.length.bodd)) ^^ w.reverse.length.bodd)::
          Bf (E (!(t ^^ w.length.bodd)) w.reverse) (J (Bf (E t w) s)) := rfl
    rw [h,e,ih,List.length_reverse]
    change _ = (!t)::J s
    congr 1; cases t <;> cases w.length.bodd <;> rfl

/-- **Lemma A.2**, `(JB)² = 1`. -/
theorem mi_mi (y : List Bool) : mi (mi y) = y := by
  cases y with
  | nil => rfl
  | cons c t =>
    have := Bf_J [c] t
    rw [mi_cons,mi_cons]
    rw [List.reverse_singleton] at this
    rw [this,J_involutive]

lemma mi_inj : Function.Injective mi := fun x y h => by rw [← mi_mi x,h,mi_mi]

/-- **Lemma A.2**: `W(JBy)` is the reversal of `W(y)`. -/
theorem Wty_mi (y : List Bool) : Wty (mi y) = (Wty y).reverse := by
  cases y with
  | nil => rfl
  | cons c t => exact reversal c t

lemma Lty_mi (y : List Bool) : Lty (mi y) = Lty y := by
  rw [Lty,Lty,Wty_mi,List.length_reverse]

lemma cut_mi (w s : List Bool) : cut w.reverse (J (Bf w s)) = ((cut w s).map mi).reverse := by
  induction w generalizing s with
  | nil => rfl
  | cons c w ih =>
    have h : Bf (c::w) s = Bf w (Bf [c] s) := Bf_append [c] w s
    rw [List.reverse_cons,cut_append,h,ih,Bf_J]
    change _ = (List.map mi ((c::s)::cut w (Bf [c] s))).reverse
    rw [List.map_cons,List.reverse_cons]
    rfl

/-- **Lemma A.2**: the depth-`m` constituents of the mirror tile are the mirrors of those of the
tile, in the reversed order. -/
theorem cs_mi (p : ℕ) (y : List Bool) : cs p (mi y) = ((cs p y).map mi).reverse := by
  cases y with
  | nil => rfl
  | cons c t =>
    have a : Bf [c] t = Bf [c] (t.take p)++Bf (W c (t.take p)) (t.drop p) := by
      conv_lhs => rw [← List.take_append_drop p t]
      exact Bf_app' _ _ _
    have b : J (Bf [c] t) = J (Bf [c] (t.take p))++J (Bf (W c (t.take p)) (t.drop p)) := by
      rw [a]; exact List.map_append
    rw [mi_cons,cs,cs,← cut_mi]
    rcases le_total p t.length with h | h
    · have l : (J (Bf [c] (t.take p))).length = p := by
        rw [J_length,length_Bf,List.length_take]; omega
      rw [b,List.take_left' l,List.drop_left' l]
      congr 1; exact reversal c _
    · have d : t.drop p = [] := List.drop_eq_nil_of_le h
      have l : (J (Bf [c] t)).length ≤ p := by rw [J_length,length_Bf]; exact h
      rw [d,List.take_of_length_le l,List.drop_eq_nil_of_le l,List.take_of_length_le h]
      congr 1; exact reversal c t

/-- `a_{ρ w}(v) = a_w(ρ v)`. -/
lemma ac_mi (p : ℕ) (w v : List Bool) : ac p (mi w) v = ac p w (mi v) := by
  rw [ac,cs_mi,List.count_reverse,ac]
  conv_lhs => rw [← mi_mi v]
  exact List.count_map_of_injective _ _ mi_inj _

/-- Constituents of constituents. -/
lemma cs_cs (hw : w ∈ KS (m+q+p)) : cs (p+q) w = (cs p w).flatMap (cs q) := by
  induction p generalizing w with
  | zero => rw [cs_zero (ne_KS hw),zero_add]; simp
  | succ p ih =>
    have e : p+1+q = p+q+1 := by omega
    rw [mem_KS] at hw
    cases w with
    | nil => simp at hw
    | cons b y =>
      have hy : y ∈ KS (m+q+p) := by rw [mem_KS]; simp only [List.length_cons] at hw; omega
      have ly := mem_KS.1 hy
      rw [e]
      cases b
      · rw [cs_false (ne_KS hy),cs_false (ne_KS hy),ih hy]
      · have hn : nx y ∈ KS (m+q+p) := by rw [mem_KS,length_nx]; exact ly
        rw [cs_true (by omega),cs_true (by omega),ih hy,ih hn,List.flatMap_append]

/-- `T^R_{m,n} = (4·3ⁿ)⁻¹ Σ_v L_m(v) Σ_w |a_w(v) − a_w(ρ v)|`. -/
noncomputable def TR (m n : ℕ) : ℝ :=
  (∑ v ∈ KS m, (Lty v:ℝ)*∑ w ∈ KS n, |(ac (n-m) w v:ℝ)-ac (n-m) w (mi v)|)/(4*3^n)

lemma TR_nonneg (m n : ℕ) : 0 ≤ TR m n := by unfold TR; positivity

/-- **Proposition 10**: `T^R_{m,n}` is nonincreasing in `n`. -/
theorem TR_anti (h : m ≤ n) : TR m (n+1) ≤ TR m n := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le h
  have e : m+p+1-m = p+1 := by omega
  rw [TR,TR,e,Nat.add_sub_cancel_left,div_le_div_iff₀ (by positivity) (by positivity)]
  have k (v : List Bool) : ∑ w ∈ KS (m+p+1), |(ac (p+1) w v:ℝ)-ac (p+1) w (mi v)| ≤
      3*∑ w ∈ KS (m+p), |(ac p w v:ℝ)-ac p w (mi v)| := by
    let D (q : ℕ) (w : List Bool) : ℝ := (ac q w v:ℝ)-ac q w (mi v)
    change ∑ w ∈ KS (m+p+1), |D (p+1) w| ≤ 3*∑ w ∈ KS (m+p), |D p w|
    rw [Es.sum_KS_cons]
    calc _ ≤ ∑ w ∈ KS (m+p), (|D p w|+(|D p w|+|D p (nx w)|)) := by
          refine sum_le_sum fun w hw => ?_
          have l := mem_KS.1 hw
          have a : D (p+1) (false::w) = D p w := by simp only [D,ac,cs_false (ne_KS hw)]
          have b : D (p+1) (true::w) = D p w+D p (nx w) := by
            simp only [D,ac,cs_true (show p < w.length by omega),List.count_append,Nat.cast_add]
            ring
          have := abs_add_le (D p w) (D p (nx w))
          rw [a,b]; linarith
      _ = _ := by
          rw [sum_add_distrib,sum_add_distrib,sum_nx (m+p) fun w => |D p w|]; ring
  have s : ∑ v ∈ KS m, (Lty v:ℝ)*∑ w ∈ KS (m+p+1), |(ac (p+1) w v:ℝ)-ac (p+1) w (mi v)| ≤
      3*∑ v ∈ KS m, (Lty v:ℝ)*∑ w ∈ KS (m+p), |(ac p w v:ℝ)-ac p w (mi v)| := by
    rw [mul_sum]
    refine sum_le_sum fun v _ => ?_
    have := mul_le_mul_of_nonneg_left (k v) (Nat.cast_nonneg (α := ℝ) (Lty v))
    linarith
  have := mul_le_mul_of_nonneg_right s (show (0:ℝ) ≤ 4*3^(m+p) by positivity)
  rw [pow_succ]; linarith

/-- A count over the constituents of the constituents. -/
lemma ac_up (hw : w ∈ KS (m+q+p)) (v : List Bool) :
    (ac (p+q) w v:ℝ) = ∑ u ∈ KS (m+q), (ac p w u:ℝ)*ac q u v := by
  have h : ∀ l : List (List Bool), (∀ u ∈ l, u ∈ KS (m+q)) →
      ((l.flatMap (cs q)).count v:ℝ) = ∑ u ∈ KS (m+q), (l.count u:ℝ)*ac q u v := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
      intro hl
      rw [List.flatMap_cons,List.count_append,Nat.cast_add,
        ih fun u hu => hl u (List.mem_cons_of_mem _ hu)]
      have : ∀ u ∈ KS (m+q), ((a::l).count u:ℝ)*ac q u v =
          (if u = a then (ac q a v:ℝ) else 0)+(l.count u:ℝ)*ac q u v := fun u _ => by
        rw [List.count_cons]
        by_cases e : u = a
        · subst e; simp; ring
        · have e' : ¬ a = u := fun h => e h.symm
          simp [e,e']
      rw [sum_congr rfl this,sum_add_distrib,sum_ite_eq',ite_eq_left (hl a List.mem_cons_self)]
      rfl
  rw [ac,cs_cs hw]
  exact h _ fun u hu => mem_cs hw hu

/-- The lengths of the constituents add up. -/
lemma sum_Lty_ac (hu : u ∈ KS (m+q)) : ∑ v ∈ KS m, (Lty v:ℝ)*ac q u v = Lty u := by
  have h : ∀ l : List (List Bool), (∀ v ∈ l, v ∈ KS m) →
      ∑ v ∈ KS m, (Lty v:ℝ)*(l.count v:ℝ) = ((l.flatMap Wty).length:ℝ) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
      intro hl
      rw [List.flatMap_cons,List.length_append,Nat.cast_add,
        ← ih fun u hu => hl u (List.mem_cons_of_mem _ hu)]
      have : ∀ v ∈ KS m, (Lty v:ℝ)*((a::l).count v:ℝ) =
          (if v = a then (Lty a:ℝ) else 0)+(Lty v:ℝ)*(l.count v:ℝ) := fun v _ => by
        rw [List.count_cons]
        by_cases e : v = a
        · subst e; simp; ring
        · have e' : ¬ a = v := fun h => e h.symm
          simp [e,e']
      rw [sum_congr rfl this,sum_add_distrib,sum_ite_eq',ite_eq_left (hl a List.mem_cons_self)]
      rfl
  have := h (cs q u) fun v hv => mem_cs hu hv
  rw [cs_flat] at this
  exact this

lemma sum_mi (n : ℕ) (f : List Bool → ℝ) : ∑ y ∈ KS n, f (mi y) = ∑ y ∈ KS n, f y :=
  sum_perm length_mi mi_inj n f

/-- **Proposition 10**: `T^R_{m,n}` is nondecreasing in `m`. -/
theorem TR_mono (h : m+1 ≤ n) : TR m n ≤ TR (m+1) n := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le h
  have e : m+1+p-m = p+1 := by omega
  rw [TR,TR,e,Nat.add_sub_cancel_left]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  simp only [mul_sum]
  rw [sum_comm,sum_comm (s := KS (m+1))]
  refine sum_le_sum fun w hw => ?_
  let D (u : List Bool) : ℝ := (ac p w u:ℝ)-ac p w (mi u)
  have k (v : List Bool) : (ac (p+1) w v:ℝ)-ac (p+1) w (mi v) = ∑ u ∈ KS (m+1), D u*ac 1 u v := by
    rw [ac_up hw v,ac_up hw (mi v),← sum_mi (m+1) fun u => (ac p w u:ℝ)*ac 1 u (mi v),
      ← sum_sub_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [ac_mi 1 u (mi v),mi_mi]; ring
  calc ∑ v ∈ KS m, (Lty v:ℝ) * |(ac (p+1) w v:ℝ)-ac (p+1) w (mi v)|
      ≤ ∑ v ∈ KS m, ∑ u ∈ KS (m+1), |D u| * ((Lty v:ℝ)*ac 1 u v) := by
        refine sum_le_sum fun v _ => ?_
        rw [k v]
        calc _ ≤ (Lty v:ℝ)*∑ u ∈ KS (m+1), |D u*ac 1 u v| :=
              mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
          _ = _ := by
              rw [mul_sum]
              refine sum_congr rfl fun u _ => ?_
              rw [abs_mul,Nat.abs_cast]; ring
    _ = ∑ u ∈ KS (m+1), |D u| * Lty u := by
        rw [sum_comm]
        exact sum_congr rfl fun u hu => by rw [← mul_sum,sum_Lty_ac hu]
    _ = _ := sum_congr rfl fun u _ => mul_comm _ _

end Kol.Kc
