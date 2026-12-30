import TwoDef

/-!
# relatives/two-adic, §2: infinite columns, the crossings of 1^b and b, orbits

* `pr n y`: the first n digits of the infinite column y. `cri b w y`: the infinite column after
  crossing w. `First b w y m`: crossing w changes y, first in the digit y_m.
* `ones b`: the word 1^b. `A b = {1^b, b}`; the products of its words are the crossings in H.
* `Same b u u'`: some crossing in H leads from u to u'.
* `gp b n c`: the map g_c on the columns of length n, `HH b n`: the group H there.
-/

namespace Kol.Tw
open List

variable {b : ℕ}

/-- The first n digits. -/
def pr (n : ℕ) (y : ℕ → Bool) : List Bool := (List.range n).map y

@[simp] lemma length_pr (n : ℕ) (y : ℕ → Bool) : (pr n y).length = n := by simp [pr]
lemma pr_succ (n : ℕ) (y : ℕ → Bool) : pr (n+1) y = pr n y++[y n] := by
  simp [pr,List.range_succ]
lemma pr_get {n k : ℕ} (h : k < n) (y : ℕ → Bool) : (pr n y).getD k false = y k := by
  simp [pr,List.getD,h]
lemma pr_ext {y z : ℕ → Bool} (h : ∀ n, pr n y = pr n z) : y = z := by
  funext k
  rw [← pr_get (Nat.lt_succ_self k) y,h,pr_get (Nat.lt_succ_self k)]
lemma pr_eq_iff {n : ℕ} {y z : ℕ → Bool} : pr n y = pr n z ↔ ∀ k < n, y k = z k := by
  simp [pr]
lemma take_pr {m n : ℕ} (h : m ≤ n) (y : ℕ → Bool) : (pr n y).take m = pr m y := by
  simp [pr,← List.map_take,List.take_range,h]

/-- The infinite column after crossing w. -/
def cri (b : ℕ) (w : List Bool) (y : ℕ → Bool) : ℕ → Bool :=
  fun k => y k ^^ (It b w (pr k y)).length.bodd

/-- The first digits after the crossing depend only on the first digits before. -/
lemma pr_cri (w : List Bool) (y : ℕ → Bool) (n : ℕ) : pr n (cri b w y) = cr b w (pr n y) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pr_succ,pr_succ,ih,cr_append]; rfl

lemma cri_eq {w : List Bool} {y z : ℕ → Bool} (h : ∀ n, cr b w (pr n y) = pr n z) :
    cri b w y = z := pr_ext fun n => by rw [pr_cri,h]
lemma cri_app (x w : List Bool) (y : ℕ → Bool) : cri b (x++w) y = cri b w (cri b x y) :=
  cri_eq fun n => by rw [cr_app,pr_cri,pr_cri]
lemma cri_nil (y : ℕ → Bool) : cri b [] y = y := cri_eq fun _ => cr_nil _

/-- The column with the first digit i and the rest u. -/
def co (i : Bool) (u : ℕ → Bool) : ℕ → Bool
  | 0 => i
  | n+1 => u n

lemma pr_co (n : ℕ) (i : Bool) (u : ℕ → Bool) : pr (n+1) (co i u) = i::pr n u := by
  simp [pr,List.range_succ_eq_map,co]
lemma co_eta (y : ℕ → Bool) : co (y 0) (fun n => y (n+1)) = y := by
  funext n; cases n <;> rfl
lemma co_inj {i j : Bool} {u v : ℕ → Bool} (h : co i u = co j v) : i = j ∧ u = v :=
  ⟨congrFun h 0,funext fun n => congrFun h (n+1)⟩
lemma cri_rep (c : Bool) (n : ℕ) (y : ℕ → Bool) :
    cri b (replicate n c) y = (cri b [c])^[n] y := by
  induction n generalizing y with
  | zero => exact cri_nil y
  | succ n ih => rw [Function.iterate_succ_apply,← ih,← cri_app]; rfl

/-- **(1)** for infinite columns: g_c(iu) = i′·g_i^c(u). -/
theorem cri_co (c i : Bool) (u : ℕ → Bool) :
    cri b [c] (co i u) = co (!i) ((cri b [i])^[vl b c] u) := by
  refine cri_eq fun n => ?_
  match n with
  | 0 => rfl
  | n+1 => rw [pr_co,pr_co,← cri_rep,pr_cri]; simp [cr,xp]

/-- Crossing w changes y, first in the digit y_m. -/
def First (b : ℕ) (w : List Bool) (y : ℕ → Bool) (m : ℕ) : Prop :=
  (∀ k < m, cri b w y k = y k) ∧ cri b w y m ≠ y m

lemma First.ne {w : List Bool} {y : ℕ → Bool} {m : ℕ} (h : First b w y m) : cri b w y ≠ y :=
  fun e => h.2 (by rw [e])

/-- A test for `First` on finite columns. -/
def fst (u u' : List Bool) (m : ℕ) : Bool :=
  (List.range m).all (fun k => u'.getD k false == u.getD k false) &&
    (u'.getD m false != u.getD m false)

lemma first_of {w : List Bool} {y : ℕ → Bool} {m n : ℕ} (h : m < n)
    (t : fst (pr n y) (cr b w (pr n y)) m = true) : First b w y m := by
  rw [← pr_cri] at t
  simp only [fst,Bool.and_eq_true,List.all_eq_true,List.mem_range,beq_iff_eq,bne_iff_ne] at t
  refine ⟨fun k hk => ?_,?_⟩
  · have := t.1 k hk; rwa [pr_get (by omega),pr_get (by omega)] at this
  · have := t.2; rwa [pr_get h,pr_get h] at this

/-- The word 1^b. -/
def ones (b : ℕ) : List Bool := replicate b false
/-- The words 1^b and b. -/
def A (b : ℕ) : Set (List Bool) := {ones b,[true]}

lemma mon_ones : Mon (A b) (ones b) := .of (by simp [A])
lemma mon_b : Mon (A b) [true] := .of (by simp [A])
lemma mon_bb : Mon (A b) [true,true] := mon_b.app mon_b

/-- Some crossing in H leads from u to u'. -/
def Same (b : ℕ) (u u' : List Bool) : Prop := ∃ w, Mon (A b) w ∧ cr b w u = u'

lemma Same.refl (u : List Bool) : Same b u u := ⟨[],.nil,cr_nil u⟩
lemma Same.trans {u v w : List Bool} (h : Same b u v) (k : Same b v w) : Same b u w := by
  obtain ⟨x,mx,rfl⟩ := h
  obtain ⟨y,my,rfl⟩ := k
  exact ⟨x++y,mx.app my,cr_app _ _ _⟩

lemma cr_inj (w : List Bool) : ∀ {u u' : List Bool}, cr b w u = cr b w u' → u = u' := by
  intro u
  induction u generalizing w with
  | nil => intro u' h; match u',h with | [],_ => rfl
  | cons i u ih =>
    intro u' h
    match u',h with
    | j::u',h =>
      simp only [cr,cons.injEq,Bool.xor_left_inj] at h
      obtain ⟨rfl,h⟩ := h
      rw [ih _ h]

/-- The words in H: products. -/
lemma mon_rep {S : Set (List Bool)} {w : List Bool} (h : Mon S w) (n : ℕ) :
    ∃ x, Mon S x ∧ ∀ u, cr b x u = (cr b w)^[n] u := by
  induction n with
  | zero => exact ⟨[],.nil,cr_nil⟩
  | succ n ih =>
    obtain ⟨x,mx,ex⟩ := ih
    exact ⟨w++x,h.app mx,fun u => by rw [cr_app,ex]; rfl⟩

lemma Same.symm (hb : b.bodd = false) {u u' : List Bool} (h : Same b u u') : Same b u' u := by
  obtain ⟨w,mw,rfl⟩ := h
  obtain ⟨x,mx,ex⟩ := mon_rep (b := b) mw (2^u.length-1)
  refine ⟨x,mx,?_⟩
  rw [ex,← Function.iterate_succ_apply,Nat.succ_eq_add_one,
    Nat.sub_add_cancel Nat.one_le_two_pow]
  exact period hb _ _ _ (by omega)

lemma cr_take (w u : List Bool) (m : ℕ) : (cr b w u).take m = cr b w (u.take m) := by
  conv_lhs => rw [← take_append_drop m u,cr_append]
  by_cases h : m ≤ u.length
  · have l : (cr b w (u.take m)).length = m := by simp [h]
    rw [take_append_of_le_length l.ge,take_of_length_le l.le]
  · rw [drop_eq_nil_of_le (by omega)]
    simp only [cr,append_nil]
    exact take_of_length_le (by simp)

lemma Same.length {u u' : List Bool} (h : Same b u u') : u'.length = u.length := by
  obtain ⟨w,_,rfl⟩ := h; exact length_cr _ _

/-- What H preserves can be tested on the two generators. -/
lemma Same.inv {α : Type*} {f : List Bool → α} {n : ℕ}
    (h1 : ∀ u, u.length = n → f (cr b (ones b) u) = f u)
    (h2 : ∀ u, u.length = n → f (cr b [true] u) = f u) {u u' : List Bool} (l : u.length = n)
    (h : Same b u u') : f u' = f u := by
  obtain ⟨w,mw,rfl⟩ := h
  induction mw generalizing u with
  | nil => rw [cr_nil]
  | cons ha _ ih =>
    rw [cr_app,ih (by rw [length_cr]; exact l)]
    rcases ha with rfl | rfl
    · exact h1 _ l
    · exact h2 _ l

/-! ## The groups -/

/-- The map g_c on the columns of length n. -/
noncomputable def gp (b n : ℕ) (c : Bool) : Equiv.Perm {u : List Bool // u.length = n} :=
  Equiv.ofBijective (fun u => ⟨cr b [c] u.1,by rw [length_cr]; exact u.2⟩) <| by
    have : Finite {u : List Bool // u.length = n} := (List.finite_length_eq Bool n).to_subtype
    refine Finite.injective_iff_bijective.1 fun u v h => Subtype.ext (cr_inj (b := b) [c] ?_)
    exact congrArg Subtype.val h

lemma gp_val (n : ℕ) (c : Bool) (u : {u : List Bool // u.length = n}) :
    (gp b n c u).1 = cr b [c] u.1 := rfl

/-- The group H, generated by g₁^b and g_b, on the columns of length n. -/
noncomputable def HH (b n : ℕ) : Subgroup (Equiv.Perm {u : List Bool // u.length = n}) :=
  Subgroup.closure {gp b n false^b,gp b n true}

lemma gp_pow (n : ℕ) (c : Bool) (r : ℕ) (u : {u : List Bool // u.length = n}) :
    ((gp b n c^r) u).1 = cr b (replicate r c) u.1 := by
  induction r generalizing u with
  | zero => exact (cr_nil _).symm
  | succ r ih =>
    rw [pow_succ,Equiv.Perm.mul_apply,ih,gp_val,← cr_app]; rfl

/-- The orbits of the group H are the classes of `Same`. -/
theorem orbit_iff (hb : b.bodd = false) {n : ℕ} (u v : {u : List Bool // u.length = n}) :
    v ∈ MulAction.orbit (HH b n) u ↔ Same b u.1 v.1 := by
  constructor
  · rintro ⟨⟨g,hg⟩,rfl⟩
    change Same b u.1 (g u).1
    induction hg using Subgroup.closure_induction generalizing u with
    | mem g hg =>
      rcases hg with rfl | rfl
      · exact ⟨_,mon_ones,(gp_pow _ _ _ _).symm⟩
      · exact ⟨_,mon_b,rfl⟩
    | one => exact Same.refl _
    | mul g h _ _ ig ih => rw [Equiv.Perm.mul_apply]; exact (ih u).trans (ig _)
    | inv g _ ih =>
      have := ih (g⁻¹ u)
      rw [← Equiv.Perm.mul_apply,mul_inv_cancel] at this
      exact this.symm hb
  · rintro ⟨w,mw,e⟩
    have : ∀ w, Mon (A b) w → ∃ g ∈ HH b n, ∀ u, (g u).1 = cr b w u.1 := by
      intro w mw
      induction mw with
      | nil => exact ⟨1,one_mem _,fun u => (cr_nil _).symm⟩
      | cons ha _ ih =>
        obtain ⟨g,hg,eg⟩ := ih
        rcases ha with rfl | rfl
        · exact ⟨g*gp b n false^b,mul_mem hg (Subgroup.subset_closure (by simp)),fun u => by
            rw [Equiv.Perm.mul_apply,eg,gp_pow,cr_app]; rfl⟩
        · exact ⟨g*gp b n true,mul_mem hg (Subgroup.subset_closure (by simp)),fun u => by
            rw [Equiv.Perm.mul_apply,eg,gp_val,cr_app]⟩
    obtain ⟨g,hg,eg⟩ := this w mw
    exact ⟨⟨g,hg⟩,Subtype.ext ((eg u).trans e)⟩

/-- The number of orbits of H on the columns of length n. -/
noncomputable def orbits (b n : ℕ) : ℕ :=
  Nat.card (MulAction.orbitRel.Quotient (HH b n) {u : List Bool // u.length = n})

/-- If the orbits are told apart by f, their number is the number of values of f. -/
lemma orbits_eq (hb : b.bodd = false) {n : ℕ} {α : Type*} (f : List Bool → α)
    (h : ∀ u v : List Bool, u.length = n → v.length = n → (Same b u v ↔ f u = f v)) :
    orbits b n = (f '' {u | u.length = n}).ncard := by
  rw [← Nat.card_coe_set_eq]
  refine Nat.card_eq_of_bijective (fun q => Quotient.liftOn' q (fun u => ⟨f u.1,u.1,u.2,rfl⟩)
    fun u v e => Subtype.ext ?_) ⟨?_,?_⟩
  · have e' := (orbit_iff hb v u).1 (MulAction.orbitRel_apply.1 e)
    exact ((h _ _ v.2 u.2).1 e').symm
  · intro p q
    induction p using Quotient.inductionOn' with | _ u
    induction q using Quotient.inductionOn' with | _ v
    intro e
    refine Quotient.sound' (MulAction.orbitRel_apply.2 ((orbit_iff hb v u).2 ?_))
    exact (h _ _ v.2 u.2).2 (congrArg Subtype.val e).symm
  · rintro ⟨_,u,l,rfl⟩
    exact ⟨Quotient.mk'' ⟨u,l⟩,rfl⟩

end Kol.Tw
