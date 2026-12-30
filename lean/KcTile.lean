import EsFin
import KolakoskiCore.OMRank
import KolakoskiCore.DensityBound
import KolakoskiCore.DZFair
import KolakoskiCore.FGHalf

/-! `results/measures/keane-criteria`, Section 2.1: the first split, the constituents of a tile, the
matching statistics `R` and `T`, Lemma 1 (also with an additive error) and Lemma A.1. -/
namespace Kol.Kc
open Finset Kol.FG
open Kol.Es (LS mem_LS LS_succ)
open Kol.DB (length_Bf)
open Kol.OM (Bf_injective)
open Kol.DZ.Ray (W_snoc E_not' d_not lenE_real)
variable {h m n p j : ℕ} {u v w x y z s t : List Bool} {S : List Bool → ℝ} {e : ℝ}

/-! ### The first split -/

/-- The next-cut map on types: it keeps the seed. -/
def nx : List Bool → List Bool
  | [] => []
  | c :: t => c :: Bf [c] t

@[simp] lemma length_nx (y : List Bool) : (nx y).length = y.length := by
  cases y with
  | nil => rfl
  | cons c t => simp [nx]

lemma Wf_app (w s t : List Bool) : Wf w (s++t) = Wf (Wf w s) t := by
  induction s generalizing w with
  | nil => rfl
  | cons c s ih => exact ih _

lemma Bf_app' (W p w : List Bool) : Bf W (p++w) = Bf W p++Bf (Wf W p) w := by
  induction p generalizing W with
  | nil => rfl
  | cons a p ih => simp [Bf,Wf,ih]

lemma nx_append (x : List Bool) : ∃ σ : List Bool → List Bool, (∀ y, nx (x++y) = nx x++σ y) ∧
    (∀ y, (σ y).length = y.length) ∧ Function.Injective σ := by
  cases x with
  | nil =>
    refine ⟨nx,fun _ => rfl,length_nx,fun a b h => ?_⟩
    cases a with
    | nil => cases b with
      | nil => rfl
      | cons c t => simp [nx] at h
    | cons c t => cases b with
      | nil => simp [nx] at h
      | cons c' t' =>
        simp only [nx,List.cons.injEq] at h
        obtain ⟨rfl,h⟩ := h
        rw [Bf_injective _ h]
  | cons c r =>
    exact ⟨Bf (Wf [c] r),fun y => by simp [nx,Bf_app'],fun y => length_Bf _ _,Bf_injective _⟩

/-- **(2.1), first half.** -/
lemma split_false (hy : y ≠ []) : Wty (false::y) = Wty y := by
  cases y with
  | nil => exact absurd rfl hy
  | cons c t => simp [Wty,W,Wf]

/-- **(2.1), second half.** -/
lemma split_true (hy : y ≠ []) : Wty (true::y) = Wty y++Wty (nx y) := by
  cases y with
  | nil => exact absurd rfl hy
  | cons c t =>
    have : W true (c::t) = Wf ([c]++[c]) t := by simp [W,Wf]
    rw [Wty,this,Wf_append]; rfl

lemma Wty_flip (u : List Bool) (b : Bool) : Wty (u++[!b]) = (Wty (u++[b])).map (!·) := by
  cases u with
  | nil => simp [Wty,W,Wf]
  | cons c t =>
    simp only [List.cons_append,Wty,W_snoc]
    exact E_not' b _

lemma Lty_last (u : List Bool) (b : Bool) : Lty (u++[b]) = Lty (u++[false]) := by
  cases b
  · rfl
  · change (Wty (u++[!false])).length = _
    rw [Wty_flip,List.length_map]; rfl

/-! ### Constituents -/

/-- The types of the letters of `w` when the phases at its start are `s`. -/
def cut : List Bool → List Bool → List (List Bool)
  | [], _ => []
  | a::w, s => (a::s)::cut w (Bf [a] s)

/-- The constituents, in order, of the tile of type `y` when it is cut into tiles whose depth is
smaller by `p`: one for each letter of the word `W_p` of the first `p` phases. -/
def cs (p : ℕ) : List Bool → List (List Bool)
  | [] => []
  | c::t => cut (W c (t.take p)) (t.drop p)

lemma cut_append (a b s : List Bool) : cut (a++b) s = cut a s++cut b (Bf a s) := by
  induction a generalizing s with
  | nil =>
    have : Bf [] s = s := by
      induction s with
      | nil => rfl
      | cons c s ih => simpa [Bf] using ih
    rw [this]; rfl
  | cons c a ih =>
    have : Bf (c::a) s = Bf a (Bf [c] s) := Bf_append [c] a s
    rw [this,List.cons_append,cut,cut,ih]; rfl

lemma cut_flat (w s : List Bool) : (cut w s).flatMap Wty = Wf w s := by
  induction w generalizing s with
  | nil =>
    induction s with
    | nil => rfl
    | cons c s ih => exact ih
  | cons c w ih =>
    have : Wf (c::w) s = Wf [c] s++Wf w (Bf [c] s) := Wf_append [c] w s
    rw [this,cut,List.flatMap_cons,ih]; rfl

/-- The constituents fill the tile. -/
lemma cs_flat (p : ℕ) (y : List Bool) : (cs p y).flatMap Wty = Wty y := by
  cases y with
  | nil => rfl
  | cons c t =>
    rw [cs,cut_flat,W,← Wf_app,List.take_append_drop]; rfl

lemma mem_cut (h : t ∈ cut w s) : t.length = s.length+1 := by
  induction w generalizing s with
  | nil => simp [cut] at h
  | cons c w ih =>
    rw [cut,List.mem_cons] at h
    rcases h with rfl | h
    · rfl
    · rw [ih h,length_Bf]

lemma mem_cs (hy : y ∈ KS (m+p)) (h : t ∈ cs p y) : t ∈ KS m := by
  have l := mem_KS.1 hy
  cases y with
  | nil => simp at l
  | cons c r =>
    rw [mem_KS,mem_cut h,List.length_drop]
    simp only [List.length_cons] at l; omega

lemma cs_zero (hy : y ≠ []) : cs 0 y = [y] := by
  cases y with
  | nil => exact absurd rfl hy
  | cons c t => simp [cs,W,cut]

lemma cs_false (hy : y ≠ []) : cs (p+1) (false::y) = cs p y := by
  cases y with
  | nil => exact absurd rfl hy
  | cons c t =>
    have : W false (c::t.take p) = W c (t.take p) := by simp [W,Wf]
    simp only [cs,List.take_succ_cons,List.drop_succ_cons,this]

lemma cs_true (hy : p < y.length) : cs (p+1) (true::y) = cs p y++cs p (nx y) := by
  cases y with
  | nil => simp at hy
  | cons c t =>
    have a : W true (c::t.take p) = W c (t.take p)++Wf [c] (Bf [c] (t.take p)) := by
      have : W true (c::t.take p) = Wf ([c]++[c]) (t.take p) := by simp [W,Wf]
      rw [this,Wf_append]; rfl
    have l : (Bf [c] (t.take p)).length = p := by
      rw [length_Bf,List.length_take]; simp only [List.length_cons] at hy; omega
    have b : Bf [c] t = Bf [c] (t.take p)++Bf (W c (t.take p)) (t.drop p) := by
      conv_lhs => rw [← List.take_append_drop p t,Bf_app']
      rfl
    simp only [cs,nx,List.take_succ_cons,List.drop_succ_cons]
    rw [a,cut_append,b,List.take_left' l,List.drop_left' l]; rfl

/-! ### Sums over types -/

lemma KS_eq (n : ℕ) : KS n = LS (n+1) := by ext; rw [mem_KS,mem_LS]

lemma ne_KS (h : y ∈ KS n) : y ≠ [] := by
  rintro rfl; have := mem_KS.1 h; simp at this

lemma sum_perm {σ : List Bool → List Bool} (h1 : ∀ y, (σ y).length = y.length)
    (h2 : Function.Injective σ) (n : ℕ) (f : List Bool → ℝ) :
    ∑ y ∈ KS n, f (σ y) = ∑ y ∈ KS n, f y :=
  have a : Set.MapsTo σ (KS n) (KS n) := fun y hy =>
    mem_coe.2 (mem_KS.2 ((h1 y).trans (mem_KS.1 (mem_coe.1 hy))))
  sum_nbij σ a h2.injOn (surjOn_of_injOn_of_card_le σ a h2.injOn le_rfl) fun _ _ => rfl

lemma sum_nx (n : ℕ) (f : List Bool → ℝ) : ∑ y ∈ KS n, f (nx y) = ∑ y ∈ KS n, f y := by
  obtain ⟨σ,a,b,c⟩ := nx_append []
  have : nx = σ := funext a
  rw [this]; exact sum_perm b c n f

lemma sum_split (j h : ℕ) (f : List Bool → ℝ) :
    ∑ u ∈ LS (h+j), f u = ∑ x ∈ LS j, ∑ y ∈ LS h, f (x++y) := by
  rw [← sum_product']
  refine sum_nbij' (fun u => (u.take j,u.drop j)) (fun q => q.1++q.2) ?_ ?_ ?_ ?_ ?_
  · intro u hu
    have := mem_LS.1 hu
    rw [mem_product,mem_LS,mem_LS,List.length_take,List.length_drop]; omega
  · intro q hq
    rw [mem_product,mem_LS,mem_LS] at hq
    rw [mem_LS,List.length_append]; omega
  · intro u _; exact List.take_append_drop _ _
  · intro q hq
    rw [mem_product,mem_LS,mem_LS] at hq
    rw [← hq.1,List.take_left,List.drop_left]
  · intro u _; rw [List.take_append_drop]

/-- The sum of `G` over the constituents. -/
def su (p : ℕ) (G : List Bool → ℝ) (y : List Bool) : ℝ := ((cs p y).map G).sum

lemma su_false (G : List Bool → ℝ) (hy : y ≠ []) : su (p+1) G (false::y) = su p G y := by
  rw [su,cs_false hy]; rfl

lemma su_true (G : List Bool → ℝ) (hy : p < y.length) :
    su (p+1) G (true::y) = su p G y+su p G (nx y) := by
  rw [su,cs_true hy,List.map_append,List.sum_append]; rfl

/-- In all types of a depth together every type occurs equally often as a constituent. -/
lemma sum_su (m p : ℕ) (G : List Bool → ℝ) :
    ∑ y ∈ KS (m+p), su p G y = 3^p*∑ y ∈ KS m, G y := by
  induction p with
  | zero =>
    rw [pow_zero,one_mul]
    exact sum_congr rfl fun y hy => by simp [su,cs_zero (ne_KS hy)]
  | succ p ih =>
    rw [← add_assoc,Es.sum_KS_cons]
    have : ∀ y ∈ KS (m+p), su (p+1) G (false::y)+su (p+1) G (true::y) =
        su p G y+(su p G y+su p G (nx y)) := fun y hy => by
      rw [su_false G (ne_KS hy),su_true G (by rw [mem_KS.1 hy]; omega)]
    rw [sum_congr rfl this,sum_add_distrib,sum_add_distrib,sum_nx _ (su p G),ih]; ring

/-- `L_j(x)` for a string `x` of a seed and `j − 1` phases (1 for the empty string): the length of a
depth-`j` word does not depend on the last phase. -/
def Lx (x : List Bool) : ℕ := Lty (x++[false])

lemma Lx_nil : Lx [] = 1 := by simp [Lx,Lty,Wty,W,Wf]

lemma Lx_false (x : List Bool) : Lx (false::x) = Lx x := by
  unfold Lx Lty; rw [List.cons_append,split_false (by simp)]

lemma Lx_true (x : List Bool) : Lx (true::x) = Lx x+Lx (nx x) := by
  obtain ⟨σ,a,b,-⟩ := nx_append x
  obtain ⟨c,hc⟩ := List.length_eq_one_iff.1 (b [false])
  unfold Lx
  rw [List.cons_append,Lty,split_true (by simp),List.length_append,a,hc]
  change Lty _+Lty _ = _
  rw [Lty_last (nx x) c]

/-- With a fixed beginning `x`, the constituents of depth `h` are `L(x)` permuted copies of all
types of depth `h`. -/
lemma sum_block (h : ℕ) (G : List Bool → ℝ) : ∀ (j : ℕ) (x : List Bool), x.length = j →
    ∑ y ∈ KS h, su j G (x++y) = Lx x*∑ y ∈ KS h, G y
  | 0, x, hx => by
    obtain rfl := List.eq_nil_of_length_eq_zero hx
    rw [Lx_nil,Nat.cast_one,one_mul]
    exact sum_congr rfl fun y hy => by simp [su,cs_zero (ne_KS hy)]
  | j+1, [], hx => by simp at hx
  | j+1, false::x, hx => by
    have hx : x.length = j := by simpa using hx
    rw [Lx_false,← sum_block h G j x hx]
    exact sum_congr rfl fun y hy => su_false G (by simp [ne_KS hy])
  | j+1, true::x, hx => by
    have hx : x.length = j := by simpa using hx
    obtain ⟨σ,a,b,c⟩ := nx_append x
    have e : ∀ y ∈ KS h, su (j+1) G (true::x++y) = su j G (x++y)+su j G (nx x++σ y) :=
      fun y hy => by
        rw [List.cons_append,su_true G (by rw [List.length_append,mem_KS.1 hy]; omega),a]
    rw [sum_congr rfl e,sum_add_distrib,sum_perm b c h fun y => su j G (nx x++y),
      sum_block h G j x hx,sum_block h G j (nx x) (by rw [length_nx,hx]),Lx_true]
    push_cast; ring

/-! ### The matching statistics -/

/-- `a_w(v)`: the number of constituents of type `v`. -/
def ac (p : ℕ) (w v : List Bool) : ℕ := (cs p w).count v

/-- `R_{m,n}(u)`. -/
noncomputable def R (m n : ℕ) (u : List Bool) : ℝ :=
  (∑ w ∈ KS n, |(ac (n-m) w (u++[true]):ℝ)-ac (n-m) w (u++[false])|)/(2*3^(n-m))

/-- The maximum over the words of length `h`. -/
noncomputable def mx (h : ℕ) (g : List Bool → ℝ) : ℝ := ⨆ y : Fin h → Bool, g (List.ofFn y)

/-- `T_{h,m,n}`. -/
noncomputable def T (h m n : ℕ) : ℝ :=
  ∑ x ∈ LS (m-h), (Lx x:ℝ)/3^(m-h)*mx h fun y => R m n (x++y)

lemma le_mx (g : List Bool → ℝ) (hy : y.length = h) : g y ≤ mx h g := by
  subst hy
  have := le_ciSup (Set.finite_range fun y' : Fin y.length → Bool => g (List.ofFn y')).bddAbove y.get
  rw [List.ofFn_get] at this; exact this

lemma mx_le {g : List Bool → ℝ} {c : ℝ} (hg : ∀ y, y.length = h → g y ≤ c) : mx h g ≤ c :=
  ciSup_le fun y => hg _ (by simp)

lemma count_sum (l : List (List Bool)) (v : List Bool) :
    (l.count v:ℝ) = (l.map fun t => if t = v then (1:ℝ) else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.count_cons,List.map_cons,List.sum_cons,← ih]; push_cast
    simp only [beq_iff_eq]; ring

lemma sum_ac (hv : v ∈ KS m) : ∑ w ∈ KS (m+p), (ac p w v:ℝ) = 3^p := by
  have := sum_su m p fun t => if t = v then (1:ℝ) else 0
  rw [sum_ite_eq' (KS m) v,ite_eq_left hv,mul_one] at this
  rw [← this]; exact sum_congr rfl fun w _ => count_sum _ v

lemma snoc_KS (hu : u.length = m) (b : Bool) : u++[b] ∈ KS m := by rw [mem_KS]; simp [hu]

lemma R_nonneg (m n : ℕ) (u : List Bool) : 0 ≤ R m n u := by unfold R; positivity

/-- `R` lies in `[0, 1]`. -/
lemma R_le_one (hu : u.length = m) (h : m ≤ n) : R m n u ≤ 1 := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [R,Nat.add_sub_cancel_left,div_le_one (by positivity)]
  calc _ ≤ ∑ w ∈ KS (m+p), ((ac p w (u++[true]):ℝ)+ac p w (u++[false])) :=
        sum_le_sum fun w _ => abs_sub_le_iff.2 ⟨by
          have : (0:ℝ) ≤ ac p w (u++[false]) := Nat.cast_nonneg _
          linarith,by
          have : (0:ℝ) ≤ ac p w (u++[true]) := Nat.cast_nonneg _
          linarith⟩
    _ = _ := by rw [sum_add_distrib,sum_ac (snoc_KS hu _),sum_ac (snoc_KS hu _)]; ring

/-- `R` does not increase with `n`. -/
lemma R_succ (h : m ≤ n) (u : List Bool) : R m (n+1) u ≤ R m n u := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le h
  have e : m+p+1-m = p+1 := by omega
  rw [R,R,e,Nat.add_sub_cancel_left]
  let D (q : ℕ) (w : List Bool) : ℝ := (ac q w (u++[true]):ℝ)-ac q w (u++[false])
  have k : ∑ w ∈ KS (m+p+1), |D (p+1) w| ≤ 3*∑ w ∈ KS (m+p), |D p w| := by
    rw [Es.sum_KS_cons]
    calc _ ≤ ∑ w ∈ KS (m+p), (|D p w|+(|D p w|+|D p (nx w)|)) := by
          refine sum_le_sum fun w hw => ?_
          have a : D (p+1) (false::w) = D p w := by simp only [D,ac,cs_false (ne_KS hw)]
          have b : D (p+1) (true::w) = D p w+D p (nx w) := by
            simp only [D,ac,cs_true (p := p) (y := w) (by rw [mem_KS.1 hw]; omega),List.count_append]
            push_cast; ring
          rw [a,b]; exact add_le_add le_rfl (abs_add_le _ _)
      _ = _ := by rw [sum_add_distrib,sum_add_distrib,sum_nx _ fun w => |D p w|]; ring
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  change (∑ w ∈ KS (m+p+1), |D (p+1) w|)*_ ≤ (∑ w ∈ KS (m+p), |D p w|)*_
  calc _ ≤ (3*∑ w ∈ KS (m+p), |D p w|)*(2*3^p) := mul_le_mul_of_nonneg_right k (by positivity)
    _ = _ := by ring

lemma mx_nonneg {g : List Bool → ℝ} (hg : ∀ y, 0 ≤ g y) : 0 ≤ mx h g := Real.iSup_nonneg fun _ => hg _

lemma T_nonneg (h m n : ℕ) : 0 ≤ T h m n :=
  sum_nonneg fun _ _ => mul_nonneg (by positivity) (mx_nonneg fun _ => R_nonneg _ _ _)

/-- The two expansions of a word have three times its length together. -/
lemma Lx_snoc (x : List Bool) : Lx (x++[false])+Lx (x++[true]) = 3*Lx x := by
  have k (b : Bool) : Wty ((x++[b])++[false]) = E false (Wty (x++[b])) := by
    cases x with
    | nil => simp [Wty,W,Wf]
    | cons c t => simp only [List.cons_append,Wty,W_snoc]
  unfold Lx Lty
  have f : Wty (x++[true]) = (Wty (x++[false])).map (!·) := Wty_flip x false
  rw [k,k,f]
  generalize Wty (x++[false]) = w
  have a := lenE_real false w
  have b := lenE_real false (w.map (!·))
  rw [d_not,List.length_map] at b
  push_cast at b
  have : ((E false w).length:ℝ)+(E false (w.map (!·))).length = 3*w.length := by rw [a,b]; ring
  exact_mod_cast this

lemma sum_Lx (j : ℕ) : ∑ x ∈ LS j, (Lx x:ℝ)/3^j = 1 := by
  induction j with
  | zero =>
    have : LS 0 = {[]} := by ext x; rw [mem_LS,mem_singleton,List.length_eq_zero_iff]
    rw [this,sum_singleton,Lx_nil]; norm_num
  | succ j ih =>
    rw [LS_succ,← ih]
    refine sum_congr rfl fun x _ => ?_
    have : (Lx (x++[false]):ℝ)+Lx (x++[true]) = 3*Lx x := by exact_mod_cast Lx_snoc x
    rw [← add_div,this,pow_succ]; field_simp

lemma T_le_one (h1 : h ≤ m) (h2 : m ≤ n) : T h m n ≤ 1 := by
  rw [← sum_Lx (m-h)]
  refine sum_le_sum fun x hx => mul_le_of_le_one_right (by positivity) (mx_le fun y hy => ?_)
  exact R_le_one (by rw [List.length_append,mem_LS.1 hx]; omega) h2

/-- **Lemma A.1, in `n`.** -/
theorem T_anti (h1 : m ≤ n) : T h m (n+1) ≤ T h m n :=
  sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (mx_le fun _ hy =>
    (R_succ h1 _).trans (le_mx (fun y => R m n (_++y)) hy)) (by positivity)

/-- **Lemma A.1, in `h`.** -/
theorem T_mono (h1 : h+1 ≤ m) : T h m n ≤ T (h+1) m n := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h1
  have a : h+1+j-h = j+1 := by omega
  rw [T,T,a,Nat.add_sub_cancel_left,LS_succ]
  refine sum_le_sum fun x _ => ?_
  have b (c : Bool) : mx h (fun y => R (h+1+j) n (x++[c]++y)) ≤
      mx (h+1) fun y => R (h+1+j) n (x++y) := mx_le fun y hy => by
    have := le_mx (h := h+1) (fun y => R (h+1+j) n (x++y)) (y := c::y) (by simp [hy])
    simpa using this
  have l : (Lx (x++[false]):ℝ)+Lx (x++[true]) = 3*Lx x := by exact_mod_cast Lx_snoc x
  calc _ ≤ (Lx (x++[false]):ℝ)/3^(j+1)*mx (h+1) (fun y => R (h+1+j) n (x++y))
        +(Lx (x++[true]):ℝ)/3^(j+1)*mx (h+1) (fun y => R (h+1+j) n (x++y)) :=
      add_le_add (mul_le_mul_of_nonneg_left (b _) (by positivity))
        (mul_le_mul_of_nonneg_left (b _) (by positivity))
    _ = _ := by rw [← add_mul,← add_div,l,pow_succ]; congr 1; field_simp

/-! ### Lemma 1 -/

/-- An almost additive function of words which changes its sign under complement. -/
structure Ad (S : List Bool → ℝ) (e : ℝ) : Prop where
  nil : S [] = 0
  add : ∀ u v, |S (u++v)-S u-S v| ≤ e
  odd : ∀ u, S (u.map (!·)) = -S u

lemma Ad.pos (a : Ad S e) : 0 ≤ e := (abs_nonneg _).trans (a.add [] [])

/-- `M_n(S)`: the mean over the types of depth `n`, with the normalisation of the note. -/
noncomputable def Mn (n : ℕ) (S : List Bool → ℝ) : ℝ := (∑ y ∈ KS n, |S (Wty y)|)/(2*3^n)

lemma Mn_nonneg (n : ℕ) (S : List Bool → ℝ) : 0 ≤ Mn n S := by unfold Mn; positivity

lemma flat_err (h0 : S [] = 0) (ha : ∀ u v, |S (u++v)-S u-S v| ≤ e) (l : List (List Bool)) :
    |S (l.flatMap Wty)-(l.map fun t => S (Wty t)).sum| ≤ e*l.length := by
  induction l with
  | nil => simp [h0]
  | cons t l ih =>
    rw [List.flatMap_cons,List.map_cons,List.sum_cons,List.length_cons]
    have := ha (Wty t) (l.flatMap Wty)
    calc _ = |(S (Wty t++l.flatMap Wty)-S (Wty t)-S (l.flatMap Wty))+
          (S (l.flatMap Wty)-(l.map fun t => S (Wty t)).sum)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (by push_cast; linarith)

lemma sum_count (K : Finset (List Bool)) (G : List Bool → ℝ) (l : List (List Bool))
    (hl : ∀ t ∈ l, t ∈ K) : (l.map G).sum = ∑ v ∈ K, (l.count v:ℝ)*G v := by
  induction l with
  | nil => simp
  | cons t l ih =>
    rw [List.map_cons,List.sum_cons,ih fun t ht => hl t (List.mem_cons_of_mem _ ht)]
    have : ∀ v ∈ K, ((t::l).count v:ℝ)*G v = (l.count v:ℝ)*G v+if t = v then G v else 0 := by
      intro v _
      rw [List.count_cons]; push_cast; simp only [beq_iff_eq]; split_ifs <;> ring
    rw [sum_congr rfl this,sum_add_distrib,sum_ite_eq K t,ite_eq_left (hl t (by simp))]; ring

lemma sum_len_cs (m p : ℕ) : ∑ y ∈ KS (m+p), ((cs p y).length:ℝ) = 3^p*2^(m+1) := by
  have := sum_su m p fun _ => 1
  simp only [su,List.map_const',List.sum_replicate,nsmul_eq_mul,mul_one,sum_const,Es.card_KS'] at this
  rw [this]; push_cast; rfl

lemma top_bound (a : Ad S e) (hw : w ∈ KS (m+p)) : |S (Wty w)| ≤
    ∑ u ∈ LS m, |(ac p w (u++[true]):ℝ)-ac p w (u++[false])| * |S (Wty (u++[true]))|
      +e*(cs p w).length := by
  have b := flat_err a.nil a.add (cs p w)
  rw [cs_flat,sum_count (KS m) (fun t => S (Wty t)) _ fun t ht => mem_cs hw ht,KS_eq,LS_succ] at b
  have c : ∀ u ∈ LS m, ((cs p w).count (u++[false]):ℝ)*S (Wty (u++[false]))+
      ((cs p w).count (u++[true]):ℝ)*S (Wty (u++[true])) =
      ((ac p w (u++[true]):ℝ)-ac p w (u++[false]))*S (Wty (u++[true])) := fun u _ => by
    have : Wty (u++[false]) = (Wty (u++[true])).map (!·) := Wty_flip u true
    rw [this,a.odd,ac,ac]; ring
  rw [sum_congr rfl c] at b
  have q := abs_sum_le_sum_abs (fun u => ((ac p w (u++[true]):ℝ)-ac p w (u++[false]))*
    S (Wty (u++[true]))) (LS m)
  simp only [abs_mul] at q
  have := abs_sub_abs_le_abs_sub (S (Wty w)) (∑ u ∈ LS m,
    ((ac p w (u++[true]):ℝ)-ac p w (u++[false]))*S (Wty (u++[true])))
  linarith

lemma low_bound (a : Ad S e) (hx : x.length = j) (h : ℕ) :
    ∑ y ∈ LS h, |S (Wty (x++y++[true]))| ≤ Lx x*(1/2*∑ y ∈ KS h, |S (Wty y)|+e*2^h) := by
  have b : 2*∑ y ∈ LS h, |S (Wty (x++y++[true]))| = ∑ y ∈ KS h, |S (Wty (x++y))| := by
    rw [KS_eq,LS_succ,mul_sum]
    refine sum_congr rfl fun y _ => ?_
    have : Wty (x++y++[false]) = (Wty (x++y++[true])).map (!·) := Wty_flip _ true
    rw [← List.append_assoc,← List.append_assoc,this,a.odd,abs_neg]; ring
  have c : ∑ y ∈ KS h, |S (Wty (x++y))| ≤ ∑ y ∈ KS h, su j (fun t => |S (Wty t)|+e) (x++y) := by
    refine sum_le_sum fun y _ => ?_
    have q := flat_err a.nil a.add (cs j (x++y))
    rw [cs_flat] at q
    have r : |((cs j (x++y)).map fun t => S (Wty t)).sum|+e*(cs j (x++y)).length ≤
        su j (fun t => |S (Wty t)|+e) (x++y) := by
      unfold su
      generalize cs j (x++y) = l
      induction l with
      | nil => simp
      | cons t l ih =>
        simp only [List.map_cons,List.sum_cons,List.length_cons]
        have := abs_add_le (S (Wty t)) (l.map fun t => S (Wty t)).sum
        push_cast; linarith
    have := abs_sub_abs_le_abs_sub (S (Wty (x++y))) ((cs j (x++y)).map fun t => S (Wty t)).sum
    linarith
  rw [sum_block h _ j x hx,sum_add_distrib,sum_const,Es.card_KS',nsmul_eq_mul] at c
  push_cast at c
  rw [← b,pow_succ] at c
  linarith

/-- **Lemma 1 with an additive error.** -/
theorem prefix_estimate (a : Ad S e) (h1 : h ≤ m) (h2 : m ≤ n) :
    Mn n S ≤ T h m n*(Mn h S+e*(2/3)^h)+e*(2/3)^m := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le h2
  set N := h+j+p
  have t : ∑ w ∈ KS N, |S (Wty w)| ≤ ∑ u ∈ LS (h+j), 2*3^p*R (h+j) N u*|S (Wty (u++[true]))|
      +e*(3^p*2^(h+j+1)) := by
    refine (sum_le_sum fun w hw => top_bound a hw).trans ?_
    rw [sum_add_distrib,← mul_sum]
    simp only [N]
    rw [sum_len_cs,sum_comm]
    refine add_le_add (sum_le_sum fun u _ => le_of_eq ?_) le_rfl
    rw [← sum_mul,R]; simp only [Nat.add_sub_cancel_left]; congr 1; field_simp
  have b : ∑ u ∈ LS (h+j), 2*3^p*R (h+j) N u*|S (Wty (u++[true]))| ≤
      2*3^p*(3^j*T h (h+j) N*(1/2*∑ y ∈ KS h, |S (Wty y)|+e*2^h)) := by
    rw [sum_split,T,Nat.add_sub_cancel_left,mul_sum,sum_mul,mul_sum]
    refine sum_le_sum fun x hx => ?_
    set r := mx h fun y => R (h+j) N (x++y)
    have r0 : 0 ≤ r := mx_nonneg fun _ => R_nonneg _ _ _
    calc _ ≤ ∑ y ∈ LS h, 2*3^p*r*|S (Wty (x++y++[true]))| := by
          refine sum_le_sum fun y hy => mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ?_ (by positivity)) (abs_nonneg _)
          exact le_mx (fun y => R (h+j) N (x++y)) (mem_LS.1 hy)
      _ ≤ 2*3^p*r*(Lx x*(1/2*∑ y ∈ KS h, |S (Wty y)|+e*2^h)) := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (low_bound a (mem_LS.1 hx) h) (by positivity)
      _ = _ := by field_simp
  have c := t.trans (add_le_add b le_rfl)
  unfold Mn
  rw [div_le_iff₀ (by positivity)]
  refine c.trans (le_of_eq ?_)
  simp only [N,div_pow,pow_add,pow_succ]
  field_simp

/-- `F_m`. -/
noncomputable def F (m : ℕ) : ℝ := (∑ y ∈ KS m, |(d (Wty y):ℝ)|)/(4*3^m)

lemma F_eq (m : ℕ) : F m = 1/2*Mn m fun w => (d w:ℝ) := by unfold F Mn; ring

lemma ad_d : Ad (fun w => (d w:ℝ)) 0 where
  nil := by simp [d]
  add u v := by rw [d_append]; push_cast; simp
  odd u := by rw [d_not]; push_cast; rfl

/-- **Lemma 1 (prefix estimate).** -/
theorem lemma1 (h1 : h ≤ m) (h2 : m ≤ n) : F n ≤ T h m n*F h := by
  have := prefix_estimate ad_d h1 h2
  rw [F_eq,F_eq]; linarith

/-- `F` does not increase. -/
theorem F_succ (n : ℕ) : F (n+1) ≤ F n := by
  unfold F
  have k : ∑ y ∈ KS (n+1), |(d (Wty y):ℝ)| ≤ 3*∑ y ∈ KS n, |(d (Wty y):ℝ)| := by
    rw [Es.sum_KS_cons]
    calc _ ≤ ∑ y ∈ KS n, (|(d (Wty y):ℝ)|+(|(d (Wty y):ℝ)|+|(d (Wty (nx y)):ℝ)|)) := by
          refine sum_le_sum fun y hy => ?_
          rw [split_false (ne_KS hy),split_true (ne_KS hy),d_append]; push_cast
          exact add_le_add le_rfl (abs_add_le _ _)
      _ = _ := by rw [sum_add_distrib,sum_add_distrib,sum_nx _ fun y => |(d (Wty y):ℝ)|]; ring
  rw [div_le_div_iff₀ (by positivity) (by positivity),pow_succ]
  nlinarith [show (0:ℝ) < 3^n by positivity]

end Kol.Kc
