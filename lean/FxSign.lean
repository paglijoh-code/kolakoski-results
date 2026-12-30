import FxTree

/-!
# structure/fixed-columns, §2: signed words, the maps s, x, y, r, and Proposition F

* `sw S`: the map of a signed word (a list of letters with signs), `cn S c`: its signed count of the
  letter c. `P_one`, `P_two`: the rule (P).
* `sK`, `xK`, `yK`, `rK`: the maps s, x, y, r = (xy⁻¹x)².
* `prop_F_a`, `prop_F_b`: Proposition F.
-/

namespace Kol.Fx
open List hiding cons
open Set MeasureTheory Filter Topology
open DZ.Ray (R tl cp Agr Cy fm cons)
open scoped Kol.Ca
open Kol.Ca (eg cy)

/-! ### Powers on finitely many digits -/

/-- V repeated 2^k times. -/
def dbl : ℕ → List Bool → List Bool
  | 0, V => V
  | k+1, V => dbl k (V++V)

lemma dbl_len (k : ℕ) (V : List Bool) : (dbl k V).length = 2^k*V.length := by
  induction k generalizing V with
  | zero => simp [dbl]
  | succ k ih => rw [dbl,ih,length_append]; ring

lemma gw_dbl (k : ℕ) (V : List Bool) : gw (dbl k V) = gw V^(2^k) := by
  induction k generalizing V with
  | zero => simp [dbl]
  | succ k ih => rw [dbl,ih,gw_app,← sq,← pow_mul,← pow_succ']

lemma E_two (a : Bool) {U : List Bool} (h : Even U.length) (V : List Bool) :
    E a (U++V) = E a U++E a V := by
  rw [E_append,bodd_even.2 h,Bool.xor_false]

lemma E_dbl (a : Bool) (k : ℕ) {V : List Bool} (h : Even V.length) :
    E a (dbl k V) = dbl k (E a V) := by
  induction k generalizing V with
  | zero => rfl
  | succ k ih => rw [dbl,ih (by rw [length_append]; exact h.add h),E_two a h]; rfl

/-- **The order of every map on 2k digits divides 2^k.** -/
theorem dbl_fix (k : ℕ) : ∀ (V t : List Bool), t.length ≤ 2*k → Bf (dbl k V) t = t := by
  induction k with
  | zero => intro V t h; rw [length_eq_zero_iff.1 (by omega : t.length = 0)]; rfl
  | succ k ih =>
    intro V t h
    have e1 : Even (V++V).length := by rw [length_append]; exact Even.add_self _
    have e2 : ∀ a, Even (E a (V++V)).length := fun a => by
      rw [len_E,valsum_append]; exact Even.add_self _
    have p : ∀ {U : List Bool}, Even U.length → (dbl k U).length.bodd = false := fun {U} u => by
      rw [bodd_even,dbl_len]; exact u.mul_left _
    match t, h with
    | [], _ => rfl
    | [a], _ =>
      show (a ^^ (dbl k (V++V)).length.bodd)::Bf _ [] = _
      rw [p e1,Bool.xor_false]; rfl
    | a::b::t, h =>
      show (a ^^ (dbl k (V++V)).length.bodd)::(b ^^ (E a (dbl k (V++V))).length.bodd)::
        Bf (E b (E a (dbl k (V++V)))) t = _
      rw [E_dbl a k e1,E_dbl b k (e2 a),p e1,p (e2 a),ih _ _ (by simp at h; omega),
        Bool.xor_false,Bool.xor_false]

lemma pow_fix (k : ℕ) (V : List Bool) (s : R) : ρ (2*k) ((gw V^(2^k)) s) = ρ (2*k) s := by
  rw [← gw_dbl,pre_gw,dbl_fix k V _ (DZ.Ray.length_pre _ _).le]

/-- In particular c^{2^k} fixes all strings of 2k digits. -/
lemma gw_rep (n : ℕ) (c : Bool) : gw (replicate n c) = eg c^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [replicate_succ,gw_cons',ih,pow_succ]

theorem rep_fix (k : ℕ) (c : Bool) (t : List Bool) (h : t.length ≤ 2*k) :
    Bf (replicate (2^k) c) t = t := by
  have e : ∀ (k n : ℕ), dbl k (replicate n c) = replicate (2^k*n) c := fun k => by
    induction k with
    | zero => intro n; rw [dbl,pow_zero,one_mul]
    | succ k ih => intro n; rw [dbl,replicate_append_replicate,ih]; congr 1; ring
  have := dbl_fix k (replicate 1 c) t h
  rwa [e,mul_one] at this

/-! ### Signed words -/

/-- The map of a letter with its sign (`true` for +). -/
def lt (p : Bool×Bool) : Equiv.Perm R := if p.2 then eg p.1 else (eg p.1)⁻¹
/-- The map of a signed word. -/
def sw : List (Bool×Bool) → Equiv.Perm R
  | [] => 1
  | p::S => sw S*lt p
/-- The signed count of the letter c. -/
def cn (S : List (Bool×Bool)) (c : Bool) : ℤ :=
  (S.map fun p => if p.1 = c then (if p.2 then (1:ℤ) else -1) else 0).sum

lemma sw_app (S T : List (Bool×Bool)) : sw (S++T) = sw T*sw S := by
  induction S with
  | nil => exact (mul_one _).symm
  | cons c S ih => rw [cons_append,sw,ih,sw,mul_assoc]
lemma cn_app (S T : List (Bool×Bool)) (c : Bool) : cn (S++T) c = cn S c+cn T c := by
  rw [cn,map_append,sum_append]; rfl
lemma cn_cons (p : Bool×Bool) (S : List (Bool×Bool)) (c : Bool) :
    cn (p::S) c = (if p.1 = c then (if p.2 then (1:ℤ) else -1) else 0)+cn S c := by
  rw [cn,map_cons,sum_cons]; rfl

/-- A word as a signed word. -/
lemma sw_pos (V : List Bool) : sw (V.map fun c => (c,true)) = gw V := by
  induction V with
  | nil => rfl
  | cons c V ih => rw [map_cons,sw,ih]; rfl

lemma lt_GG (p : Bool×Bool) : lt p ∈ GG := by
  rw [lt]; split
  · exact eg_GG _
  · exact inv_mem (eg_GG _)
lemma sw_GG (S : List (Bool×Bool)) : sw S ∈ GG := by
  induction S with
  | nil => exact one_mem _
  | cons c V ih => exact mul_mem ih (lt_GG c)
lemma sw_Au (S : List (Bool×Bool)) : sw S ∈ Au := GG_le (sw_GG S)

lemma sw_inv (S : List (Bool×Bool)) : sw (S.reverse.map fun p => (p.1,!p.2)) = (sw S)⁻¹ := by
  induction S with
  | nil => exact inv_one.symm
  | cons p S ih =>
    rw [reverse_cons,map_append,sw_app,ih,sw,mul_inv_rev]
    congr 1
    obtain ⟨c,e⟩ := p
    cases e
    · exact (one_mul _).trans (inv_inv _).symm
    · exact one_mul _

/-- Every element of G is the map of a signed word. -/
theorem GG_sw {g : Equiv.Perm R} (h : g ∈ GG) : ∃ S, sw S = g := by
  refine Subgroup.closure_induction ?_ ⟨[],rfl⟩ ?_ ?_ h
  · rintro _ ⟨c,rfl⟩; exact ⟨[(c,true)],one_mul _⟩
  · rintro _ _ _ _ ⟨S,rfl⟩ ⟨T,rfl⟩; exact ⟨T++S,sw_app _ _⟩
  · rintro _ _ ⟨S,rfl⟩; exact ⟨_,sw_inv S⟩

/-- A word that acts as the signed word S on 2k digits. -/
def wk' (k : ℕ) : List (Bool×Bool) → List Bool
  | [] => []
  | p::S => (if p.2 then [p.1] else replicate (2^k-1) p.1)++wk' k S

theorem sw_word (k : ℕ) (S : List (Bool×Bool)) (u : R) :
    ρ (2*k) (sw S u) = Bf (wk' k S) (ρ (2*k) u) := by
  induction S generalizing u with
  | nil => exact (Bf_nil_left _).symm
  | cons p S ih =>
    show ρ (2*k) (sw S (lt p u)) = _
    rw [ih,wk',Bf_append]
    congr 1
    obtain ⟨c,e⟩ := p
    cases e
    · show ρ (2*k) ((eg c)⁻¹ u) = Bf (replicate (2^k-1) c) _
      have h := pow_fix k [c] ((eg c)⁻¹ u)
      rw [gw_one] at h
      rw [← h,← pre_gw,gw_rep,← Equiv.Perm.mul_apply]
      congr 2
      rw [← pow_sub_one_mul (pow_ne_zero k two_ne_zero),mul_assoc,mul_inv_cancel,mul_one]
    · show ρ (2*k) (eg c u) = Bf [c] _
      rw [← pre_gw,gw_one]

/-! ### The rule (P) -/

lemma eg_zero (c : Bool) (u : R) : eg c u 0 = !u 0 := DZ.Ray.g_zero c u
lemma eg_one (c : Bool) (u : R) : eg c u 1 = (u 1 ^^ !c) := by
  show tl (DZ.Ray.g c u) 0 = _
  rw [DZ.Ray.tl_g]
  cases c
  · show DZ.Ray.g (u 0) (tl u) 0 = _
    rw [DZ.Ray.g_zero,Bool.not_false,Bool.xor_true]; rfl
  · show DZ.Ray.g (u 0) (DZ.Ray.g (u 0) (tl u)) 0 = _
    rw [DZ.Ray.g_zero,DZ.Ray.g_zero,Bool.not_not,Bool.not_true,Bool.xor_false]; rfl

lemma lt_zero (p : Bool×Bool) (u : R) : lt p u 0 = !u 0 := by
  obtain ⟨c,e⟩ := p
  cases e
  · show (eg c)⁻¹ u 0 = _
    have := eg_zero c ((eg c)⁻¹ u)
    rw [show eg c ((eg c)⁻¹ u) = u from (eg c).apply_symm_apply u] at this
    rw [this,Bool.not_not]
  · exact eg_zero c u
lemma lt_one (p : Bool×Bool) (u : R) : lt p u 1 = (u 1 ^^ !p.1) := by
  obtain ⟨c,e⟩ := p
  cases e
  · show (eg c)⁻¹ u 1 = _
    have := eg_one c ((eg c)⁻¹ u)
    rw [show eg c ((eg c)⁻¹ u) = u from (eg c).apply_symm_apply u] at this
    rw [this,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
  · exact eg_one c u

/-- The signed length. -/
def sl (S : List (Bool×Bool)) : ℤ := cn S false+cn S true
/-- The signed letter sum. -/
def ss (S : List (Bool×Bool)) : ℤ := cn S false+2*cn S true

/-- **(P), first digit.** -/
theorem P_one (S : List (Bool×Bool)) (u : R) :
    (Odd (sl S) → sw S u 0 ≠ u 0) ∧ (Even (sl S) → sw S u 0 = u 0) := by
  have : ∀ u : R, sw S u 0 = (u 0 ^^ decide (Odd (sl S))) := by
    induction S with
    | nil => intro u; simp [sw,sl,cn]
    | cons p S ih =>
      intro u
      show sw S (lt p u) 0 = _
      rw [ih,lt_zero]
      have : decide (Odd (sl (p::S))) = !decide (Odd (sl S)) := by
        rw [sl,cn_cons,cn_cons]
        obtain ⟨c,e⟩ := p
        cases c <;> cases e <;> simp only [sl] <;> simp [Int.odd_iff] <;>
          (rw [← decide_not]; congr 1; apply propext; omega)
      rw [this]; cases u 0 <;> cases decide (Odd (sl S)) <;> rfl
  rw [this]
  refine ⟨fun h => ?_,fun h => ?_⟩
  · rw [decide_eq_true h]; cases u 0 <;> decide
  · rw [decide_eq_false (Int.not_odd_iff_even.2 h),Bool.xor_false]
/-- **(P), second digit.** -/
theorem P_two (S : List (Bool×Bool)) (u : R) :
    (Odd (ss S) → sw S u 1 ≠ u 1) ∧ (Even (ss S) → sw S u 1 = u 1) := by
  have : ∀ u : R, sw S u 1 = (u 1 ^^ decide (Odd (ss S))) := by
    induction S with
    | nil => intro u; simp [sw,ss,cn]
    | cons p S ih =>
      intro u
      show sw S (lt p u) 1 = _
      rw [ih,lt_one]
      have : decide (Odd (ss (p::S))) = ((!p.1) ^^ decide (Odd (ss S))) := by
        rw [ss,cn_cons,cn_cons]
        obtain ⟨c,e⟩ := p
        cases c <;> cases e <;> simp only [ss] <;> simp [Int.odd_iff] <;>
          rw [← decide_not] <;> congr 1 <;> apply propext <;> omega
      rw [this,Bool.xor_assoc]
  rw [this]
  refine ⟨fun h => ?_,fun h => ?_⟩
  · rw [decide_eq_true h]; cases u 1 <;> decide
  · rw [decide_eq_false (Int.not_odd_iff_even.2 h),Bool.xor_false]

/-! ### Four maps -/

lemma eg_inv_cons (c a : Bool) (u : R) :
    (eg c)⁻¹ (cons a u) = cons (!a) ((((eg (!a))^(val c))⁻¹ : Equiv.Perm R) u) := by
  rw [Equiv.Perm.inv_eq_iff_eq,eg_cons,Bool.not_not]
  congr 1
  exact (((eg (!a))^(val c)).apply_symm_apply u).symm

/-- s = AB⁻¹A. -/
def sK : Equiv.Perm R := eg false*(eg true)⁻¹*eg false
/-- x = A⁻¹B. -/
def xK : Equiv.Perm R := (eg false)⁻¹*eg true
/-- y = BA⁻¹. -/
def yK : Equiv.Perm R := eg true*(eg false)⁻¹
/-- r = (xy⁻¹x)². -/
def rK : Equiv.Perm R := (xK*yK⁻¹*xK)^2

/-- s changes the first digit and nothing else. -/
theorem s_app (a : Bool) (u : R) : sK (cons a u) = cons (!a) u := by
  show eg false ((eg true)⁻¹ (eg false (cons a u))) = _
  rw [eg_cons,eg_inv_cons,eg_cons,Bool.not_not]
  congr 1
  rw [Bool.not_not]
  show ((eg a)^1*((eg a)^2)⁻¹*(eg a)^1) u = u
  rw [show (eg a)^1*((eg a)^2)⁻¹*(eg a)^1 = 1 by group]; rfl
/-- x = (A,B). -/
theorem x_app (a : Bool) (u : R) : xK (cons a u) = cons a (eg a u) := by
  show (eg false)⁻¹ (eg true (cons a u)) = _
  rw [eg_cons,eg_inv_cons,Bool.not_not]
  congr 1
  show (((eg a)^1)⁻¹*(eg a)^2) u = _
  rw [show ((eg a)^1)⁻¹*(eg a)^2 = eg a by group]
/-- y = (B,A). -/
theorem y_app (a : Bool) (u : R) : yK (cons a u) = cons a (eg (!a) u) := by
  show eg true ((eg false)⁻¹ (cons a u)) = _
  rw [eg_inv_cons,eg_cons,Bool.not_not]
  congr 1
  show ((eg !a)^2*((eg !a)^1)⁻¹) u = _
  rw [show (eg !a)^2*((eg !a)^1)⁻¹ = eg !a by group]

lemma ext_cons {e e' : Equiv.Perm R} (h : ∀ a u, e (cons a u) = e' (cons a u)) : e = e' :=
  Equiv.ext fun x => by rw [← DZ.Ray.cons_tl x]; exact h _ _

theorem s_sq : sK*sK = 1 := ext_cons fun a u => by
  show sK (sK (cons a u)) = cons a u
  rw [s_app,s_app,Bool.not_not]
lemma s_inv : sK⁻¹ = sK := inv_eq_of_mul_eq_one_left s_sq
theorem A_eq : eg false = sK*xK := ext_cons fun a u => by
  show _ = sK (xK (cons a u))
  rw [x_app,s_app,eg_cons]; rfl
/-- B = sx². -/
theorem B_eq : eg true = sK*xK^2 := by
  have : xK = (eg false)⁻¹*eg true := rfl
  rw [sq,← mul_assoc,← A_eq,this,mul_inv_cancel_left]
/-- y = sxs. -/
theorem y_eq : yK = sK*xK*sK := ext_cons fun a u => by
  show _ = sK (xK (sK (cons a u)))
  rw [s_app,x_app,s_app,y_app,Bool.not_not]
/-- JxJ = y⁻¹ = sx⁻¹s. -/
theorem JxJ : JJ*xK*JJ = yK⁻¹ ∧ yK⁻¹ = sK*xK⁻¹*sK := by
  constructor
  · have e : JJ*xK*JJ = (JJ*(eg false)⁻¹*JJ)*(JJ*eg true*JJ) := by
      have := JJ_sq
      calc _ = JJ*(eg false)⁻¹*1*eg true*JJ := by rw [xK]; group
        _ = _ := by rw [← this]; group
    rw [e,JJ_eg]
    have : JJ*(eg false)⁻¹*JJ = eg false := by
      rw [← JJ_eg false]
      calc _ = (JJ*JJ)*eg false*(JJ*JJ) := by group
        _ = _ := by rw [JJ_sq,one_mul,mul_one]
    rw [this,yK,mul_inv_rev,inv_inv]
  · rw [y_eq,mul_inv_rev,mul_inv_rev,s_inv,mul_assoc]

/-! ### Proposition F -/

/-- xy⁻¹x as a signed word: read from the first letter crossed, x = B then A⁻¹. -/
def Sx : List (Bool×Bool) := [(true,true),(false,false)]
def Sy' : List (Bool×Bool) := [(true,false),(false,true)]
/-- The signed word of r. -/
def Sr : List (Bool×Bool) := (Sx++Sy'++Sx)++(Sx++Sy'++Sx)

lemma sw_Sx : sw Sx = xK := by show (1*lt _)*lt _ = _; rw [one_mul]; rfl
lemma sw_Sy' : sw Sy' = yK⁻¹ := by
  show (1*lt _)*lt _ = _; rw [one_mul,yK,mul_inv_rev,inv_inv]; rfl
lemma sw_Sr : sw Sr = rK := by
  rw [Sr,sw_app,sw_app,sw_app,sw_Sx,sw_Sy',rK,sq]; simp only [mul_assoc]

/-- **Proposition F(a)**, the counts of r. -/
theorem Sr_counts : cn Sr false = -2 ∧ cn Sr true = 2 ∧ ss Sr = 2 := by decide

lemma U_app (a : Bool) (u : R) :
    (xK*yK⁻¹*xK) (cons a u) = cons a ((eg a*(eg !a)⁻¹*eg a) u) := by
  show xK (yK⁻¹ (xK (cons a u))) = _
  have : ∀ v, yK⁻¹ (cons a v) = cons a ((eg !a)⁻¹ v) := fun v => by
    rw [Equiv.Perm.inv_eq_iff_eq,y_app]
    congr 1; exact ((eg !a).apply_symm_apply v).symm
  rw [x_app,this,x_app]; rfl

/-- A finite test: if a word for S moves every string of four digits with a property, then S moves
every column with this property. -/
lemma test (S : List (Bool×Bool)) (p : List Bool → Bool)
    (h : ∀ a b c d, p [a,b,c,d] = true → Bf (wk' 2 S) [a,b,c,d] ≠ [a,b,c,d]) (u : R)
    (hp : p [u 0,u 1,u 2,u 3] = true) : sw S u ≠ u := fun q => by
  have := sw_word 2 S u
  rw [q] at this
  exact h _ _ _ _ hp this.symm

/-- **Proposition F(a)**: r fixes every column that begins with 1 and moves every column that
begins with 2. -/
theorem prop_F_a (u : R) : rK u = u ↔ u 0 = false := by
  constructor
  · intro h
    by_contra q
    rw [← sw_Sr] at h
    refine test Sr (fun l => l.head!) ?_ u ?_ h
    · decide +kernel
    · show u 0 = true
      cases e : u 0
      · exact absurd e q
      · rfl
  · intro h
    rw [← DZ.Ray.cons_tl u,h,rK,sq,Equiv.Perm.mul_apply,U_app,U_app]
    congr 1
    show (sK*sK) (tl u) = _
    rw [s_sq]; rfl

/-- The cube of r has the same fixed columns. -/
theorem r_cube (u : R) : (rK^3) u = u ↔ u 0 = false := by
  constructor
  · intro h
    by_contra q
    have e : sw (Sr++Sr++Sr) = rK^3 := by rw [sw_app,sw_app,sw_Sr,pow_succ,sq,mul_assoc]
    rw [← e] at h
    refine test (Sr++Sr++Sr) (fun l => l.head!) ?_ u ?_ h
    · decide +kernel
    · show u 0 = true
      cases e : u 0
      · exact absurd e q
      · rfl
  · intro h
    have := (prop_F_a u).2 h
    show rK (rK (rK u)) = u
    rw [this,this,this]

/-- **Proposition F(b)**: for every n there are a (nonempty) word that fixes all strings of n digits
and a word that acts on all strings of n digits as r. -/
theorem prop_F_b (n : ℕ) :
    (∀ t : List Bool, t.length ≤ n → Bf (replicate (2^n) false) t = t) ∧
    ∃ V : List Bool, ∀ u : R, ρ n (gw V u) = ρ n (rK u) := by
  refine ⟨fun t h => rep_fix n false t (by omega),wk' n Sr,fun u => ?_⟩
  have := sw_word n Sr u
  rw [← pre_gw,sw_Sr] at this
  exact Ca.pre_agr.2 ((Ca.pre_agr.1 this.symm).mono (by omega))
end Kol.Fx
#print axioms Kol.Fx.prop_F_a
#print axioms Kol.Fx.prop_F_b
