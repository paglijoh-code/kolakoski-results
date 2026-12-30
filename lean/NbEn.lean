import NbMain

/-!
# extreme-neighbours, Theorem 5: energy of the tile biases

For a row v, `en t v y` is the sum of |tile|·bias² over the t-tiles below v. Refining tiles never lowers
it (the finite form of orthogonal martingale increments), and an unpaired height gives a definite gain.
-/

namespace Kol.Nb
open List Kol.Lc Kol.Lc.Cut Kol.FS Kol.Oh Filter Topology

variable {θ : ℝ} {j m n t : ℕ} {c w y z : Ray} {u v : List Bool}

/-! ### Every 13 consecutive letters contain 22 -/

lemma grid : ∀ w ∈ Oh.gr 13, [true,true] <:+: w := by decide +kernel

/-- A nonnegative additive function of rows that is ≥ q on every 22 is ≥ q(|v|/13-1). -/
lemma chop {f : List Bool → Ray → ℝ} {q : ℝ} (app : ∀ u v y, f (u++v) y = f u y+f v (cr u y))
    (nn : ∀ v y, 0 ≤ f v y) (q0 : 0 ≤ q) (one : ∀ y, q ≤ f [true,true] y) (l : ℕ) :
    ∀ (v : List Bool) (y : Ray), v.length ≤ l → DB.Smooth v → q*((v.length : ℝ)/13-1) ≤ f v y := by
  induction l with
  | zero =>
    intro v y h _
    refine le_trans ?_ (nn v y)
    rw [Nat.le_zero.1 h]
    exact mul_nonpos_of_nonneg_of_nonpos q0 (by norm_num)
  | succ l ih =>
    intro v y h hv
    obtain k | k := lt_or_ge v.length 13
    · refine le_trans (mul_nonpos_of_nonneg_of_nonpos q0 ?_) (nn v y)
      have : (v.length : ℝ) ≤ 13 := by exact_mod_cast k.le
      linarith
    · have e := take_append_drop 13 v
      have su : DB.Smooth (v.take 13) := DB.smooth_infix (take_prefix _ _).isInfix hv
      have g := mem_gr su
      rw [length_take,min_eq_left k] at g
      obtain ⟨a,b,hab⟩ := grid _ g
      have p : q ≤ f (v.take 13) y := by
        rw [← hab,app,app]
        linarith [nn a y,nn b (cr (a++[true,true]) y),one (cr a y)]
      have r := ih (v.drop 13) (cr (v.take 13) y) (by rw [length_drop]; omega)
        (DB.smooth_infix (drop_suffix _ _).isInfix hv)
      rw [length_drop,Nat.cast_sub k] at r
      rw [← e,app,e]
      push_cast at r
      linarith

lemma chop' {f : List Bool → Ray → ℝ} {q : ℝ} (app : ∀ u v y, f (u++v) y = f u y+f v (cr u y))
    (nn : ∀ v y, 0 ≤ f v y) (q0 : 0 ≤ q) (one : ∀ y, q ≤ f [true,true] y) (hv : DB.Smooth v)
    (h : 26 ≤ v.length) (y : Ray) : q*v.length ≤ 26*f v y := by
  have a := chop app nn q0 one _ v y le_rfl hv
  have b : (26 : ℝ) ≤ v.length := by exact_mod_cast h
  have := mul_le_mul_of_nonneg_left b q0
  linarith

/-! ### Shortest and longest tiles of a 2 -/

/-- ℓ₋(t). -/
noncomputable def lo (t : ℕ) : ℝ := ⨅ y : Ray, M t [true] y
/-- ℓ₊(t). -/
noncomputable def hi (t : ℕ) : ℝ := ⨆ y : Ray, M t [true] y
/-- M(t) = ℓ₊(t)/ℓ₋(t). -/
noncomputable def ra (t : ℕ) : ℝ := hi t/lo t

lemma lo_le (t : ℕ) (y : Ray) : lo t ≤ M t [true] y :=
  ciInf_le (f := fun y : Ray => M t [true] y) ⟨0,by rintro _ ⟨y,rfl⟩; exact M_nonneg _ _ _⟩ y
lemma le_hi (t : ℕ) (y : Ray) : M t [true] y ≤ hi t :=
  le_ciSup (f := fun y : Ray => M t [true] y) ⟨2^t,by rintro _ ⟨y,rfl⟩; exact M_one _ _ _⟩ y
lemma lo_one (t : ℕ) : 1 ≤ lo t := le_ciInf fun y => by
  have := M_ge [true] y t; simpa using this
lemma lo_pos (t : ℕ) : 0 < lo t := by linarith [lo_one t]
lemma lo_hi (t : ℕ) : lo t ≤ hi t := (lo_le t fun _ => true).trans (le_hi t _)
lemma hi_pos (t : ℕ) : 0 < hi t := (lo_pos t).trans_le (lo_hi t)
lemma ra_one (t : ℕ) : 1 ≤ ra t := (one_le_div (lo_pos t)).2 (lo_hi t)

lemma M_succ (t : ℕ) (v : List Bool) (y : Ray) : M t v y ≤ M (t+1) v y := by
  rw [len_M]; exact Nat.cast_le.2 (length_le_valsum _)
lemma M_two (t : ℕ) (v : List Bool) (y : Ray) : M (t+1) v y ≤ 2*M t v y := by
  have a := sum_d (Ex t v y)
  have b := (abs_le.1 (DZ.Ray.abs_dR (Ex t v y))).2
  rw [← len_M] at a
  change _ ≤ M t v y at b
  change 2*M (t+1) v y = 3*M t v y+_ at a
  linarith
lemma hi_succ (t : ℕ) : hi t ≤ hi (t+1) := ciSup_le fun y => (M_succ t _ y).trans (le_hi _ y)
/-- A t-tile of a letter 1 is not longer than ℓ₊(t). -/
lemma le_hi' : ∀ (t : ℕ) (a : Bool) (y : Ray), M t [a] y ≤ hi t
  | t,true,y => le_hi t y
  | 0,false,y => by
    have : M 0 [false] y = 1 := by simp [M,Ex]
    rw [this]; exact (lo_one 0).trans (lo_hi 0)
  | t+1,false,y => (show M (t+1) [false] y = M t [y 0] (tl y) by
      unfold M; change ((Ex t (E (y 0) [false]) (tl y)).length : ℝ) = _
      cases y 0 <;> rfl) ▸ (le_hi' t (y 0) (tl y)).trans (hi_succ t)

lemma M_hi (t : ℕ) : ∀ (v : List Bool) (y : Ray), M t v y ≤ v.length*hi t
  | [],y => by simp [M_nil]
  | c::v,y => by
    rw [show c::v = [c]++v from rfl,M_app,length_append,length_singleton]
    push_cast
    linarith [le_hi' t c y,M_hi t v (cr [c] y)]

/-- At most 26M/ℓ₋(t) tiles of height t. -/
lemma M_lo (t : ℕ) (hv : DB.Smooth v) (h : 26 ≤ v.length) (y : Ray) :
    lo t*v.length ≤ 26*M t v y :=
  chop' (M_app t) (M_nonneg t) (lo_pos t).le (fun y => by
    rw [show [true,true] = [true]++[true] from rfl,M_app]
    linarith [lo_le t y,M_nonneg t [true] (cr [true] y)]) hv h y

/-- The two values of the last colour: the next lengths add up to three times the length. -/
lemma M_flip (t : ℕ) (x : Ray) : ∃ y, M (t+2) [true] x+M (t+2) [true] y = 3*M (t+1) [true] x := by
  let y : Ray := fun i => if i = t then !x i else x i
  have e : ex t y = ex t x := Ex_congr _ _ fun i hi => ite_eq_right (by omega)
  refine ⟨y,?_⟩
  have a := sum_d (Ex (t+1) [true] x)
  have b := sum_d (Ex (t+1) [true] y)
  rw [← len_M] at a b
  have e1 : Ex (t+1) [true] y = (Ex (t+1) [true] x).map not := by
    rw [Ex_snoc,Ex_snoc,show y t = !x t from ite_eq_left rfl,← E_not_map]
    exact congrArg _ e
  have e2 : ((Ex (t+1) [true] y).length : ℝ) = (Ex (t+1) [true] x).length := by
    rw [e1,length_map]
  have e3 : (d (Ex (t+1) [true] y) : ℝ) = -(d (Ex (t+1) [true] x) : ℝ) := by
    rw [e1,DZ.Ray.d_not]; push_cast; ring
  rw [e2,e3] at b
  change _ = 3*((Ex (t+1) [true] x).length : ℝ)
  linarith

/-- M is nondecreasing. -/
lemma ra_succ (t : ℕ) : ra (t+1) ≤ ra (t+2) := by
  have a : 3/2*hi (t+1) ≤ hi (t+2) := by
    have : hi (t+1) ≤ 2/3*hi (t+2) := ciSup_le fun x => by
      obtain ⟨y,e⟩ := M_flip t x
      linarith [le_hi (t+2) x,le_hi (t+2) y]
    linarith
  have b : lo (t+2) ≤ 3/2*lo (t+1) := by
    have : 2/3*lo (t+2) ≤ lo (t+1) := le_ciInf fun x => by
      obtain ⟨y,e⟩ := M_flip t x
      linarith [lo_le (t+2) x,lo_le (t+2) y]
    linarith
  unfold ra
  rw [div_le_div_iff₀ (lo_pos _) (lo_pos _)]
  have p := mul_le_mul_of_nonneg_left b (hi_pos (t+1)).le
  have q := mul_le_mul_of_nonneg_right a (lo_pos (t+1)).le
  linarith
lemma ra_mono {s t : ℕ} (hs : 1 ≤ s) (h : s ≤ t) : ra s ≤ ra t := by
  induction t, h using Nat.le_induction with
  | base => rfl
  | succ t h ih =>
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' (hs.trans h)
    exact ih.trans (ra_succ r)
lemma ra_double (t : ℕ) : ra (t+1) ≤ 2*ra t := by
  have a : hi (t+1) ≤ 2*hi t := ciSup_le fun y => (M_two t _ y).trans (by linarith [le_hi t y])
  have b : lo t ≤ lo (t+1) := le_ciInf fun y => (lo_le t y).trans (M_succ t _ y)
  unfold ra
  rw [← mul_div_assoc,div_le_div_iff₀ (lo_pos _) (lo_pos _)]
  have p := mul_le_mul_of_nonneg_right a (lo_pos t).le
  have q := mul_le_mul_of_nonneg_left b (hi_pos t).le
  linarith
lemma ra_pow (t i : ℕ) : ra (t+i) ≤ 2^i*ra t := by
  induction i with
  | zero => simp
  | succ i ih => have := ra_double (t+i); rw [pow_succ',← Nat.add_assoc]; linarith

/-! ### Energy -/

/-- Σ |tile|·bias² over the t-tiles below v. -/
noncomputable def en (t : ℕ) : List Bool → Ray → ℝ
  | [],_ => 0
  | c::v,y => D t [c] y^2/M t [c] y+en t v (Lc.g c y)

lemma en_one (t : ℕ) (a : Bool) (y : Ray) : en t [a] y = D t [a] y^2/M t [a] y := by simp [en]
lemma en_app (t : ℕ) : ∀ (u v : List Bool) (y : Ray), en t (u++v) y = en t u y+en t v (cr u y)
  | [],v,y => by simp [en,cr]
  | c::u,v,y => by
    rw [cons_append,en,en,en_app t u v]; exact (add_assoc _ _ _).symm

lemma M_pos (t : ℕ) (a : Bool) (y : Ray) : 0 < M t [a] y := by
  have := M_ge [a] y t; rw [length_singleton] at this; push_cast at this; linarith

/-- Σ |tile|·(bias-F)². -/
noncomputable def var (F : ℝ) (t : ℕ) (v : List Bool) (y : Ray) : ℝ :=
  en t v y-2*F*D t v y+F^2*M t v y
lemma var_app (F : ℝ) (t : ℕ) (u v : List Bool) (y : Ray) :
    var F t (u++v) y = var F t u y+var F t v (cr u y) := by
  unfold var; rw [en_app,D_app,M_app]; ring
lemma var_one (F : ℝ) (t : ℕ) (a : Bool) (y : Ray) :
    var F t [a] y = M t [a] y*(D t [a] y/M t [a] y-F)^2 := by
  have := (M_pos t a y).ne'
  unfold var; rw [en_one]; field_simp; ring
lemma var_nonneg (F : ℝ) (t : ℕ) : ∀ (v : List Bool) (y : Ray), 0 ≤ var F t v y
  | [],y => by simp [var,en,D_nil,M_nil]
  | c::v,y => by
    rw [show c::v = [c]++v from rfl,var_app,var_one]
    exact add_nonneg (mul_nonneg (M_pos t c y).le (sq_nonneg _)) (var_nonneg F t v _)

lemma D_psi (t : ℕ) (y : Ray) : D t [true] y/M t [true] y = psi t y := by
  rw [div_eq_iff (M_pos t true y).ne']; exact d_ex t y

/-- At an unpaired height every 22 has a poor half. -/
lemma poor_half {a b r F : ℝ} (hp : ¬Pair θ t) (a0 : 0 < a) (ha : θ*del t ≤ a) (r0 : 0 ≤ r)
    (hb : a+r = b) (hF : b ≤ F) (y : Ray) : r^2*lo t ≤ var F t [true,true] y := by
  rw [show [true,true] = [true]++[true] from rfl,var_app,var_one,var_one,D_psi,D_psi]
  have key (z : Ray) (hz : psi t z < a) : r^2*lo t ≤ M t [true] z*(psi t z-F)^2 := by
    have q : r^2 ≤ (psi t z-F)^2 := by
      rw [show (psi t z-F)^2 = (F-psi t z)^2 by ring]
      exact pow_le_pow_left₀ r0 (by linarith) 2
    calc r^2*lo t ≤ (psi t z-F)^2*M t [true] z :=
          mul_le_mul q (lo_le t z) (lo_pos t).le (sq_nonneg _)
      _ = _ := mul_comm _ _
  have nn (z : Ray) : 0 ≤ M t [true] z*(psi t z-F)^2 := mul_nonneg (M_nonneg _ _ _) (sq_nonneg _)
  obtain k | k := lt_or_ge (psi t y) a
  · linarith [key y k,nn (cr [true] y)]
  · obtain k' | k' := lt_or_ge (psi t (cr [true] y)) a
    · linarith [key _ k',nn y]
    · refine absurd ⟨y,Or.inl ⟨by linarith,?_⟩,?_,?_⟩ hp
      · exact a0.trans_le k'
      · exact (ha.trans k).trans (le_abs_self _)
      · exact (ha.trans k').trans (le_abs_self _)

/-! ### Refining the tiles -/

lemma cr_E : ∀ (v : List Bool) (y : Ray), cr (E (y 0) v) (tl y) = tl (cr v y)
  | [],y => rfl
  | c::v,y => by
    have e : tl (Lc.g c y) = cr (E (y 0) [c]) (tl y) := by
      conv_lhs => rw [← co_tl y,g_co]
      cases c <;> rfl
    have e0 : Lc.g c y 0 = !y 0 := rfl
    have r := cr_E v (Lc.g c y)
    rw [e0,e] at r
    rw [show cr (c::v) y = cr v (Lc.g c y) from rfl,← r,← cr_append]
    cases c <;> rfl

lemma cr_Ex : ∀ (j : ℕ) (v : List Bool) (y : Ray), cr (Ex j v y) (sh j y) = sh j (cr v y)
  | 0,v,y => by
    have (y : Ray) : sh 0 y = y := by funext i; exact congrArg y (Nat.zero_add i)
    rw [this,this]; rfl
  | j+1,v,y => by
    rw [sh_succ,sh_succ,← cr_E]; exact cr_Ex j _ _

/-- The energy at height t below a row at height t+j. -/
noncomputable def ej (t j : ℕ) (v : List Bool) (y : Ray) : ℝ := en t (Ex j v y) (sh j y)
lemma ej_app (t j : ℕ) (u v : List Bool) (y : Ray) :
    ej t j (u++v) y = ej t j u y+ej t j v (cr u y) := by
  unfold ej; rw [Ex_append,en_app,cr_Ex]
lemma ej_add (t i j : ℕ) (v : List Bool) (y : Ray) :
    ej t (i+j) v y = ej t j (Ex i v y) (sh i y) := by
  unfold ej; rw [Ex_add]; congr 1; funext k; exact congrArg y (by omega)
lemma M_add (t j : ℕ) (v : List Bool) (y : Ray) : M t (Ex j v y) (sh j y) = M (t+j) v y := by
  unfold M; rw [← Ex_add,Nat.add_comm]
lemma D_add (t j : ℕ) (v : List Bool) (y : Ray) : D t (Ex j v y) (sh j y) = D (t+j) v y := by
  unfold D; rw [← Ex_add,Nat.add_comm]

/-- The gain below one tile is Σ |t-tile|·(bias-F)², F the bias of the big tile. -/
lemma gain_var (t j : ℕ) (a : Bool) (y : Ray) : ej t j [a] y-en (t+j) [a] y =
    var (D (t+j) [a] y/M (t+j) [a] y) t (Ex j [a] y) (sh j y) := by
  have := (M_pos (t+j) a y).ne'
  unfold var ej; rw [M_add,D_add,en_one]; field_simp; ring

/-- Refining never lowers the energy. -/
lemma refine_le (t j : ℕ) : ∀ (v : List Bool) (y : Ray), en (t+j) v y ≤ ej t j v y
  | [],y => by unfold ej; rw [Ex_nil]; simp [en]
  | c::v,y => by
    rw [show c::v = [c]++v from rfl,en_app,ej_app]
    have := gain_var t j c y
    linarith [var_nonneg (D (t+j) [c] y/M (t+j) [c] y) t (Ex j [c] y) (sh j y),
      refine_le t j v (cr [c] y)]

/-- The gain at an unpaired height, for one tile of height t+j. -/
lemma gain_one {a b r G A : ℝ} (hp : ¬Pair θ t) (a0 : 0 < a) (ha : θ*del t ≤ a) (r0 : 0 < r)
    (hb : a+r = b) (hG : b+r ≤ G) (A0 : 0 ≤ A) (e : Bool) (y : Ray)
    (hD : D (t+j) [e] y ≤ G*M (t+j) [e] y+A) :
    r^2/(26*ra t)*(M (t+j) [e] y-26*hi t-(G*M (t+j) [e] y-D (t+j) [e] y+A)/r) ≤
      ej t j [e] y-en (t+j) [e] y := by
  have rp : 0 < ra t := by linarith [ra_one t]
  have mp := M_pos (t+j) e y
  rw [gain_var]
  have nn := var_nonneg (D (t+j) [e] y/M (t+j) [e] y) t (Ex j [e] y) (sh j y)
  have hp0 := hi_pos t
  have q0 : 0 ≤ (G*M (t+j) [e] y-D (t+j) [e] y+A)/r := div_nonneg (by linarith) r0.le
  have c0 : 0 ≤ r^2/(26*ra t) := by positivity
  have len := M_hi t (Ex j [e] y) (sh j y)
  rw [M_add] at len
  obtain k | k := lt_or_ge (Ex j [e] y).length 26
  · refine (mul_nonpos_of_nonneg_of_nonpos c0 ?_).trans nn
    have : ((Ex j [e] y).length : ℝ) ≤ 26 := by exact_mod_cast k.le
    linarith [mul_le_mul_of_nonneg_right this hp0.le]
  obtain k' | k' := lt_or_ge (D (t+j) [e] y/M (t+j) [e] y) b
  · refine (mul_nonpos_of_nonneg_of_nonpos c0 ?_).trans nn
    rw [div_lt_iff₀ mp] at k'
    have : M (t+j) [e] y ≤ (G*M (t+j) [e] y-D (t+j) [e] y+A)/r := by
      rw [le_div_iff₀ r0]
      linarith [mul_le_mul_of_nonneg_right hG mp.le]
    linarith
  · have h := chop' (var_app (D (t+j) [e] y/M (t+j) [e] y) t) (var_nonneg _ t)
      (mul_nonneg (sq_nonneg r) (lo_pos t).le) (poor_half hp a0 ha r0.le hb k')
      (smooth_Ex (smooth_one e) j y) k (sh j y)
    refine le_trans (mul_le_mul_of_nonneg_left (by linarith :
      _ ≤ ((Ex j [e] y).length : ℝ)*hi t) c0) ?_
    have e' : r^2/(26*ra t)*(((Ex j [e] y).length : ℝ)*hi t) =
        r^2*lo t*(Ex j [e] y).length/26 := by
      have := (lo_pos t).ne'
      have := hp0.ne'
      unfold ra; field_simp
    rw [e']; linarith

/-- The same, summed over a row. -/
lemma gain {a b r G A : ℝ} (hp : ¬Pair θ t) (a0 : 0 < a) (ha : θ*del t ≤ a) (r0 : 0 < r)
    (hb : a+r = b) (hG : b+r ≤ G) (A0 : 0 ≤ A) (hD : ∀ e y, D (t+j) [e] y ≤ G*M (t+j) [e] y+A) :
    ∀ (v : List Bool) (y : Ray), r^2/(26*ra t)*(M (t+j) v y-26*hi t*v.length-
      (G*M (t+j) v y-D (t+j) v y+A*v.length)/r) ≤ ej t j v y-en (t+j) v y
  | [],y => by unfold ej; rw [Ex_nil]; simp [en,M_nil,D_nil]
  | c::v,y => by
    rw [show c::v = [c]++v from rfl,en_app,ej_app,M_app,D_app,length_append,length_singleton]
    have x := gain_one hp a0 ha r0 hb hG A0 c y (hD c y)
    have z := gain hp a0 ha r0 hb hG A0 hD v (cr [c] y)
    push_cast
    refine le_trans (le_of_eq ?_) ((add_le_add x z).trans (le_of_eq (by ring)))
    ring

end Kol.Nb
