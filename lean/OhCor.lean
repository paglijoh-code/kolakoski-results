import OhTwo
import KolakoskiCore.RangeRate
import LcSlow

/-!
# one-height: Corollaries 3 and 4, the height 2, and the density remark of §6
-/

namespace Kol.Oh
open List Kol.Lc Kol.Lc.Cut Kol.FS Filter Topology

variable {m n N : ℕ} {u w v : List Bool} {x y z : Ray}

/-! ### Δ_X -/

/-- The largest |disc u|/N over the smooth words u of length N. -/
noncomputable def bal (N : ℕ) : ℝ :=
  ⨆ u : {u : List Bool // DB.Smooth u ∧ u.length = N}, |(d u.1 : ℝ)|/N
/-- Δ_X. -/
noncomputable def DX : ℝ := limsup bal atTop

lemma ratio_le (u : List Bool) : |(d u : ℝ)|/u.length ≤ 1 :=
  div_le_one_of_le₀ (DZ.Ray.abs_dR u) (Nat.cast_nonneg _)

lemma le_bal (h : DB.Smooth u) : |(d u : ℝ)|/u.length ≤ bal u.length :=
  le_ciSup (f := fun v : {v : List Bool // DB.Smooth v ∧ v.length = u.length} =>
    |(d v.1 : ℝ)|/u.length) ⟨1,by
      rintro _ ⟨v,rfl⟩; have := ratio_le v.1; rw [v.2.2] at this; exact this⟩ ⟨u,h,rfl⟩

lemma bal_le {c : ℝ} (h : ∀ u, DB.Smooth u → u.length = N → |(d u : ℝ)|/N ≤ c) : bal N ≤ c :=
  haveI : Nonempty {u : List Bool // DB.Smooth u ∧ u.length = N} :=
    ⟨⟨pre N,DB.smooth_pre N,length_pre N⟩⟩
  ciSup_le fun u => h u.1 u.2.1 u.2.2

lemma bal_nonneg (N : ℕ) : 0 ≤ bal N := by
  have := le_bal (DB.smooth_pre N)
  rw [length_pre] at this
  exact (div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)).trans this
lemma bal_le_one (N : ℕ) : bal N ≤ 1 := bal_le fun u _ h => by rw [← h]; exact ratio_le u

lemma bal_above : IsBoundedUnder (· ≤ ·) atTop bal := isBoundedUnder_of ⟨1,bal_le_one⟩
lemma bal_co : IsCoboundedUnder (· ≤ ·) atTop bal :=
  (isBoundedUnder_of ⟨0,bal_nonneg⟩ : IsBoundedUnder (· ≥ ·) atTop bal).isCoboundedUnder_le
lemma del_above : IsBoundedUnder (· ≤ ·) atTop del := isBoundedUnder_of ⟨1,del_le_one⟩
lemma del_below : IsBoundedUnder (· ≥ ·) atTop del := isBoundedUnder_of ⟨0,del_nonneg⟩
lemma DX_nonneg : 0 ≤ DX :=
  le_limsup_of_frequently_le (Eventually.of_forall bal_nonneg).frequently bal_above

/-- A bound c|u|+C for all smooth words gives Δ_X ≤ c. -/
lemma DX_le {c C : ℝ} (h : ∀ u, DB.Smooth u → |(d u : ℝ)| ≤ c*u.length+C) : DX ≤ c := by
  refine le_of_forall_pos_le_add fun ε he => limsup_le_of_le bal_co ?_
  obtain ⟨N,hN⟩ := exists_nat_gt (C/ε)
  filter_upwards [eventually_ge_atTop (N+1)] with n hn
  have p : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  refine bal_le fun u hu hl => ?_
  have a := h u hu
  rw [hl] at a
  rw [div_lt_iff₀ he] at hN
  have b : (N : ℝ) ≤ n := by exact_mod_cast (by omega : N ≤ n)
  have := mul_le_mul_of_nonneg_right b he.le
  rw [div_le_iff₀ p]; linarith

/-- **Theorem 1**, for Δ_X. -/
theorem theorem_one_DX (hm : 2 ≤ m) : DX ≤ max (del m) (del (m+1)) :=
  DX_le fun _ hu => theorem_one hm hu
/-- **Theorem 2**, for Δ_X. -/
theorem theorem_two_DX (hm : 3 ≤ m) : DX ≤ 7/3*del m := DX_le fun _ hu => theorem_two hm hu

/-- Long smooth words have bias at most Δ_X+ε. -/
lemma long_words {c : ℝ} (hc : DX < c) : ∃ N : ℕ, ∀ u, DB.Smooth u → N ≤ u.length →
    |(d u : ℝ)| ≤ c*u.length := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt hc bal_above)
  refine ⟨N+1,fun u hu hl => ?_⟩
  have p : (0 : ℝ) < u.length := by exact_mod_cast (by omega : 0 < u.length)
  exact (div_le_iff₀ p).1 ((le_bal hu).trans (hN _ (by omega)).le)

/-- Uniform balance, written out. -/
theorem DX_zero_iff : DX = 0 ↔ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ u, DB.Smooth u → N ≤ u.length →
    |(d u : ℝ)| ≤ ε*u.length := by
  refine ⟨fun h ε he => long_words (h ▸ he),fun h => le_antisymm ?_ DX_nonneg⟩
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨N,hN⟩ := h ε he
  rw [zero_add]
  refine DX_le (C := N) fun u hu => ?_
  have q := mul_nonneg he.le (Nat.cast_nonneg (α := ℝ) u.length)
  obtain g | g := le_total N u.length
  · linarith [hN u hu g,Nat.cast_nonneg (α := ℝ) N]
  · linarith [DZ.Ray.abs_dR u,(Nat.cast_le (α := ℝ)).2 g]

/-- The shortest m-tile gets arbitrarily long. -/
lemma tall (K : ℝ) : ∃ N : ℕ, ∀ n, N ≤ n → ∀ y, K ≤ (ex n y).length := by
  obtain ⟨a,ha,l⟩ := len_geo
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (K/a) (by norm_num : (1 : ℝ) < 71/50)
  refine ⟨N,fun n hn y => le_trans ?_ (l n y)⟩
  rw [div_lt_iff₀ ha] at hN
  have := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 71/50) hn) ha.le
  linarith

lemma del_ev {c : ℝ} (hc : DX < c) : ∀ᶠ m in atTop, del m ≤ c := by
  obtain ⟨N,hN⟩ := long_words hc
  obtain ⟨M,hM⟩ := tall N
  filter_upwards [eventually_ge_atTop M] with m hm
  refine del_le fun y => ?_
  unfold psi
  rw [abs_div,Nat.abs_cast,div_le_iff₀ (ex_pos m y)]
  exact hN _ (smooth_Ex (smooth_one true) m y) (by exact_mod_cast hM m hm y)

/-- **Corollary 3(a).** -/
theorem corollary_three_a : limsup del atTop = DX := by
  apply le_antisymm
  · exact le_of_forall_pos_le_add fun ε he =>
      limsup_le_of_le del_below.isCoboundedUnder_le (del_ev (by linarith))
  · by_contra! h
    obtain ⟨N,hN⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt h del_above)
    exact (theorem_one_DX (m := N+2) (by omega)).not_gt
      (max_lt (hN _ (by omega)) (hN _ (by omega)))

/-- **Corollary 3(b).** -/
theorem corollary_three_b : [DX = 0,liminf del atTop = 0,Tendsto del atTop (𝓝 0)].TFAE := by
  tfae_have 1 → 3 := fun h => by
    rw [Metric.tendsto_atTop]
    intro ε he
    obtain ⟨N,hN⟩ := eventually_atTop.1 (del_ev (c := ε/2) (by linarith))
    refine ⟨N,fun n hn => ?_⟩
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (del_nonneg n)]
    linarith [hN n hn]
  tfae_have 3 → 2 := fun h => h.liminf_eq
  tfae_have 2 → 1 := fun h => by
    refine le_antisymm (le_of_forall_pos_le_add fun ε he => ?_) DX_nonneg
    have f := frequently_lt_of_liminf_lt del_above.isCoboundedUnder_ge
      (show liminf del atTop < 3/7*ε by rw [h]; positivity)
    obtain ⟨m,hm,h3⟩ := (f.and_eventually (eventually_ge_atTop 3)).exists
    linarith [theorem_two_DX h3]
  tfae_finish

/-- **Corollary 3(c).** -/
theorem corollary_three_c (h : DX ≠ 0) (hm : 3 ≤ m) : 3/7*DX ≤ del m ∧ 0 < 3/7*DX :=
  ⟨by linarith [theorem_two_DX hm],mul_pos (by norm_num) (lt_of_le_of_ne DX_nonneg h.symm)⟩

/-- **Corollary 4.** -/
theorem corollary_four : ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 3 ≤ m →
    DX ≤ c*m*2^(√(m : ℝ))*(ee (m-1)+ee m+ee (m+1)) := by
  obtain ⟨B,hB,b⟩ := nine_two'
  refine ⟨12*B,by positivity,fun m hm => (theorem_two_DX hm).trans ?_⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m by omega)
  have : del (n+1) ≤ _ := del_le fun y => by rw [← abs_rr]; exact b n y
  rw [Nat.add_sub_cancel]
  have e0 := ee_nonneg n
  have e1 := ee_nonneg (n+1)
  have e2 := ee_nonneg (n+2)
  set X := B*((n+1 : ℕ) : ℝ)*2^(√((n+1 : ℕ) : ℝ)) with hX
  have X0 : 0 ≤ X := by positivity
  calc 7/3*del (n+1) ≤ 7/3*(X*(5*ee n+5*ee (n+1)+2*ee (n+2))) := by linarith
    _ ≤ X*(12*(ee n+ee (n+1)+ee (n+2))) := by
      nlinarith [mul_nonneg X0 e0,mul_nonneg X0 e1,mul_nonneg X0 e2]
    _ = _ := by rw [hX]; ring

/-- **Corollary 4, the consequence.** The hypothesis says that the liminf is 0. -/
theorem corollary_four_balance (h : ∀ ε : ℝ, 0 < ε → ∃ᶠ m : ℕ in atTop,
    (m : ℝ)*2^(√(m : ℝ))*(ee (m-1)+ee m+ee (m+1)) < ε) : DX = 0 := by
  obtain ⟨c,hc,b⟩ := corollary_four
  refine le_antisymm (le_of_forall_pos_le_add fun ε he => ?_) DX_nonneg
  obtain ⟨m,hm,h3⟩ := ((h (ε/c) (by positivity)).and_eventually (eventually_ge_atTop 3)).exists
  rw [lt_div_iff₀ hc] at hm
  linarith [b m h3]

/-- The share of the letter 2. -/
lemma share (hu : u ≠ []) : (u.count true : ℝ)/u.length-1/2 = d u/(2*u.length) := by
  have p : (0 : ℝ) < u.length := by exact_mod_cast length_pos_of_ne_nil hu
  have b := DZ.count_add u
  have e : (d u : ℝ) = 2*u.count true-u.length := by
    have : d u = 2*(u.count true : ℤ)-u.length := by unfold d; omega
    rw [this]; push_cast; ring
  rw [e]; field_simp

/-- Uniform balance gives the density ½ of the letter 2 in K. -/
theorem density_half (h : DX = 0) :
    Tendsto (fun N : ℕ => ((pre N).count true : ℝ)/N) atTop (𝓝 (1/2)) := by
  rw [Metric.tendsto_atTop]
  intro ε he
  obtain ⟨N,hN⟩ := DX_zero_iff.1 h ε he
  refine ⟨N+1,fun n hn => ?_⟩
  have a := hN (pre n) (DB.smooth_pre n) (by rw [length_pre]; omega)
  have ne : pre n ≠ [] := by rw [← length_pos_iff,length_pre]; omega
  have s := share ne
  rw [length_pre] at a s
  have p : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [Real.dist_eq,s,abs_div,abs_of_pos (by positivity : (0 : ℝ) < 2*n),div_lt_iff₀ (by positivity)]
  nlinarith

/-! ### The height 2 -/

lemma psi_one (y : Ray) : |psi 1 y| = 1 := by
  have e : ex 1 y = [y 0,y 0] := rfl
  unfold psi; rw [e]; cases y 0 <;> norm_num [d]
lemma psi_two (y : Ray) : psi 2 y = 0 := by
  have e : ex 2 y = Wf [true] [y 0,y 1] := rfl
  have : ∀ a b, d (Wf [true] [a,b]) = 0 := by decide
  unfold psi; rw [e,this]; simp

theorem del_one : del 1 = 1 := by unfold del; simp only [psi_one]; exact ciSup_const
theorem del_two : del 2 = 0 := by unfold del; simp only [psi_two,abs_zero]; exact ciSup_const

/-- For every m ≥ 3 there is an m-tile of odd length. -/
lemma odd_tile (n : ℕ) : ∃ y, (ex (3+n) y).length%2 = 1 := by
  induction n with
  | zero => exact ⟨fun _ => false,by decide⟩
  | succ n ih =>
    obtain ⟨y,hy⟩ := ih
    let y' : Ray := fun i => if i = 2+n then !y i else y i
    have e (z : Ray) : (ex (3+(n+1)) z).length = (ex (3+n) z).length+(ex (3+n) z).count true := by
      rw [← DZ.length_E' (z (3+n))]; exact congrArg length (Ex_snoc (3+n) [true] z)
    have s (z : Ray) : ex (3+n) z = E (z (2+n)) (ex (2+n) z) := by
      rw [show 3+n = 2+n+1 by omega]; exact Ex_snoc (2+n) [true] z
    have f : ex (3+n) y' = (ex (3+n) y).map (!·) := by
      rw [s,s,show ex (2+n) y' = ex (2+n) y from Ex_congr _ _ fun i hi => ite_eq_right hi.ne,
        show y' (2+n) = !y (2+n) from ite_eq_left rfl]
      exact E_not_map _ _
    have c : ((ex (3+n) y).map (!·)).count true = (ex (3+n) y).count false := by
      rw [show true = !false from rfl]
      exact count_map_of_injective _ _ (fun a b h => by simpa using h) _
    have a := e y
    have b := e y'
    have t := DZ.count_add (ex (3+n) y)
    rw [f,length_map,c] at b
    by_cases g : (ex (3+(n+1)) y).length%2 = 1
    · exact ⟨y,g⟩
    · exact ⟨y',by omega⟩

/-- **Only the height 2 has δ_m = 0** (for m ≥ 1). -/
theorem del_zero_iff (hm : 1 ≤ m) : del m = 0 ↔ m = 2 := by
  refine ⟨fun h => ?_,fun h => h ▸ del_two⟩
  by_contra g
  obtain rfl | h3 : m = 1 ∨ 3 ≤ m := by omega
  · rw [del_one] at h; norm_num at h
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h3
  obtain ⟨y,hy⟩ := odd_tile n
  have a := psi_del (3+n) y
  rw [h] at a
  have z := d_ex (3+n) y
  rw [abs_nonpos_iff.1 a,zero_mul] at z
  have z : d (ex (3+n) y) = 0 := by exact_mod_cast z
  have := DZ.count_add (ex (3+n) y)
  unfold d at z; omega

/-- The discrepancy of the prefixes of K. -/
lemma d_pre (n : ℕ) : d (pre n) = RG.D n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pre_succ,d_append,ih]; unfold RG.D
    rw [RG.ht_succ]; cases k n <;> rfl

/-- **Why m = 2 is excluded in Theorem 2**: no constant in place of 7/3 would do. -/
theorem two_excluded (c C : ℝ) :
    ¬ ∀ u, DB.Smooth u → |(d u : ℝ)| ≤ c*del 2*u.length+C := by
  intro h
  rw [del_two] at h
  obtain ⟨B,hB⟩ := exists_nat_gt (2*C)
  obtain ⟨p,-,q,-,g⟩ := RG.K_range_note (B+1) (by omega)
  have a := h _ (DB.smooth_pre p)
  have b := h _ (DB.smooth_pre q)
  rw [d_pre,mul_zero,zero_mul,zero_add] at a b
  have g : ((B+1 : ℕ) : ℝ) < RG.D p-RG.D q := by exact_mod_cast g
  push_cast at g
  linarith [(abs_le.1 a).2,(abs_le.1 b).1]

/-! ### The remark of §6 -/

lemma ex_row (n : ℕ) (x : Ray) : ex n x = Slow.row x n := by unfold ex; rw [Slow.Ex_eq]; rfl

/-- The flip of the last letter isolates the tile of height t+28. -/
lemma last_tile {B : ℤ} (h1 : DB.ThmA 1 B) (h2 : DB.ThmA (-1) B) (x : Ray) (t : ℕ) :
    1000000*|d (ex (t+28) x)| ≤ 50*Slow.Q x t+B := by
  let x' : Ray := fun i => if i = t+27 then !x i else x i
  have low (j : ℕ) (hj : j ≤ t+27) : ex j x' = ex j x :=
    Ex_congr _ _ fun i hi => ite_eq_right (by omega)
  have top : ex (t+28) x' = (ex (t+28) x).map (!·) := by
    have s (z : Ray) : ex (t+28) z = E (z (t+27)) (ex (t+27) z) := Ex_snoc (t+27) [true] z
    rw [s,s,low _ le_rfl,show x' (t+27) = !x (t+27) from ite_eq_left rfl]
    exact E_not_map _ _
  have dn (w : List Bool) : d (w.map (!·)) = -d w := by
    induction w with
    | nil => rfl
    | cons a w ih =>
      rw [map_cons,show (!a)::w.map (!·) = [!a]++w.map (!·) from rfl,
        show a::w = [a]++w from rfl,d_append,d_append,ih]
      cases a <;> simp [d] <;> ring
  have hQ : Slow.Q x' t = Slow.Q x t := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_Ico.1 hj
    rw [← ex_row,← ex_row]
    by_cases g : j = 28
    · subst g; rw [top,length_map]
    · rw [low _ (by omega)]
  have hD : Slow.D x t-Slow.D x' t = 2*d (ex (t+28) x) := by
    have c : ∑ j ∈ Finset.Ico 14 28, d (Slow.row x' (t+j)) =
        ∑ j ∈ Finset.Ico 14 28, d (Slow.row x (t+j)) := Finset.sum_congr rfl fun j hj => by
      have := Finset.mem_Ico.1 hj; rw [← ex_row,← ex_row,low _ (by omega)]
    unfold Slow.D
    have p (f : ℕ → ℤ) : ∑ j ∈ Finset.Ico 14 29, f j = ∑ j ∈ Finset.Ico 14 28, f j+f 28 :=
      Finset.sum_Ico_succ_top (by norm_num) f
    rw [p,p,c,
      ← ex_row (t+28) x',← ex_row (t+28) x,top,dn]
    ring
  have a1 := Slow.input h1 x t
  have a2 := Slow.input h2 x t
  have b1 := Slow.input h1 x' t
  have b2 := Slow.input h2 x' t
  rw [hQ] at b1 b2
  rcases abs_cases (d (ex (t+28) x)) with ⟨e,-⟩ | ⟨e,-⟩ <;> rw [e] <;> omega

/-- **The remark of §6**, from the two density bounds: at all large heights δ_m ≤ .00014999. -/
theorem del_small {B : ℤ} (h1 : DB.ThmA 1 B) (h2 : DB.ThmA (-1) B) :
    ∀ᶠ m in atTop, del m ≤ 0.00014999 := by
  have B0 : (0 : ℝ) ≤ B := by exact_mod_cast DB.ThmA_nonneg h1
  obtain ⟨N,hN⟩ := tall (10*B)
  -- the bound for the tile of height t+28 from the lengths of the rows above
  have main (t : ℕ) (x : Ray) : |psi (t+28) x| * (ex (t+28) x).length ≤
      50/1000000*(∑ j ∈ Finset.range 15, ((ex (t+14+j) x).length : ℝ))+B/1000000 := by
    have a := last_tile h1 h2 x t
    have a : 1000000*|(d (ex (t+28) x) : ℝ)| ≤ 50*(Slow.Q x t : ℝ)+B := by exact_mod_cast a
    rw [d_ex,abs_mul,Nat.abs_cast] at a
    have q : (Slow.Q x t : ℝ) = ∑ j ∈ Finset.range 15, ((ex (t+14+j) x).length : ℝ) := by
      unfold Slow.Q
      rw [Finset.sum_Ico_eq_sum_range]; push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ex_row,Nat.add_assoc]
    rw [q] at a; linarith
  have grow {r c : ℝ} (r0 : 0 ≤ r) (hr : 1 ≤ r*((3-c)/2)) {i : ℕ} (x : Ray) : ∀ j : ℕ,
      (∀ k, i ≤ k → |psi k x| ≤ c) →
      ((ex i x).length : ℝ) ≤ r^j*(ex (i+j) x).length := by
    intro j h
    induction j with
    | zero => simp
    | succ j ih =>
      refine ih.trans ?_
      rw [show i+(j+1) = i+j+1 by omega,len_succ,pow_succ]
      have a := (abs_le.1 (h (i+j) (by omega))).1
      have p := pow_nonneg r0 j
      have l := Nat.cast_nonneg (α := ℝ) (ex (i+j) x).length
      have : 1 ≤ r*((3+psi (i+j) x)/2) :=
        hr.trans (mul_le_mul_of_nonneg_left (by linarith) r0)
      have := mul_le_mul_of_nonneg_left this (mul_nonneg p l)
      linarith
  have fin {r c s : ℝ} (r0 : 0 ≤ r) (hr : 1 ≤ r*((3-c)/2)) {i : ℕ} (hi : N ≤ i)
      (h : ∀ k, i ≤ k → ∀ x, |psi k x| ≤ c)
      (hs : ∑ j ∈ Finset.range 15, r^(14-j) ≤ s) (k : ℕ) (hk : i+28 ≤ k) (x : Ray) :
      |psi k x| ≤ 50/1000000*s+1/10000000 := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' (show 28 ≤ k by omega)
    have L := hN (t+28) (by omega) x
    have p := ex_pos (t+28) x
    refine le_of_mul_le_mul_right ((main t x).trans ?_) p
    have q : ∑ j ∈ Finset.range 15, ((ex (t+14+j) x).length : ℝ) ≤ s*(ex (t+28) x).length := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hs p.le)
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj => ?_
      have hj := Finset.mem_range.1 hj
      have := grow r0 hr (i := t+14+j) x (14-j) fun k hk => h k (by omega) x
      rwa [show t+14+j+(14-j) = t+28 by omega] at this
    have b : (B : ℝ) ≤ 1/10*(ex (t+28) x).length := by linarith
    linarith
  have s1 := fin (r := 1) (c := 1) (s := 15) zero_le_one (by norm_num) le_rfl
    (fun k _ x => abs_psi k x) (by simp)
  have s2 := fin (r := 2/2.9992) (c := 0.0008) (s := 2.995) (by norm_num) (by norm_num)
    (i := N+28) (by omega) (fun k hk x => (s1 k hk x).trans (by norm_num))
    (by simp only [Finset.sum_range_succ,Finset.sum_range_zero]; norm_num)
  filter_upwards [eventually_ge_atTop (N+28+28)] with m hm
  exact del_le fun x => (s2 m hm x).trans (by norm_num)

/-- … so Δ_X < .00015. -/
theorem DX_small {B : ℤ} (h1 : DB.ThmA 1 B) (h2 : DB.ThmA (-1) B) : DX < 0.00015 := by
  rw [← corollary_three_a]
  exact (limsup_le_of_le del_below.isCoboundedUnder_le (del_small h1 h2)).trans_lt (by norm_num)

/-- … and in all long smooth words the share of 2s is within .000075 of ½. -/
theorem share_small {B : ℤ} (h1 : DB.ThmA 1 B) (h2 : DB.ThmA (-1) B) : ∃ N : ℕ, ∀ u,
    DB.Smooth u → N ≤ u.length → |(u.count true : ℝ)/u.length-1/2| ≤ 0.000075 := by
  obtain ⟨N,hN⟩ := long_words (DX_small h1 h2)
  refine ⟨N+1,fun u hu hl => ?_⟩
  have p : (0 : ℝ) < u.length := by exact_mod_cast (by omega : 0 < u.length)
  rw [share (length_pos_iff.1 (by omega)),abs_div,abs_of_pos (by positivity : (0:ℝ) < 2*u.length),
    div_le_iff₀ (by positivity)]
  linarith [hN u hu (by omega)]

end Kol.Oh
#print axioms Kol.Oh.odd_tile
#print axioms Kol.Oh.last_tile
#print axioms Kol.Oh.share_small
