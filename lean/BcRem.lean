import BcErg
import BcMain
import LimitShareWord

/-!
# structure/balanced-columns: the remarks

* `morphic_iff_bounded` (Section 1.1): K is morphic if and only if v is bounded; `fork_each` a fork of
  each length if K is not morphic;
* `starts`: with uniform frequency 1/2 every law on X_K gives the h-starts the probability (2/3)^h;
  `law_on_Z`: Z carries a law (proof of Theorem 1(a));
* `one_place`, `half_places` (Section 6): the 2s on the even and on the odd places of K;
* `range_24`, `phase_24` (Section 7), `phase_13` (Section 4): the alphabets {2,4} and {1,3}.
-/

namespace Kol.Bc
open Finset Filter Topology MeasureTheory
open Kol.Strips Kol.DZ Kol.TT Kol.TZ Kol.OM
open Kol.FS (UFreq)

/-! ### v is bounded exactly for a morphic K -/

lemma no_fork {n h : ℕ} (l : PL.Lock n) (hn : n ≤ h) : branches h = ∅ := by
  classical
  refine Finset.eq_empty_of_forall_notMem fun w hw => ?_
  rw [branches,mem_inter,side_iff,side_iff,recurring,recurring] at hw
  obtain ⟨x,-,hx⟩ := hw.1 0
  obtain ⟨y,-,hy⟩ := hw.2 0
  have sx : phs (h+1) x = phs h x++[(P^[h] x).bodd] := phs_snoc h x
  have sy : phs (h+1) y = phs h y++[(P^[h] y).bodd] := phs_snoc h y
  rw [sx] at hx; rw [sy] at hy
  obtain ⟨a,b⟩ := List.append_inj' (hx : _ = w++[false]) rfl
  obtain ⟨c,d⟩ := List.append_inj' (hy : _ = w++[true]) rfl
  have e := phase_word h (a.trans c.symm)
  have e' := congrArg (List.take n) e
  have t : ∀ z, (seg z (z+h)).take n = seg z (z+n) := fun z => by
    rw [← seg_append (show z ≤ z+n by omega) (show z+n ≤ z+h by omega),
      List.take_left' (by rw [length_seg]; omega)]
  rw [t,t] at e'
  have p := l _ _ e'
  rw [List.singleton_inj.1 b,List.singleton_inj.1 d] at p
  exact Bool.false_ne_true p

/-- If K is not morphic, there is a fork of each length. -/
theorem fork_each (h : ¬ PL.Morphic Kol.k) (n : ℕ) : count n < count (n+1) := by
  have c : CondI := condI_iff.mpr fun c => h (Mor.morphic_iff.mpr c)
  obtain ⟨N,hN⟩ := forks_in n 1
  obtain ⟨i,j,e,p⟩ := c N
  obtain ⟨a,ha,-⟩ := hN i j N le_rfl e p
  have : 0 < (branches n).card := card_pos.2 ⟨_,ha 0 one_pos⟩
  have r := count_real n
  have : (0 : ℝ) < (branches n).card := by exact_mod_cast this
  have : (count n : ℝ) < count (n+1) := by linarith
  exact_mod_cast this

/-- **K is morphic if and only if v is bounded.** -/
theorem morphic_iff_bounded : PL.Morphic Kol.k ↔ ∃ B, ∀ n, count n ≤ B := by
  constructor
  · intro h
    obtain ⟨n,l⟩ := Mor.morphic_iff.mp h
    have mono : Monotone count := monotone_nat_of_le_succ count_up
    have c : ∀ m, count (n+m) = count n := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        have r := count_real (n+m)
        rw [no_fork l (by omega),card_empty,Nat.cast_zero,sub_eq_zero] at r
        rw [← ih]; exact_mod_cast r
    exact ⟨count n,fun m => (mono (by omega : m ≤ n+m)).trans (c m).le⟩
  · rintro ⟨B,hB⟩
    by_contra h
    have := (strictMono_nat_of_lt_succ (fork_each h)).le_apply (x := B+1)
    have := hB (B+1)
    omega

/-! ### Laws with uniform frequency 1/2 -/

lemma Bs_two_thirds (h : UFreq (1/2)) {μ : Measure (ℤ → Bool)} (hμ : μ ∈ DZ.Law FC.Yh) :
    μ.real Bs = 2/3 ∧ Palm μ ∈ DZ.Law FC.Yh := by
  have M := FS.law_MX Yh_sub_Xs hμ
  have p := MX.palm_mem M
  have q : Palm μ ∈ DZ.Law FC.Yh := by
    refine ⟨p.1,p.2.1,?_⟩
    rw [Palm_apply μ (S := FC.Yhᶜ) BY.closed.measurableSet.compl]
    exact mul_eq_zero_of_right _ (measure_mono_null (t := FC.Yhᶜ)
      (fun x hx hw => hx.2 (Dz_mem_Yh hw (mem_Bs_iff.1 hx.1))) hμ.2.2)
  have e : mb (Palm μ) = 1+1/2 := FS.mean_law h q
  exact ⟨by rw [Bs_real M,e]; norm_num,q⟩

lemma measurable_St : ∀ h, MeasurableSet {y | St h y}
  | 0 => by simp [St]
  | h+1 => by
    have : {y | St (h+1) y} = Bs ∩ Dz ⁻¹' {y | St h y} := by
      ext y; exact and_congr mem_Bs_iff.symm Iff.rfl
    rw [this]
    exact measurableSet_Bs.inter (measurable_Dz (measurable_St h))

/-- **Every law on X_K gives the h-starts the probability (2/3)^h**, if 2 has the uniform frequency 1/2. -/
theorem starts (u : UFreq (1/2)) (h : ℕ) : ∀ {μ : Measure (ℤ → Bool)}, μ ∈ DZ.Law FC.Yh →
    μ.real {y | St h y} = (2/3 : ℝ)^h := by
  induction h with
  | zero =>
    intro μ hμ
    have := hμ.1
    simp [St]
  | succ h ih =>
    intro μ hμ
    have := hμ.1
    obtain ⟨b,q⟩ := Bs_two_thirds u hμ
    have e : {y | St (h+1) y} = Bs ∩ Dz ⁻¹' {y | St h y} := by
      ext y; exact and_congr mem_Bs_iff.symm Iff.rfl
    have p := ih q
    rw [measureReal_def,Palm_apply μ (measurable_St h),ENNReal.toReal_mul,ENNReal.toReal_inv,
      ← measureReal_def,← measureReal_def,b] at p
    rw [e,pow_succ,← p]; ring

lemma Zs_shift (m : ℤ) {y : ℤ → Bool} (hy : y ∈ Zs) : zsh m y ∈ Zs := by
  obtain ⟨x,hx,h0,h1,rfl⟩ := hy
  have hN := noTri_of_mem_Xs (Yh_Xs hx)
  refine ⟨zsh (rs x m) x,OM.zsh_mem_Yh hx _,isRS_zsh.2 (by rw [zero_add]; exact isRS_rs hN h0 _),?_,
    Dz_shift hN h0 m⟩
  rw [cpl_zsh]
  exact OM.zsh_mem_Yh h1 _

/-- Z is not empty if K is not morphic. -/
theorem Zs_nonempty (c : CondI) : Zs.Nonempty := by
  obtain ⟨x,hx,h1⟩ := exists_cpl_pair c
  obtain ⟨p,hp⟩ : ∃ p, IsRS x p := by
    by_contra! n
    have a := noTri_of_mem_Xs (Yh_Xs hx) 0
    have b := n 1; have c := n 2
    simp only [IsRS,not_not] at b c
    exact a ⟨by simpa using b,by simpa using c⟩
  refine ⟨_,zsh p x,OM.zsh_mem_Yh hx _,isRS_zsh.2 (by rwa [zero_add]),?_,rfl⟩
  rw [cpl_zsh]; exact OM.zsh_mem_Yh h1 _

/-- **Z carries a law**, and with uniform frequency 1/2 each law on Z has the property that Theorem 1(b) asks for. -/
theorem law_on_Z (u : UFreq (1/2)) :
    (∃ μ, IsProbabilityMeasure μ ∧ MeasurePreserving (zsh 1) μ μ ∧ μ Zsᶜ = 0) ∧
    ∀ μ, IsProbabilityMeasure μ → MeasurePreserving (zsh 1) μ μ → μ Zsᶜ = 0 →
      ∀ h, μ.real {y | St h y} = (2/3 : ℝ)^h := by
  constructor
  · obtain ⟨μ,hμ⟩ := nonempty_law (⟨Zs,Zs_nonempty (condI_of u),Zs_closed,fun x => ⟨fun h => by
      have := Zs_shift (-1) h
      rwa [zsh_zsh,show (-1:ℤ)+1 = 0 by norm_num,zsh_zero] at this,Zs_shift 1⟩,
      fun _ h => Yh_Xs (Zs_Yh h)⟩ : Sh BX)
    exact ⟨μ,hμ.1,hμ.2.1,hμ.2.2⟩
  · exact fun μ p i s h => starts u h ⟨p,i,measure_mono_null (Set.compl_subset_compl.2 Zs_Yh) s⟩

/-- Lemma 1 needs its bound on the entries: one coordinate, L_j = 2^(k−j)·3^j and w = 2^(−k). -/
theorem entries_needed {k j : ℕ} (h : j ≤ k) :
    (((2^(k-j)*3^j : ℕ) : ℤ) : ℝ)*(1/2^k) = (3/2 : ℝ)^j := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left,div_pow]
  push_cast
  rw [pow_add]; field_simp

/-! ### Even and odd places -/

/-- N₁(n) = P(P(n)) − P(n) − ⌊n/2⌋, the number of 2s among the letters K_i with i < n odd. -/
theorem one_place (n : ℕ) : Ls.evenTwos n+P n+n/2 = P (P n) := by
  rw [Ls.P_eq (P n),Ls.twos_P]; omega

/-- **If the 2s have frequency 1/2 along the beginnings of K, they have it on the odd and on the even places**:
each class has n/4 + o(n) letters 2 among the first n. -/
theorem half_places (h : Tendsto (fun N => (Ls.twos N : ℝ)/N) atTop (𝓝 (1/2))) :
    Tendsto (fun N => (Ls.evenTwos N : ℝ)/N) atTop (𝓝 (1/4)) ∧
    Tendsto (fun N => ((Ls.twos N : ℝ)-Ls.evenTwos N)/N) atTop (𝓝 (1/4)) := by
  have a := (Ls.hammam (by norm_num) (by norm_num)).1 h
  rw [show (1/2 : ℝ)*(1/2+1)-1/2 = 1/4 by norm_num] at a
  refine ⟨a,?_⟩
  have b := h.sub a
  rw [show (1/2 : ℝ)-1/4 = 1/4 by norm_num] at b
  exact b.congr fun N => (sub_div _ _ _).symm

/-! ### The alphabets {2,4} and {1,3} -/

section controls
open Kol.Oa

lemma ex_len_24 (q : Bool) (x : List Bool) : (ex 2 4 q x).length.bodd = false := by
  induction x generalizing q with
  | nil => simp [ex,wr]
  | cons c x ih =>
    rw [← List.singleton_append,ex_app,List.length_append,Nat.bodd_add,ih,ex_one]
    cases c <;> simp [vl]

lemma sh_twice (m : ℕ) (c : Bool) (s : List Bool) : sh 2 4 (List.replicate (2*m) c) s = s := by
  induction s generalizing m c with
  | nil => rfl
  | cons t s ih =>
    have two : ∀ q, sh 2 4 (ex 2 4 q [c,c]) s = s := fun q => by
      rw [show [c,c] = [c]++[c] from rfl,ex_app,ex_one,ex_one,sh_append]
      cases c
      · exact (congrArg _ (ih 1 q)).trans (ih 1 _)
      · exact (congrArg _ (ih 2 q)).trans (ih 2 _)
    induction m with
    | zero => exact sh_nil _
    | succ m im =>
      rw [show 2*(m+1) = 2+2*m by ring,List.replicate_add,sh_append]
      have : sh 2 4 (List.replicate 2 c) (t::s) = t::s := by
        rw [show List.replicate 2 c = [c,c] from rfl,sh,two]
        simp
      rw [this,im]

/-- **Over {2,4} crossing a letter changes only the first digit of a phase**, so along every smooth sequence
there are exactly two phases of each length. -/
theorem phase_24 (c t : Bool) (s : List Bool) : sh 2 4 [c] (t::s) = (!t)::s := by
  rw [sh,ex_one,show (t ^^ [c].length.bodd) = !t by simp]
  cases c
  · exact congrArg _ (sh_twice 1 t s)
  · exact congrArg _ (sh_twice 2 t s)

/-- **Over {1,3} crossing a letter changes all digits**: again two phases of each length. -/
theorem phase_13 (x s : List Bool) : sh 1 3 x s = if x.length.bodd then s.map (!·) else s := by
  induction s generalizing x with
  | nil => cases x.length.bodd <;> rfl
  | cons t s ih =>
    have l : ∀ (y : List Bool) q, (ex 1 3 q y).length.bodd = y.length.bodd := by
      intro y
      induction y with
      | nil => exact fun _ => rfl
      | cons c y iy =>
        intro q
        rw [← List.singleton_append,ex_app,List.length_append,Nat.bodd_add,iy,ex_one,List.length_append,
          Nat.bodd_add]
        cases c <;> simp [vl]
    change (t ^^ x.length.bodd)::sh 1 3 (ex 1 3 t x) s = _
    rw [ih,l]
    cases x.length.bodd <;> simp

lemma sc_append (u v : List Bool) : sc (u++v) = sc u+sc v := by
  induction u with
  | nil => simp [sc]
  | cons c u ih => rw [List.cons_append,sc,sc,ih]; ring

lemma sc_rep (n : ℕ) (c : Bool) : sc (List.replicate n c) = n*eps c := by
  induction n with
  | zero => simp [sc]
  | succ n ih => rw [List.replicate_succ,sc,ih]; push_cast; ring

/-- All prefixes stay between 0 and 4, on the side of q. -/
def Side (q : Bool) (r : List Bool) : Prop := ∀ u, u <+: r → 0 ≤ eps q*sc u ∧ eps q*sc u ≤ 4

/-- One pair of equal letters goes out and comes back. -/
lemma side_pair {q : Bool} {r : List Bool} (h : Side q r) (c : Bool) (y : List Bool)
    (e : r = ex 2 4 q y) : Side q (ex 2 4 q (c::c::y)) := by
  have ee : eps q*eps q = 1 := by cases q <;> rfl
  have en : eps q*eps (!q) = -1 := by cases q <;> rfl
  have cut : ∀ {p r u : List Bool}, u <+: p++r → u <+: p ∨ ∃ r', r' <+: r ∧ u = p++r' := by
    intro p r u hu
    rcases List.prefix_or_prefix_of_prefix hu (List.prefix_append p r) with a | ⟨r',rfl⟩
    · exact Or.inl a
    · exact Or.inr ⟨r',(List.prefix_append_right_inj p).1 hu,rfl⟩
  have v4 : ((vl 2 4 c : ℕ) : ℤ) ≤ 4 := by cases c <;> decide
  have s : ex 2 4 q (c::c::y) = List.replicate (vl 2 4 c) q++(List.replicate (vl 2 4 c) (!q)++r) := by
    rw [show c::c::y = [c]++([c]++y) from rfl,ex_app,ex_app,ex_one,ex_one,e]
    simp
  intro u hu
  rw [s] at hu
  rcases cut hu with a | ⟨r',a,rfl⟩
  · obtain ⟨l,g⟩ := List.prefix_replicate_iff.1 a
    rw [g,sc_rep,mul_left_comm,ee]
    have : ((u.length : ℕ) : ℤ) ≤ vl 2 4 c := by exact_mod_cast l
    constructor <;> linarith [Int.natCast_nonneg u.length]
  rcases cut a with a | ⟨r'',a2,rfl⟩
  · obtain ⟨l,g⟩ := List.prefix_replicate_iff.1 a
    rw [g,sc_append,sc_rep,sc_rep,mul_add,mul_left_comm,ee,mul_left_comm,en]
    have : ((r'.length : ℕ) : ℤ) ≤ vl 2 4 c := by exact_mod_cast l
    constructor <;> linarith [Int.natCast_nonneg r'.length]
  · have := h _ a2
    rw [sc_append,sc_append,sc_rep,sc_rep,mul_add,mul_add,mul_left_comm,ee,mul_left_comm (eps q) _ (eps (!q)),en]
    constructor <;> linarith [this.1,this.2]

lemma side_24 (q : Bool) (x : List Bool) : ∀ e, Side q (ex 2 4 q (ex 2 4 e x)) := by
  induction x with
  | nil =>
    intro e u hu
    have : u = [] := List.prefix_nil.1 hu
    subst this; simp [sc]
  | cons c x ih =>
    intro e
    rw [← List.singleton_append,ex_app,ex_one]
    have h := ih (e ^^ [c].length.bodd)
    cases c
    · exact side_pair h e _ rfl
    · exact side_pair (side_pair h e _ rfl) e _ rfl

/-- **Over {2,4} every range is at most 4**, in every word that is two steps below another word. -/
theorem range_24 {q e : Bool} {x w : List Bool} (h : w <:+: ex 2 4 q (ex 2 4 e x)) : |sc w| ≤ 4 := by
  obtain ⟨s,t,h⟩ := h
  have a := side_24 q x e s ⟨w++t,by rw [← h,List.append_assoc]⟩
  have b := side_24 q x e (s++w) ⟨t,h⟩
  rw [sc_append,mul_add] at b
  have c : |eps q*sc w| ≤ 4 := abs_le.2 ⟨by linarith [a.2,b.1],by linarith [a.1,b.2]⟩
  rwa [abs_mul,show |eps q| = 1 by cases q <;> rfl,one_mul] at c
end controls

end Kol.Bc
#print axioms Kol.Bc.morphic_iff_bounded
#print axioms Kol.Bc.law_on_Z
#print axioms Kol.Bc.half_places
#print axioms Kol.Bc.one_place
#print axioms Kol.Bc.phase_24
#print axioms Kol.Bc.phase_13
#print axioms Kol.Bc.range_24
