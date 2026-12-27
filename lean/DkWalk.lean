import DkFork
import DkLen

/-! dekking-law, Theorem 4.1(a) and (b): the fork walk, the sets S_h, and the three extensions. -/
namespace Kol.Dk
open List Kol.CX
variable {a b c z : Bool} {p u v w : List Bool} {h n k : ℕ}

/-! ### The fork walk -/
open Classical in
/-- The mass of a word under the fork walk: one factor 1/2 for each fork among its proper prefixes. -/
noncomputable def l (w : List Bool) : ℝ :=
  if DB.Smooth w then ∏ i ∈ Finset.range w.length, (if R (w.take i) then (1/2:ℝ) else 1) else 0

lemma l_null (h : ¬ DB.Smooth w) : l w = 0 := by rw [l,ite_eq_right h]
lemma l_nil : l [] = 1 := by
  have : DB.Smooth [] := DB.smooth_prefix (nil_prefix (l := [true])) (R_nil true)
  rw [l,ite_eq_left this]; simp

open Classical in
lemma l_snoc (h : DB.Smooth (w ++ [z])) : l (w ++ [z]) = l w*(if R w then 1/2 else 1) := by
  have hw : DB.Smooth w := DB.smooth_prefix (prefix_append _ _) h
  rw [l,l,ite_eq_left h,ite_eq_left hw,length_append,length_singleton,Finset.prod_range_succ,
    take_left' rfl]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [take_append_of_le_length (Finset.mem_range.1 hi).le]

lemma l_fork (h : R w) (z : Bool) : l (w ++ [z]) = l w/2 := by
  classical rw [l_snoc (h z),ite_eq_left h]; ring
lemma l_forced (h : ¬ R w) (hz : DB.Smooth (w ++ [z])) : l (w ++ [z]) = l w := by
  classical rw [l_snoc hz,ite_eq_right h,mul_one]
lemma l_pos (h : DB.Smooth w) : 0 < l w := by
  classical
  rw [l,ite_eq_left h]
  exact Finset.prod_pos fun i _ => by split_ifs <;> norm_num
lemma l_nonneg (w : List Bool) : 0 ≤ l w := by
  by_cases h : DB.Smooth w
  · exact (l_pos h).le
  · exact (l_null h).ge

/-- The other letter after a forced one is forbidden. -/
lemma other (h : ¬ R w) (hz : DB.Smooth (w ++ [z])) : ¬ DB.Smooth (w ++ [!z]) := fun g =>
  h fun y => by
    rcases Bool.eq_or_eq_not y z with e | e <;> rw [e] <;> assumption

lemma sum_z (f : Bool → ℝ) (z : Bool) : f true+f false = f z+f (!z) := by cases z <;> simp [add_comm]

lemma m_forced (h : ¬ R w) (hz : DB.Smooth (w ++ [z])) : m (w ++ [z]) = m w := by
  rw [m_right w,sum_z (fun z => m (w ++ [z])) z,m_null (other h hz),add_zero]

lemma m_nonneg (w : List Bool) : 0 ≤ m w := MeasureTheory.measureReal_nonneg

/-- The mass does not grow along a word. -/
lemma m_anti (h : u <+: v) : m v ≤ m u := by
  obtain ⟨t,rfl⟩ := h
  induction t using List.reverseRecOn with
  | nil => simp
  | append_singleton t z ih =>
    rw [← append_assoc]
    refine le_trans ?_ ih
    rw [m_right (u ++ t),sum_z (fun z => m (u ++ t ++ [z])) z]
    linarith [m_nonneg (u ++ t ++ [!z])]

/-! ### The masses -/
/-- m_h and m*_h. -/
noncomputable def mM (h : ℕ) : ℝ := 1/(2*3^h)
noncomputable def mS (h : ℕ) : ℝ := 1/3^(h+1)

lemma mM_pos (h : ℕ) : 0 < mM h := by unfold mM; positivity
lemma mM_succ (h : ℕ) : mM (h+1) = mM h/3 := by unfold mM; rw [pow_succ]; field_simp
lemma mS_eq (h : ℕ) : mS h = 2/3*mM h := by unfold mM mS; rw [pow_succ]; field_simp
lemma mM_lt : mM k < mM h ↔ h < k := by
  unfold mM
  rw [one_div_lt_one_div (by positivity) (by positivity),mul_lt_mul_iff_right₀ (by norm_num),
    pow_lt_pow_iff_right₀ (by norm_num)]
lemma mM_le (hk : h ≤ k) : mM k ≤ mM h := by
  rcases hk.eq_or_lt with rfl | g
  · exact le_rfl
  · exact (mM_lt.2 g).le

/-- Every smooth word with a letter has mass m_n or m*_n. -/
theorem classes (hw : DB.Smooth w) (h0 : w ≠ []) : (∃ n, m w = mM n) ∨ ∃ n, m w = mS n := by
  obtain ⟨n,a,b⟩ := exists_depth _ w le_rfl hw
  rw [mass hw a b]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 b with e | e
  · rw [e]
    cases n with
    | zero => exact absurd (length_eq_zero_iff.1 e) h0
    | succ n => exact Or.inr ⟨n,by simp [mS]⟩
  · rw [e]; exact Or.inl ⟨n,by unfold mM; norm_num⟩

lemma no_pow {i j a b : ℕ} (hi : a*3^i = b*3^j) (ha : a.Coprime 3) (hb : b.Coprime 3) : a = b := by
  rcases lt_trichotomy i j with q | rfl | q
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_lt q
    have : a = b*3^(d+1) := by
      refine Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (n := i) (by norm_num : 0 < 3)) ?_
      rw [hi]; ring
    have t : 3 ∣ a := ⟨b*3^d,by rw [this]; ring⟩
    exact absurd (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.symm ha) t) (by norm_num)
  · exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by norm_num)) hi
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_lt q
    have : b = a*3^(d+1) := by
      refine Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (n := j) (by norm_num : 0 < 3)) ?_
      rw [← hi]; ring
    have t : 3 ∣ b := ⟨a*3^d,by rw [this]; ring⟩
    exact absurd (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.symm hb) t) (by norm_num)

/-- A fork of mass m_h has children of mass m*_h and m_{h+1}. -/
theorem fork_M (r : R w) (e : m w = mM h) : ∃ z, m (w ++ [z]) = mM (h+1) ∧ m (w ++ [!z]) = mS h := by
  have o := odds w r
  have s := m_right w
  by_cases q : Even (nb w)
  · have f : m (w ++ [true]) = m (w ++ [false]) := o.1 q
    have g : m (w ++ [true]) = 1/(4*3^h) := by
      rw [e,← f] at s; unfold mM at s
      have : (1:ℝ)/(2*3^h) = 2*(1/(4*3^h)) := by field_simp; norm_num
      linarith
    exfalso
    rcases classes (r true) (by simp) with ⟨n,k⟩ | ⟨n,k⟩
    · rw [g,mM,one_div,one_div,inv_inj] at k
      have := no_pow (i := h) (j := n) (a := 4) (b := 2) (by exact_mod_cast k) (by norm_num) (by norm_num)
      omega
    · rw [g,mS,one_div,one_div,inv_inj] at k
      have := no_pow (i := h) (j := n+1) (a := 4) (b := 1) (by rw [one_mul]; exact_mod_cast k)
        (by norm_num) (by norm_num)
      omega
  · obtain ⟨z,f⟩ := o.2 q
    rw [sum_z (fun z => m (w ++ [z])) z] at s
    refine ⟨!z,?_,?_⟩
    · rw [mM_succ]; linarith
    · rw [Bool.not_not,mS_eq]; linarith

/-- A fork of mass m*_h has two children of mass m_{h+1}. -/
theorem fork_S (r : R w) (e : m w = mS h) (z : Bool) : m (w ++ [z]) = mM (h+1) := by
  have o := odds w r
  have s := m_right w
  by_cases q : Even (nb w)
  · have f : m (w ++ [true]) = m (w ++ [false]) := o.1 q
    rw [e,mS_eq] at s; rw [mM_succ]
    cases z <;> linarith
  · exfalso
    obtain ⟨y,f⟩ := o.2 q
    rw [sum_z (fun z => m (w ++ [z])) y,e] at s
    have g : m (w ++ [y]) = 2/(3^(h+2)) := by
      have : 2/(3:ℝ)^(h+2) = 2/3*mS h := by unfold mS; rw [pow_succ _ (h+1)]; field_simp
      linarith
    have g' : (m (w ++ [y]))⁻¹*2 = 3^(h+2) := by rw [g]; field_simp
    rcases classes (r y) (by simp) with ⟨n,k⟩ | ⟨n,k⟩
    · rw [k,mM,one_div,inv_inv] at g'
      have := no_pow (i := n) (j := h+2) (a := 4) (b := 1)
        (by rw [one_mul]; exact_mod_cast (by linarith : (4:ℝ)*3^n = 3^(h+2))) (by norm_num) (by norm_num)
      omega
    · rw [k,mS,one_div,inv_inv] at g'
      have := no_pow (i := n+1) (j := h+2) (a := 2) (b := 1)
        (by rw [one_mul]; exact_mod_cast (by linarith : (2:ℝ)*3^(n+1) = 3^(h+2))) (by norm_num) (by norm_num)
      omega

/-! ### The next fork -/
/-- v is the first fork at or after w. -/
structure Next (w v : List Bool) : Prop where
  pre : w <+: v
  fork : R v
  mass : m v = m w
  walk : l v = l w
  comp : ∀ u, DB.Smooth u → w <+: u → u <+: v ∨ v <+: u

lemma pre_snoc (h : u <+: v) (ne : u ≠ v) : ∃ z, u ++ [z] <+: v := by
  obtain ⟨t,rfl⟩ := h
  cases t with
  | nil => simp at ne
  | cons z t => exact ⟨z,t,by simp⟩

theorem exists_next (hw : DB.Smooth w) : ∃ v, Next w v := by
  obtain ⟨N,hN⟩ : ∃ N : ℕ, (1/3:ℝ)^N < m w := exists_pow_lt_of_lt_one (m_pos hw) (by norm_num)
  obtain ⟨L,hL⟩ := mass_small N
  suffices H : ∀ d (u : List Bool), L ≤ u.length+d → DB.Smooth u → m u = m w → ∃ v, Next u v from
    H L w (by omega) hw rfl
  intro d
  induction d with
  | zero =>
    intro u a _ c
    have := hL u (by omega); linarith
  | succ d ih =>
    intro u a b c
    by_cases r : R u
    · exact ⟨u,prefix_rfl,r,rfl,rfl,fun x _ h => Or.inr h⟩
    · obtain ⟨z,hz⟩ := smooth_ext b
      obtain ⟨v,i⟩ := ih (u ++ [z]) (by rw [length_append,length_singleton]; omega) hz
        ((m_forced r hz).trans c)
      refine ⟨v,(prefix_append _ _).trans i.pre,i.fork,i.mass.trans (m_forced r hz),
        i.walk.trans (l_forced r hz),fun x hx h => ?_⟩
      by_cases ne : u = x
      · rw [← ne]; exact Or.inl ((prefix_append _ _).trans i.pre)
      · obtain ⟨y,hy⟩ := pre_snoc h ne
        rcases Bool.eq_or_eq_not y z with e | e
        · exact i.comp x hx (e ▸ hy)
        · exact absurd (DB.smooth_prefix hy hx) (e ▸ other r hz)

/-! ### The sets S_h -/
/-- The smooth words of mass at most m_h all of whose proper prefixes have larger mass. -/
def Sh (h : ℕ) : Set (List Bool) :=
  {w | DB.Smooth w ∧ m w ≤ mM h ∧ ∀ v, v <+: w → v ≠ w → mM h < m v}

lemma mM_lt_one (h : ℕ) : mM h < 1 := (mM_le (Nat.zero_le h)).trans_lt (by norm_num [mM])
lemma Sh.ne_nil (hw : w ∈ Sh h) : w ≠ [] := by
  rintro rfl
  have := hw.2.1
  rw [m_nil] at this
  linarith [mM_lt_one h]

/-- A child of a word of mass more than m_h has mass at least m_h or is m_h. -/
lemma child (hw : DB.Smooth (w ++ [z])) (g : mM h < m w) : mM h ≤ m (w ++ [z]) := by
  by_cases r : R w
  · by_cases e : w = []
    · subst e
      rw [nil_append,m_letter]
      exact (mM_le (Nat.zero_le h)).trans (by norm_num [mM])
    · rcases classes (DB.smooth_prefix (prefix_append _ _) hw) e with ⟨n,k⟩ | ⟨n,k⟩
      · have q : h > n := mM_lt.1 (k ▸ g)
        obtain ⟨y,a,b⟩ := fork_M r k
        have q' := mM_le (h := n+1) (k := h) (by omega)
        rcases Bool.eq_or_eq_not z y with e | e
        · rw [e,a]; exact q'
        · rw [e,b,mS_eq]; rw [mM_succ] at q'; linarith [mM_pos n]
      · rw [k,mS_eq] at g
        have q : h > n := by
          by_contra! q
          have := mM_le q
          linarith [mM_pos n]
        rw [fork_S r k z]
        exact mM_le q
  · rw [m_forced r hw]; exact g.le

/-- **Theorem 4.1(a)**: the words of S_h have mass exactly m_h. -/
theorem Sh_mass (hw : w ∈ Sh h) : m w = mM h := by
  refine le_antisymm hw.2.1 ?_
  rcases eq_nil_or_concat' w with e | ⟨v,z,rfl⟩
  · exact absurd e (Sh.ne_nil hw)
  · exact child hw.1 (hw.2.2 v (prefix_append _ _) (by simp))

/-- Two words of S_h, one a prefix of the other, agree. -/
lemma Sh_anti (hu : u ∈ Sh h) (hw : w ∈ Sh h) (p : u <+: w) : u = w := by
  by_contra! ne
  have := hw.2.2 u p ne
  linarith [hu.2.1]

/-- A word of small mass has a prefix in S_h. -/
theorem Sh_prefix (hw : DB.Smooth w) (g : m w ≤ mM h) : ∃ u ∈ Sh h, u <+: w := by
  classical
  have ex : ∃ i, m (w.take i) ≤ mM h := ⟨w.length,by rwa [take_length]⟩
  refine ⟨w.take (Nat.find ex),⟨DB.smooth_prefix (take_prefix _ _) hw,Nat.find_spec ex,
    fun v hv ne => ?_⟩,take_prefix _ _⟩
  have le := hv.length_le
  have lt : v.length < (w.take (Nat.find ex)).length :=
    lt_of_le_of_ne le fun e => ne (hv.eq_of_length e)
  have := Nat.find_min ex (m := v.length) (by rw [length_take] at lt; omega)
  rw [← prefix_iff_eq_take.1 (hv.trans (take_prefix _ _))] at this
  exact not_le.1 this

lemma Sh_unique (hu : u ∈ Sh h) (hv : v ∈ Sh h) (a : u <+: w) (b : v <+: w) : u = v := by
  rcases prefix_or_prefix_of_prefix a b with c | c
  · exact Sh_anti hu hv c
  · exact (Sh_anti hv hu c).symm

lemma mem_child (hv : DB.Smooth (v ++ [z])) (g : mM h < m v) (e : m (v ++ [z]) = mM h) :
    v ++ [z] ∈ Sh h := by
  refine ⟨hv,e.le,fun u hu ne => ?_⟩
  rcases prefix_concat_iff.1 hu with q | q
  · exact absurd q ne
  · exact g.trans_le (m_anti q)

/-- The three extensions of a word of S_h in S_{h+1}. -/
structure Three (h : ℕ) (w : List Bool) (g : Fin 3 → List Bool) : Prop where
  mem : ∀ i, g i ∈ Sh (h+1)
  pre : ∀ i, w <+: g i
  all : ∀ u ∈ Sh (h+1), w <+: u → ∃ i, u = g i
  inj : Function.Injective g
  walk0 : l (g 0) = l w/2
  walk1 : l (g 1) = l w/4
  walk2 : l (g 2) = l w/4

lemma branch (p : v ++ [z] <+: u) (q : v ++ [!z] <+: u) : False := by
  have := (prefix_or_prefix_of_prefix p q).elim (fun a => a.eq_of_length (by simp))
    fun a => (a.eq_of_length (by simp)).symm
  simp at this

/-- **Theorem 4.1(a)**: every word of S_h has exactly three extensions in S_{h+1}. -/
theorem three (hw : w ∈ Sh h) : ∃ g, Three h w g := by
  obtain ⟨v,nv⟩ := exists_next hw.1
  have ev := nv.mass.trans (Sh_mass hw)
  obtain ⟨z,hz,hy⟩ := fork_M nv.fork ev
  obtain ⟨x,nx⟩ := exists_next (nv.fork !z)
  have ex := nx.mass.trans hy
  have lt : mM (h+1) < m v := by rw [ev,mM_succ]; linarith [mM_pos h]
  have lt' : mM (h+1) < m x := by rw [ex,mS_eq,mM_succ]; linarith [mM_pos h]
  have ch := fork_S nx.fork ex
  have M0 := mem_child (nv.fork z) lt hz
  have M1 (y : Bool) := mem_child (nx.fork y) lt' (ch y)
  have wv := nv.pre
  have vx := nx.pre
  refine ⟨![v ++ [z],x ++ [true],x ++ [false]],?_,?_,?_,?_,?_,?_,?_⟩
  · intro i; fin_cases i
    exacts [M0,M1 _,M1 _]
  · intro i; fin_cases i
    exacts [wv.trans (prefix_append _ _),(wv.trans (prefix_append _ _)).trans (vx.trans (prefix_append _ _)),
      (wv.trans (prefix_append _ _)).trans (vx.trans (prefix_append _ _))]
  · intro u hu pu
    have big {t : List Bool} (g : mM (h+1) < m t) (c : u <+: t ∨ t <+: u) : ∃ y, t ++ [y] <+: u := by
      have no : ¬ u <+: t := fun q => by
        have := m_anti q; linarith [hu.2.1]
      have q := c.resolve_left no
      exact pre_snoc q fun e => no (e ▸ prefix_rfl)
    obtain ⟨y,qy⟩ := big lt (nv.comp u hu.1 pu)
    rcases Bool.eq_or_eq_not y z with e | e
    · subst e; exact ⟨0,(Sh_anti M0 hu qy).symm⟩
    · subst e
      obtain ⟨y,qx⟩ := big lt' (nx.comp u hu.1 qy)
      have := (Sh_anti (M1 y) hu qx).symm
      cases y
      · exact ⟨2,this⟩
      · exact ⟨1,this⟩
  · have n1 (y : Bool) : v ++ [z] ≠ x ++ [y] := fun e =>
      branch (u := x ++ [y]) (e ▸ prefix_rfl) (vx.trans (prefix_append _ _))
    have n2 : x ++ [true] ≠ x ++ [false] := by simp
    intro i j
    fin_cases i <;> fin_cases j <;> intro e <;>
      first
        | rfl
        | exact absurd e (n1 _)
        | exact absurd e.symm (n1 _)
        | exact absurd e n2
        | exact absurd e.symm n2
  · change l (v ++ [z]) = _
    rw [l_fork nv.fork,nv.walk]
  · change l (x ++ [true]) = _
    rw [l_fork nx.fork,nx.walk,l_fork nv.fork,nv.walk]; ring
  · change l (x ++ [false]) = _
    rw [l_fork nx.fork,nx.walk,l_fork nv.fork,nv.walk]; ring

open Classical in
/-- The three extensions, as a function. -/
noncomputable def ch (h : ℕ) (w : List Bool) : Fin 3 → List Bool :=
  if hw : w ∈ Sh h then (three hw).choose else fun _ => []
lemma ch_spec (hw : w ∈ Sh h) : Three h w (ch h w) := by
  rw [ch,dite_eq_left hw]; exact (three hw).choose_spec

/-- The set S_h, as a finite set. -/
noncomputable def Sf : ℕ → Finset (List Bool)
  | 0 => {[true],[false]}
  | h+1 => (Sf h).biUnion fun w => Finset.univ.image (ch h w)

lemma mem_zero : w ∈ Sh 0 ↔ w = [true] ∨ w = [false] := by
  have k (z : Bool) : [z] ∈ Sh 0 := by
    have := mem_child (h := 0) (v := []) (z := z) (R_nil z) (by rw [m_nil]; exact mM_lt_one 0)
      (by rw [nil_append,m_letter]; norm_num [mM])
    exact this
  constructor
  · intro h
    cases w with
    | nil => exact absurd rfl (Sh.ne_nil h)
    | cons a t =>
      have := Sh_anti (k a) h (by simp)
      rw [← this]; cases a <;> simp
  · rintro (rfl | rfl) <;> exact k _

theorem mem_Sf : ∀ {h : ℕ} {w : List Bool}, w ∈ Sf h ↔ w ∈ Sh h
  | 0,w => by rw [mem_zero,Sf]; simp
  | h+1,w => by
    simp only [Sf,Finset.mem_biUnion,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨u,hu,i,rfl⟩
      exact (ch_spec (mem_Sf.1 hu)).mem i
    · intro hw
      obtain ⟨u,hu,p⟩ := Sh_prefix (h := h) hw.1 (hw.2.1.trans (mM_le (Nat.le_succ h)))
      obtain ⟨i,e⟩ := (ch_spec hu).all w hw p
      exact ⟨u,mem_Sf.2 hu,i,e.symm⟩

/-- Sums over S_{h+1}. -/
theorem sum_Sf (h : ℕ) (f : List Bool → ℝ) :
    ∑ w ∈ Sf (h+1), f w = ∑ w ∈ Sf h, ∑ i, f (ch h w i) := by
  rw [Sf,Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun w hw => Finset.sum_image fun i _ j _ e => (ch_spec (mem_Sf.1 hw)).inj e
  · intro u hu v hv ne
    refine Finset.disjoint_left.2 fun x a b => ne ?_
    simp only [Finset.mem_image,Finset.mem_univ,true_and] at a b
    obtain ⟨i,rfl⟩ := a
    obtain ⟨j,e⟩ := b
    have U := mem_Sf.1 hu
    have V := mem_Sf.1 hv
    exact Sh_unique U V ((ch_spec U).pre i) (e ▸ (ch_spec V).pre j)

/-- **|S_h| = 2·3^h.** -/
theorem card_Sf (h : ℕ) : (Sf h).card = 2*3^h := by
  have : ((Sf h).card : ℝ) = 2*3^h := by
    induction h with
    | zero => simp [Sf]
    | succ h ih =>
      have := sum_Sf h fun _ => 1
      simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ,Fintype.card_fin] at this
      rw [this,ih,pow_succ]; push_cast; ring
  exact_mod_cast this

theorem ncard_Sh (h : ℕ) : (Sh h).ncard = 2*3^h := by
  rw [← card_Sf,← Set.ncard_coe_finset]; congr 1; ext w; exact mem_Sf.symm

/-- The conditional probabilities of the three labels. -/
noncomputable def qm (_ : Fin 3) : ℝ := 1/3
noncomputable def ql : Fin 3 → ℝ := ![1/2,1/4,1/4]

theorem ch_m (hw : w ∈ Sh h) (i : Fin 3) : m (ch h w i) = m w*qm i := by
  rw [Sh_mass hw,Sh_mass ((ch_spec hw).mem i),mM_succ,qm]; ring
theorem ch_l (hw : w ∈ Sh h) (i : Fin 3) : l (ch h w i) = l w*ql i := by
  have := ch_spec hw
  fin_cases i
  · exact this.walk0.trans (by simp [ql]; ring)
  · exact this.walk1.trans (by simp [ql]; ring)
  · exact this.walk2.trans (by simp [ql]; ring)

/-- **Theorem 4.1(b)**: the cell with first letter a and labels p, the last label first. -/
noncomputable def cel (a : Bool) : List (Fin 3) → List Bool
  | [] => [a]
  | i :: p => ch p.length (cel a p) i

theorem cel_mem (a : Bool) : ∀ p, cel a p ∈ Sh p.length
  | [] => mem_zero.2 (by cases a <;> simp [cel])
  | i :: p => (ch_spec (cel_mem a p)).mem i

/-- The labels are independent under both laws. -/
theorem cel_mass (a : Bool) : ∀ p, m (cel a p) = 1/2*(p.map qm).prod ∧ l (cel a p) = 1/2*(p.map ql).prod
  | [] => by
    refine ⟨by simp [cel,m_letter],?_⟩
    have := l_fork R_nil a
    rw [l_nil,nil_append] at this
    simp [cel,this]
  | i :: p => by
    obtain ⟨x,y⟩ := cel_mass a p
    rw [cel,ch_m (cel_mem a p),ch_l (cel_mem a p),x,y,map_cons,map_cons,prod_cons,prod_cons]
    constructor <;> ring

/-- The code: each word of S_h is one cell. -/
theorem cel_bij (h : ℕ) (w : List Bool) (hw : w ∈ Sh h) :
    ∃! t : Bool × List (Fin 3), t.2.length = h ∧ cel t.1 t.2 = w := by
  induction h generalizing w with
  | zero =>
    rcases mem_zero.1 hw with rfl | rfl
    · refine ⟨(true,[]),⟨rfl,rfl⟩,?_⟩
      rintro ⟨a,p⟩ ⟨e,f⟩
      have := length_eq_zero_iff.1 e
      simp only at this; subst this
      simp only [cel,cons.injEq,and_true] at f; rw [f]
    · refine ⟨(false,[]),⟨rfl,rfl⟩,?_⟩
      rintro ⟨a,p⟩ ⟨e,f⟩
      have := length_eq_zero_iff.1 e
      simp only at this; subst this
      simp only [cel,cons.injEq,and_true] at f; rw [f]
  | succ h ih =>
    obtain ⟨u,hu,p⟩ := Sh_prefix (h := h) hw.1 (hw.2.1.trans (mM_le (Nat.le_succ h)))
    obtain ⟨i,e⟩ := (ch_spec hu).all w hw p
    obtain ⟨⟨a,q⟩,⟨lq,cq⟩,uq⟩ := ih u hu
    simp only at lq cq uq
    refine ⟨(a,i :: q),⟨by simp [lq],by simp only [cel]; rw [lq,cq,e]⟩,?_⟩
    rintro ⟨b,s⟩ ⟨ls,cs⟩
    cases s with
    | nil => simp at ls
    | cons j s =>
      simp only [length_cons,Nat.add_right_cancel_iff] at ls
      simp only [cel] at cs
      have ms := cel_mem b s
      have es : cel b s = u := by
        refine Sh_unique (ls ▸ ms) hu (w := w) ?_ p
        rw [← cs]; exact (ch_spec ms).pre j
      have := uq (b,s) ⟨ls,es⟩
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl,rfl⟩ := this
      rw [ls,es,e] at cs
      rw [(ch_spec hu).inj cs]

/-- ρ = 1/√6 + 1/√3. -/
noncomputable def rh : ℝ := 1/√6+1/√3

lemma rh_sum : ∑ i, √(qm i*ql i) = rh := by
  have a : √(1/3*(1/2)) = 1/√6 := by
    rw [show (1/3*(1/2):ℝ) = 1/6 by norm_num,Real.sqrt_div (by norm_num),Real.sqrt_one]
  have b : √(1/3*(1/4)) = 1/√3/2 := by
    rw [show (1/3*(1/4):ℝ) = 1/3/2^2 by norm_num,Real.sqrt_div (by norm_num),
      Real.sqrt_sq (by norm_num),Real.sqrt_div (by norm_num),Real.sqrt_one]
  rw [Fin.sum_univ_three]
  change √(1/3*(1/2))+√(1/3*(1/4))+√(1/3*(1/4)) = _
  rw [a,b,rh]; ring

/-- **Theorem 4.1(b)**: the Hellinger sum over S_h is ρ^h. -/
theorem hellinger (h : ℕ) : ∑ w ∈ Sf h, √(m w*l w) = rh^h := by
  induction h with
  | zero =>
    have q (z : Bool) : √(m [z]*l [z]) = 1/2 := by
      have := cel_mass z []
      simp only [cel,map_nil,prod_nil,mul_one] at this
      rw [this.1,this.2,Real.sqrt_mul_self (by norm_num)]
    rw [Sf,Finset.sum_pair (by simp),q,q]; norm_num
  | succ h ih =>
    rw [sum_Sf,pow_succ,← ih,Finset.sum_mul]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [← rh_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have W := mem_Sf.1 hw
    rw [ch_m W,ch_l W,← Real.sqrt_mul (mul_nonneg (m_nonneg _) (l_nonneg _))]
    congr 1; ring

end Kol.Dk
#print axioms Kol.Dk.Sh_mass
#print axioms Kol.Dk.three
#print axioms Kol.Dk.ncard_Sh
#print axioms Kol.Dk.cel_mass
#print axioms Kol.Dk.cel_bij
#print axioms Kol.Dk.hellinger
