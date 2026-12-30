import EvRow
import EvTree

/-!
# structure/even-spreading, §10: the parity rules below a finite top

`At t` is the map A_t: it keeps the first colour of a string and changes the colour at place j ≥ 2 if
and only if t is odd at the first j − 2 colours. `Rul r t` says that the rules (13) hold for all
strings of length at least r. The parities of the real lengths satisfy them with r = 0.
Proposition 10: with r = 2 exactly two tops satisfy the first sum rule everywhere, the zero top and
the real one. Proposition 11: below every string u of A there is an odd length at depth at most 2|u|.
-/

namespace Kol.Ev
open Fx
open Kol.Rg (Ga Gf)

variable {t t' : List Bool → Bool}

/-- The map A_t on strings. -/
def At (t : List Bool → Bool) (z : List Bool) : List Bool :=
  z.mapIdx fun i c => c ^^ (decide (i ≠ 0) && t (z.take (i-1)))

/-- **The rules (13)** for the strings of length at least r. -/
def Rul (r : ℕ) (t : List Bool → Bool) : Prop :=
  ∀ z, r ≤ z.length → t (false::z) = t z ∧ t (true::z) = (t z ^^ t (At t z))

@[simp] lemma At_length (t : List Bool → Bool) (z : List Bool) : (At t z).length = z.length := by
  simp [At]

lemma At_congr {z : List Bool} (h : ∀ v : List Bool, v.length+2 ≤ z.length → t v = t' v) :
    At t z = At t' z := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < z.length := by simpa using h1
  simp only [At,List.getElem_mapIdx]
  cases i with
  | zero => rfl
  | succ i => rw [h _ (by rw [List.length_take]; omega)]

lemma At_snoc (t : List Bool → Bool) (v : List Bool) (hv : v ≠ []) (c : Bool) :
    At t (v++[c]) = At t v++[c ^^ t v.dropLast] := by
  have l : 0 < v.length := List.length_pos_iff.2 hv
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < v.length+1 := by simpa using h1
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
  · rw [List.getElem_append_left (by simpa using h)]
    simp only [At,List.getElem_mapIdx]
    rw [List.getElem_append_left h,List.take_append_of_le_length (by omega)]
  · rw [List.getElem_append_right (by simp)]
    simp only [At,List.getElem_mapIdx]
    rw [List.getElem_append_right le_rfl]
    simp [List.take_append_of_le_length,l.ne',List.dropLast_eq_take]

/-! ### The real lengths -/

/-- The parity of the length of A at z: of the letter sum of W_n(1; z). -/
noncomputable def rl (z : List Bool) : Bool := od (ln z (eA false))

lemma eA_ga : eA false = ga GS.gA := Subtype.ext ac_A.symm

lemma A0_mem : ga GS.x ∈ Gb := ga_mem _

lemma X_A0 (z : List Bool) : ln z (ga GS.x) = ln z (eA false) := by
  rw [eA_ga]
  cases z with
  | nil => show X (ga GS.x) = X (ga GS.gA); rw [X_ga,X_ga,ch_A,ch_x]
  | cons c z =>
    show X (sv z _) = X (sv z _)
    cases c
    · rw [x_ga.2.1,A_ga.2.1]
    · rw [x_ga.2.2,A_ga.2.2]

lemma gl_getElem (e : Au) (z : List Bool) (i : ℕ) (h : i < (gl e z).length) (h' : i < z.length) :
    (gl e z)[i] = (z[i] ^^ p (sv (z.take i) e)) := by
  induction z generalizing e i with
  | nil => simp at h'
  | cons c z ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih _ _ _ (by simpa using h')

lemma gl_length (e : Au) (z : List Bool) : (gl e z).length = z.length := by
  induction z generalizing e with
  | nil => rfl
  | cons c z ih => simp [gl,ih]

/-- For the real parities the map A_t is A₀ = σA. -/
theorem At_real (z : List Bool) : At rl z = gl (ga GS.x) z := by
  refine List.ext_getElem (by rw [At_length,gl_length]) fun i h1 h2 => ?_
  have hi : i < z.length := by simpa using h1
  rw [gl_getElem _ _ _ _ hi]
  simp only [At,List.getElem_mapIdx]
  congr 1
  cases i with
  | zero => simpa [sv] using x_ga.1.symm
  | succ i =>
    have e : z.take (i+1) = z.take i++[z[i]] := (List.take_append_getElem (by omega)).symm
    rw [e,sv_append]
    have := p_sc (sv_mem A0_mem (z.take i)) z[i]
    simp only [Nat.add_sub_cancel]
    refine Eq.trans ?_ this.symm
    show (_ && od (ln _ _)) = od (ln _ _)
    rw [X_A0]; simp

lemma od_add (x y : Z2) : od (x+y) = (od x ^^ od y) := by
  have h : ∀ x : Z2, ∃ a : ℤ, (2:Z2) ∣ x-(a:Z2) := fun x => by
    obtain ⟨a,ha⟩ := apx x
    exact ⟨a 1,(dvd_neg.2 (by simpa using ha 1)).trans (by rw [neg_sub])⟩
  obtain ⟨a,ha⟩ := h x
  obtain ⟨b,hb⟩ := h y
  have hc : (2:Z2) ∣ x+y-((a+b:ℤ):Z2) := by
    have := dvd_add ha hb
    push_cast; convert this using 1; ring
  rw [od_congr ha,od_congr hb,od_congr hc,od_int,od_int,od_int]
  by_cases h1 : (2:ℤ) ∣ a <;> by_cases h2 : (2:ℤ) ∣ b
  · have : (2:ℤ) ∣ a+b := by omega
    simp [h1,h2,this]
  · have : ¬(2:ℤ) ∣ a+b := by omega
    simp [h1,h2,this]
  · have : ¬(2:ℤ) ∣ a+b := by omega
    simp [h1,h2,this]
  · have : (2:ℤ) ∣ a+b := by omega
    simp [h1,h2,this]

/-- The lengths of A satisfy s_{1z} = s_z and s_{2z} = s_z + s_{A₀z}. -/
theorem real_len (z : List Bool) : ln (false::z) (eA false) = ln z (eA false) ∧
    ln (true::z) (eA false) = ln (gl (ga GS.x) z) (eA false)+ln z (eA false) := by
  constructor
  · show X (sv z (sc false _)) = X (sv z _)
    rw [eA_ga,A_ga.2.1]
  · have : ln (true::z) (eA false) = ln z (ga GS.x^2) := by
      rw [eA_ga]
      show X (sv z (sc true _)) = X (sv z _)
      rw [A_ga.2.2]
      have e : ga GS.gB = ga GS.s*ga GS.x^2 := by rw [← map_pow,← map_mul,GS.B_eq]
      cases z with
      | nil =>
        show X (ga GS.gB) = X (ga GS.x^2)
        rw [← map_pow,X_ga,X_ga,ch_B,pow_two,ch_mul,ch_x]; rfl
      | cons c z =>
        show X (sv z (sc c _)) = X (sv z (sc c _))
        rw [e,sc_mul,s_ga.2,one_mul]
    rw [this,pow_two,ln_mul _ A0_mem A0_mem,X_A0,X_A0]

/-- **The real parities satisfy (13) with r = 0**, and the root is odd. -/
theorem real_rule : Rul 0 rl ∧ rl [] = true := by
  refine ⟨fun z _ => ⟨?_,?_⟩,?_⟩
  · unfold rl; rw [(real_len z).1]
  · rw [At_real]; unfold rl; rw [(real_len z).2,od_add,Bool.xor_comm]
  · show od (X (eA false)) = true
    rw [eA_ga,X_ga,ch_A,od_int]; decide

/-- The real parity at z is the parity of the letter sum of the row W_n(1; z), that is, of the length
of the next row. -/
theorem rl_row (z : List Bool) : rl z = qb (W false z) := by
  have a := p_sc (sv_mem (eA_Gb false) z) false
  have b : sc false (sv z (eA false)) = sv (z++[false]) (eA false) := by rw [sv_append]; rfl
  rw [b,p_row] at a
  rw [show rl z = od (X (sv z (eA false))) from rfl,← a]
  show pb (Wf [false] (z++[false])) = _
  rw [Aer.W_snoc',pb_E]; rfl

/-! ### Proposition 10 -/

/-- f(v) = t(v1) + t(v2) + t(v). -/
def fs (t : List Bool → Bool) (v : List Bool) : Bool :=
  (t (v++[false]) ^^ t (v++[true])) ^^ t v

/-- **Proposition 10, the rule for f.** -/
theorem fs_rule (h : Rul 2 t) {v : List Bool} (hv : 2 ≤ v.length) :
    fs t (false::v) = fs t v ∧ fs t (true::v) = (fs t v ^^ fs t (At t v)) := by
  have n : v ≠ [] := fun e => by simp [e] at hv
  have a := fun c => h (v++[c]) (by simp; omega)
  have b := h v hv
  constructor
  · unfold fs
    rw [List.cons_append,List.cons_append,(a false).1,(a true).1,b.1]
  · unfold fs
    rw [List.cons_append,List.cons_append,(a false).2,(a true).2,b.2,At_snoc t v n,At_snoc t v n]
    cases t v.dropLast <;> simp only [Bool.xor_false,Bool.xor_true,Bool.not_false,Bool.not_true] <;>
    cases t (v++[false]) <;> cases t (v++[true]) <;> cases t v <;>
    cases t (At t v++[false]) <;> cases t (At t v++[true]) <;> cases t (At t v) <;> rfl

/-- If f = 0 at the strings of length at most 2, then f = 0 everywhere. -/
theorem fs_zero (h : Rul 2 t) (h0 : ∀ v : List Bool, v.length ≤ 2 → fs t v = false) :
    ∀ v, fs t v = false := by
  have : ∀ n, ∀ v : List Bool, v.length ≤ n → fs t v = false := fun n => by
    induction n with
    | zero => exact fun v hv => h0 v (by omega)
    | succ n ih =>
      intro v hv
      by_cases h2 : v.length ≤ 2
      · exact h0 v h2
      · cases v with
        | nil => simp at h2
        | cons c v =>
          simp only [List.length_cons] at hv h2
          have r := fs_rule h (v := v) (by omega)
          have e := ih v (by omega)
          have e' := ih (At t v) (by rw [At_length]; omega)
          cases c
          · rw [r.1,e]
          · rw [r.2,e,e']; rfl
  exact fun v => this _ v le_rfl

/-- The top and the rules determine t. -/
theorem top_unique {r : ℕ} (h : Rul r t) (h' : Rul r t')
    (h0 : ∀ v : List Bool, v.length ≤ r → t v = t' v) : t = t' := by
  have : ∀ n, ∀ v : List Bool, v.length ≤ n → t v = t' v := fun n => by
    induction n with
    | zero => exact fun v hv => h0 v (by omega)
    | succ n ih =>
      intro v hv
      by_cases h2 : v.length ≤ r
      · exact h0 v h2
      · cases v with
        | nil => simp at h2
        | cons c v =>
          simp only [List.length_cons] at hv h2
          have e := At_congr (t := t) (t' := t') (z := v) fun w hw => ih w (by omega)
          cases c
          · rw [(h v (by omega)).1,(h' v (by omega)).1,ih v (by omega)]
          · rw [(h v (by omega)).2,(h' v (by omega)).2,ih v (by omega),e,
              ih (At t' v) (by rw [At_length]; omega)]
  exact funext fun v => this _ v le_rfl

/-- One level of the extension of a top by the rules. -/
def lvl (r : ℕ) (τ : List Bool → Bool) : ℕ → List Bool → Bool
  | 0, z => τ z
  | n+1, z => if z.length ≤ r then τ z else match z with
    | [] => τ []
    | false::y => lvl r τ n y
    | true::y => lvl r τ n y ^^ lvl r τ n (At (lvl r τ n) y)

lemma lvl_low (r : ℕ) (τ : List Bool → Bool) (n : ℕ) {z : List Bool} (hz : z.length ≤ r) :
    lvl r τ n z = τ z := by
  cases n with
  | zero => rfl
  | succ n => rw [lvl.eq_def]; exact ite_eq_left hz

lemma lvl_eq (r : ℕ) (τ : List Bool → Bool) (n : ℕ) :
    ∀ m (z : List Bool), z.length ≤ n → z.length ≤ m → lvl r τ n z = lvl r τ m z := by
  have low : ∀ n (z : List Bool), z.length ≤ r → lvl r τ n z = τ z := fun n z hz => lvl_low r τ n hz
  induction n with
  | zero =>
    intro m z hz _
    rw [low 0 z (by omega),low m z (by omega)]
  | succ n ih =>
    intro m z hz hm
    by_cases h : z.length ≤ r
    · rw [low _ z h,low _ z h]
    · cases z with
      | nil => simp at h
      | cons c y =>
        cases m with
        | zero => simp at hm
        | succ m =>
          simp only [List.length_cons] at hz hm
          have e := At_congr (t := lvl r τ n) (t' := lvl r τ m) (z := y) fun w hw =>
            ih m w (by omega) (by omega)
          rw [lvl.eq_def,lvl.eq_def r τ (m+1)]
          refine (ite_eq_right h).trans (Eq.trans ?_ (ite_eq_right h).symm)
          cases c
          · exact ih m y (by omega) (by omega)
          · show (_ ^^ _) = (_ ^^ _)
            rw [ih m y (by omega) (by omega),e,
              ih m _ (by rw [At_length]; omega) (by rw [At_length]; omega)]

/-- The top is free: every choice of the values at the strings of length at most r extends to exactly
one t that satisfies (13). -/
theorem top_free (r : ℕ) (τ : List Bool → Bool) :
    ∃! t, Rul r t ∧ ∀ v : List Bool, v.length ≤ r → t v = τ v := by
  have low : ∀ z : List Bool, z.length ≤ r → lvl r τ z.length z = τ z := fun z hz => lvl_low r τ _ hz
  have R : Rul r fun z => lvl r τ z.length z := fun z hz => by
    have g : ¬(z.length+1 ≤ r) := by omega
    have e := At_congr (t := lvl r τ z.length) (t' := fun z => lvl r τ z.length z) (z := z)
      fun w hw => lvl_eq r τ _ _ w (by omega) le_rfl
    constructor
    · show lvl r τ (z.length+1) (false::z) = _
      rw [lvl.eq_def]; exact ite_eq_right (by simpa using g)
    · show lvl r τ (z.length+1) (true::z) = _
      rw [lvl.eq_def]
      refine (ite_eq_right (by simpa using g)).trans ?_
      show (_ ^^ lvl r τ z.length (At _ z)) = (_ ^^ lvl r τ (At _ z).length (At _ z))
      rw [e,At_length]
  exact ⟨_,⟨R,low⟩,fun t ht => top_unique ht.1 R fun v hv => (ht.2 v hv).trans (low v hv).symm⟩

/-- The real top: odd at the empty string, at 1 and at 11, and even at the four other strings of
length at most 2. -/
def realTop (v : List Bool) : Bool := v.all (! ·)

/-- **Proposition 10.** Let t satisfy (13) with r = 2. Then f = 0 everywhere if and only if the top is
the zero top or the real one. -/
theorem prop_ten (h : Rul 2 t) : (∀ v, fs t v = false) ↔
    (∀ v : List Bool, v.length ≤ 2 → t v = false) ∨ ∀ v : List Bool, v.length ≤ 2 → t v = realTop v := by
  have all : ∀ {P : List Bool → Prop}, (∀ v : List Bool, v.length ≤ 2 → P v) ↔
      P [] ∧ (∀ a, P [a]) ∧ ∀ a b, P [a,b] := fun {P} => by
    constructor
    · exact fun h => ⟨h _ (by simp),fun a => h _ (by simp),fun a b => h _ (by simp)⟩
    · rintro ⟨a,b,c⟩ v hv
      match v, hv with
      | [], _ => exact a
      | [x], _ => exact b x
      | [x,y], _ => exact c x y
  have T : ∀ a b, t (false::[a,b]) = t [a,b] ∧
      t (true::[a,b]) = (t [a,b] ^^ t [a,b ^^ t []]) := fun a b => by
    have := h [a,b] (by simp)
    have e : At t [a,b] = [a,b ^^ t []] := by simp [At]
    rwa [e] at this
  have E : (∀ v : List Bool, v.length ≤ 2 → fs t v = false) ↔
      (∀ v : List Bool, v.length ≤ 2 → t v = false) ∨
        ∀ v : List Bool, v.length ≤ 2 → t v = realTop v := by
    rw [all,all,all]
    simp only [fs,List.nil_append,List.cons_append,Bool.forall_bool,(T _ _).1,(T _ _).2,realTop,
      List.all_cons,List.all_nil]
    generalize t [] = e
    cases e <;> simp only [Bool.xor_false,Bool.xor_true,Bool.not_false,Bool.not_true] <;>
    generalize t [false] = a, t [true] = b, t [false,false] = c, t [false,true] = d,
      t [true,false] = f, t [true,true] = g <;>
    revert a b c d f g <;> decide
  exact ⟨fun a => E.1 fun v _ => a v,fun a => fs_zero h (E.2 a)⟩

/-- The two tops belong to the zero function and to the parities of the real lengths. -/
theorem prop_ten_real : (∀ v : List Bool, v.length ≤ 2 → rl v = realTop v) ∧ ∀ v, fs rl v = false := by
  have hf : ∀ v, fs rl v = false := fun v => by
    have h := S_one (sv_mem (eA_Gb false) v)
    have e : ∀ c, ln (v++[c]) (eA false) = X (sc c (sv v (eA false))) := fun c => by
      show X (sv _ _) = _
      rw [sv_append]; rfl
    unfold fs rl
    rw [e,e,← od_add,h,← od_add]
    refine od_false.2 ⟨2*X (sv v (eA false)),?_⟩
    show 3*X _+X _ = _
    ring
  have m : ∀ {r s} {t : List Bool → Bool}, r ≤ s → Rul r t → Rul s t := fun h a z hz =>
    a z (h.trans hz)
  rcases (prop_ten (m (Nat.zero_le 2) real_rule.1)).1 hf with a | a
  · have := a [] (by simp)
    rw [real_rule.2] at this; simp at this
  · exact ⟨a,hf⟩

/-! ### Proposition 11 -/

/-- If all lengths of g at the strings uw with |w| ≤ D are even, then 2^{1+⌊D/2⌋} divides s_u(g). -/
theorem even_deep {g : Au} (hg : g ∈ Gb) (D : ℕ) : ∀ u : List Bool,
    (∀ w : List Bool, w.length ≤ D → (2:Z2) ∣ ln (u++w) g) → (2:Z2)^(1+D/2) ∣ ln u g := by
  induction D using Nat.strong_induction_on with
  | _ D ih =>
    intro u h
    by_cases hD : D < 2
    · have : D/2 = 0 := by omega
      rw [this,pow_one]; simpa using h [] (by simp)
    · have hu : (2:Z2) ∣ ln u g := by simpa using h [] (by simp)
      have m := sv_mem hg u
      have a := S_one m
      have b := S_two m
      have o : od (X (sv u g)) = false := od_false.2 hu
      rw [o,ite_eq_right (by simp)] at b
      have a1 := S_one (sc_mem m false)
      have a2 := S_one (sc_mem m true)
      have e : ∀ c, X (sc false (sc c (sv u g))) = ln (u++[c,false]) g := fun c => by
        show _ = X (sv _ _)
        rw [sv_append]; rfl
      have k : 2*(ln (u++[false,false]) g+ln (u++[true,false]) g) = 9*ln u g := by
        rw [← e,← e]
        unfold df at b
        show _ = 9*X (sv u g)
        linear_combination a1+a2-b+3*a
      have d : ∀ c, (2:Z2)^(1+(D-2)/2) ∣ ln (u++[c,false]) g := fun c =>
        ih (D-2) (by omega) _ fun w hw => by
          rw [List.append_assoc]; exact h _ (by simp; omega)
      have z : (2:Z2)^(1+D/2) ∣ 9*ln u g := by
        rw [← k,show 1+D/2 = (1+(D-2)/2)+1 by omega,pow_succ']
        exact mul_dvd_mul_left 2 (dvd_add (d false) (d true))
      have co : IsCoprime (2:Z2) 9 := ⟨-4,1,by norm_num⟩
      exact co.pow_left.dvd_of_dvd_mul_left z

lemma X_eA (c : Bool) : X (eA c) = (val c:ℕ) := by
  cases c
  · rw [eA_ga,X_ga,ch_A]; rfl
  · rw [show eA true = ga GS.gB from Subtype.ext ac_B.symm,X_ga,ch_B]; rfl

lemma X_word (w : List Bool) : gA w ∈ Gb ∧ X (gA w) = (valsum w:ℕ) := by
  induction w with
  | nil => exact ⟨one_mem _,by rw [show gA [] = 1 from rfl,X_one]; simp [valsum]⟩
  | cons c w ih =>
    rw [gA_cons]
    refine ⟨mul_mem ih.1 (eA_Gb c),?_⟩
    rw [X_mul ih.1 (eA_Gb c),ih.2,X_eA,← Nat.cast_add]
    congr 1; simp [valsum]; omega

lemma valsum_grow (u w : List Bool) : valsum w ≤ valsum (Wf w u) ∧
    valsum (Wf w u) ≤ 2^u.length*valsum w := by
  have two : ∀ w : List Bool, w.length ≤ valsum w ∧ valsum w ≤ 2*w.length := fun w => by
    induction w with
    | nil => simp [valsum]
    | cons c w ih => cases c <;> simp [valsum,val] at ih ⊢ <;> omega
  induction u generalizing w with
  | nil => simp [Wf]
  | cons c u ih =>
    have a := ih (E c w)
    have b := two (E c w)
    rw [len_E] at b
    refine ⟨b.1.trans a.1,a.2.trans ?_⟩
    rw [List.length_cons,pow_succ,mul_assoc]
    exact Nat.mul_le_mul_left _ b.2

/-- The length of A at u is the letter sum of the row W_n(1; u). -/
theorem len_row (u : List Bool) : ln u (eA false) = ((valsum (W false u):ℕ):Z2) := by
  show X (sv u (eA false)) = _
  rw [← gA_one,sv_gA,(X_word _).2]; rfl

/-- **Proposition 11.** For every string u there is a string w of length at most 2|u| such that
s_{uw}(A) is odd. -/
theorem prop_eleven (u : List Bool) : ∃ w : List Bool, w.length ≤ 2*u.length ∧ rl (u++w) = true := by
  by_contra hc
  push Not at hc
  have h := even_deep (eA_Gb false) (2*u.length) u fun w hw => od_false.1 (Bool.eq_false_iff.2 (hc w hw))
  have e : 1+2*u.length/2 = u.length+1 := by omega
  rw [e,len_row,← Int.cast_natCast] at h
  have a := Int.natCast_dvd_natCast.1 (by exact_mod_cast int_dvd h :
    ((2^(u.length+1):ℕ):ℤ) ∣ ((valsum (W false u):ℕ):ℤ))
  have b := valsum_grow u [false]
  have o : valsum [false] = 1 := rfl
  rw [o,mul_one] at b
  have c := Nat.le_of_dvd b.1 a
  have d : 2^(u.length+1) = 2*2^u.length := pow_succ' _ _
  have q := b.2
  change valsum (W false u) ≤ _ at q
  have := Nat.two_pow_pos u.length
  omega

end Kol.Ev
#print axioms Kol.Ev.prop_ten
#print axioms Kol.Ev.prop_ten_real
#print axioms Kol.Ev.prop_eleven
#print axioms Kol.Ev.top_free
