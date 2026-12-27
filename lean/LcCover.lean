import LcCut
import CxSmooth
import KolakoskiCore.TileEmbed

/-!
# local-comparison, §9.2, Step 2: splitting a factor of an expansion

* `cover`: a factor of the n-fold expansion of a word v is a factor of the expansion of one letter,
  or consists of a suffix of such an expansion, the whole expansions of consecutive letters of v, and
  a prefix of such an expansion.
* `tile`: a smooth word is a factor of a row that comes from one letter.
* `spread`: if the biases of the expansions of 2s from height k on are within τ of Φ, then so are
  those of long factors.
-/

namespace Kol.Lc.Cut
open List Kol.FS Kol.Lc.Schr

lemma pre_app {p u v : List Bool} (h : p <+: u++v) : p <+: u ∨ ∃ q, p = u++q ∧ q <+: v := by
  obtain ⟨t,h⟩ := h
  obtain ⟨a,h1,h2⟩ | ⟨a,h1,h2⟩ := append_eq_append_iff.1 h
  · exact .inl ⟨a,h1.symm⟩
  · exact .inr ⟨a,h1,t,h2.symm⟩
lemma suf_app {s u v : List Bool} (h : s <:+ u++v) : s <:+ v ∨ ∃ q, s = q++v ∧ q <:+ u := by
  obtain ⟨t,h⟩ := h
  obtain ⟨a,h1,h2⟩ | ⟨a,h1,h2⟩ := append_eq_append_iff.1 h
  · exact .inr ⟨a,h2,t,h1.symm⟩
  · exact .inl ⟨a,h2.symm⟩

lemma pre_split (n : ℕ) : ∀ (v p : List Bool) (y : Ray), p <+: Ex n v y →
    ∃ v1 v2 B b z, v = v1++v2 ∧ p = Ex n v1 y++B ∧ B <+: Ex n [b] z := by
  intro v
  induction v with
  | nil =>
    intro p y h
    rw [Ex_nil,prefix_nil] at h
    exact ⟨[],[],[],true,y,rfl,by rw [h,Ex_nil]; rfl,nil_prefix⟩
  | cons c v ih =>
    intro p y h
    rw [show c::v = [c]++v from rfl,Ex_append] at h
    obtain h | ⟨q,hq,h⟩ := pre_app h
    · exact ⟨[],c::v,p,c,y,rfl,by rw [Ex_nil]; rfl,h⟩
    · obtain ⟨v1,v2,B,b,z,rfl,rfl,h3⟩ := ih q _ h
      refine ⟨c::v1,v2,B,b,z,rfl,?_,h3⟩
      rw [hq,show c::v1 = [c]++v1 from rfl,Ex_append,append_assoc]

lemma suf_split (n : ℕ) : ∀ (v s : List Bool) (y : Ray), s <:+ Ex n v y →
    ∃ v1 v2 A a z, v = v1++v2 ∧ s = A++Ex n v2 (cr v1 y) ∧ A <:+ Ex n [a] z := by
  intro v
  induction v with
  | nil =>
    intro s y h
    rw [Ex_nil,suffix_nil] at h
    exact ⟨[],[],[],true,y,rfl,by rw [h,Ex_nil]; rfl,nil_suffix⟩
  | cons c v ih =>
    intro s y h
    rw [show c::v = [c]++v from rfl,Ex_append] at h
    obtain h | ⟨q,hq,h⟩ := suf_app h
    · obtain ⟨v1,v2,A,a,z,rfl,h2,h3⟩ := ih s _ h
      exact ⟨c::v1,v2,A,a,z,rfl,h2,h3⟩
    · exact ⟨[c],v,q,c,y,rfl,hq,h⟩

theorem cover (n : ℕ) (v w : List Bool) (y : Ray) (h : w <:+: Ex n v y) :
    (∃ a z, w <:+: Ex n [a] z) ∨ ∃ v1 mid v2 A B a b z z', v = v1++mid++v2 ∧
      w = A++Ex n mid (cr v1 y)++B ∧ A <:+ Ex n [a] z ∧ B <+: Ex n [b] z' := by
  obtain ⟨s,h1,h2⟩ := infix_iff_prefix_suffix.1 h
  obtain ⟨v1,v2,A,a,z,rfl,rfl,h3⟩ := suf_split n v s y h2
  obtain h1 | ⟨q,rfl,h5⟩ := pre_app h1
  · exact .inl ⟨a,z,h1.isInfix.trans h3.isInfix⟩
  · obtain ⟨m,v3,B,b,z',rfl,rfl,h4⟩ := pre_split n v2 q _ h5
    exact .inr ⟨v1,m,v3,A,B,a,b,z,z',by rw [append_assoc],by rw [append_assoc],h3,h4⟩

/-! ### Rows from one letter -/

lemma Wf_ex : ∀ (ts v : List Bool), ∃ y, Wf v ts = Ex ts.length v y := by
  intro ts
  induction ts with
  | nil => exact fun v => ⟨fun _ => true,rfl⟩
  | cons t ts ih =>
    intro v
    obtain ⟨y,h⟩ := ih (E t v)
    exact ⟨co t y,h⟩

lemma ex_Wf (n : ℕ) : ∀ (v : List Bool) (y : Ray), ∃ ts : List Bool, ts.length = n ∧
    Ex n v y = Wf v ts := by
  induction n with
  | zero => exact fun v y => ⟨[],rfl,rfl⟩
  | succ n ih =>
    intro v y
    obtain ⟨ts,l,h⟩ := ih (E (y 0) v) fun i => y (i+1)
    exact ⟨y 0::ts,by simp [l],h⟩

lemma tile {u : List Bool} (h : DB.Smooth u) : ∃ n c y, u <:+: Ex n [c] y := by
  obtain ⟨c,ts,A,B,e,-,-⟩ := OM.tile_embedding u h 0
  obtain ⟨y,hy⟩ := Wf_ex ts [c]
  exact ⟨ts.length,c,y,A,B,by rw [← hy]; exact e.symm⟩

/-- The first letters above height m are dropped. -/
def sh (m : ℕ) (y : Ray) : Ray := fun i => y (m+i)

lemma sh_succ (m : ℕ) (y : Ray) : sh (m+1) y = sh m (tl y) := by
  funext i; exact congrArg y (by omega)

lemma Ex_add (m n : ℕ) : ∀ (v : List Bool) (y : Ray), Ex (m+n) v y = Ex n (Ex m v y) (sh m y) := by
  induction m with
  | zero => intro v y; rw [Nat.zero_add]; congr 1; funext i; exact congrArg y (Nat.zero_add i).symm
  | succ m ih =>
    intro v y
    rw [show m+1+n = (m+n)+1 by omega,sh_succ]; exact ih _ _

lemma smooth_Ex {v : List Bool} (h : DB.Smooth v) (n : ℕ) (y : Ray) : DB.Smooth (Ex n v y) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Ex_snoc]; exact DB.smooth_E ih _

lemma smooth_one (c : Bool) : DB.Smooth [c] := DZ.smooth_single c

lemma len_le (n : ℕ) (c : Bool) (y : Ray) : (Ex n [c] y).length ≤ 2^n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [Ex_snoc,length_E,pow_succ]; have := valsum_le (Ex n [c] y); omega

/-- At most two consecutive 1s. -/
lemma ones {w : List Bool} (h : DB.Smooth w) (h' : true ∉ w) : w.length ≤ 2 := by
  have := CX.smooth_nt w h
  match w,this,h' with
  | [],_,_ => simp
  | [_],_,_ => simp
  | [_,_],_,_ => simp
  | a::b::c::_,h,h' =>
    cases a <;> cases b <;> cases c <;> simp at h'
    exact absurd ⟨rfl,rfl⟩ h.1

/-- Consecutive letters without three equal ones: a third of them are 2s. -/
lemma third : ∀ w : List Bool, IG.NoTriple w → w.length ≤ 3*w.count true+2
  | [],_ => by simp
  | [a],_ => by simp only [length_singleton]; omega
  | [a,b],_ => by simp only [length_cons,length_nil]; omega
  | a::b::c::w,h => by
    have h3 := third w h.drop3.1
    have : 1 ≤ [a,b,c].count true := by
      have := h.drop3.2
      revert this; cases a <;> cases b <;> cases c <;> decide
    rw [show a::b::c::w = [a,b,c]++w from rfl,count_append,length_append]
    simp only [length_cons,length_nil]; omega

/-! ### Balance on long factors -/

/-- A property of rows at each height, with their first letters, that passes to parts and to the
next row. -/
structure Her (Q : ℕ → List Bool → Ray → Prop) : Prop where
  left : ∀ {n u v y}, Q n (u++v) y → Q n u y
  right : ∀ {n u v y}, Q n (u++v) y → Q n v (cr u y)
  next : ∀ {n v y}, Q (n+1) v y → Q n (E (y 0) v) (tl y)

/-- The defect of a word against the bias φ. -/
noncomputable def F (φ : ℝ) (u : List Bool) : ℝ := d u-φ*u.length

lemma F_append (φ : ℝ) (u v : List Bool) : F φ (u++v) = F φ u+F φ v := by
  unfold F; rw [d_append,length_append]; push_cast; ring
lemma F_le {φ : ℝ} (h : |φ| ≤ 1) (u : List Bool) : |F φ u| ≤ 2*u.length := by
  have a := DZ.Ray.abs_dR u
  have b : |φ*u.length| ≤ u.length := by
    rw [abs_mul,Nat.abs_cast]; exact mul_le_of_le_one_left (Nat.cast_nonneg _) h
  have := abs_sub (d u : ℝ) (φ*u.length)
  unfold F; linarith

variable {Q : ℕ → List Bool → Ray → Prop} {φ τ : ℝ} {k : ℕ}

lemma F_letter (hQ : Her Q) (h0 : |φ| ≤ 1) (hτ : 0 ≤ τ)
    (h : ∀ n y, k ≤ n → Q n [true] y → |psi n y-φ| ≤ τ) (n : ℕ) :
    ∀ c y, Q n [c] y → |F φ (Ex n [c] y)| ≤ τ*(Ex n [c] y).length+2*2^k := by
  induction n with
  | zero =>
    intro c y _
    have a := F_le h0 (Ex 0 [c] y)
    have : ((Ex 0 [c] y).length : ℝ) = 1 := by simp [Ex]
    rw [this] at a ⊢
    have := one_le_pow₀ (M₀ := ℝ) one_le_two (n := k)
    linarith
  | succ n ih =>
    intro c y q
    cases c
    · exact ih _ _ (hQ.next q)
    · by_cases e : k ≤ n+1
      · have a := h _ y e q
        have : F φ (Ex (n+1) [true] y) = (psi (n+1) y-φ)*(Ex (n+1) [true] y).length := by
          have := d_ex (n+1) y
          unfold F; unfold ex at this; rw [this]; ring
        rw [this,abs_mul,Nat.abs_cast]
        have b := mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α := ℝ) (Ex (n+1) [true] y).length)
        have := pow_nonneg (M₀ := ℝ) zero_le_two k
        linarith
      · have a := F_le h0 (Ex (n+1) [true] y)
        have b : ((Ex (n+1) [true] y).length : ℝ) ≤ 2^k := by
          have := (len_le (n+1) true y).trans
            (Nat.pow_le_pow_right two_pos (Nat.le_of_lt (not_le.1 e)))
          exact_mod_cast this
        have := mul_nonneg hτ (Nat.cast_nonneg (α := ℝ) (Ex (n+1) [true] y).length)
        linarith

lemma F_word (hQ : Her Q) (h0 : |φ| ≤ 1) (hτ : 0 ≤ τ)
    (h : ∀ n y, k ≤ n → Q n [true] y → |psi n y-φ| ≤ τ) (n : ℕ) (v : List Bool) :
    ∀ y, Q n v y → |F φ (Ex n v y)| ≤ τ*(Ex n v y).length+v.length*(2*2^k) := by
  induction v with
  | nil => intro y _; rw [Ex_nil]; simp [F,d]
  | cons c v ih =>
    intro y q
    rw [show c::v = [c]++v from rfl] at *
    rw [Ex_append,F_append,length_append,length_append]
    have a := F_letter hQ h0 hτ h n c y (hQ.left q)
    have b := ih _ (hQ.right q)
    have := abs_add_le (F φ (Ex n [c] y)) (F φ (Ex n v (cr [c] y)))
    push_cast; simp only [length_singleton,Nat.cast_one]; linarith

lemma count_len (n : ℕ) {l : ℝ} (hl : ∀ y, l ≤ (ex n y).length) (v : List Bool) :
    ∀ y, v.count true*l ≤ (Ex n v y).length := by
  induction v with
  | nil => intro y; simp
  | cons c v ih =>
    intro y
    rw [show c::v = [c]++v from rfl,Ex_append,count_append,length_append]
    have := ih (cr [c] y)
    cases c
    · simp only [count_singleton,push_cast]; norm_num; linarith [Nat.cast_nonneg (α := ℝ) (Ex n [false] y).length]
    · have := hl y
      simp only [count_singleton_self,push_cast]; unfold ex at this; linarith

/-- Long factors of a row have bias near φ. The two constants do not depend on the row. -/
theorem spread (hQ : Her Q) (h0 : |φ| ≤ 1) (hτ : 0 ≤ τ)
    (h : ∀ n y, k ≤ n → Q n [true] y → |psi n y-φ| ≤ τ) {n : ℕ} {l : ℝ} (l0 : 0 < l)
    (hl : ∀ y, l ≤ (ex n y).length) {v w : List Bool} {y : Ray} (hv : DB.Smooth v) (q : Q n v y)
    (hw : w <:+: Ex n v y) :
    |F φ w| ≤ (τ+6*2^k/l)*w.length+(4*2^n+4*2^k) := by
  have p2 : (0 : ℝ) < 2^n := by positivity
  have pk : (0 : ℝ) < 2^k := by positivity
  have L (a : Bool) (z : Ray) : ((Ex n [a] z).length : ℝ) ≤ 2^n := by exact_mod_cast len_le n a z
  have W := Nat.cast_nonneg (α := ℝ) w.length
  have pl : 0 ≤ 6*2^k/l := by positivity
  obtain ⟨a,z,h1⟩ | ⟨v1,mid,v2,A,B,a,b,z,z',rfl,rfl,hA,hB⟩ := cover n v w y hw
  · have a1 := F_le h0 w
    have a2 : (w.length : ℝ) ≤ 2^n := (Nat.cast_le.2 h1.length_le).trans (L a z)
    have := mul_nonneg (add_nonneg hτ pl) W
    linarith
  · have a1 := F_le h0 A
    have a2 : (A.length : ℝ) ≤ 2^n := (Nat.cast_le.2 hA.length_le).trans (L a z)
    have b1 := F_le h0 B
    have b2 : (B.length : ℝ) ≤ 2^n := (Nat.cast_le.2 hB.length_le).trans (L b z')
    set M := Ex n mid (cr v1 y) with hM
    have c1 := F_word hQ h0 hτ h n mid _ (hQ.right (hQ.left q))
    have c2 := count_len n hl mid (cr v1 y)
    rw [← hM] at c1 c2
    have c3 : (mid.length : ℝ) ≤ 3*mid.count true+2 := by
      exact_mod_cast third mid (CX.smooth_nt _ (DB.smooth_infix ⟨v1,v2,rfl⟩ hv))
    have c4 : (mid.count true : ℝ) ≤ M.length/l := (le_div_iff₀ l0).2 c2
    have c5 : mid.length*(2*2^k) ≤ 6*2^k/l*M.length+4*2^k := by
      calc _ ≤ (3*(M.length/l)+2)*(2*2^k) := by gcongr; linarith
        _ = _ := by ring
    have c6 : (M.length : ℝ) ≤ (A++M++B).length := by
      rw [length_append,length_append]; push_cast
      linarith [Nat.cast_nonneg (α := ℝ) A.length,Nat.cast_nonneg (α := ℝ) B.length]
    have c7 := mul_le_mul_of_nonneg_left c6 (add_nonneg hτ pl)
    rw [F_append,F_append]
    have := abs_add_three (F φ A) (F φ M) (F φ B)
    linarith

end Kol.Lc.Cut
