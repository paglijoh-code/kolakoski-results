import FinFreq
import KolakoskiCore.Reversal
import KolakoskiCore.RangeF4

/-! finitely-many-subsystems, sections 4.1 and 4.2: iterated expansions, the cut comparison and the
local comparison of numbers of descendants. -/
namespace Kol.FS
open List Function
variable {a b c d n r s t Q S : ℕ} {u v w : List Bool} {x : ℕ → Bool}

/-- The n-fold expansion of v with first letters x. -/
def Ex : ℕ → List Bool → (ℕ → Bool) → List Bool
  | 0,v,_ => v
  | n+1,v,x => Ex n (E (x 0) v) fun i => x (i+1)

/-- ℓ_n(v; x). -/
def ell (n : ℕ) (v : List Bool) (x : ℕ → Bool) : ℕ := (Ex n v x).length

/-- L_n(x) = ℓ_n(2; x). -/
def Lx (n : ℕ) (x : ℕ → Bool) : ℕ := ell n [true] x

/-- The complementary sequence. -/
def neg' (x : ℕ → Bool) : ℕ → Bool := fun i => !x i

/-- The cut comparison (CR). -/
def CR : Prop := ∃ Q, ∀ n x, Lx n x ≤ Q*Lx n (neg' x)

/-- The first letters at the cut s of K: x(s)_j = 1+(P^j(s) mod 2). -/
def xs (s : ℕ) : ℕ → Bool := fun j => (P^[j] s).bodd

/-- (CR_K): the cut comparison at late cuts of K. -/
def CRK : Prop := ∃ Q S, ∀ n, ∀ s ≥ S, Lx n (xs s) ≤ Q*Lx n (neg' (xs s)) ∧
  Lx n (neg' (xs s)) ≤ Q*Lx n (xs s)

lemma neg_neg' : neg' (neg' x) = x := by funext i; simp [neg']

lemma crk_of_cr (h : CR) : CRK := by
  obtain ⟨Q,h⟩ := h
  refine ⟨Q,0,fun n s _ => ⟨h n _,?_⟩⟩
  have := h n (neg' (xs s))
  rwa [neg_neg'] at this

lemma ell_prefix (h : u <+: v) (n : ℕ) (x : ℕ → Bool) : ell n u x ≤ ell n v x := by
  induction n generalizing u v x with
  | zero => exact h.length_le
  | succ n ih => exact ih (E_prefix' h _) _
where
  E_prefix' {u v : List Bool} (h : u <+: v) (b : Bool) : E b u <+: E b v := by
    obtain ⟨t,rfl⟩ := h
    rw [E_append]; exact prefix_append _ _

/-- ℓ_n is additive; the first letters used for the second part depend only on the first part. -/
lemma ell_append (n : ℕ) (u : List Bool) (x : ℕ → Bool) :
    ∃ y, ∀ v, ell n (u++v) x = ell n u x+ell n v y := by
  induction n generalizing u x with
  | zero => exact ⟨x,fun v => length_append⟩
  | succ n ih =>
    obtain ⟨y,hy⟩ := ih (E (x 0) u) fun i => x (i+1)
    refine ⟨fun i => Nat.casesOn i (x 0 ^^ u.length.bodd) y,fun v => ?_⟩
    change ell n (E (x 0) (u++v)) _ = ell n (E (x 0) u) _+ell n (E (x 0 ^^ u.length.bodd) v) y
    rw [E_append]; exact hy _

lemma one_le_two (n : ℕ) (x : ℕ → Bool) : ell n [false] x ≤ ell n [true] x := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact ell_prefix (u := [x 0]) (v := [x 0,x 0]) ⟨[x 0],rfl⟩ n _

/-- Lemma 4.1. -/
theorem three_letters (n : ℕ) : ∀ (x : ℕ → Bool) (a b c : Bool), (a = true ∨ b = true ∨ c = true) →
    Lx n x ≤ ell n [a,b,c] x := by
  induction n with
  | zero => intro x a b c _; simp [Lx,ell,Ex]
  | succ n ih =>
    intro x a b c h
    cases a with
    | true => exact ell_prefix (u := [true]) ⟨[b,c],rfl⟩ _ _
    | false =>
      change ell n [x 0,x 0] _ ≤ ell n (E (x 0) [false,b,c]) _
      obtain ⟨y,hy⟩ := ell_append n [x 0] fun i => x (i+1)
      have l := hy [x 0]
      change ell n [x 0,x 0] _ = _ at l
      have r := hy (E (!x 0) [b,c])
      change ell n (E (x 0) [false,b,c]) _ = _ at r
      rw [l,r]
      refine Nat.add_le_add_left ?_ _
      cases h0 : x 0 with
      | false =>
        refine (one_le_two n y).trans (ell_prefix ?_ n y)
        cases b
        · exact ⟨E false [c],rfl⟩
        · exact ⟨true :: E false [c],rfl⟩
      | true =>
        cases b with
        | true =>
          have : [false,false,true] <+: E false [true,c] := by
            cases c
            · exact ⟨[],rfl⟩
            · exact ⟨[true],rfl⟩
          exact (ih y false false true (by simp)).trans (ell_prefix this n y)
        | false =>
          have hc : c = true := by simpa using h
          subst hc
          exact (ih y false true true (by simp)).trans (ell_prefix ⟨[],rfl⟩ n y)

/-- The descendants of a factor of K, seen from its left end. -/
lemma ex_seg (n : ℕ) : ∀ a b, a ≤ b → Ex n (seg a b) (xs a) = seg (P^[n] a) (P^[n] b) := by
  induction n with
  | zero => intro a b _; rfl
  | succ n ih =>
    intro a b h
    change Ex n (E a.bodd (seg a b)) (xs (P a)) = _
    rw [E_seg h]; exact ih _ _ (P_mono h)

/-- The same from the right end: reversed words and complementary first letters. -/
lemma ex_seg_rev (n : ℕ) : ∀ a b, a ≤ b →
    Ex n (seg a b).reverse (neg' (xs b)) = (seg (P^[n] a) (P^[n] b)).reverse := by
  induction n with
  | zero => intro a b _; rfl
  | succ n ih =>
    intro a b h
    have e : E (!b.bodd) (seg a b).reverse = (seg (P a) (P b)).reverse := by
      rw [← E_seg h,RO.reverse_E,length_seg]
      congr 1
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
      rw [Nat.add_sub_cancel_left,Nat.bodd_add]
      cases a.bodd <;> cases m.bodd <;> rfl
    change Ex n (E (!b.bodd) (seg a b).reverse) (neg' (xs (P b))) = _
    rw [e]; exact ih _ _ (P_mono h)

/-- The number of descendants after n steps of the sites in (a,b]. -/
def De (n a b : ℕ) : ℕ := P^[n] b-P^[n] a

lemma De_left (h : a ≤ b) : De n a b = ell n (seg a b) (xs a) := by
  rw [ell,ex_seg n a b h,length_seg]; rfl

lemma De_right (h : a ≤ b) : De n a b = ell n (seg a b).reverse (neg' (xs b)) := by
  rw [ell,ex_seg_rev n a b h,length_reverse,length_seg]; rfl

lemma De_add (h : a ≤ b) (h' : b ≤ c) : De n a c = De n a b+De n b c := by
  have := iter_mono h n; have := iter_mono h' n; unfold De; omega

lemma De_mono (h : a ≤ b) (h' : c ≤ d) (h2 : b ≤ c) : De n b c ≤ De n a d := by
  have := iter_mono h n; have := iter_mono h' n; have := iter_mono h2 n; unfold De; omega

lemma le_two (n : ℕ) (c : Bool) (x : ℕ → Bool) : ell n [c] x ≤ Lx n x := by
  cases c
  · exact one_le_two n x
  · exact le_rfl

lemma triple (t : ℕ) : seg t (t+3) = [k t,k (t+1),k (t+2)] := by
  rw [seg_cons (by omega),seg_cons (by omega),seg_cons (by omega),seg_self]

/-- The hypothesis (CR_K) with its constants. -/
def CK (Q S : ℕ) : Prop := ∀ n, ∀ s ≥ S, Lx n (xs s) ≤ Q*Lx n (neg' (xs s)) ∧
  Lx n (neg' (xs s)) ≤ Q*Lx n (xs s)

/-- One site against the next three. -/
lemma next_three (h : CK Q S) (l : S ≤ t+1) : De n t (t+1) ≤ Q*De n (t+1) (t+4) := by
  rw [De_right (Nat.le_succ t),seg_single,reverse_singleton]
  refine (le_two n _ _).trans (((h n (t+1) l).2).trans (Nat.mul_le_mul_left Q ?_))
  rw [De_left (by omega),show t+4 = t+1+3 by omega,triple]
  exact three_letters n _ _ _ _ (no_111 _)

/-- One site against the three before it. -/
lemma last_three (h : CK Q S) (l : S ≤ t+3) : De n (t+3) (t+4) ≤ Q*De n t (t+3) := by
  rw [De_left (Nat.le_succ (t+3)),seg_single]
  refine (le_two n _ _).trans (((h n (t+3) l).1).trans (Nat.mul_le_mul_left Q ?_))
  rw [De_right (by omega),triple]
  refine three_letters n _ _ _ _ ?_
  rcases no_111 t with q | q | q
  · exact Or.inr (Or.inr q)
  · exact Or.inr (Or.inl q)
  · exact Or.inl q

/-- Sliding a triple of sites by one place. -/
lemma slide (h : CK Q S) (l : S ≤ t) : De n t (t+3) ≤ (1+Q)*De n (t+1) (t+4) ∧
    De n (t+1) (t+4) ≤ (1+Q)*De n t (t+3) := by
  have a := next_three (n := n) h (show S ≤ t+1 by omega)
  have b := last_three (n := n) h (show S ≤ t+3 by omega)
  have e1 := De_add (n := n) (Nat.le_add_right t 1) (show t+1 ≤ t+3 by omega)
  have e2 := De_mono (n := n) (le_refl (t+1)) (show t+3 ≤ t+4 by omega) (by omega)
  have e3 := De_add (n := n) (show t+1 ≤ t+3 by omega) (show t+3 ≤ t+4 by omega)
  have e4 := De_mono (n := n) (Nat.le_add_right t 1) (le_refl (t+3)) (by omega)
  constructor <;> rw [add_mul,one_mul] <;> omega

lemma slides (h : CK Q S) (l : S ≤ t) (r : ℕ) : De n t (t+3) ≤ (1+Q)^r*De n (t+r) (t+r+3) ∧
    De n (t+r) (t+r+3) ≤ (1+Q)^r*De n t (t+3) := by
  induction r with
  | zero => simp
  | succ r ih =>
    obtain ⟨a,b⟩ := slide (n := n) h (show S ≤ t+r by omega)
    rw [show t+r+4 = t+(r+1)+3 by omega,show t+r+1 = t+(r+1) by omega] at a b
    constructor
    · refine ih.1.trans ((Nat.mul_le_mul_left _ a).trans (le_of_eq ?_)); rw [pow_succ]; ring
    · refine b.trans ((Nat.mul_le_mul_left _ ih.2).trans (le_of_eq ?_)); rw [pow_succ]; ring

/-- The triple around a letter 2 against this letter. -/
lemma around (h : CK Q S) (l : S ≤ t+1) (two : k (t+1) = true) :
    De n t (t+3) ≤ (1+2*Q)*De n (t+1) (t+2) := by
  have a : De n t (t+1) ≤ Q*De n (t+1) (t+2) := by
    rw [De_right (Nat.le_succ t),seg_single,reverse_singleton]
    refine (le_two n _ _).trans ((h n (t+1) l).2.trans (le_of_eq ?_))
    rw [De_left (by omega),show t+2 = t+1+1 from rfl,seg_single,two]; rfl
  have b : De n (t+2) (t+3) ≤ Q*De n (t+1) (t+2) := by
    rw [De_left (Nat.le_succ (t+2)),seg_single]
    refine (le_two n _ _).trans ((h n (t+2) (by omega)).1.trans (le_of_eq ?_))
    rw [De_right (by omega : t+1 ≤ t+2),show t+2 = t+1+1 from rfl,seg_single,
      reverse_singleton,two]; rfl
  have e1 := De_add (n := n) (Nat.le_add_right t 1) (show t+1 ≤ t+3 by omega)
  have e2 := De_add (n := n) (show t+1 ≤ t+2 by omega) (show t+2 ≤ t+3 by omega)
  have : (1+2*Q)*De n (t+1) (t+2) = De n (t+1) (t+2)+Q*De n (t+1) (t+2)+Q*De n (t+1) (t+2) := by
    ring
  omega

/-- Lemma 4.2, the local comparison: f_n(s) ≤ C(r)·f_n(t) if K_t = 2 and |s−t| ≤ r. The site
s is written as the interval (s−1,s]. -/
theorem local_comparison (h : CRK) : ∃ S, ∀ r, ∃ C, ∀ n s t, S ≤ s → S ≤ t → s ≤ t+r → t ≤ s+r →
    k t = true → De n s (s+1) ≤ C*De n t (t+1) := by
  obtain ⟨Q,S,h⟩ := h
  have h : CK Q S := h
  refine ⟨S+1,fun r => ⟨(1+Q)^r*(1+2*Q),fun n s t ls lt st ts two => ?_⟩⟩
  obtain ⟨s,rfl⟩ : ∃ s', s = s'+1 := ⟨s-1,by omega⟩
  obtain ⟨t,rfl⟩ : ∃ t', t = t'+1 := ⟨t-1,by omega⟩
  have i := De_mono (n := n) (Nat.le_add_right s 1) (show s+1+1 ≤ s+3 by omega) (by omega)
  have c := around (n := n) h (show S ≤ t+1 by omega) two
  have m : De n s (s+3) ≤ (1+Q)^r*De n t (t+3) := by
    have mono {j : ℕ} (q : j ≤ r) : (1+Q)^j ≤ (1+Q)^r := Nat.pow_le_pow_right (by omega) q
    rcases le_total s t with q | q
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le q
      exact (slides h (by omega) j).1.trans (Nat.mul_le_mul_right _ (mono (by omega)))
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le q
      exact (slides h (by omega) j).2.trans (Nat.mul_le_mul_right _ (mono (by omega)))
  rw [mul_assoc]
  exact (i.trans m).trans (Nat.mul_le_mul_left _ c)

/-- An interval of at most r sites against one letter 2 inside it. -/
theorem local_share (h : CRK) : ∃ S, ∀ r, ∃ C, ∀ n a b t, S ≤ a → a ≤ t → t < b → b ≤ a+r →
    k t = true → De n a b ≤ C*De n t (t+1) := by
  obtain ⟨S,h⟩ := local_comparison h
  refine ⟨S,fun r => ?_⟩
  obtain ⟨C,h⟩ := h r
  refine ⟨r*C,fun n a b t l1 l2 l3 l4 two => ?_⟩
  have key (j : ℕ) (q : j ≤ r) : De n a (a+j) ≤ j*C*De n t (t+1) := by
    induction j with
    | zero => simp [De]
    | succ j ih =>
      rw [show a+(j+1) = a+j+1 from rfl,De_add (Nat.le_add_right a j) (Nat.le_succ _)]
      have := h n (a+j) t (by omega) (by omega) (by omega) (by omega) two
      have := ih (by omega)
      rw [show (j+1)*C*De n t (t+1) = j*C*De n t (t+1)+C*De n t (t+1) by ring]
      exact Nat.add_le_add ‹_› ‹_›
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ b by omega)
  exact (key j (by omega)).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right C (by omega)))

end Kol.FS
#print axioms Kol.FS.three_letters
#print axioms Kol.FS.local_comparison
#print axioms Kol.FS.local_share
