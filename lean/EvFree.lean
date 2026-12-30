import EvMach
import EvPot

/-!
# structure/even-spreading, §8.4: free nodes

Every element with positive integer lengths, the first of them at least 2, agrees down to any given
depth with one that is made by the rules below that depth.
-/

namespace Kol.Ev
open Fx

lemma od_nat (s : ℕ) : od (s:Z2) = !decide (2 ∣ s) := by
  have := od_int s
  rw [Int.cast_natCast] at this
  rw [this]; congr 1
  exact decide_eq_decide.2 (by exact_mod_cast Iff.rfl)

/-- The elements made by the rules. -/
theorem rules_good : ∃ G : Nd → Bool → Au, ∀ q, Vd q → ∀ b, Good 0 258 (G q b) ∧ p (G q b) = b ∧
    X (G q b) = (le q:ℕ) ∧ df (G q b) = (dd q:ℤ) := by
  have dif : ∀ q, Vd q → ((le (nx true q):ℕ):Z2)-(le (nx false q):ℕ) = (dd q:ℤ) := fun q h => by
    rw [← (nx_ok h).2.2.1]; push_cast; rfl
  obtain ⟨G,hG⟩ := machine nx (fun q => ((le q:ℕ):Z2)) Vd (fun q h => (nx_ok h).1)
    (fun q h => by exact_mod_cast congrArg (Nat.cast : ℕ → Z2) (nx_ok h).2.1)
    (fun q h => by
      rw [dif _ ((nx_ok h).1 _),dif _ ((nx_ok h).1 _),← Int.cast_add,(nx_ok h).2.2.2.1,od_nat]
      by_cases c : 2 ∣ le q <;> simp [c])
  have hd : ∀ q, Vd q → ∀ b, df (G q b) = (dd q:ℤ) := fun q h b => by
    obtain ⟨-,-,-,a4⟩ := hG q h b
    unfold df
    rw [a4,a4,(hG _ ((nx_ok h).1 _) _).2.2.1,(hG _ ((nx_ok h).1 _) _).2.2.1]; exact dif q h
  have st : ∀ v : List Bool, ∀ q, Vd q → ∀ b, Str (sv v (G q b)) := fun v => by
    induction v with
    | nil =>
      intro q h b
      obtain ⟨-,-,-,-,b1,b2,b3⟩ := nx_ok h
      exact ⟨le q,dd q,(hG q h b).2.2.1,hd q h b,b1,b2,b3⟩
    | cons c v ih =>
      intro q h b
      show Str (sv v (sc c (G q b)))
      rw [(hG q h b).2.2.2 c]; exact ih _ ((nx_ok h).1 c) _
  have dc : ∀ n, ∀ q, Vd q → ∀ b, sh n (G q b) ≤ 5/2*Ph q*rh^n := fun n => by
    induction n with
    | zero =>
      intro q h b
      obtain ⟨b1,-,b3⟩ := Ph_bd h
      classical
      rw [pow_zero,mul_one,sh,Sr.pr_zero]
      split_ifs with c
      · have c : od (X (G q b)) = true := c
        rw [(hG q h b).2.2.1,od_nat] at c
        have := b3 (by simpa using c)
        linarith
      · positivity
    | succ n ih =>
      intro q h b
      have s := (hG q h b).2.2.2
      rw [sh_succ,s,s]
      have i0 := ih _ ((nx_ok h).1 false) (od (le q:ℕ))
      have i1 := ih _ ((nx_ok h).1 true) (od (le q:ℕ))
      have k := mul_le_mul_of_nonneg_right (Ph_step h) (pow_nonneg rh_pos.le n)
      have e : rh^(n+1) = 99/100*rh^n := by rw [pow_succ,rh]; ring
      rw [e]; linarith
  refine ⟨G,fun q h b => ⟨⟨(hG q h b).1,fun v => (st v q h b).loc,fun v _ => st v q h b,fun n => ?_,
    by norm_num⟩,(hG q h b).2.1,(hG q h b).2.2.1,hd q h b⟩⟩
  refine (dc n q h b).trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg rh_pos.le n))
  linarith [(Ph_bd h).2.1]

/-- There are good elements with length s, difference a and either first bit. -/
def Occ (N : ℕ) (C : ℝ) (s : ℕ) (a : ℤ) : Prop :=
  ∀ b, ∃ g, Good N C g ∧ p g = b ∧ X g = s ∧ df g = a

lemma Occ.mono {N M : ℕ} {C D : ℝ} {s : ℕ} {a : ℤ} (h : Occ N C s a) (x : N ≤ M) (y : C ≤ D) : Occ M D s a :=
  fun b => let ⟨g,k,l⟩ := h b; ⟨g,k.mono x y,l⟩

lemma Occ_nz {z : ℕ} (h : 4 ≤ z) : Occ 0 258 z (if 2 ∣ z then 0 else 3) := fun b => by
  obtain ⟨G,hG⟩ := rules_good
  have := hG (nz z) (Vd_nz h) b
  rw [le_nz,dd_nz] at this
  exact ⟨_,this⟩

lemma Occ_E {z : ℕ} (h : 2 ≤ z) (e : 2 ∣ z) : Occ 0 258 z 0 := fun b => by
  obtain ⟨G,hG⟩ := rules_good
  exact ⟨_,hG (.E z) ⟨e,h⟩ b⟩

lemma Occ.glue {N : ℕ} {C : ℝ} {z z' s : ℕ} {d d' a : ℤ} (h : Occ N C z d) (h' : Occ N C z' d')
    (h1 : z+z' = 3*s) (h2 : (z':ℤ)-z = a) (h3 : d+d' = if 2 ∣ s then 0 else 3) (h4 : 1 ≤ s)
    (h5 : |a| ≤ s) : Occ (N+1) (2*C) s a := fun b => by
  obtain ⟨u,gu,pu,xu,du⟩ := h (od (s:Z2))
  obtain ⟨w,gw,pw,xw,dw⟩ := h' (od (s:Z2))
  obtain ⟨m,x,d⟩ := glue_data (b := b) gu.mem gw.mem xu xw du dw pu pw h1 h2 h3
  refine ⟨_,Good.of_sec m (fun c => ?_) ⟨s,a,x,d,h4,h5⟩,jp_p _ _ _,x,d⟩
  rw [jp_sc]; cases c
  · exact gu
  · exact gw

/-- An odd length with difference 1 or −1. -/
lemma Occ_one {z : ℕ} (h : 3 ≤ z) (o : ¬2 ∣ z) {a : ℤ} (ha : a = 1 ∨ a = -1) : Occ 1 516 z a := by
  obtain ⟨x,hx⟩ : ∃ x : ℕ, x = (3*z-1)/2 := ⟨_,rfl⟩
  obtain ⟨y,hy⟩ : ∃ x : ℕ, x = (3*z+1)/2 := ⟨_,rfl⟩
  have e : (516:ℝ) = 2*258 := by norm_num
  rw [e]
  have k := Occ_nz (z := x) (by omega)
  have l := Occ_nz (z := y) (by omega)
  rcases ha with rfl | rfl
  · exact k.glue l (by omega) (by omega) (by simp only [o,ite_false]; split_ifs <;> omega) (by omega)
      (by simp; omega)
  · exact l.glue k (by omega) (by omega) (by simp only [o,ite_false]; split_ifs <;> omega) (by omega)
      (by simp; omega)

/-- **Free nodes**: all data s ≥ 2, |a| ≤ s, a ≡ s mod 2 occur. -/
theorem Occ_free {s : ℕ} {a : ℤ} (h : 2 ≤ s) (ha : |a| ≤ s) (e : (2:ℤ) ∣ s-a) : Occ 3 2064 s a := by
  rw [abs_le] at ha
  obtain ⟨z,hz⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (3*s-a)/2 by omega)
  obtain ⟨z',hz'⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (3*s+a)/2 by omega)
  have fin : ∀ d d' : ℤ, Occ 1 516 z d → Occ 1 516 z' d' → d+d' = (if 2 ∣ s then 0 else 3) →
      Occ 3 2064 s a := fun d d' x y k =>
    (x.glue y (by omega) (by omega) k (by omega) (abs_le.2 ha)).mono (by norm_num) (by norm_num)
  have ev : ∀ z : ℕ, 2 ≤ z → 2 ∣ z → Occ 1 516 z 0 := fun z h e =>
    (Occ_E h e).mono (by norm_num) (by norm_num)
  have od3 : ∀ z : ℕ, 5 ≤ z → ¬2 ∣ z → Occ 1 516 z 3 := fun z h e => by
    have := Occ_nz (z := z) (by omega)
    rw [ite_eq_right e] at this
    exact this.mono (by norm_num) (by norm_num)
  have six : Occ 1 516 6 2 := by
    have := (Occ_E (z := 8) (by norm_num) (by norm_num)).glue (Occ_E (z := 10) (by norm_num) (by norm_num))
      (s := 6) (a := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact this.mono (by norm_num) (by norm_num)
  by_cases c : 2 ∣ z <;> by_cases c' : 2 ∣ z'
  · exact fin 0 0 (ev z (by omega) c) (ev z' (by omega) c') (by rw [ite_eq_left (by omega)]; rfl)
  · by_cases f : 5 ≤ z'
    · exact fin 0 3 (ev z (by omega) c) (od3 z' f c') (by rw [ite_eq_right (by omega)]; rfl)
    · obtain rfl : z' = 3 := by omega
      obtain rfl : z = 6 := by omega
      exact fin 2 1 six (Occ_one le_rfl c' (Or.inl rfl)) (by rw [ite_eq_right (by omega)]; rfl)
  · by_cases f : 5 ≤ z
    · exact fin 3 0 (od3 z f c) (ev z' (by omega) c') (by rw [ite_eq_right (by omega)]; rfl)
    · obtain rfl : z = 3 := by omega
      obtain rfl : z' = 6 := by omega
      exact fin 1 2 (Occ_one le_rfl c (Or.inl rfl)) six (by rw [ite_eq_right (by omega)]; rfl)
  · exact fin 1 (-1) (Occ_one (by omega) c (Or.inl rfl)) (Occ_one (by omega) c' (Or.inr rfl))
      (by rw [ite_eq_left (by omega)]; rfl)

/-- e' and e have the same first bit, difference, and lengths down to depth n. -/
def Same (n : ℕ) (e' e : Au) : Prop :=
  p e' = p e ∧ df e' = df e ∧ ∀ v : List Bool, v.length ≤ n → ln v e' = ln v e

/-- The length of a section, as a natural number. -/
lemma child {e : Au} (h : PL e) {s : ℕ} {a : ℤ} (hs : X e = s) (ha : df e = a) (c : Bool) :
    ∃ z : ℕ, X (sc c e) = z ∧ 2*(z:ℤ) = 3*s+if c then a else -a := by
  obtain ⟨z,-,hz,-⟩ := h.2 [c]
  have hz : X (sc c e) = z := hz
  refine ⟨z,hz,?_⟩
  have s1 := S_one h.1
  have s2 : X (sc true e)-X (sc false e) = a := ha
  rw [hs] at s1
  have : ((2*(z:ℤ):ℤ):Z2) = ((3*s+if c then a else -a:ℤ):Z2) := by
    push_cast
    rw [← hz]
    cases c
    · simp only [Bool.false_eq_true,ite_false]; linear_combination s1-s2
    · simp only [ite_true]; linear_combination s1+s2
  exact_mod_cast this

end Kol.Ev
#print axioms Kol.Ev.rules_good
#print axioms Kol.Ev.Occ_free
