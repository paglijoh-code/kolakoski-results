import EvFix
import EvRow

/-!
# structure/even-spreading, §8.4: the pair (H, K)

K is fixed by R and agrees with B down to a given depth. H is the element with first bit 1 whose
sections are H and K.
-/

namespace Kol.Ev
open Fx

/-- 0 or 2. -/
def an (z : ℕ) : ℕ := if 4 ∣ z then 0 else 2

lemma an_le (z : ℕ) : an z ≤ 2 := by unfold an; split_ifs <;> omega

lemma ae_an (z : ℕ) : ae z = an z := by unfold ae an; split_ifs <;> rfl

/-- The two lengths below a node of length o and difference a. -/
def cz (c : Bool) (q : ℕ × ℕ) : ℕ := if c then (3*q.1+q.2)/2 else (3*q.1-q.2)/2

/-- The states of the path: odd length o, difference 1 or 3. -/
def Vc (q : ℕ × ℕ) : Prop := ¬2 ∣ q.1 ∧ ((q.2 = 1 ∧ 3 ≤ q.1) ∨ (q.2 = 3 ∧ 5 ≤ q.1))

lemma cz_ok {q : ℕ × ℕ} (h : Vc q) : cz false q+cz true q = 3*q.1 ∧ (cz true q:ℤ)-cz false q = q.2 ∧
    4 ≤ cz false q ∧ 4 ≤ cz true q ∧ (2 ∣ cz false q ↔ ¬2 ∣ cz true q) := by
  obtain ⟨o,a⟩ := q
  obtain ⟨h1,h2⟩ := h
  simp only [cz,Bool.false_eq_true,ite_false,ite_true] at *
  omega

/-- Fixed elements with first bit 1 and odd length. -/
theorem fix_path : ∃ F : ℕ × ℕ → Au, ∀ q, Vc q → Good 0 2064 (F q) ∧ rv (F q) = F q ∧ p (F q) = true ∧
    X (F q) = (q.1:ℕ) ∧ df (F q) = (q.2:ℕ) := by
  classical
  have ex : ∀ z : ℕ, ∃ g, (2 ∣ z ∧ 4 ≤ z) → Good 0 1032 g ∧ rv g = g ∧ p g = true ∧ X g = z ∧
      df g = (ae z:ℤ) := fun z => by
    by_cases h : 2 ∣ z ∧ 4 ≤ z
    · obtain ⟨g,k⟩ := fix_even_at h.1 h.2; exact ⟨g,fun _ => k⟩
    · exact ⟨1,fun k => absurd k h⟩
  choose fe hfe using ex
  let stp : Bool → ℕ × ℕ → (ℕ × ℕ) ⊕ Au := fun c q =>
    if 2 ∣ cz c q then .inr (fe (cz c q)) else .inl (cz c q,3-an (cz (!c) q))
  have ev : ∀ c q, 2 ∣ cz c q → stp c q = .inr (fe (cz c q)) := fun c q h => ite_eq_left h
  have ov : ∀ c q, ¬2 ∣ cz c q → stp c q = .inl (cz c q,3-an (cz (!c) q)) := fun c q h => ite_eq_right h
  have big : ∀ q, Vc q → ∀ c, 4 ≤ cz c q := fun q h c => by
    obtain ⟨-,-,a,b,-⟩ := cz_ok h
    cases c
    · exact a
    · exact b
  have par : ∀ q, Vc q → ∀ c, (2 ∣ cz c q ↔ ¬2 ∣ cz (!c) q) := fun q h c => by
    obtain ⟨-,-,-,-,k⟩ := cz_ok h
    cases c
    · exact k
    · rw [Bool.not_true,k,not_not]
  have fk : ∀ q, Vc q → ∀ c, 2 ∣ cz c q → _ := fun q h c e => hfe (cz c q) ⟨e,big q h c⟩
  have vn : ∀ q, Vc q → ∀ c, ¬2 ∣ cz c q → Vc (cz c q,3-an (cz (!c) q)) := fun q h c e => by
    refine ⟨e,?_⟩
    have := big q h c
    show (3-an _ = 1 ∧ 3 ≤ cz c q) ∨ (3-an _ = 3 ∧ 5 ≤ cz c q)
    unfold an; split_ifs <;> omega
  have lx : ∀ q, Vc q → ∀ c, Sum.elim (fun q : ℕ × ℕ => ((q.1:ℕ):Z2)) X (stp c q) = (cz c q:ℕ) :=
    fun q h c => by
      by_cases e : 2 ∣ cz c q
      · rw [ev c q e]; exact (fk q h c e).2.2.2.1
      · rw [ov c q e]; rfl
  obtain ⟨F,hF⟩ := chain stp (fun q => ((q.1:ℕ):Z2)) (fun q => ((q.2:ℕ):Z2)) Vc
    (fun q h c => by
      by_cases e : 2 ∣ cz c q
      · rw [ev c q e]
        obtain ⟨a,b,d,-⟩ := fk q h c e
        exact ⟨a.mem,d,b⟩
      · rw [ov c q e]; exact vn q h c e)
    (fun q h => by rw [od_nat]; simp [h.1])
    (fun q h => by rw [lx q h,lx q h]; exact_mod_cast congrArg (Nat.cast : ℕ → Z2) (cz_ok h).1)
    (fun q h => by
      rw [lx q h,lx q h]
      have := congrArg (Int.cast : ℤ → Z2) (cz_ok h).2.1
      push_cast at this; exact this)
    (fun q h => by
      have key : ∀ c, 2 ∣ cz c q → Sum.elim (fun q : ℕ × ℕ => ((q.2:ℕ):Z2)) df (stp c q)+
          Sum.elim (fun q : ℕ × ℕ => ((q.2:ℕ):Z2)) df (stp (!c) q) = 3 := fun c e => by
        rw [ev c q e,ov (!c) q ((par q h c).1 e),Bool.not_not]
        show df (fe (cz c q))+((3-an (cz c q):ℕ):Z2) = 3
        rw [(fk q h c e).2.2.2.2,ae_an,Int.cast_natCast,← Nat.cast_add,Nat.add_sub_cancel' ((an_le _).trans (by norm_num))]
        norm_num
      by_cases e : 2 ∣ cz false q
      · exact key false e
      · have := key true ((par q h true).2 e)
        rw [add_comm]; exact this)
  have str : ∀ v : List Bool, ∀ q, Vc q → Str (sv v (F q)) := fun v => by
    induction v with
    | nil =>
      intro q h
      obtain ⟨-,-,a,b,-⟩ := hF q h
      obtain ⟨-,h2⟩ := h
      refine ⟨q.1,q.2,a,by rw [Int.cast_natCast]; exact b,by omega,?_,?_⟩
      · rcases h2 with ⟨e,k⟩ | ⟨e,k⟩ <;> rw [e] <;> norm_num <;> omega
      · rcases h2 with ⟨e,k⟩ | ⟨e,k⟩ <;> rw [e] <;> norm_num <;> omega
    | cons c v ih =>
      intro q h
      show Str (sv v (sc c (F q)))
      rw [(hF q h).2.2.2.2.2 c]
      by_cases e : 2 ∣ cz c q
      · rw [ev c q e]; exact (fk q h c e).1.str v (Nat.zero_le _)
      · rw [ov c q e]; exact ih _ (vn q h c e)
  have dec := fun n => chain_dec (F := F) (V := Vc) (C := 1032) (by norm_num) (fun q h => by
    have key : ∀ c, ¬2 ∣ cz c q → ∃ c t, Vc t ∧ sc c (F q) = F t ∧ ∀ n, sh n (sc (!c) (F q)) ≤ 1032*rh^n :=
      fun c e => by
        have e' : 2 ∣ cz (!c) q := by
          by_contra k; exact e ((par q h c).2 k)
        refine ⟨c,_,vn q h c e,?_,fun n => ?_⟩
        · rw [(hF q h).2.2.2.2.2 c,ov c q e]; rfl
        · rw [(hF q h).2.2.2.2.2 (!c),ev _ q e']; exact (fk q h _ e').1.dec n
    by_cases e : 2 ∣ cz false q
    · exact key true ((par q h false).1 e)
    · exact key false e) n
  refine ⟨F,fun q h => ?_⟩
  obtain ⟨a1,a2,a3,a4,a5,-⟩ := hF q h
  refine ⟨⟨a1,fun v => (str v q h).loc,fun v _ => str v q h,fun n => ?_,by norm_num⟩,a5,a2,a3,a4⟩
  refine (dec n q h).trans (le_of_eq ?_); norm_num

/-- Odd length s ≥ 3, any odd difference a with |a| ≤ s. -/
lemma fix_odd_at {s : ℕ} {a : ℤ} (h : 3 ≤ s) (o : ¬2 ∣ s) (ha : |a| ≤ s) (e : (2:ℤ) ∣ s-a) :
    ∃ g, Good 1 4128 g ∧ rv g = g ∧ p g = true ∧ X g = s ∧ df g = a := by
  rw [abs_le] at ha
  obtain ⟨z,hz⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (3*s-a)/2 by omega)
  obtain ⟨z',hz'⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (3*s+a)/2 by omega)
  obtain ⟨F,hF⟩ := fix_path
  have os : od (s:Z2) = true := by rw [od_nat]; simp [o]
  have ev : ∀ w : ℕ, 2 ∣ w → 4 ≤ w → ∃ g, Good 0 2064 g ∧ rv g = g ∧ p g = true ∧ X g = w ∧
      df g = ((an w:ℤ):Z2) := fun w h2 h4 => by
    obtain ⟨g,g1,g2⟩ := fix_even_at h2 h4
    rw [ae_an] at g2
    exact ⟨g,g1.mono le_rfl (by norm_num),g2⟩
  have od' : ∀ w u : ℕ, ¬2 ∣ w → 3 ≤ w → (w = 3 → ¬4 ∣ u) → ∃ g, Good 0 2064 g ∧ rv g = g ∧ p g = true ∧
      X g = w ∧ df g = ((3-an u:ℤ):Z2) := fun w u h2 h3 k => by
    have v : Vc (w,3-an u) := by
      refine ⟨h2,?_⟩
      show (3-an u = 1 ∧ 3 ≤ w) ∨ (3-an u = 3 ∧ 5 ≤ w)
      unfold an; split_ifs with c
      · right; refine ⟨rfl,?_⟩
        have : w ≠ 3 := fun x => k x c
        omega
      · left; omega
    obtain ⟨b1,b2,b3,b4,b5⟩ := hF _ v
    refine ⟨_,b1,b2,b3,b4,b5.trans ?_⟩
    have := an_le u
    show ((3-an u:ℕ):Z2) = _
    rw [Nat.cast_sub (by omega)]; push_cast; rfl
  have fin : ∀ d d' : ℤ, d+d' = 3 →
      (∃ g, Good 0 2064 g ∧ rv g = g ∧ p g = true ∧ X g = z ∧ df g = (d:Z2)) →
      (∃ g, Good 0 2064 g ∧ rv g = g ∧ p g = true ∧ X g = z' ∧ df g = (d':Z2)) →
      ∃ g, Good 1 4128 g ∧ rv g = g ∧ p g = true ∧ X g = s ∧ df g = a := by
    rintro d d' k ⟨u,u1,u2,u3,u4,u5⟩ ⟨w,w1,w2,w3,w4,w5⟩
    obtain ⟨m,x,y⟩ := glue_data (b := true) (s := s) (a := a) u1.mem w1.mem u4 w4 u5 w5 (u3.trans os.symm)
      (w3.trans os.symm) (by omega) (by omega) (by rw [ite_eq_right o]; exact k)
    refine ⟨_,?_,fix_one u2 w2,jp_p _ _ _,x,y⟩
    have := Good.of_sec (N := 0) (C := 2064) m (fun c => by
      rw [jp_sc]; cases c
      · exact u1
      · exact w1) ⟨s,a,x,y,by omega,abs_le.2 ha⟩
    exact this.mono le_rfl (by norm_num)
  by_cases c : 2 ∣ z
  · exact fin (an z) (3-an z) (by ring) (ev z c (by omega)) (by
      have := od' z' z (by omega) (by omega) (by omega)
      push_cast at this ⊢; exact this)
  · exact fin (3-an z') (an z') (by ring) (by
      have := od' z z' c (by omega) (by omega)
      push_cast at this ⊢; exact this) (ev z' (by omega) (by omega))

/-- **Fixed nodes with p = 1**, to any depth. -/
theorem fix_top_one (n : ℕ) : ∀ {e : Au}, PL e → rv e = e → p e = true → ∀ {s : ℕ}, X e = s → 2 ≤ s →
    ∃ e' N C, Good N C e' ∧ rv e' = e' ∧ Same n e' e := by
  have even : ∀ n, ∀ {e : Au}, PL e → rv e = e → p e = true → ∀ {s : ℕ}, X e = s → 2 ≤ s → 2 ∣ s →
      ∃ e' N C, Good N C e' ∧ rv e' = e' ∧ Same n e' e := by
    intro n e h hr hp s hs h2 hv
    have t := (fix_sec hr).1 hp
    have o : od (X e) = false := by rw [hs,od_nat]; simp [hv]
    obtain ⟨z,z2,z1⟩ := sec_two h hs h2 false
    obtain ⟨w,w2,w1⟩ := sec_two h hs h2 true
    obtain ⟨u,N,C,gu,ru,su⟩ := fix_top_zero n (h.sc false) (t _) ((p_sc h.1 _).trans o) z1 z2
    obtain ⟨u',M,D,gu',ru',su'⟩ := fix_top_zero n (h.sc true) (t _) ((p_sc h.1 _).trans o) w1 w2
    obtain ⟨m,sm⟩ := Same.join h.1 gu.mem gu'.mem su su'
    obtain ⟨N',C',g⟩ := Good.join m (sm.loc (h.2 [])) gu gu' (jp_sc _ _ _ _) (jp_sc _ _ _ _)
    exact ⟨_,N',C',g,by rw [hp]; exact fix_one ru ru',sm.mono (by omega)⟩
  induction n with
  | zero =>
    intro e h hr hp s hs h2
    by_cases hv : 2 ∣ s
    · exact even 0 h hr hp hs h2 hv
    · obtain ⟨s',a,k1,k2,k3,k4⟩ := h.2 []
      have k1 : X e = s' := k1
      have k2 : df e = a := k2
      obtain rfl : s = s' := by exact_mod_cast hs.symm.trans k1
      obtain ⟨z,-,z2⟩ := child h hs k2 true
      rw [ite_eq_left rfl] at z2
      obtain ⟨g,g1,g2,g3,g4,g5⟩ := fix_odd_at (by omega) hv k4 (by omega)
      refine ⟨g,_,_,g1,g2,g3.trans hp.symm,g5.trans k2.symm,fun v hv => ?_⟩
      obtain rfl : v = [] := List.length_eq_zero_iff.1 (by omega)
      exact g4.trans hs.symm
  | succ n ih =>
    intro e h hr hp s hs h2
    by_cases hv : 2 ∣ s
    · exact even _ h hr hp hs h2 hv
    · have t := (fix_sec hr).1 hp
      have o : od (X e) = true := by rw [hs,od_nat]; simp [hv]
      obtain ⟨z,z2,z1⟩ := sec_two h hs h2 false
      obtain ⟨w,w2,w1⟩ := sec_two h hs h2 true
      obtain ⟨u,N,C,gu,ru,su⟩ := ih (h.sc false) (t _) ((p_sc h.1 _).trans o) z1 z2
      obtain ⟨u',M,D,gu',ru',su'⟩ := ih (h.sc true) (t _) ((p_sc h.1 _).trans o) w1 w2
      obtain ⟨m,sm⟩ := Same.join h.1 gu.mem gu'.mem su su'
      obtain ⟨N',C',g⟩ := Good.join m (sm.loc (h.2 [])) gu gu' (jp_sc _ _ _ _) (jp_sc _ _ _ _)
      exact ⟨_,N',C',g,by rw [hp]; exact fix_one ru ru',sm⟩

end Kol.Ev
#print axioms Kol.Ev.fix_path
#print axioms Kol.Ev.fix_top_one
