import ReturnDirection

/-! Reading forward or backward from a cut in the second-start argument. -/
namespace Kol.ReturnDirection
open Kol.PR Kol.RO

def site (r : Bool) (v i : ℕ) := if r then v - (i+1) else v+i
def room (r : Bool) (v n : ℕ) := r = true → n ≤ v
def span (r : Bool) (v i : ℕ) :=
  if r then P v - P (v-i) else P (v+i) - P v
def placementV (r : Bool) (v n : ℕ) :=
  room r v n ∧ ∀ i < n, k (site r v i) = k (1+i)

lemma run_inside {r : Bool} {v i j : ℕ} (hv : room r v (i+1))
    (lo : span r v i ≤ j) (hi : j < span r v (i+1)) :
    k (site r (P v) j) = (site r v i).bodd := by
  cases r
  · simp only [site, span, Bool.false_eq_true, ite_false] at *
    rw [← Nat.add_assoc] at hi
    apply k_run <;> omega
  · simp only [room, site, span, ite_true, forall_const] at *
    apply k_run
    · omega
    · rw [show v-(i+1)+1 = v-i by omega]; omega

lemma span_next {r : Bool} {v i : ℕ} (hv : room r v (i+1)) :
    span r v (i+1) = span r v i + val (k (site r v i)) := by
  cases r
  · simp only [site, span, Bool.false_eq_true, ite_false]
    have := P_mono (show v ≤ v+i by omega)
    rw [← Nat.add_assoc, P_succ (v+i)]
    omega
  · simp only [room, site, span, ite_true, forall_const] at *
    have h := P_succ (v-(i+1))
    rw [show v-(i+1)+1 = v-i by omega] at h
    have := P_mono (show v-i ≤ v by omega)
    omega

lemma span_eq {r : Bool} {v i : ℕ} (h : placementV r v i) :
    span r v i + 1 = P (1+i) := by
  induction i with
  | zero => cases r <;> simp [span, show P 1 = 1 by decide]
  | succ i ih =>
    have prev := ih ⟨fun e => Nat.le_of_succ_le (h.1 e),fun j hj => h.2 j (by omega)⟩
    rw [span_next h.1,h.2 i (by omega),← Nat.add_assoc 1 i 1,P_succ (1+i)]
    omega

lemma parity {r : Bool} {v i : ℕ} (hv : room r v (i+1))
    (hc : (site r v 0).bodd = true) : (site r v i).bodd = (1+i).bodd := by
  cases r
  · simp only [site, Bool.false_eq_true, ite_false, Nat.add_zero] at *
    rw [Nat.bodd_add, Nat.bodd_add, hc]
    rfl
  · simp only [room, site, ite_true, forall_const] at *
    have e := bodd_sub (show i ≤ v-1 by omega)
    rw [hc,show v-1-i = v-(i+1) by omega] at e
    rw [Nat.bodd_add]
    cases h : i.bodd <;> cases g : (v-(i+1)).bodd <;> simp_all

lemma span_zero (r : Bool) (v : ℕ) : span r v 0 = 0 := by cases r <;> simp [span]

lemma run_initial {r : Bool} {v i : ℕ} (hv : room r v (i+1)) :
    k (site r (P v) (span r v i)) = (site r v i).bodd := by
  apply run_inside hv le_rfl
  rw [span_next hv]
  exact Nat.lt_add_of_pos_right (val_pos _)

lemma parent_room {r : Bool} {v n i : ℕ} (h : room r (P v) n)
    (lt : span r v i < n) : room r v (i+1) := by
  intro e
  subst r
  have := h rfl
  by_contra! bad
  simp [span, Nat.sub_eq_zero_of_le (show v ≤ i by omega), P_zero] at lt
  omega

lemma same_run {r : Bool} {v i : ℕ} (hv : room r v (i+1))
    (extra : room r (P v) (span r v i + 2)) :
    k (site r v i) = true ↔
      k (site r (P v) (span r v i + 1)) = k (site r (P v) (span r v i)) := by
  rw [run_initial hv]
  cases hk : k (site r v i)
  · have step := span_next hv
    rw [hk, show val false = 1 by rfl] at step
    have next := parent_room extra (show span r v (i+1) < span r v i+2 by omega)
    rw [← step, run_initial next]
    cases r
    · simp [site, ← Nat.add_assoc, Nat.bodd_succ]
    · have := next rfl
      simp only [site, ite_true]
      rw [show v-(i+1) = v-(i+1+1)+1 by omega, Nat.bodd_succ]
      simp
  · have e := span_next hv
    rw [hk,show val true = 2 by rfl] at e
    exact iff_of_true rfl (run_inside hv (by omega) (by omega))

lemma decode_prefix {r : Bool} {v n q : ℕ} (h : placementV r (P v) n)
    (short : ∀ i < q, P (1+i) < n) : placementV r v q := by
  induction q with
  | zero => exact ⟨fun _ => Nat.zero_le _,fun i hi => by omega⟩
  | succ q ih =>
    have prev := ih (fun i hi => short i (by omega))
    have hs := span_eq prev
    have last := short q (by omega)
    have hv := parent_room h.1 (show span r v q < n by omega)
    refine ⟨hv,fun i hi => ?_⟩
    rcases Nat.eq_or_lt_of_le (show i ≤ q by omega) with rfl | lt
    · have a := same_run hv (show room r (P v) (span r v i + 2) from
        fun e => by have := h.1 e; omega)
      rw [h.2 _ (by omega), h.2 _ (by omega),
        show 1+(span r v i+1) = P (1+i)+1 by omega,
        show 1+span r v i = P (1+i) by omega, ← SQ.run_len] at a
      exact Bool.eq_iff_iff.mpr a
    exact prev.2 _ lt

lemma fixed_V {r : Bool} {v n : ℕ} (hr : room r v n)
    (hc : (site r v 0).bodd = true)
    (eq : ∀ i < n, k (site r v i) = k (site r (P v) i)) : placementV r v n := by
  refine ⟨hr,fun i hi => ?_⟩
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    obtain ⟨c,lo,high⟩ := exists_run (1+i)
    have pos : 0 < c := by
      by_contra! bad
      rw [show c = 0 by omega, show P (0+1) = 1 by decide] at high
      omega
    set j := c-1
    have cj : c = 1+j := by omega
    rw [cj] at lo high
    by_cases iz : i = 0
    · subst i
      have h := run_initial (v := v) (i := 0) (r := r) (fun e => by have := hr e; omega)
      rw [span_zero,hc] at h
      rw [eq 0 hi,h]; decide
    have ji : j < i := by
      by_cases small : c ≤ 1
      · omega
      have := SQ.P_add_ge (show 2 ≤ c by omega)
      rw [P_two,cj] at this
      omega
    have prev : placementV r v j :=
      ⟨fun e => by have := hr e; omega,fun m hm => ih m (by omega) (by omega)⟩
    have hv : room r v (j+1) := fun e => by have := hr e; omega
    have s := span_eq prev
    have step := span_next hv
    rw [ih j ji (by omega)] at step
    rw [P_succ (1+j)] at high
    rw [eq i hi, run_inside hv (by omega) (by omega),parity hv hc]
    exact (k_run (c := 1+j) lo (by rw [P_succ]; omega)).symm

def base (r : Bool) : ℕ := if r then 0 else 1

lemma boundary {r : Bool} {v n : ℕ} (h : placementV r v n) (hn : 4 ≤ n) :
    ∃ w, P w = v ∧ w.bodd = (base r).bodd := by
  have a := h.2 0 (by omega)
  have b := h.2 1 (by omega)
  rw [show k (1+0) = true by decide] at a
  rw [show k (1+1) = true by decide] at b
  cases r
  · simp [site] at a b
    have pos : 1 ≤ v := by
      by_contra! bad
      rw [show v = 0 by omega,show k 0 = false by decide] at a
      contradiction
    have e := FC.no_222 (v-1)
    rw [show v-1+1 = v by omega,show v-1+2 = v+1 by omega,a,b] at e
    obtain ⟨w,hw⟩ := (bd_iff pos).mpr (by rw [a]; simp_all)
    exact ⟨w,hw,by rw [← k_P,hw,a]; rfl⟩
  · have pos := h.1 rfl
    simp [site] at a b
    have e := FC.no_222 (v-2)
    rw [show v-2+1 = v-1 by omega,show v-2+2 = v by omega,a,b] at e
    obtain ⟨w,hw⟩ := (bd_iff (show 1 ≤ v by omega)).mpr (by rw [a]; simp_all)
    have pw : 1 ≤ w := by
      by_contra! bad
      rw [show w = 0 by omega,P_zero] at hw
      omega
    rw [← hw,SQ.k_pred_P pw] at a
    exact ⟨w,hw,by simpa [base] using a⟩

lemma terminal {r : Bool} {v n : ℕ} (h : placementV r v n) :
    ∃ t c : ℕ, v = P^[t] c ∧ n+4 ≤ P^[t] 7 ∧
      ∀ i < t, (P^[i] (base r)).bodd = (P^[i] c).bodd := by
  induction n using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    by_cases hn : 4 ≤ n
    · obtain ⟨w,hw,hbit⟩ := boundary h hn
      subst v
      have ex : ∃ i : ℕ, n ≤ P (1+i) :=
        ⟨n-1,by rw [show 1+(n-1) = n by omega]; exact le_P _⟩
      let q := Nat.find ex
      have hq : n ≤ P (1+q) := Nat.find_spec ex
      have lt : q < n := by
        have := Nat.find_min' ex (m := n-1) (by rw [show 1+(n-1) = n by omega]; exact le_P _)
        unfold q
        omega
      have hp := decode_prefix h (q := q) (fun i hi => lt_of_not_ge (Nat.find_min ex hi))
      obtain ⟨t,c,eq,bound,agree⟩ := ih q lt hp
      refine ⟨t+1,c,by rw [iter_succ,eq],?_,?_⟩
      · rw [iter_succ]
        have := P_add3 (1+q)
        have := P_mono (show 1+q+3 ≤ P^[t] 7 by omega)
        omega
      · intro i hi
        rcases Nat.eq_or_lt_of_le (show i ≤ t by omega) with rfl | small
        · have fix : P (base r) = base r := by cases r <;> decide
          rw [Function.iterate_fixed fix,← eq,hbit]
        exact agree i small
    exact ⟨0,v,rfl,by simp; omega,fun i hi => by omega⟩

theorem prefix_V {r : Bool} {v n B : ℕ} (hp : Tight B)
    (large : 1000*(B+1) ≤ v) (h : placementV r v n) : 1000*n ≤ 199*v := by
  obtain ⟨t,c,eq,bound,agree⟩ := terminal h
  exact placement hp large eq bound (by cases r <;> decide : base r ≤ 1) agree

lemma arm_bound {v n B : ℕ} {r : Bool} (hp : Tight B) (big : 2000*(B+1) ≤ v)
    (hr : room r v n)
    (eq : ∀ i < n, k (site r v i) = k (site r (P v) i)) : 5*n ≤ v := by
  by_cases hn : n = 0
  · omega
  cases hc : (site r v 0).bodd
  · have h := run_initial (r := r) (i := 0) (v := v)
      (fun e => by have := hr e; omega)
    rw [span_zero,← eq _ (by omega),hc] at h
    cases r
    · simp [site] at h hc
      have step := P_succ v
      rw [h, show val false = 1 by rfl] at step
      have m : placementV false (v+1) (n-1) := by
        apply fixed_V (by simp [room]) (by simp [site,hc])
        intro i hi
        have := eq (1+i) (by omega)
        simpa [site,step,Nat.add_assoc] using this
      have := prefix_V hp (by omega) m
      omega
    · simp [site] at h hc
      have step := P_succ (v-1)
      rw [h, show val false = 1 by rfl, Nat.sub_add_cancel (by omega)] at step
      have m : placementV true (v-1) (n-1) := by
        apply fixed_V (fun _ => by have := hr rfl; omega)
        · simp only [site,ite_true]
          rw [bodd_pred (by omega),hc]; rfl
        intro i hi
        have := eq (1+i) (by omega)
        simp only [site,ite_true] at this ⊢
        rw [show v-1-(i+1) = v-(1+i+1) by omega,
          show P (v-1)-(i+1) = P v-(1+i+1) by omega]
        exact this
      have := prefix_V hp (by omega) m
      omega
  · have := prefix_V hp (by omega) (fixed_V hr hc eq)
    omega

theorem arms {x n y u B : ℕ} (hp : Tight B) (large : 4000*(B+1) ≤ y)
    (same : seg x (x+n) = seg y (y+n))
    (lo : x ≤ u) (hi : u ≤ x+n) (cross : P u + x = u+y) :
    5*(u-x) ≤ u ∧ 5*(x+n-u) ≤ u ∧ 1000*n < 309*y := by
  have big : 2000*(B+1) ≤ u := by have := P_le_two u; omega
  have l : 5*(u-x) ≤ u := by
    apply arm_bound (r := true) hp big (fun _ => by omega)
    intro i bound
    have e := MR.letters_eq same (i := u-x-(i+1)) (by omega)
    simp only [site,ite_true]
    rw [show u-(i+1) = x+(u-x-(i+1)) by omega,
      show P u-(i+1) = y+(u-x-(i+1)) by omega]
    exact e
  have r : 5*(x+n-u) ≤ u := by
    apply arm_bound (r := false) hp big (by simp [room])
    intro i bound
    have e := MR.letters_eq same (i := u-x+i) (by omega)
    simp only [site,Bool.false_eq_true,ite_false]
    rw [show u+i = x+(u-x+i) by omega,
      show P u+i = y+(u-x+i) by omega]
    exact e
  exact ⟨l,r,from_arms hp (by omega) cross lo l r⟩

theorem direction {B : ℕ} (hp : Tight B) {x n y : ℕ} (large : 4000*(B+1) ≤ y)
    (order : x < y) (same : seg x (x+n) = seg y (y+n)) (lo : P x ≤ y) :
    1000*n < 315*y := by
  by_cases hi : y+n ≤ P (x+n)
  · obtain ⟨u,a,b,e⟩ := crossing lo hi
    have := (arms hp large same a b e).2.2
    omega
  exact beyond hp (by omega) order same (by omega)

#print axioms prefix_V
#print axioms fixed_V
#print axioms direction
end Kol.ReturnDirection
