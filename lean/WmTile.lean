import WmLaw
import KolakoskiCore.DZHull

/-!
# structure/self-reading-model, Theorem 1 (c): smooth words at both parities, and early enough
-/

namespace Kol.Wm
open Finset

variable {D j1 : ℕ} {X : St} {W : ℕ → Bool}

/-- The first n digits of the column of p. -/
def digs (W : ℕ → Bool) (n p : ℕ) : List Bool := (List.range n).map fun m => (it W m p).bodd

lemma digs_succ (n p : ℕ) : digs W (n+1) p = digs W n p++[(it W n p).bodd] := by
  simp [digs,List.range_succ]

lemma digs_eq {ts : List Bool} {p : ℕ} (h : ∀ m < ts.length, (it W m p).bodd = ts.getD m false) :
    digs W ts.length p = ts := by
  refine List.ext_getElem (by simp [digs]) fun i a b => ?_
  have := h i b
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem b] at this
  simpa [digs] using this

/-- Behind a cut that is good to depth n stands the exact n-fold expansion of its letter. -/
theorem good_tile : ∀ {n p : ℕ}, GoodTo W n p →
    ws W (it W n p) (it W n (p+1)-it W n p) = Wf [W p] (digs W n p)
  | 0,p,_ => by
    rw [it_zero,it_zero,Nat.add_sub_cancel_left]
    simp [ws,digs]
  | n+1,p,g => by
    have ih := good_tile (n := n) (p := p) fun i hi => g i (by omega)
    have g := g n (by omega)
    have l := it_strict (W := W) n (show p < p+1 by omega)
    set a := it W n p with ha
    set b := it W n (p+1) with hb
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le l.le
    rw [digs_succ,Wf_snoc,← ih,E_ws,← ha]
    have v := valsum_ws (W := W) a (b-a)
    rw [show a+(b-a) = b by omega] at v
    have e : it W (n+1) (p+1)-it W (n+1) p = valsum (ws W a (b-a)) := by
      rw [it_succ,it_succ,← ha,← hb]; omega
    rw [e,it_succ,← ha]
    refine ws_ext fun i hi => ?_
    obtain ⟨u1,u2⟩ := up_spec (W := W) (PW W a+i)
    set q := up W (PW W a+i)
    have q1 : a ≤ q := by
      by_contra f
      have := (PW_strict (W := W)).monotone (show q+1 ≤ a by omega)
      omega
    have q2 : q < b := (PW_strict (W := W)).lt_iff_lt.1 (by omega)
    exact good_iff.1 (g q q1 q2) _ u1 u2

lemma ws_sub {a l : ℕ} {s w t : List Bool} (h : ws W a l = s++w++t) : ws W (a+s.length) w.length = w := by
  have hl : l = s.length+w.length+t.length := by
    have := congrArg List.length h
    simp only [ws_length,List.length_append] at this
    exact this
  subst hl
  rw [ws_add,ws_add] at h
  have h1 := List.append_inj_left h (by simp)
  exact List.append_inj_right h1 (by simp)

open Classical in
/-- The cuts p < N that are good to depth n, have the letter a behind them, and whose column begins with u₀, …, u_{n−1}. -/
noncomputable def gcnt (W : ℕ → Bool) (n : ℕ) (a : Bool) (u : ℕ → Bool) (N : ℕ) : ℕ :=
  #{x ∈ range N | (W x = a ∧ ∀ m < n, (it W m x).bodd = u m) ∧ GoodTo W n x}

lemma cnt_le_gcnt (n : ℕ) (a : Bool) (u : ℕ → Bool) (N : ℕ) : cnt W n a u N ≤ gcnt W n a u N+cBadTo W n N := by
  classical
  unfold cnt gcnt cBadTo
  refine (card_le_card fun x hx => ?_).trans (card_union_le _ _)
  obtain ⟨a,b⟩ := mem_filter.1 hx
  rw [mem_union,mem_filter,mem_filter]
  by_cases c : GoodTo W n x
  · exact Or.inl ⟨a,b,c⟩
  · exact Or.inr ⟨a,c⟩

/-- A word of n letters begins at two cuts of different parity and ends before N. -/
def Conf (W : ℕ → Bool) (n N : ℕ) : Prop :=
  ∃ x y, x.bodd ≠ y.bodd ∧ x+n ≤ N ∧ y+n ≤ N ∧ ws W x n = ws W y n

section
variable (h : Full (par D j1) X)
include h

lemma Full.good_count : ∃ C > 0, ∀ N : ℕ, 2 ≤ N → ∀ (n : ℕ) (a : Bool) (u : ℕ → Bool),
    (N/2^(n+1) : ℝ)*Real.log N^D ≤ gcnt X.W n a u N*Real.log N^D+C*2^n*N := by
  obtain ⟨C,C0,hC⟩ := h.law_point
  obtain ⟨C',C0',hC'⟩ := h.badTo
  refine ⟨C+C',by positivity,fun N hN n a u => ?_⟩
  have a1 := hC N hN n a u
  have a2 := hC' n N hN
  have a3 : (cnt X.W n a u N : ℝ) ≤ gcnt X.W n a u N+cBadTo X.W n N := by exact_mod_cast cnt_le_gcnt n a u N
  have a4 := (abs_le.1 (le_refl |(cnt X.W n a u N : ℝ)-N/2^(n+1)|)).1
  have N1 : (1:ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have p : 0 < Real.log N^D := by have := Real.log_pos N1; positivity
  have a5 : (N/2^(n+1) : ℝ) ≤ gcnt X.W n a u N+cBadTo X.W n N+|(cnt X.W n a u N : ℝ)-N/2^(n+1)| := by linarith
  have := mul_le_mul_of_nonneg_right a5 p.le
  linarith

/-- Good cuts with a given letter and given first digits exist below N, as soon as (log N)^D is large against 4^n. -/
lemma Full.place : ∃ C > 0, ∀ N : ℕ, 2 ≤ N → ∀ (n : ℕ) (a : Bool) (u : ℕ → Bool), C*4^n < Real.log N^D →
    ∃ p < N, X.W p = a ∧ (∀ m < n, (it X.W m p).bodd = u m) ∧ GoodTo X.W n p := by
  classical
  obtain ⟨C,C0,hC⟩ := h.good_count
  refine ⟨2*C,by positivity,fun N hN n a u hn => ?_⟩
  have N0 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have k := hC N hN n a u
  have pos : gcnt X.W n a u N ≠ 0 := by
    intro e
    rw [e,Nat.cast_zero,zero_mul,zero_add,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at k
    have : C*2^n*(N:ℝ)*2^(n+1) = N*(2*C*4^n) := by
      rw [show (4:ℝ) = 2*2 by norm_num,mul_pow,pow_succ]; ring
    rw [this] at k
    have := le_of_mul_le_mul_left k N0
    linarith
  obtain ⟨p,hp⟩ := card_ne_zero.1 pos
  obtain ⟨p1,⟨p2,p3⟩,p4⟩ := mem_filter.1 hp
  exact ⟨p,mem_range.1 p1,p2,p3,p4⟩

/-- Such cuts exist arbitrarily far out. -/
lemma Full.far (hD : 1 ≤ D) (n : ℕ) (a : Bool) (u : ℕ → Bool) (N0 : ℕ) :
    ∃ p ≥ N0, X.W p = a ∧ (∀ m < n, (it X.W m p).bodd = u m) ∧ GoodTo X.W n p := by
  classical
  obtain ⟨C,C0,hC⟩ := h.good_count
  by_contra! f
  have b : ∀ N, gcnt X.W n a u N ≤ N0 := by
    intro N
    have : gcnt X.W n a u N ≤ #(range N0) := by
      refine card_le_card fun p hp => mem_range.2 ?_
      obtain ⟨p1,⟨p2,p3⟩,p4⟩ := mem_filter.1 hp
      by_contra g
      exact f p (not_lt.1 g) p2 p3 p4
    rwa [card_range] at this
  have l1 : Filter.Tendsto (fun N : ℕ => Real.log N) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have e1 := l1.eventually_gt_atTop (C*2^n*2^(n+2)+1)
  have e2 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop ((N0:ℝ)*2^(n+2))
  obtain ⟨N,⟨h1,h2⟩,h3⟩ := ((e1.and e2).and (Filter.eventually_ge_atTop 2)).exists
  have N0' : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have L1 : 1 ≤ Real.log N := by
    have : 0 ≤ C*2^n*2^(n+2) := by positivity
    linarith
  have L2 : Real.log N ≤ Real.log N^D := le_self_pow₀ L1 (by omega)
  have k := hC N h3 n a u
  have b : (gcnt X.W n a u N : ℝ) ≤ N0 := by exact_mod_cast b N
  have q : (0:ℝ) < 2^(n+2) := by positivity
  have x1 : (N0:ℝ) < N/2^(n+2) := by rwa [lt_div_iff₀ q]
  have x2 : C*2^n < Real.log N^D/2^(n+2) := by rw [lt_div_iff₀ q]; linarith
  have p : 0 < Real.log N^D := by linarith
  have x3 : (gcnt X.W n a u N : ℝ)*Real.log N^D < N/2^(n+2)*Real.log N^D :=
    mul_lt_mul_of_pos_right (b.trans_lt x1) p
  have x4 : C*2^n*(N:ℝ) < Real.log N^D/2^(n+2)*N := mul_lt_mul_of_pos_right x2 N0'
  have x5 : (N/2^(n+1) : ℝ)*Real.log N^D = N/2^(n+2)*Real.log N^D+Real.log N^D/2^(n+2)*N := by
    rw [pow_succ _ (n+1)]; field_simp; ring
  linarith

/-- Theorem 1 (c), first part: each smooth word occurs arbitrarily far out at both parities. -/
theorem Full.smooth_both (hD : 1 ≤ D) {w : List Bool} (hw : DB.Smooth w) (b : Bool) (N0 : ℕ) :
    ∃ x ≥ N0, x.bodd = b ∧ ws X.W x w.length = w := by
  obtain ⟨n,hn⟩ := DZ.in_tile_two hw
  obtain ⟨ts,hts,s,t,e⟩ := hn n le_rfl
  obtain ⟨p,p1,p2,p3,p4⟩ := h.far hD (n+1) true (fun m => if m < n then ts.getD m false else b ^^ s.length.bodd) N0
  have g := good_tile (n := n) (p := p) fun i hi => p4 i (by omega)
  have d : digs X.W n p = ts := by
    rw [← hts]
    refine digs_eq fun m hm => ?_
    rw [p3 m (by omega),ite_eq_left (by omega)]
  rw [d,p2] at g
  have g' : ws X.W (it X.W n p) (it X.W n (p+1)-it X.W n p) = s++w++t := g.trans e.symm
  refine ⟨it X.W n p+s.length,(p1.trans (le_it _ _)).trans (Nat.le_add_right _ _),?_,ws_sub g'⟩
  have q := p3 n (by omega)
  rw [ite_eq_right (lt_irrefl n)] at q
  rw [Nat.bodd_add,q]
  cases b <;> cases s.length.bodd <;> rfl

/-- A tile that begins with the step 2 → 22 → 1122 or 2211 has at least 2(4/3)^i letters after i+2 steps. -/
lemma Full.long_tile {p i : ℕ} (hp : X.W p = true) (h0 : p.bodd = true) (g : GoodTo X.W 1 p) :
    2*(4/3:ℝ)^i ≤ (it X.W (i+2) (p+1)-it X.W (i+2) p : ℕ) := by
  have g := g 0 (by omega) p (by rw [it_zero]) (by rw [it_zero]; omega)
  have v : val (X.W p) = 2 := by rw [hp]; rfl
  have g0 := g 0 (by omega)
  have g1 := g 1 (by omega)
  rw [h0] at g0 g1
  have P1 := PW_succ (W := X.W) p
  rw [v] at P1
  have P2 := PW_succ (W := X.W) (PW X.W p)
  have P3 := PW_succ (W := X.W) (PW X.W p+1)
  rw [show X.W (PW X.W p) = true from g0] at P2
  rw [g1] at P3
  change _ = _+2 at P2; change PW X.W (PW X.W p+2) = _+2 at P3
  have e : ∀ q, it X.W 2 q = PW X.W (PW X.W q) := fun q => rfl
  have d : it X.W 2 p+(2+2) ≤ it X.W 2 (p+1) := by rw [e,e,P1]; omega
  obtain ⟨n,hn⟩ : ∃ n, ∀ j < i, it X.W j (it X.W 2 (p+1)) ≤ A X.W (n+1) := by
    refine ⟨it X.W i (it X.W 2 (p+1)),fun j hj => ?_⟩
    have a := h.big (it X.W i (it X.W 2 (p+1)))
    have := it_mono_left (W := X.W) hj.le (it X.W 2 (p+1))
    omega
  have k := grow_it (h.pre n).noTr d i hn
  rw [it_add,it_add]
  have k' : (3:ℝ)^i*2+4^i*2 ≤ 3^i*((it X.W i (it X.W 2 (p+1))-it X.W i (it X.W 2 p) : ℕ):ℝ) := by exact_mod_cast k
  have q : (0:ℝ) < 3^i := by positivity
  rw [div_pow,mul_div_assoc',div_le_iff₀ q]
  linarith

/-- Theorem 1 (c), the upper bound: a conflict of length n comes before exp(n^6). -/
theorem Full.conflict_upper (hD : 1 ≤ D) : ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → ∃ N : ℕ, (N:ℝ) ≤ Real.exp ((n:ℝ)^6) ∧ Conf X.W n N := by
  obtain ⟨C,C0,hC⟩ := h.place
  obtain ⟨m0,hm0⟩ := exists_nat_ge (4^6*(C+1)+4^6)
  refine ⟨m0+2,fun n hn => ?_⟩
  have n2 : (2:ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have nm : 4^6*(C+1)+4^6 ≤ (n:ℝ) := hm0.trans (by exact_mod_cast (by omega : m0 ≤ n))
  have ex : ∃ s : ℕ, (n:ℝ) ≤ (4/3)^s := (pow_unbounded_of_one_lt (n:ℝ) (by norm_num : (1:ℝ) < 4/3)).imp fun _ => le_of_lt
  classical
  obtain ⟨s,s1,s2⟩ : ∃ s : ℕ, (n:ℝ) ≤ (4/3)^s ∧ (4:ℝ)^s ≤ 4*(n:ℝ)^5 := by
    refine ⟨Nat.find ex,Nat.find_spec ex,?_⟩
    rcases Nat.eq_zero_or_pos (Nat.find ex) with c | c
    · rw [c,pow_zero]
      have : (1:ℝ) ≤ (n:ℝ)^5 := one_le_pow₀ (by linarith)
      linarith
    · obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le' c
      have q := Nat.find_min ex (show r < Nat.find ex by omega)
      rw [not_le] at q
      rw [hr,pow_succ]
      have : (4:ℝ)^r ≤ (n:ℝ)^5 := by
        calc (4:ℝ)^r ≤ ((4/3)^5)^r := by gcongr; norm_num
          _ = ((4/3)^r)^5 := by rw [← pow_mul,← pow_mul,mul_comm]
          _ ≤ _ := by gcongr
      linarith
  set t := s+2 with ht
  set G := (C+1)*4^(t+1)+1 with hG
  have G1 : 1 ≤ G := by have : 0 ≤ (C+1)*4^(t+1) := by positivity
                        linarith
  set M := ⌈Real.exp G⌉₊ with hM
  have M1 : Real.exp G ≤ M := Nat.le_ceil _
  have Me : (2:ℝ) ≤ Real.exp G := by have := Real.add_one_le_exp G; linarith
  have M2 : 2 ≤ M := by exact_mod_cast Me.trans M1
  have lM : G ≤ Real.log M := (Real.le_log_iff_exp_le (by linarith)).2 M1
  have big : C*4^(t+1) < Real.log M^D := by
    calc C*4^(t+1) < G := by rw [hG]; have : (0:ℝ) < 4^(t+1) := by positivity
                             linarith
      _ ≤ Real.log M := lM
      _ ≤ _ := le_self_pow₀ (G1.trans lM) (by omega)
  have key : ∀ b, ∃ p < M, X.W p = true ∧ (∀ m < t+1, (it X.W m p).bodd = if m = 0 then true else if m = t then b else false) ∧
      GoodTo X.W (t+1) p := fun b =>
    hC M M2 (t+1) true (fun m => if m = 0 then true else if m = t then b else false) big
  obtain ⟨p,p1,p2,p3,p4⟩ := key false
  obtain ⟨q,q1,q2,q3,q4⟩ := key true
  have fin : ∀ p b, p < M → X.W p = true → (∀ m < t+1, (it X.W m p).bodd = if m = 0 then true else if m = t then b else false) →
      GoodTo X.W (t+1) p → n ≤ it X.W t (p+1)-it X.W t p ∧ it X.W t (p+1) ≤ 2^t*M ∧
      ws X.W (it X.W t p) (it X.W t (p+1)-it X.W t p) =
        Wf [true] ((List.range t).map fun m => if m = 0 then true else false) := by
    intro p b p1 p2 p3 p4
    refine ⟨?_,?_,?_⟩
    · have a := h.long_tile (i := s) p2 (p3 0 (by omega)) fun i hi => p4 i (by omega)
      have : (0:ℝ) < (4/3)^s := by positivity
      have : (n:ℝ) ≤ (it X.W t (p+1)-it X.W t p : ℕ) := by linarith
      exact_mod_cast this
    · exact (it_le _ _).trans (Nat.mul_le_mul_left _ p1)
    · rw [good_tile fun i hi => p4 i (by omega),p2]
      congr 1
      refine List.map_congr_left fun m hm => ?_
      have hm := List.mem_range.1 hm
      rw [p3 m (by omega),ite_eq_right (show ¬ m = t by omega)]
  obtain ⟨a1,a2,a3⟩ := fin p _ p1 p2 p3 p4
  obtain ⟨b1,b2,b3⟩ := fin q _ q1 q2 q3 q4
  refine ⟨2^t*M,?_,it X.W t p,it X.W t q,?_,by omega,by omega,?_⟩
  · have Mu : (M:ℝ) ≤ Real.exp (G+1) := by
      have a := (Nat.ceil_lt_add_one (Real.exp_pos G).le).le
      have b := Real.add_one_le_exp (1:ℝ)
      rw [Real.exp_add]
      nlinarith
    have t2 : (2:ℝ)^t ≤ Real.exp (4^t) := by
      calc (2:ℝ)^t ≤ 4^t := by gcongr; norm_num
        _ ≤ Real.exp (4^t) := by linarith [Real.add_one_le_exp ((4:ℝ)^t)]
    push_cast
    calc (2:ℝ)^t*M ≤ Real.exp (4^t)*Real.exp (G+1) := by gcongr
      _ = Real.exp (4^t+(G+1)) := (Real.exp_add _ _).symm
      _ ≤ _ := by
        rw [Real.exp_le_exp,hG]
        have e1 : (4:ℝ)^t = 16*4^s := by rw [ht,pow_add]; norm_num; ring
        have e2 : (4:ℝ)^(t+1) = 64*4^s := by rw [pow_succ,e1]; ring
        rw [e2,e1]
        have x : (1:ℝ) ≤ (n:ℝ)^5 := one_le_pow₀ (by linarith)
        have y : (0:ℝ) < (n:ℝ)^5 := by linarith
        have z := mul_le_mul_of_nonneg_left s2 (show 0 ≤ 16+(C+1)*64 by positivity)
        have w := mul_le_mul_of_nonneg_right nm y.le
        rw [pow_succ (n:ℝ) 5]
        nlinarith [mul_pos C0 y]
  · have x1 := p3 t (by omega)
    have x2 := q3 t (by omega)
    rw [ite_eq_right (show ¬ t = 0 by omega),ite_eq_left rfl] at x1 x2
    rw [x1,x2]; decide
  · have pre : ∀ a l, n ≤ l → ws X.W a n = (ws X.W a l).take n := by
      intro a l hl
      obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hl
      rw [ws_add]
      simp
    rw [pre _ _ a1,pre _ _ b1,a3,b3]

end

end Kol.Wm
