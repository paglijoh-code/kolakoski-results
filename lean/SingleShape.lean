import Mathlib

/-! singleton-doubling: six lengths, and what they imply for a count with integer slopes
(results/returns/singleton-doubling). Nothing here is specific to K. -/
namespace Kol.Sg

/-- A family of widths that splits into at most five sequences with ratios near 3/2. -/
structure Widths (w : ℕ → ℕ) (R i₀ : ℕ) : Prop where
  rpos : 1 ≤ R
  rle : R ≤ 5
  pos : ∀ i ≥ i₀, 1 ≤ w i
  lo : ∀ i ≥ i₀, 1499*w i ≤ 1000*w (i+R)
  hi : ∀ i ≥ i₀, 1000*w (i+R) ≤ 1501*w i

variable {w : ℕ → ℕ} {R i₀ i j : ℕ}

lemma Widths.pow_lo (W : Widths w R i₀) (hi : i₀ ≤ i) (h : ℕ) :
    1499^h*w i ≤ 1000^h*w (i+h*R) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have := W.lo (i+h*R) (by omega)
    rw [show i+(h+1)*R = i+h*R+R by ring]
    calc 1499^(h+1)*w i = 1499*(1499^h*w i) := by ring
      _ ≤ 1499*(1000^h*w (i+h*R)) := by gcongr
      _ = 1000^h*(1499*w (i+h*R)) := by ring
      _ ≤ 1000^h*(1000*w (i+h*R+R)) := by gcongr
      _ = _ := by ring

lemma Widths.pow_hi (W : Widths w R i₀) (hi : i₀ ≤ i) (h : ℕ) :
    1000^h*w (i+h*R) ≤ 1501^h*w i := by
  induction h with
  | zero => simp
  | succ h ih =>
    have := W.hi (i+h*R) (by omega)
    rw [show i+(h+1)*R = i+h*R+R by ring]
    calc 1000^(h+1)*w (i+h*R+R) = 1000^h*(1000*w (i+h*R+R)) := by ring
      _ ≤ 1000^h*(1501*w (i+h*R)) := by gcongr
      _ = 1501*(1000^h*w (i+h*R)) := by ring
      _ ≤ 1501*(1501^h*w i) := by gcongr
      _ = _ := by ring

lemma Widths.grow (W : Widths w R i₀) (hi : i₀ ≤ i) (h : ℕ) : w i ≤ w (i+h*R) := by
  have := W.pow_lo hi h
  have : 1000^h*w i ≤ 1000^h*w (i+h*R) := le_trans (by gcongr; norm_num) this
  exact Nat.le_of_mul_le_mul_left this (by positivity)

/-- Two indices of one sequence cannot give widths near N and near 2^j N with 1 ≤ j ≤ 5. -/
lemma Widths.no_two (W : Widths w R i₀) (hi : i₀ ≤ i) (h j N : ℕ) (j1 : 1 ≤ j) (j5 : j ≤ 5)
    (a1 : 99*N ≤ 100*w i) (a2 : 100*w i ≤ 101*N) (b1 : 99*(2^j*N) ≤ 100*w (i+h*R))
    (b2 : 100*w (i+h*R) ≤ 101*(2^j*N)) : False := by
  have wp := W.pos i hi
  -- the ratio lies strictly between consecutive powers
  have key (k : ℕ) (s1 : 1501^k*101 < 1000^k*(99*2^j)) (s2 : 1000^(k+1)*(101*2^j) < 1499^(k+1)*99) :
      False := by
    rcases Nat.lt_or_ge k h with o | o
    · have g := W.pow_lo hi (k+1)
      have m : w (i+(k+1)*R) ≤ w (i+h*R) := by
        obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ h by omega)
        have := W.grow (i := i+(k+1)*R) (by omega) d
        rwa [show i+(k+1)*R+d*R = i+(k+1+d)*R by ring] at this
      generalize w (i+(k+1)*R) = y at *
      generalize w (i+h*R) = z at *
      generalize w i = x at *
      have : 1499^(k+1)*99*N*100 ≤ 1000^(k+1)*(101*2^j)*N*100 := by
        calc 1499^(k+1)*99*N*100 = 1499^(k+1)*(99*N)*100 := by ring
          _ ≤ 1499^(k+1)*(100*x)*100 := by gcongr
          _ = (1499^(k+1)*x)*10000 := by ring
          _ ≤ (1000^(k+1)*y)*10000 := by gcongr
          _ ≤ (1000^(k+1)*z)*10000 := by gcongr
          _ = 1000^(k+1)*(100*z)*100 := by ring
          _ ≤ 1000^(k+1)*(101*(2^j*N))*100 := by gcongr
          _ = _ := by ring
      have n0 : 0 < N := by omega
      have : 1499^(k+1)*99 ≤ 1000^(k+1)*(101*2^j) :=
        Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_right this (by norm_num)) n0
      omega
    · have g := W.pow_hi hi k
      have m : w (i+h*R) ≤ w (i+k*R) := by
        obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le o
        have := W.grow (i := i+h*R) (by omega) d
        rwa [show i+h*R+d*R = i+(h+d)*R by ring] at this
      generalize w (i+k*R) = y at *
      generalize w (i+h*R) = z at *
      generalize w i = x at *
      have : 1000^k*(99*2^j)*N*100 ≤ 1501^k*101*N*100 := by
        calc 1000^k*(99*2^j)*N*100 = 1000^k*(99*(2^j*N))*100 := by ring
          _ ≤ 1000^k*(100*z)*100 := by gcongr
          _ ≤ 1000^k*(100*y)*100 := by gcongr
          _ = (1000^k*y)*10000 := by ring
          _ ≤ (1501^k*x)*10000 := by gcongr
          _ = 1501^k*(100*x)*100 := by ring
          _ ≤ 1501^k*(101*N)*100 := by gcongr
          _ = _ := by ring
      have n0 : 0 < N := by omega
      have : 1000^k*(99*2^j) ≤ 1501^k*101 :=
        Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_right this (by norm_num)) n0
      omega
  interval_cases j
  · exact key 1 (by norm_num) (by norm_num)
  · exact key 3 (by norm_num) (by norm_num)
  · exact key 5 (by norm_num) (by norm_num)
  · exact key 6 (by norm_num) (by norm_num)
  · exact key 8 (by norm_num) (by norm_num)

/-- One of six successive doublings has no width within one percent. -/
theorem Widths.six (W : Widths w R i₀) {N : ℕ} (hN : 1 ≤ N) :
    ∃ e < 6, ∀ i ≥ i₀, ¬ (99*(2^e*N) ≤ 100*w i ∧ 100*w i ≤ 101*(2^e*N)) := by
  by_contra! h
  choose! g g0 g1 g2 using h
  have key (e f : ℕ) (ef : e < f) (f6 : f < 6) (m : g e % R = g f % R) : False := by
    have e6 : e < 6 := by omega
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_lt ef
    have lt : w (g e) < w (g (e+j+1)) := by
      have p1 := g2 e e6
      have p2 := g1 _ f6
      have : 2*(2^e*N) ≤ 2^(e+j+1)*N := by
        rw [show 2^(e+j+1)*N = 2^j*(2*(2^e*N)) by ring]
        exact Nat.le_mul_of_pos_left _ (by positivity)
      have : 1 ≤ 2^e*N := Nat.mul_pos (by positivity) hN
      omega
    rcases Nat.lt_or_ge (g (e+j+1)) (g e) with o | o
    · have dv := (Nat.modEq_iff_dvd' o.le).mp m.symm
      obtain ⟨h,hh⟩ := dv
      have := W.grow (g0 _ f6) h
      rw [Nat.mul_comm h R,← hh,Nat.add_sub_cancel' o.le] at this
      omega
    · obtain ⟨h,hh⟩ := (Nat.modEq_iff_dvd' o).mp m
      have q : g (e+j+1) = g e+h*R := by rw [Nat.mul_comm h R,← hh,Nat.add_sub_cancel' o]
      have b1 := g1 _ f6
      have b2 := g2 _ f6
      rw [q,show 2^(e+j+1)*N = 2^(j+1)*(2^e*N) by ring] at b1 b2
      exact W.no_two (g0 e e6) h (j+1) (2^e*N) (by omega) (by omega) (g1 e e6) (g2 e e6) b1 b2
  have rp := W.rpos
  have r5 := W.rle
  obtain ⟨e,he,f,hf,ne,m⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range 6) (t := Finset.range R) (f := fun e => g e % R)
    (by simp only [Finset.card_range]; omega)
    (fun e _ => Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ rp)))
  have he := Finset.mem_range.mp he
  have hf := Finset.mem_range.mp hf
  rcases Nat.lt_or_gt_of_ne ne with o | o
  · exact key e f o hf m
  · exact key f e o he m.symm

/-- At most thirty widths lie in [N,8N]. -/
theorem Widths.few (W : Widths w R i₀) (N : ℕ) (s : Finset ℕ)
    (hs : ∀ i ∈ s, i₀ ≤ i ∧ N ≤ w i ∧ w i ≤ 8*N) : s.card ≤ 30 := by
  have rp := W.rpos
  have r5 := W.rle
  have key (a b : ℕ) (ha : a ∈ s) (hb : b ∈ s) (ab : a < b) (m : a % R = b % R)
      (d : a/R % 6 = b/R % 6) : False := by
    obtain ⟨q,hq⟩ := (Nat.modEq_iff_dvd' (Nat.div_le_div_right (c := R) ab.le)).mp d
    have e1 := Nat.div_add_mod a R
    have e2 := Nat.div_add_mod b R
    have le := Nat.div_le_div_right (c := R) ab.le
    have q0 : 1 ≤ q := by
      by_contra! o
      have : b/R = a/R := by omega
      rw [this,← m] at e2
      omega
    have e3 : b = a+(6*q)*R := by
      have : b/R = a/R+6*q := by omega
      rw [this,← m] at e2
      calc b = R*(a/R+6*q)+a%R := e2.symm
        _ = (R*(a/R)+a%R)+(6*q)*R := by ring
        _ = _ := by rw [e1]
    obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le q0
    have g6 := W.pow_lo (hs a ha).1 6
    have g := W.grow (i := a+6*R) (by have := (hs a ha).1; omega) (6*p)
    rw [show a+6*R+6*p*R = b by rw [e3]; ring] at g
    have := (hs a ha).2.1
    have := (hs b hb).2.2
    have := W.pos a (hs a ha).1
    norm_num at g6
    omega
  have inj : Set.InjOn (fun i => (i % R,i/R % 6)) (s : Set ℕ) := by
    intro a ha b hb e
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    dsimp only at e1 e2
    rcases Nat.lt_trichotomy a b with o | o | o
    · exact (key a b ha hb o e1 e2).elim
    · exact o
    · exact (key b a hb ha o e1.symm e2.symm).elim
  have := Finset.card_le_card_of_injOn (t := Finset.range R ×ˢ Finset.range 6)
    (fun i => (i % R,i/R % 6)) (fun i _ => Finset.mem_coe.mpr (Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.mod_lt _ rp),Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num))⟩)) inj
  rw [Finset.card_product,Finset.card_range,Finset.card_range] at this
  omega

/-- What the endpoint lists say about the shape of a count. -/
structure Shape (V : ℕ → ℕ) : Prop where
  mono : ∃ n₀, ∀ n ≥ n₀, V n ≤ V (n+1)
  low : ∃ N₀, ∀ N ≥ N₀, ∃ e < 6, ∀ n, 99*(2^e*N) ≤ 100*n → 100*n ≤ 101*(2^e*N) →
    V (n+2)+V n ≤ 2*V (n+1)
  high : ∃ N₀, ∀ N ≥ N₀, ∃ e < 6, ∀ n, 99*(2^e*N) ≤ 100*n → 100*n ≤ 101*(2^e*N) →
    2*V (n+1) ≤ V (n+2)+V n
  few : ∃ N₀, ∀ N ≥ N₀, ∀ m n, N ≤ m → m ≤ 8*N → N ≤ n → n ≤ 8*N →
    V (n+1)+V m ≤ V (m+1)+V n+30

#print axioms Widths.six
#print axioms Widths.few
end Kol.Sg
