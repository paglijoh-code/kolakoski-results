import Roots

/-! signed-gaps: a finite lower limit of F(n)/n bounds the disjoint failures of strong supply in
every row. -/
namespace Kol.Pairs
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR Finset Filter
variable {a b c d x y z r q n m N M B C t i j u v s : ℕ}

/-- Padding an exact copy. -/
lemma full_pads (ha : 3 ≤ a) (ab : a ≤ b) (hc : 3 ≤ c) (h : Full a b c) (t : ℕ) :
    left^[t] a ≤ right^[t] b ∧ Full (left^[t] a) (right^[t] b) (left^[t] c) ∧
    right^[t] (c+(b-a)) = left^[t] c+(right^[t] b-left^[t] a) := by
  induction t with
  | zero => exact ⟨ab,h,rfl⟩
  | succ t ih =>
    obtain ⟨o,f,e⟩ := ih
    have a3 := grows ha t
    have c3 := grows hc t
    simp only [Function.iterate_succ_apply']
    have o' : left (left^[t] a) ≤ right (right^[t] b) := by
      have := P_mono o
      show P (left^[t] a)-1 ≤ P (right^[t] b)+1
      omega
    refine ⟨o',fun r => pad_at (by omega) o (by omega) (f (r+1)),?_⟩
    have p : Match false 1 (left^[t] a) (right^[t] b) (left^[t] c)
        (left^[t] c+(right^[t] b-left^[t] a)) := ⟨(f 1).word,(f 1).bits⟩
    have w := congrArg List.length (p.pad (by omega) o (by omega) (by omega)).word
    simp only [orient,Bool.false_eq_true,ite_false,length_seg] at w
    rw [e]
    have m := P_mono (Nat.le_add_right (left^[t] c) (right^[t] b-left^[t] a))
    have m' : left (left^[t] c) ≤ right (left^[t] c+(right^[t] b-left^[t] a)) := by
      show P (left^[t] c)-1 ≤ P (left^[t] c+(right^[t] b-left^[t] a))+1
      omega
    omega

/-- The last exact copy of a failure has no later copy at any large age. -/
lemma last_copy (ha : 3 ≤ a) (ab : a ≤ b) (h : ¬ Strong a b) :
    ∃ y ≥ a, Full a b y ∧ ∃ T, ∀ t ≥ T, ¬ Hit 0 (left^[t] y) (right^[t] (y+(b-a))) := by
  classical
  obtain ⟨R,M,g⟩ := finite_full ab h
  have ex : ∃ j, j ≤ M ∧ Full a b (M-j) := by
    have self : Full a b a := fun r => ⟨by rw [Nat.add_sub_of_le ab],rfl⟩
    have := (g a (self R)).1
    exact ⟨M-a,by omega,by rwa [show M-(M-a) = a by omega]⟩
  obtain ⟨l,f⟩ := Nat.find_spec ex
  have last (c : ℕ) (p : At R a b c) : c ≤ M-Nat.find ex := by
    obtain ⟨cM,q⟩ := g c p
    have := Nat.find_min' ex ⟨Nat.sub_le M c,by rwa [show M-(M-c) = c by omega]⟩
    omega
  have ge : a ≤ M-Nat.find ex := last a ⟨by rw [Nat.add_sub_of_le ab],rfl⟩
  refine ⟨_,ge,f,R,fun t ht hit => ?_⟩
  obtain ⟨c,lt,p⟩ := (full_test (by omega) (Nat.le_add_right _ _) t 0).mp hit
  have q := (f R).trans ((p.weaken (show R ≤ 0+t by omega)))
  have := last c q
  omega

/-- A linear bound along a subsequence. -/
lemma linear_often {G : ℕ → ℕ} {L : NNReal}
    (h : liminf (fun n : ℕ => (G n : ENNReal)/n) atTop = L) :
    ∃ C, ∀ N, ∃ n ≥ N, 1 ≤ n ∧ G n ≤ C*n := by
  obtain ⟨C,hC⟩ := exists_nat_gt L
  refine ⟨C,fun N => ?_⟩
  have lt : liminf (fun n : ℕ => (G n : ENNReal)/n) atTop < (C : ENNReal) := by
    rw [h]; exact_mod_cast hC
  have f := frequently_lt_of_liminf_lt (by isBoundedDefault) lt
  obtain ⟨n,hn,g⟩ := (frequently_atTop.mp f) (N+1)
  refine ⟨n,by omega,by omega,?_⟩
  have n0 : (n : ENNReal) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have le := (ENNReal.div_le_iff n0 (ENNReal.natCast_ne_top n)).mp g.le
  exact_mod_cast le

lemma left_gain (x : ℕ) : x+x/3 ≤ left x+1 := by
  have := P_extra x
  unfold left
  omega

/-- The windows seen at consecutive ages of one failure. -/
lemma ages (hn : 1 ≤ n) (y w : ℕ → ℕ) (big : ∀ i < M, 12*n ≤ y i)
    (next : ∀ i, y (i+1) = left (y i)) (short : ∀ i < M, w i ≤ n-n/2)
    (no : ∀ i < M, ¬ Hit 0 (y i) (y i+w i)) : M*(n/2+1) ≤ F n := by
  classical
  have mono {i j : ℕ} (ij : i < j) (hj : j < M) : y i+n < y j := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_lt ij
    clear ij
    induction d with
    | zero =>
      have := left_gain (y i)
      have := big i (by omega)
      rw [Nat.add_zero,next]
      omega
    | succ d ih =>
      have a := ih (by omega)
      have b := left_gain (y (i+d+1))
      have := big (i+d+1) (by omega)
      rw [show i+(d+1)+1 = i+d+1+1 by omega,next]
      omega
  let T := ((range M) ×ˢ (range (n/2+1))).image fun p => y p.1-p.2
  have inj : Set.InjOn (fun p : ℕ × ℕ => y p.1-p.2) ((range M ×ˢ range (n/2+1) : Finset _) :
      Set (ℕ × ℕ)) := by
    rintro ⟨i,j⟩ hp ⟨i',j'⟩ hp' e
    have hp := mem_product.mp (mem_coe.mp hp)
    have hp' := mem_product.mp (mem_coe.mp hp')
    simp only [mem_range] at hp hp'
    have e : y i-j = y i'-j' := e
    have a := big i hp.1
    have a' := big i' hp'.1
    rcases lt_trichotomy i i' with l | rfl | l
    · have := mono l hp'.1; omega
    · rw [show j = j' by omega]
    · have := mono l hp.1; omega
  have card : T.card = M*(n/2+1) := by
    unfold T
    rw [card_image_of_injOn inj,card_product,card_range,card_range]
  rw [← card]
  apply count_F
  intro s hs hit
  obtain ⟨⟨i,j⟩,hp,rfl⟩ := mem_image.mp hs
  have hp := mem_product.mp hp
  simp only [mem_range] at hp
  have a := big i hp.1
  have b := short i hp.1
  exact no i hp.1 (hit.sub (show y i-j ≤ y i by omega) (Nat.le_add_right _ _)
    (show y i+w i ≤ y i-j+n by omega))

lemma ordered {F : ℕ → ℕ → Prop} {lo hi : ℕ} {f g : ℕ → ℕ} (h : Spaced F lo hi m f g) (t l : ℕ)
    (wide : ∀ q < m, left^[t] (f q)+l ≤ right^[t] (g q)) :
    ∀ q < m, (q+1)*l ≤ right^[t] (g q) := by
  intro q
  induction q with
  | zero => intro hq; have := wide 0 hq; omega
  | succ q ih =>
    intro hq
    have a := ih (by omega)
    have b := pad_gap (h.gap q (by omega) (q+1) hq (Nat.lt_succ_self q)) t
    have c := wide (q+1) hq
    rw [Nat.succ_mul]
    omega

lemma u_double (i t : ℕ) : Kol.u (i+t) ≤ 2^t*Kol.u i := by
  induction t with
  | zero => simp
  | succ t ih =>
    have := double (Kol.u (i+t))
    rw [← Nat.add_assoc,u_succ,pow_succ]
    nlinarith

theorem strong_spaced (hC : ∀ N, ∃ n ≥ N, 1 ≤ n ∧ F n ≤ C*n) (hi : 1 ≤ i) {f g : ℕ → ℕ}
    (h : Spaced (fun a b => ¬ Strong a b) (Kol.u i) (Kol.u (i+1)) m f g) :
    m ≤ 48*2^(2*C+1) := by
  classical
  have u3 := row_two hi
  have ex (q : ℕ) : ∃ y T, q < m → f q ≤ y ∧ Full (f q) (g q) y ∧
      ∀ t ≥ T, ¬ Hit 0 (left^[t] y) (right^[t] (y+(g q-f q))) := by
    by_cases hq : q < m
    · have := h.lo q hq
      obtain ⟨y,l,e,T,p⟩ := last_copy (by omega) (h.lt q hq).le (h.bad q hq)
      exact ⟨y,T,fun _ => ⟨l,e,p⟩⟩
    · exact ⟨0,0,fun g => (hq g).elim⟩
  choose y T hy using ex
  let K := i+∑ q ∈ range m, T q
  obtain ⟨n,hn,n1,bound⟩ := hC (Kol.u K+1)
  have exJ : ∃ J, 12*n ≤ Kol.u J := ⟨12*n,by have := u_ge (12*n); omega⟩
  let J := Nat.find exJ
  have J1 : 12*n ≤ Kol.u J := Nat.find_spec exJ
  have KJ : K < J := by
    by_contra! w
    have := row_mono w
    omega
  have J2 : Kol.u J ≤ 24*n := by
    have a := Nat.find_min exJ (show J-1 < J by omega)
    have b := u_double (J-1) 1
    rw [Nat.sub_add_cancel (by omega)] at b
    omega
  let M := 2*C+1
  let t₁ := J-i+(M-1)
  have wide (q : ℕ) (hq : q < m) : n ≤ 2*(right^[t₁] (g q)-left^[t₁] (f q)) := by
    by_contra! w
    obtain ⟨l,e,p⟩ := hy q hq
    have lo := h.lo q hq
    have lt := h.lt q hq
    have hT : T q ≤ J-i := by
      have : T q ≤ ∑ q ∈ range m, T q :=
        single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hq)
      omega
    have res := ages (M := M) n1 (fun j => left^[J-i+j] (y q))
      (fun j => width (f q) (g q) (J-i+j)) (fun j _ => by
        have a := pad_margin lo (J-i+j)
        rw [row_iter] at a
        have b := lam_add (show 3 ≤ f q by omega) l (J-i+j)
        have := row_mono (show J ≤ i+(J-i+j) by omega)
        show 12*n ≤ left^[J-i+j] (y q)
        omega) (fun j => Function.iterate_succ_apply' _ _ _) (fun j hj => by
        have := width_mono (show 3 ≤ f q by omega) lt (show J-i+j ≤ t₁ by omega)
        show width (f q) (g q) (J-i+j) ≤ _
        unfold width at this ⊢
        omega) (fun j _ => by
        have := (full_pads (show 3 ≤ f q by omega) lt.le (by omega) e (J-i+j)).2.2
        have := p (J-i+j) (by omega)
        show ¬ Hit 0 (left^[J-i+j] (y q)) (left^[J-i+j] (y q)+width (f q) (g q) (J-i+j))
        unfold width
        rwa [← (full_pads (show 3 ≤ f q by omega) lt.le (by omega) e (J-i+j)).2.2])
    have big := res.trans bound
    have : n ≤ 2*(n/2+1)-1 := by omega
    have : (2*C+1)*n ≤ 2*(C*n) := by
      calc (2*C+1)*n ≤ (2*C+1)*(2*(n/2+1)) := Nat.mul_le_mul_left _ (by omega)
        _ = 2*(M*(n/2+1)) := by ring
        _ ≤ 2*(C*n) := Nat.mul_le_mul_left _ big
    nlinarith
  rcases Nat.eq_zero_or_pos m with e | mpos
  · rw [e]; exact Nat.zero_le _
  have a := ordered h t₁ ((n+1)/2) (fun q hq => by
    have := wide q hq
    omega) (m-1) (by omega)
  have b := pad_end (h.hi (m-1) (by omega)) t₁
  rw [row_iter,show i+1+t₁ = J+M by omega] at b
  have c := u_double J M
  rw [Nat.sub_add_cancel mpos] at a
  have d : m*n ≤ 2*(m*((n+1)/2)) := by
    have := Nat.mul_le_mul_left m (show n ≤ 2*((n+1)/2) by omega)
    linarith
  have e : 2^M*Kol.u J ≤ 2^M*(24*n) := Nat.mul_le_mul_left _ J2
  have f : m*n ≤ (48*2^M)*n := by linarith
  exact Nat.le_of_mul_le_mul_right f n1

theorem strong_rows {L : NNReal} (h : liminf (fun n : ℕ => (F n : ENNReal)/n) atTop = L) :
    ∃ B, Rows Strong B := by
  obtain ⟨C,hC⟩ := linear_often h
  refine ⟨7*(48*2^(2*C+1))+12,fun i S fam => ?_⟩
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have := first_row fam; omega
  · obtain ⟨m,f,g,card,sp⟩ := fam.spaced
    have := strong_spaced hC hi sp
    omega

theorem other_rows {L : NNReal} (h : liminf (fun n : ℕ => (U n : ENNReal)/n) atTop = L) :
    ∃ B, Rows Other B := by
  refine ⟨⌊7*(8*(L : ℝ)+1)+12⌋₊,fun i S fam => Nat.le_floor (row_other h i ?_)⟩
  exact ⟨fam.lt,fam.lo,fam.hi,fun p hp => noOther_iff.mpr (fam.bad p hp),fam.apart⟩

theorem supply_rows {L : NNReal} (h : liminf (fun n : ℕ => (F n : ENNReal)/n) atTop = L) :
    ∃ B, Rows Supply B :=
  ⟨⌊7*(8*(L : ℝ)+1)+12⌋₊,fun i _ fam => Nat.le_floor (row_later h i
    ⟨fam.lt,fam.lo,fam.hi,fun p hp => fam.bad p hp,fam.apart⟩)⟩

#print axioms strong_rows
#print axioms other_rows
#print axioms supply_rows
end Kol.Pairs
