import RpPath
import BandJump

/-! split-recovery-path: spacing of early return ages of an actual seed. -/
namespace Kol.Rp
open Kol.OM Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.EndsTest
open Kol.Ages hiding one
open Kol.RO Kol.FC Kol.MR Kol.Pairs Kol.Place Function
open Kol.Band (Clus clusters)
variable {a b c x y i j k q r s t u v w d e m n p L M N B G D : ℕ} {z : ℕ → ℕ}
  {H : ℕ → Prop} {T : ℕ → ℕ → Prop}

/-! ### The argument on timings alone -/

/-- What the spacing argument uses: long high runs, and shifts of high ages by returns. -/
structure Sys (H : ℕ → Prop) (T : ℕ → ℕ → Prop) : Prop where
  pos : ∀ {p k}, T p k → 1 ≤ k
  anti : ∀ {p q k}, q ≤ p → T p k → T q k
  sh : ∀ {p k i}, T p k → i ≤ p → H i → H (i+k)
  run : ∀ n N, ∃ t ≥ N, ∀ i ≤ n, H (t+i)

lemma Sys.pull (S : Sys H T) (h : T p k) (ki : k ≤ i) (ip : i ≤ p+k) (l : ¬ H i) : ¬ H (i-k) :=
  fun g => l (by have := S.sh h (by omega) g; rwa [Nat.sub_add_cancel ki] at this)

/-- A cluster translated back by b and b+e gives one longer cluster. -/
lemma join (c : Clus H G t u) (e1 : 1 ≤ e) (eG : e ≤ G) (be : b+e ≤ t)
    (h1 : ∀ i, t ≤ i → i ≤ u → ¬ H i → ¬ H (i-b))
    (h2 : ∀ i, t ≤ i → i ≤ u → ¬ H i → ¬ H (i-(b+e))) : Clus H G (t-(b+e)) (u-b) := by
  have tu := c.le
  refine ⟨by omega,h2 _ le_rfl tu c.lo,h1 _ tu le_rfl c.hi,fun x hx hx' => ?_⟩
  by_cases g1 : x+(b+e)+G ≤ u+1
  · obtain ⟨y,y1,y2,y3⟩ := c.gap (x+(b+e)) (by omega) g1
    exact ⟨y-(b+e),by omega,by omega,h2 y (by omega) (by omega) y3⟩
  by_cases g2 : t ≤ x+b
  · obtain ⟨y,y1,y2,y3⟩ := c.gap (x+b) g2 (by omega)
    exact ⟨y-b,by omega,by omega,h1 y (by omega) (by omega) y3⟩
  by_cases g3 : t < x+b+G
  · exact ⟨t-b,by omega,by omega,h1 t le_rfl tu c.lo⟩
  · exact ⟨u-(b+e),by omega,by omega,h2 u tu le_rfl c.hi⟩

lemma back (c : Clus H G t u) (kt : k ≤ t) (h : ∀ i, t ≤ i → i ≤ u → ¬ H i → ¬ H (i-k)) :
    Clus H G (t-k) (u-k) := by
  have tu := c.le
  refine ⟨by omega,h _ le_rfl tu c.lo,h _ tu le_rfl c.hi,fun x hx hx' => ?_⟩
  obtain ⟨y,y1,y2,y3⟩ := c.gap (x+k) (by omega) (by omega)
  exact ⟨y-k,by omega,by omega,h y (by omega) (by omega) y3⟩

/-- A cluster no shorter than the ones just before it is preceded by G highs. -/
lemma before (c : Clus H G t u) (mx : ∀ t' < t, t ≤ t'+G → ¬ Clus H G t' u) (hi : i < t)
    (ti : t ≤ i+G) : H i := by
  by_contra l
  have tu := c.le
  refine mx i hi ti ⟨by omega,l,c.hi,fun x hx hx' => ?_⟩
  rcases Nat.eq_or_lt_of_le hx with rfl | g
  · exact ⟨i,le_rfl,by omega,l⟩
  rcases le_or_gt t x with h | h
  · exact c.gap x h hx'
  · exact ⟨t,h.le,by omega,c.lo⟩

/-- Every return at precision t-1 is longer than the span of the cluster. -/
lemma Sys.long (S : Sys H T) (c : Clus H G t u) (tG : G < t)
    (pr : ∀ i < t, t ≤ i+G → H i) (h : T (t-1) k) : u+1 < t+k := by
  by_contra! le
  have k1 := S.pos h
  have high (y : ℕ) (h1 : t+k ≤ y+G) (h2 : y < t+k) : H y := by
    have := S.sh h (i := y-k) (by omega) (pr _ (by omega) (by omega))
    rwa [Nat.sub_add_cancel (by omega)] at this
  rcases le_or_gt (t+G) (t+k) with g | g
  · obtain ⟨y,y1,y2,y3⟩ := c.gap (t+k-G) (by omega) (by omega)
    exact y3 (high y (by omega) (by omega))
  · exact c.lo (high t (by omega) (by omega))

/-- **Spacing** for abstract timings. -/
theorem Sys.spacing (S : Sys H T) (low : ∀ N, ∃ t ≥ N, ¬ H t) (hG : 1 ≤ G) :
    ∃ c, ∀ N, ∃ p ≥ N, ∀ k l, T p k → T p l → k < l → l+c ≤ p → k+G < l := by
  obtain ⟨A,-,cl⟩ := clusters low S.run hG
  refine ⟨A,fun N => ?_⟩
  obtain ⟨t,ht,u,c,mx⟩ := cl (N+A+G+1)
  have tu := c.le
  have pr : ∀ i < t, t ≤ i+G → H i := fun i => before c fun t' h1 h2 c' => by
    have := mx t' u (by omega) h1 c'
    omega
  refine ⟨t-1,by omega,fun k l hk hl kl lp => ?_⟩
  by_contra! g
  have o1 := S.long c (by omega) pr hk
  have o2 := S.long c (by omega) pr hl
  have new := join (b := k) (e := l-k) c (by omega) (by omega) (by omega)
    (fun i i1 i2 => S.pull hk (by omega) (by omega))
    (fun i i1 i2 => by
      rw [show k+(l-k) = l by omega]
      exact S.pull hl (by omega) (by omega))
  have := mx _ _ (by omega) (by omega) new
  omega

/-- Sets with gaps more than G are sparse. -/
lemma sparse (F : Finset ℕ) (m : ℕ) (le : ∀ k ∈ F, k ≤ m) (gap : ∀ k ∈ F, ∀ l ∈ F, k < l → k+G < l) :
    F.card ≤ m/(G+1)+1 := by
  have := Finset.card_le_card_of_injOn (s := F) (t := Finset.range (m/(G+1)+1)) (fun k => k/(G+1))
    (fun k hk => Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le
      (Nat.div_le_div_right (le k (Finset.mem_coe.1 hk))))))
    (fun k hk l hl h => by
      have no {a b : ℕ} (ha : a ∈ F) (hb : b ∈ F) (h : a/(G+1) = b/(G+1)) : ¬ a < b := fun ab => by
        have g := gap a ha b hb ab
        have : a/(G+1)+1 ≤ b/(G+1) := by
          rw [← Nat.add_div_right a (Nat.succ_pos G)]
          exact Nat.div_le_div_right (by omega)
        omega
      have := no (Finset.mem_coe.1 hk) (Finset.mem_coe.1 hl) h
      have := no (Finset.mem_coe.1 hl) (Finset.mem_coe.1 hk) h.symm
      omega)
  rwa [Finset.card_range] at this

open Classical in
/-- Number of members of T(p) in [1,p]. -/
noncomputable def ret (T : ℕ → ℕ → Prop) (p : ℕ) : ℕ := ((Finset.Icc 1 p).filter (T p)).card

/-- **Lower density zero** for abstract timings. -/
theorem Sys.liminf (S : Sys H T) (low : ∀ N, ∃ t ≥ N, ¬ H t) :
    Filter.liminf (fun p => (ret T p:ℝ)/p) Filter.atTop = 0 := by
  classical
  have nn (p : ℕ) : (0:ℝ) ≤ (ret T p:ℝ)/p := by positivity
  have le1 (p : ℕ) : (ret T p:ℝ)/p ≤ 1 := by
    refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
    have : ret T p ≤ p := (Finset.card_filter_le _ _).trans (by simp)
    exact_mod_cast this
  have bd : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop fun p => (ret T p:ℝ)/p :=
    Filter.isBoundedUnder_of ⟨0,nn⟩
  have bu : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop fun p => (ret T p:ℝ)/p :=
    Filter.isBoundedUnder_of ⟨1,le1⟩
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
    (Filter.le_liminf_of_le bu.isCoboundedUnder_ge (Filter.Eventually.of_forall nn))
  rw [zero_add]
  refine Filter.liminf_le_of_frequently_le (Filter.frequently_atTop.2 fun N => ?_) bd
  obtain ⟨G,hG⟩ := exists_nat_gt (2/ε)
  have G0 : (0:ℝ) < G := lt_trans (by positivity) hG
  obtain ⟨c,hc⟩ := S.spacing low (G := G) (by exact_mod_cast G0)
  obtain ⟨M,hM⟩ := exists_nat_gt (2*(c+1)/ε)
  obtain ⟨p,hp,h⟩ := hc (N+M+1)
  refine ⟨p,by omega,?_⟩
  have card : ret T p ≤ p/(G+1)+1+c := by
    have sub : (Finset.Icc 1 p).filter (T p) ⊆
        ((Finset.Icc 1 (p-c)).filter (T p)) ∪ Finset.Ioc (p-c) p := by
      intro k hk
      simp only [Finset.mem_union,Finset.mem_filter,Finset.mem_Icc,Finset.mem_Ioc] at hk ⊢
      rcases le_or_gt k (p-c) with g | g
      · exact Or.inl ⟨⟨hk.1.1,g⟩,hk.2⟩
      · exact Or.inr ⟨g,hk.1.2⟩
    have s1 := sparse (G := G) ((Finset.Icc 1 (p-c)).filter (T p)) p (fun k hk => by
        simp only [Finset.mem_filter,Finset.mem_Icc] at hk; omega) (fun k hk l hl kl => by
        simp only [Finset.mem_filter,Finset.mem_Icc] at hk hl
        exact h k l hk.2 hl.2 kl (by omega))
    have s2 := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    rw [Nat.card_Ioc] at s2
    unfold ret
    omega
  have p0 : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  rw [div_le_iff₀ p0]
  have r1 : (ret T p:ℝ) ≤ (p/(G+1) : ℕ)+1+c := by exact_mod_cast card
  have r2 : ((p/(G+1) : ℕ):ℝ) ≤ p/G := by
    refine Nat.cast_div_le.trans ?_
    push_cast
    exact div_le_div_of_nonneg_left p0.le G0 (by linarith)
  have r3 : (p:ℝ)/G ≤ ε/2*p := by
    rw [div_le_iff₀ G0]
    have := (div_lt_iff₀ hε).1 hG
    nlinarith
  have r4 : (1+c:ℝ) ≤ ε/2*p := by
    have h1 := (div_lt_iff₀ hε).1 hM
    have h2 : (M:ℝ) ≤ p := by exact_mod_cast (show M ≤ p by omega)
    nlinarith
  linarith

/-- **One return** for abstract timings. -/
theorem Sys.one_return (S : Sys H T) (hyp : ∃ P0, ∀ p ≥ P0, ∃ k ≤ p, T p k) (hG : 1 ≤ G) :
    ∃ C, ∀ N, ∃ t ≥ N, t ≤ N+C ∧ ∀ i < G, H (t+i) := by
  classical
  obtain ⟨P0,hyp⟩ := hyp
  have spans : ∃ C, ∀ t u, Clus H G t u → u ≤ t+C := by
    by_contra! no
    obtain ⟨r,hr,h⟩ := S.run G (P0+G+1)
    have ex : ∃ t u, Clus H G t u ∧ t+(r+G) < u := by
      obtain ⟨t,u,c,g⟩ := no (r+G); exact ⟨t,u,c,g⟩
    obtain ⟨u,c,g⟩ := Nat.find_spec ex
    have mn : ∀ t' u', t' < Nat.find ex → Clus H G t' u' → u' ≤ t'+(r+G) := fun t' u' h1 h2 => by
      have := Nat.find_min ex h1
      push Not at this
      exact this u' h2
    generalize Nat.find ex = t at *
    have late : r < t := by
      by_contra! l
      obtain ⟨y,h1,h2,h3⟩ := c.gap r l (by omega)
      have := h (y-r) (by omega)
      rw [Nat.add_sub_of_le h1] at this
      exact h3 this
    have pr : ∀ i < t, t ≤ i+G → H i := fun i => before c fun t' h1 h2 c' => by
      have := mn t' u h1 c'
      omega
    obtain ⟨k,kp,hk⟩ := hyp (t-1) (by omega)
    have := S.long c (by omega) pr hk
    have k1 := S.pos hk
    have := mn (t-k) (u-k) (by omega) (back c (by omega) fun i i1 i2 => S.pull hk (by omega) (by omega))
    omega
  obtain ⟨C,hC⟩ := spans
  refine ⟨C+G+1,fun N => ?_⟩
  have ex : ∃ t, N ≤ t ∧ ∀ i < G, H (t+i) := by
    obtain ⟨t,ht,h⟩ := S.run G N
    exact ⟨t,ht,fun i hi => h i hi.le⟩
  obtain ⟨h1,h2⟩ := Nat.find_spec ex
  have mn : ∀ m, N ≤ m → m < Nat.find ex → ∃ y ≥ m, y < m+G ∧ ¬ H y := fun m m1 m2 => by
    have := Nat.find_min ex m2
    push Not at this
    obtain ⟨i,hi,l⟩ := this m1
    exact ⟨m+i,by omega,by omega,l⟩
  refine ⟨Nat.find ex,h1,?_,h2⟩
  generalize Nat.find ex = t at *
  by_contra! far
  obtain ⟨v,v1,v2,v3⟩ := mn N le_rfl (by omega)
  have last : ¬ H (t-1) := by
    obtain ⟨y,y1,y2,y3⟩ := mn (t-1) (by omega) (by omega)
    rcases Nat.eq_or_lt_of_le y1 with rfl | g
    · exact y3
    · have := h2 (y-t) (by omega)
      rw [Nat.add_sub_of_le (by omega)] at this
      exact (y3 this).elim
  have := hC v (t-1) ⟨by omega,v3,last,fun x hx hx' => mn x (by omega) (by omega)⟩
  omega

/-- s_G(p): the least k in T(p) with another member at distance at most G above it. -/
noncomputable def pair (T : ℕ → ℕ → Prop) (G p : ℕ) := sInf {k | T p k ∧ ∃ d, 1 ≤ d ∧ d ≤ G ∧ T p (k+d)}

/-- Long runs in every T(p). -/
def Runs (T : ℕ → ℕ → Prop) := ∀ p n N, ∃ t ≥ N, ∀ i ≤ n, T p (t+i)

lemma pair_spec (R : Runs T) (hG : 1 ≤ G) (p : ℕ) :
    T p (pair T G p) ∧ ∃ d, 1 ≤ d ∧ d ≤ G ∧ T p (pair T G p+d) := by
  obtain ⟨t,-,h⟩ := R p 1 0
  exact Nat.sInf_mem (s := {k | T p k ∧ ∃ d, 1 ≤ d ∧ d ≤ G ∧ T p (k+d)})
    ⟨t,h 0 (by omega),1,le_rfl,hG,h 1 le_rfl⟩

lemma pair_mono (S : Sys H T) (R : Runs T) (hG : 1 ≤ G) (h : p ≤ q) : pair T G p ≤ pair T G q := by
  obtain ⟨h0,d,d1,d2,h3⟩ := pair_spec R hG q
  exact Nat.sInf_le ⟨S.anti h h0,d,d1,d2,S.anti h h3⟩

/-- No age is a return at every precision. -/
lemma Sys.no_fixed (S : Sys H T) (low : ∀ N, ∃ t ≥ N, ¬ H t) (k : ℕ) : ∃ p, ¬ T p k := by
  by_contra! all
  have k1 := S.pos (all 0)
  obtain ⟨t,-,h⟩ := S.run k 0
  have tail (n : ℕ) : H (t+n) := by
    induction n using Nat.strongRec with
    | ind n ih =>
      rcases Nat.lt_or_ge n k with e | e
      · exact h n e.le
      · have := S.sh (all (t+(n-k))) le_rfl (ih (n-k) (by omega))
        rwa [show t+(n-k)+k = t+n by omega] at this
  obtain ⟨u,hu,l⟩ := low t
  have := tail (u-t)
  rw [Nat.add_sub_of_le hu] at this
  exact l this

/-- The first close pair tends to infinity. -/
theorem Sys.pair_top (S : Sys H T) (R : Runs T) (low : ∀ N, ∃ t ≥ N, ¬ H t) (hG : 1 ≤ G) (N : ℕ) :
    ∃ p0, ∀ p ≥ p0, N < pair T G p := by
  choose f hf using S.no_fixed low
  refine ⟨(Finset.range (N+1)).sup f,fun p hp => ?_⟩
  by_contra! c
  exact hf _ (S.anti ((Finset.le_sup (f := f) (Finset.mem_range.2 (by omega))).trans hp)
    (pair_spec R hG p).1)

/-- **Jumps of the first close pair** for abstract timings. -/
theorem Sys.jumps (S : Sys H T) (R : Runs T) (low : ∀ N, ∃ t ≥ N, ¬ H t) (hG : 1 ≤ G) :
    ∃ A, ∀ N, ∃ p ≥ N, pair T G p+(p+1) ≤ pair T G (p+1)+A := by
  classical
  obtain ⟨A,block,cl⟩ := clusters low S.run hG
  refine ⟨A,fun N => ?_⟩
  obtain ⟨t,ht,u,c,mxc⟩ := cl (A+G+pair T G (N+A+G))
  have top : ∃ p, t-A-G < pair T G p := by
    obtain ⟨p,h⟩ := S.pair_top R low hG (t-A-G)
    exact ⟨p,h p le_rfl⟩
  have big : N+A+G < Nat.find top := by
    by_contra! h
    have := pair_mono S R hG h
    have := Nat.find_spec top
    omega
  obtain ⟨p,hp⟩ : ∃ p, Nat.find top = p+1 := ⟨Nat.find top-1,by omega⟩
  have hi := Nat.find_spec top
  have lo := Nat.find_min top (show p < Nat.find top by omega)
  rw [hp] at hi big
  push Not at lo
  refine ⟨p,by omega,?_⟩
  obtain ⟨a1,-⟩ := pair_spec R hG (p+1)
  obtain ⟨b1,e,e1,e2,b2⟩ := pair_spec R hG p
  have b0 := S.pos b1
  generalize pair T G (p+1) = z at *
  generalize pair T G p = b at *
  have far : u < A+z := by
    by_contra! le
    have high (i : ℕ) (h1 : A+z ≤ i) (h2 : i < A+z+G) : H i := by
      have := S.sh a1 (show i-z ≤ p+1 by omega) (by
        have := block (i-z-A) (by omega)
        rwa [show A+(i-z-A) = i-z by omega] at this)
      rwa [show i-z+z = i by omega] at this
    rcases le_or_gt (A+z) t with h | h
    · exact c.lo (high t h (by omega))
    · rcases Nat.lt_or_ge u (A+z+G) with h' | h'
      · exact c.hi (high u le h')
      · obtain ⟨y,y1,y2,y3⟩ := c.gap (A+z) h.le (by omega)
        exact y3 (high y y1 y2)
  have near : p+b < u := by
    by_contra! le
    have new := join (b := b) (e := e) c e1 e2 (by omega)
      (fun i i1 i2 => S.pull b1 (by omega) (by omega)) (fun i i1 i2 => S.pull b2 (by omega) (by omega))
    have := mxc _ _ (by omega) (by omega) new
    have := c.le
    omega
  omega

/-! ### Return ages of an actual seed -/

/-- T(p): positive ages k at which the image of (x,y] contains a copy of (x,y] agreeing with it in
the first p phase bits. -/
def Rt (x y p k : ℕ) := 1 ≤ k ∧ ∃ c, P^[k] x ≤ c ∧ c+(y-x) ≤ P^[k] y ∧ At p x y c

/-- The seed lies in a band and contains the path site z_B. -/
structure Seed (z : ℕ → ℕ) (B x y : ℕ) : Prop where
  bd : ∃ i, Bd i x y
  lo : x ≤ z B-1
  hi : z B ≤ y

lemma Rt.anti (h : Rt x y p k) (le : q ≤ p) : Rt x y q k := by
  obtain ⟨k1,c,h1,h2,h3⟩ := h
  exact ⟨k1,c,h1,h2,h3.weaken le⟩

/-- The translated image at age i inside the image at age i+k. -/
lemma Rt.image (xy : x ≤ y) (h : Rt x y (r+p) k) (ip : i ≤ p) : ∃ c, P^[i+k] x ≤ c ∧
    c+(P^[i] y-P^[i] x) ≤ P^[i+k] y ∧ At r (P^[i] x) (P^[i] y) c := by
  obtain ⟨-,c,h1,h2,h3⟩ := h
  obtain ⟨g1,g2⟩ := P_it xy (h3.weaken (show r+i ≤ r+p by omega))
  rw [iterate_add_apply,iterate_add_apply]
  exact ⟨_,P_iter_mono i h1,by rw [g2]; exact P_iter_mono i h2,g1⟩

lemma seed_run (hz : Path z) (hs : ∀ b, Suf (z b)) (E : Seed z B x y) (p n N : ℕ) :
    ∃ t ≥ N, ∀ i ≤ n, Rt x y p (t+i) := by
  obtain ⟨n0,h0,f,h1,-,h3⟩ := requests hz hs B [(p,x,y)] (by simpa using E.bd) (n+1) 1 (N+B+1)
  obtain ⟨p1,-,p3,-⟩ := h1 B le_rfl 0 one_pos
  refine ⟨n0-B,by omega,fun i hi => ⟨by omega,?_⟩⟩
  obtain ⟨c,c1,c2,c3⟩ := h3 0 one_pos i (by omega) _ List.mem_cons_self
  refine ⟨c,?_,?_,c3⟩
  · rw [Nat.add_comm (n0-B) i,iterate_add_apply]
    exact (P_iter_mono i ((P_iter_mono _ E.lo).trans p1)).trans c1
  · rw [Nat.add_comm (n0-B) i,iterate_add_apply]
    exact c2.trans (P_iter_mono i (p3.trans (P_iter_mono _ E.hi)))

theorem seed_sys (T : Top s) (hz : Path z) (hs : ∀ b, Suf (z b)) (E : Seed z B x y) :
    Sys (Hi s P P x y) (Rt x y) := by
  obtain ⟨_,bd⟩ := E.bd
  refine ⟨fun h => h.1,fun le h => h.anti le,fun {p k i} h ip g => ?_,fun n N => ?_⟩
  · obtain ⟨c,c1,c2,c3⟩ := Rt.image (r := 0) (p := p) bd.le (by rwa [Nat.zero_add]) ip
    have g : High s (P^[i] x) (P^[i] y) := g
    unfold High at g
    rw [← c3.word] at g
    exact High.mono g c1 (Nat.le_add_right _ _) c2
  · obtain ⟨t,ht,h⟩ := site_runs T hz hs B (n+1) (N+B)
    refine ⟨t-B,by omega,fun i hi => ?_⟩
    exact High.mono (h B le_rfl i (by omega)) (P_iter_mono _ E.lo) (P_iter_mono _ (Nat.sub_le _ _))
      (P_iter_mono _ E.hi)

theorem seed_low (S : Unb) (T : Top s) (E : Seed z B x y) (N : ℕ) : ∃ t ≥ N, ¬ Hi s P P x y t := by
  obtain ⟨_,bd⟩ := E.bd
  exact low_ages S T whole bd N

/-- **Spacing.** -/
theorem spacing (S : Unb) (T : Top s) (hz : Path z) (hs : ∀ b, Suf (z b)) (E : Seed z B x y)
    (hG : 1 ≤ G) : ∃ c, ∀ N, ∃ p ≥ N, ∀ k l, Rt x y p k → Rt x y p l → k < l → l+c ≤ p → k+G < l :=
  (seed_sys T hz hs E).spacing (seed_low S T E) hG

/-- The number of return ages up to p has lower density zero. -/
theorem density_zero (S : Unb) (T : Top s) (hz : Path z) (hs : ∀ b, Suf (z b)) (E : Seed z B x y) :
    Filter.liminf (fun p => (ret (Rt x y) p:ℝ)/p) Filter.atTop = 0 :=
  (seed_sys T hz hs E).liminf (seed_low S T E)

/-- **One return** gives bounded gaps between starts of G consecutive high ages. -/
theorem one_return (T : Top s) (hz : Path z) (hs : ∀ b, Suf (z b)) (E : Seed z B x y)
    (hyp : ∃ P0, ∀ p ≥ P0, ∃ k ≤ p, Rt x y p k) (hG : 1 ≤ G) :
    ∃ C, ∀ N, ∃ t ≥ N, t ≤ N+C ∧ ∀ i < G, Hi s P P x y (t+i) :=
  (seed_sys T hz hs E).one_return hyp hG

/-- (a,b] contains M disjoint intervals, each with every member (q,v,w) of the marked list R. -/
def Visit (M : ℕ) (R : List (ℕ × ℕ × ℕ)) (a b : ℕ) := ∃ f, Pack M a b f ∧ ∀ i < M, ∀ v ∈ R,
  ∃ c, (f i).1 ≤ c ∧ c+(v.2.2-v.2.1) ≤ (f i).2 ∧ At v.1 v.2.1 v.2.2 c

lemma Visit.copy {R : List (ℕ × ℕ × ℕ)} (hR : ∀ v ∈ R, v.1 ≤ q ∧ v.2.1 ≤ v.2.2)
    (h : Visit M R a b) (g : At q a b c) (l : t ≤ c) (r : c+(b-a) ≤ u) : Visit M R t u := by
  obtain ⟨f,h1,h2⟩ := h
  refine ⟨fun i => (c+((f i).1-a),c+((f i).2-a)),fun i hi => ?_,fun i hi v hv => ?_⟩
  · obtain ⟨a1,a2,a3,a4⟩ := h1 i hi
    dsimp only
    refine ⟨by omega,by omega,by omega,fun j hj => ?_⟩
    have := a4 j hj
    omega
  · obtain ⟨a1,a2,a3,a4⟩ := h1 i hi
    obtain ⟨d,d1,d2,d3⟩ := h2 i hi v hv
    obtain ⟨v1,v2⟩ := hR v hv
    dsimp only
    refine ⟨c+(d-a),by omega,by omega,?_⟩
    exact d3.trans ((g.sub (x := d) (z := d+(v.2.2-v.2.1)) (by omega) (by omega) (by omega)).weaken v1)

/-- **One return with slack** gives bounded gaps between starts of G consecutive visits to a
marked list, with any fixed number of disjoint repetitions. -/
theorem list_return (hz : Path z) (hs : ∀ b, Suf (z b)) (E : Seed z B x y)
    (R : List (ℕ × ℕ × ℕ)) (hR : ∀ v ∈ R, ∃ i, Bd i v.2.1 v.2.2) (M : ℕ)
    (hyp : ∀ D, ∃ P0, ∀ p ≥ P0, ∃ k, k+D ≤ p ∧ Rt x y p k) (hG : 1 ≤ G) :
    ∃ C, ∀ N, ∃ t ≥ N, t ≤ N+C ∧ ∀ i < G, Visit M R (P^[t+i] x) (P^[t+i] y) := by
  obtain ⟨_,bd⟩ := E.bd
  obtain ⟨q,hq⟩ : ∃ q, ∀ v ∈ R, v.1 ≤ q := by
    refine ⟨(R.map Prod.fst).sum,fun v hv => List.single_le_sum (fun _ _ => Nat.zero_le _) _
      (List.mem_map_of_mem hv)⟩
  have ok : ∀ v ∈ R, v.1 ≤ q ∧ v.2.1 ≤ v.2.2 := fun v hv =>
    ⟨hq v hv,by obtain ⟨_,h⟩ := hR v hv; exact h.le⟩
  have S : Sys (fun i => Visit M R (P^[i] x) (P^[i] y)) (fun p => Rt x y (q+p)) := by
    refine ⟨fun h => h.1,fun le h => h.anti (by omega),fun {p k i} h ip g => ?_,fun n N => ?_⟩
    · obtain ⟨c,c1,c2,c3⟩ := h.image bd.le ip
      exact g.copy ok c3 c1 c2
    · obtain ⟨n0,h0,f,h1,h2,h3⟩ := requests hz hs B R hR (n+1) M (N+B)
      refine ⟨n0-B,by omega,fun i hi => ⟨fun r => (P^[i] (f r).1,P^[i] (f r).2),fun r hr => ?_,
        fun r hr v hv => h3 r hr i (by omega) v hv⟩⟩
      obtain ⟨p1,p2,p3,-⟩ := h1 B le_rfl r hr
      dsimp only
      rw [Nat.add_comm (n0-B) i,iterate_add_apply,iterate_add_apply]
      exact ⟨P_iter_mono i ((P_iter_mono _ E.lo).trans p1),RO.P_strictMono.iterate i p2,
        P_iter_mono i (p3.trans (P_iter_mono _ E.hi)),fun r' hr' => h2 i r hr r' hr'⟩
  refine S.one_return ?_ hG
  obtain ⟨P0,h⟩ := hyp q
  refine ⟨P0,fun p hp => ?_⟩
  obtain ⟨k,k1,k2⟩ := h (q+p) (by omega)
  exact ⟨k,by omega,k2⟩

/-- The first close pair is finite, tends to infinity and jumps by p-O(1) infinitely often. -/
theorem seed_jumps (S : Unb) (T : Top s) (hz : Path z) (hs : ∀ b, Suf (z b)) (E : Seed z B x y)
    (hG : 1 ≤ G) :
    (∀ p, Rt x y p (pair (Rt x y) G p) ∧ ∃ d, 1 ≤ d ∧ d ≤ G ∧ Rt x y p (pair (Rt x y) G p+d)) ∧
    (∀ N, ∃ p0, ∀ p ≥ p0, N < pair (Rt x y) G p) ∧
    ∃ A, ∀ N, ∃ p ≥ N, pair (Rt x y) G p+(p+1) ≤ pair (Rt x y) G (p+1)+A := by
  have Y := seed_sys T hz hs E
  have R : Runs (Rt x y) := seed_run hz hs E
  exact ⟨pair_spec R hG,Y.pair_top R (seed_low S T E) hG,Y.jumps R (seed_low S T E) hG⟩

/-- A single site of the path at depth at least two is such a seed. -/
theorem site_seed (hz : Path z) (B2 : 2 ≤ B) : Seed z B (z B-1) (z B) :=
  ⟨⟨B,hz.bd B2⟩,le_rfl,le_rfl⟩

/-! ### Control -/

/-- High except at the ages 2^j-1, j≥1. -/
def Ctl (n : ℕ) := ¬ ∃ j ≥ 1, n+1 = 2^j

/-- **Timing control**: shifts with growing slack exist despite infinitely many low ages. -/
theorem control : (∀ N, ∃ t ≥ N, ¬ Ctl t) ∧
    ∀ D, ∃ P0, ∀ p ≥ P0, ∃ k ≥ 1, k+D ≤ p ∧ ∀ i ≤ p, Ctl i → Ctl (i+k) := by
  constructor
  · intro N
    have := Nat.lt_two_pow_self (n := N+1)
    refine ⟨2^(N+1)-1,by omega,fun h => h ⟨N+1,by omega,by omega⟩⟩
  · intro D
    refine ⟨3*D+10,fun p hp => ?_⟩
    have ex : ∃ m, p+2 ≤ 3*2^m := ⟨p+2,by have := Nat.lt_two_pow_self (n := p+2); omega⟩
    have h1 := Nat.find_spec ex
    obtain ⟨m,hm⟩ : ∃ m, Nat.find ex = m+1 := by
      refine ⟨Nat.find ex-1,?_⟩
      have : Nat.find ex ≠ 0 := fun e => by rw [e] at h1; omega
      omega
    have h2 := Nat.find_min ex (show m < Nat.find ex by omega)
    rw [hm] at h1
    have e := Nat.pow_succ (n := 2) (m := m)
    refine ⟨2^(m+1),by omega,by omega,fun i hi g => ?_⟩
    rintro ⟨j,-,hj⟩
    have j1 : m+1 < j := (Nat.pow_lt_pow_iff_right (show 1 < 2 by omega)).1 (by omega)
    have j2 : j < m+3 := (Nat.pow_lt_pow_iff_right (show 1 < 2 by omega)).1 (by
      rw [show m+3 = m+1+1+1 by omega,Nat.pow_succ,Nat.pow_succ]; omega)
    obtain rfl : j = m+1+1 := by omega
    rw [Nat.pow_succ] at hj
    exact g ⟨m+1,by omega,by omega⟩

end Kol.Rp
