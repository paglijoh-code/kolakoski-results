import BandOrbit

/-! Positive-shift transitivity against consecutive occupied ages
(results/returns/occupied-ages, second part). -/
namespace Kol.Band
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.Strips (Split)
open Filter
variable {a b d c g h i j l m n p q r s t u v w x y z D E F N : ℕ}

/-- Cut 3 has no later match at some finite precision. -/
def Cut3 := ∃ p, ∀ y > 3, phs p y ≠ phs p 3

/-- An exact copy of the seed at `y` inside band `i`. -/
def Ex (a d i y : ℕ) := ∀ p, Pl a d p i y

lemma Pl.fit (h : Pl a d p i y) (f : Fit a d p i n D) : Pl a d p n (y+D) := by
  have h1 := f.lo
  have h2 := f.hi
  have h3 := h.lo
  have h4 := h.hi
  have s := f.sh.inner h.lo (Nat.le_add_right y d) h.hi
  refine ⟨by omega,by omega,?_,?_⟩
  · rw [h.word,s.word,show y+d+D = y+D+d by omega]
  · rw [h.bits,s.bits]

lemma Ex.fit (h : Ex a d i y) (f : ∀ q, Fit a d q i n D) : Ex a d n (y+D) :=
  fun p => (h p).fit (f p)

lemma Ex.move (ha : 3 ≤ a) (h : Ex a d j y) (i : ℕ) :
    ∃ D, L a i+D = left^[i] y ∧ ∀ q, Fit a d q i (i+j) D := by
  obtain ⟨D,_,l,_⟩ := place (q := 0) (i := i) ha (h _)
  refine ⟨D,l,fun q => ?_⟩
  obtain ⟨D',s,l',r1,r2⟩ := place (q := q) (i := i) ha (h _)
  obtain rfl : D = D' := by omega
  exact ⟨s,r1,r2⟩

/-! ### Growth of distances -/

lemma step (hy : 1 ≤ y) (h : y ≤ z) : left y+(z-y) ≤ left z := by
  have := SQ.P_add_ge h
  have := le_P y
  change P y-1+(z-y) ≤ P z-1
  omega

lemma step2 (hy : 3 ≤ y) (h : y+2 ≤ z) : left (left y)+(z-y)+1 ≤ left (left z) := by
  have e := expand (show y ≤ z by omega)
  have e1 := le_P y
  have s0 := step (show 1 ≤ y by omega) (show y ≤ z by omega)
  have l1 : left y = P y-1 := rfl
  have l2 : left z = P z-1 := rfl
  by_cases c : z-y+1 ≤ P z-P y
  · have := step (show 1 ≤ left y by omega) (show left y ≤ left z by omega)
    omega
  · have : z = y+2 := by omega
    subst this
    have p1 := P_succ y
    have p2 := P_succ (y+1)
    rw [show y+1+1 = y+2 from rfl] at p2
    have v1 : ∀ b, 1 ≤ val b := by decide
    have := v1 (k y)
    have := v1 (k (y+1))
    have k1 := k_P y
    have k2 : k (P y-1) = !y.bodd := SQ.k_pred_P (by omega)
    have q1 := P_succ (P y-1)
    have q2 := P_succ (P y)
    rw [show P y-1+1 = P y by omega,k2] at q1
    rw [k1] at q2
    have e2 : left (y+2) = P y+1 := by
      change P (y+2)-1 = _
      omega
    rw [e2,l1]
    change P (P y-1)-1+(y+2-y)+1 ≤ P (P y+1)-1
    have t1 : val false = 1 := by decide
    have t2 : val true = 2 := by decide
    have total : P (P y+1) = P (P y-1)+3 := by
      cases hb : y.bodd
      · rw [hb,Bool.not_false,t2] at q1
        rw [hb,t1] at q2
        omega
      · rw [hb,Bool.not_true,t1] at q1
        rw [hb,t2] at q2
        omega
    rw [total,Nat.add_sub_cancel_left]
    have := le_P (P y-1)
    omega

lemma wide (hy : 3 ≤ y) (h : y+2 ≤ z) (m : ℕ) : left^[2*m] y+m+2 ≤ left^[2*m] z := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+1+1 by omega]
    simp only [Function.iterate_succ_apply']
    have b := LL hy (2*m)
    change y+2*m ≤ left^[2*m] y at b
    have := step2 (show 3 ≤ left^[2*m] y by omega)
      (show left^[2*m] y+2 ≤ left^[2*m] z by omega)
    omega

/-- A clearance of six is kept by padding. -/
lemma clear (h : u+6 ≤ v) (n : ℕ) : right^[n] u+6 ≤ left^[n] v := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    have := expand (show right^[n] u ≤ left^[n] v by omega)
    change P (right^[n] u)+1+6 ≤ P (left^[n] v)-1
    omega

lemma P_shift (w : seg x z = seg (x+D) (z+D)) (l : x ≤ u) (h : u ≤ z) :
    P (u+D)+P x = P u+P (x+D) := by
  induction u, l using Nat.le_induction with
  | base => omega
  | succ u l ih =>
    have e := ((⟨w,rfl⟩ : Sh 0 x z D).inner l (Nat.le_succ u) h).word
    rw [show u+1+D = u+D+1 by omega,seg_single,seg_single] at e
    have e := (List.cons.inj e).1
    have := ih (by omega)
    rw [show u+1+D = u+D+1 by omega,P_succ,P_succ,← e]
    omega

/-! ### Orbits of constant parity -/

lemma orbit {f : ℕ → ℕ} {b : Bool} (f4 : ∀ n, 4 ≤ f n) (st : ∀ n, P (f n) = f (n+1))
    (pr : ∀ n, (f n).bodd = b) : ¬ Cut3 := by
  rintro ⟨p,hp⟩
  have mk (m : ℕ) : ∀ n, phs m (f n) = List.replicate m b := by
    induction m with
    | zero => exact fun _ => rfl
    | succ m ih => exact fun n => by rw [phs_succ,pr,st,ih,List.replicate_succ]
  have k0 (n : ℕ) : k (f (n+1)) = b := by rw [← st,k_P,pr]
  have ps (n : ℕ) := P_succ (f (n+1))
  cases b
  · have c0 (m : ℕ) : phs m 0 = List.replicate m false := by
      induction m with
      | zero => rfl
      | succ m ih => rw [phs_succ,show P 0 = 0 by decide,ih]; rfl
    have k1 (n : ℕ) : k (f (n+2)+1) = true := by
      have := ps n
      rw [k0,st] at this
      change P (f (n+1)+1) = f (n+2)+1 at this
      rw [← this,k_P,Nat.bodd_succ,pr]; rfl
    have k2 : k (f 3+2) = true := by
      have h1 := ps 1
      rw [k0,st] at h1
      have h2 := P_succ (f 2+1)
      rw [k1 0] at h2
      change P (f 2+1) = f 3+1 at h1
      change P (f 2+2) = P (f 2+1)+2 at h2
      have h3 : k (P (f 2+2)-1) = !(f 2+2).bodd := SQ.k_pred_P (by omega)
      rw [show P (f 2+2)-1 = f 3+2 by omega,Nat.bodd_succ,Nat.bodd_succ,pr] at h3
      exact h3
    have w : seg 0 3 = seg (0+f 3) (3+f 3) := by
      have e0 := k0 2
      have e1 := k1 1
      rw [Nat.zero_add,seg_cons (show f 3 < 3+f 3 by omega),
        seg_cons (show f 3+1 < 3+f 3 by omega),seg_cons (show f 3+1+1 < 3+f 3 by omega),
        show f 3+1+1+1 = 3+f 3 by omega,seg_self,e0,e1,k2]
      decide
    have := (cross w (Nat.zero_le 3) le_rfl p).mp (by rw [c0,Nat.zero_add,mk])
    exact hp (3+f 3) (by have := f4 3; omega) this.symm
  · have c1 (m : ℕ) : phs m 1 = List.replicate m true := by
      induction m with
      | zero => rfl
      | succ m ih => rw [phs_succ,show P 1 = 1 by decide,ih]; rfl
    have k1 : k (f 2+1) = true := by
      have h1 := ps 0
      rw [k0,st] at h1
      change P (f 1+1) = f 2+2 at h1
      have h3 : k (P (f 1+1)-1) = !(f 1+1).bodd := SQ.k_pred_P (by omega)
      rw [show P (f 1+1)-1 = f 2+1 by omega,Nat.bodd_succ,pr] at h3
      exact h3
    have f2 := f4 2
    have w : seg 1 3 = seg (1+(f 2-1)) (3+(f 2-1)) := by
      rw [show 1+(f 2-1) = f 2 by omega,show 3+(f 2-1) = f 2+2 by omega,
        seg_cons (show f 2 < f 2+2 by omega),seg_single,k0 1,k1]
      decide
    have := (cross w (by omega) le_rfl p).mp (by
      rw [c1,show 1+(f 2-1) = f 2 by omega,mk])
    exact hp (3+(f 2-1)) (by omega) this.symm

lemma hit {G : ℕ → ℤ} (h0 : G 0 < 0) (h1 : 0 ≤ G m) (st : ∀ t, G (t+1) ≤ G t+1) :
    ∃ t ≤ m, G t = 0 := by
  classical
  have ex : ∃ t, 0 ≤ G t := ⟨m,h1⟩
  have h := Nat.find_spec ex
  have le := Nat.find_min' ex h1
  refine ⟨_,le,?_⟩
  have p : Nat.find ex ≠ 0 := fun e => by rw [e] at h; omega
  obtain ⟨s,hs⟩ := Nat.exists_eq_succ_of_ne_zero p
  have := Nat.find_min ex (show s < Nat.find ex by omega)
  have := st s
  rw [hs] at h ⊢
  change 0 ≤ G (s+1) at h
  change G (s+1) = 0
  omega

/-- One exact start in every late band contradicts the exclusion at cut 3. -/
lemma isolated (C : Chain a d) (uni : ∀ i y z, Ex a d i y → Ex a d i z → y = z)
    (ages : ∀ n ≥ N, ∃ y, Ex a d n y) : ¬ Cut3 := by
  have ha : 3 ≤ a := by have := C.lo; omega
  have hd := C.wd
  choose! f hf using ages
  have no (n u : ℕ) (h : Ex a d n u) (h' : Ex a d (n+1) u) : False := by
    have eq (m : ℕ) (hm : m ≥ N) : f (m+n) = f (m+n+1) := by
      obtain ⟨D,e,k1⟩ := h.move ha m
      obtain ⟨D',e',k2⟩ := h'.move ha m
      obtain rfl : D = D' := by omega
      have h1 := (hf m hm).fit k1
      have h2 := (hf m hm).fit k2
      rw [uni _ _ _ (hf (m+n) (by omega)) h1]
      exact uni _ _ _ h2 (hf (m+n+1) (by omega))
    have all (j : ℕ) : f (N+n+j) = f (N+n) := by
      induction j with
      | zero => rfl
      | succ j ih =>
        have := eq (N+j) (by omega)
        rw [show N+n+(j+1) = N+j+n+1 by omega,← this,show N+j+n = N+n+j by omega,ih]
    have h1 := (hf (N+n+(f (N+n)+1)) (by omega) 0).lo
    have h2 := LL ha (N+n+(f (N+n)+1))
    rw [all] at h1
    omega
  have shift (n h : ℕ) (hn : N ≤ n) (hh : N ≤ h) : ∃ D D', f (n+h) = f n+D ∧
      f (n+1+h) = f (n+1)+D' ∧ ∀ u, L a n ≤ u → u ≤ R a d n → P (u+D) = P u+D' := by
    obtain ⟨D,e,k1⟩ := (hf h hh).move ha n
    obtain ⟨D',e',k2⟩ := (hf h hh).move ha (n+1)
    refine ⟨D,D',uni _ _ _ (hf _ (by omega)) ((hf n hn).fit k1),
      uni _ _ _ (hf _ (by omega)) ((hf (n+1) (by omega)).fit k2),fun u l r => ?_⟩
    have s := P_shift (k1 0).sh.word l r
    have e1 : L a (n+1) = P (L a n)-1 := Function.iterate_succ_apply' left n a
    rw [Function.iterate_succ_apply',← e,e1] at e'
    change P (L a n)-1+D' = P (L a n+D)-1 at e'
    have := le_P (L a n)
    have := LL ha n
    have := P_mono (Nat.le_add_right (L a n) D)
    omega
  let c (n : ℕ) : ℤ := P (f n)-f (n+1)
  have cs (n h : ℕ) (hn : N ≤ n) (hh : N ≤ h) : c (n+h) = c n := by
    obtain ⟨D,D',e,e',s⟩ := shift n h hn hh
    have := s (f n) (hf n hn 0).lo ((Nat.le_add_right _ _).trans (hf n hn 0).hi)
    change (P (f (n+h)):ℤ)-f (n+h+1) = P (f n)-f (n+1)
    rw [show n+h+1 = n+1+h by omega,e,e',this]
    push_cast; ring
  have cc (n : ℕ) (hn : N ≤ n) : c n = c N := by
    rw [← cs n N hn le_rfl,Nat.add_comm,cs N n le_rfl hn]
  let r := 3*((c N).natAbs+1)
  obtain ⟨M,hM⟩ := C.grow (r+1)
  have lo (n : ℕ) (hn : N+M+1 ≤ n) : L a n+r ≤ f n := by
    obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
    have h1 := hM m (by omega)
    by_contra! c
    have e := hf (m+1) (by omega)
    refine no m _ (fun p => ⟨?_,?_,(e p).word,(e p).bits⟩) e
    · exact (Llt ha (Nat.lt_succ_self m)).le.trans (e p).lo
    · omega
  have hi (n : ℕ) (hn : N+M+1 ≤ n) : f n+r ≤ R a d n := by
    have h1 := hM n (by omega)
    by_contra! c
    have e := hf n (by omega)
    refine no n _ e fun p => ⟨?_,?_,(e p).word,(e p).bits⟩
    · omega
    · have := (e p).hi
      have : R a d n ≤ R a d (n+1) := Rmono a d (Nat.le_succ n)
      omega
  let G (n t : ℕ) : ℤ := P (f n-r+t)-(f (n+1)-r+t)
  have gs (n h t : ℕ) (hn : N+M+1 ≤ n) (hh : N ≤ h) (ht : t ≤ 2*r) : G (n+h) t = G n t := by
    obtain ⟨D,D',e,e',s⟩ := shift n h (by omega) hh
    have h1 := lo n hn
    have h2 := hi n hn
    have := s (f n-r+t) (by omega) (by omega)
    change (P (f (n+h)-r+t):ℤ)-(f (n+h+1)-r+t) = P (f n-r+t)-(f (n+1)-r+t)
    rw [show n+h+1 = n+1+h by omega,e,e',show f n+D-r+t = f n-r+t+D by omega,this]
    push_cast; ring
  let B := N+M+1
  have gg (n t : ℕ) (hn : B ≤ n) (ht : t ≤ 2*r) : G n t = G B t := by
    rw [← gs n B t hn (by omega) ht,Nat.add_comm,gs B n t le_rfl (by omega) ht]
  have cB := cc B (by omega)
  change (P (f B):ℤ)-f (B+1) = c N at cB
  have lB := lo B le_rfl
  obtain ⟨t,ht,h0⟩ : ∃ t ≤ 2*r, G B t = 0 := by
    apply hit
    · have := expand (show f B-r ≤ f B by omega)
      change (P (f B-r+0):ℤ)-(f (B+1)-r+(0:ℕ)) < 0
      rw [Nat.add_zero]
      omega
    · have := expand (show f B ≤ f B-r+2*r by omega)
      change 0 ≤ (P (f B-r+2*r):ℤ)-(f (B+1)-r+(2*r:ℕ))
      omega
    · intro t
      have := P_succ (f B-r+t)
      have v2 : ∀ b, val b ≤ 2 := by decide
      have := v2 (k (f B-r+t))
      change (P (f B-r+(t+1)):ℤ)-(f (B+1)-r+(t+1:ℕ)) ≤ P (f B-r+t)-(f (B+1)-r+t)+1
      rw [← Nat.add_assoc]
      omega
  refine orbit (f := fun n => f (B+n)-r+t) (b := (a.bodd ^^ r.bodd) ^^ t.bodd)
    (fun n => ?_) (fun n => ?_) (fun n => ?_)
  · have := lo (B+n) (by omega)
    have := LL ha (B+n)
    omega
  · have h1 := gg (B+n) t (by omega) ht
    rw [h0] at h1
    change (P (f (B+n)-r+t):ℤ)-(f (B+n+1)-r+t) = 0 at h1
    have := lo (B+n+1) (by omega)
    change P (f (B+n)-r+t) = f (B+n+1)-r+t
    omega
  · have h1 := lo (B+n) (by omega)
    have h2 := (hf (B+n) (by omega) 1).bits
    have h3 : a.bodd = (f (B+n)).bodd := by
      rw [phs_succ,phs_succ] at h2
      exact (List.cons.inj h2).1
    have h4 : (f (B+n)-r+r).bodd = a.bodd := by rw [Nat.sub_add_cancel (by omega),h3]
    rw [Nat.bodd_add] at h4
    change (f (B+n)-r+t).bodd = _
    rw [Nat.bodd_add,← h4]
    cases (f (B+n)-r).bodd <;> cases r.bodd <;> cases t.bodd <;> rfl

/-! ### Separated copies -/

lemma nine {f : Fin 9 → ℕ} (inj : Function.Injective f) : ∃ i j, f i+8 ≤ f j := by
  obtain ⟨i,hi⟩ := Finite.exists_min f
  by_contra! c
  have := Finset.card_le_card_of_injOn (s := Finset.univ) (t := Finset.Ico (f i) (f i+8)) f
    (fun j _ => by
      have h1 := hi j
      have h2 := c i j
      simpa using ⟨h1,h2⟩) inj.injOn
  simp at this

/-- Two copies of the seed in one band, at least eight apart. -/
theorem separated (K : Cons a d) (C : Chain a d) (A : Cut3) (h : ℕ) :
    ∃ n y z, Pl a d h n y ∧ Pl a d h n z ∧ y+8 ≤ z := by
  have ha : 3 ≤ a := by have := C.lo; omega
  by_cases unb : ∀ N, ∃ t ≥ N, Ht a d t
  · obtain ⟨M,hM⟩ := cover ha C.grow d
    obtain ⟨T,hT⟩ := split_late a M
    obtain ⟨φ,mono,hφ⟩ := extraction_of_frequently_atTop (frequently_atTop.mpr unb)
    have big (n : ℕ) : n ≤ φ n := mono.le_apply
    have ch (j : Fin 9) : ∃ i y, Pl a d (φ (T+h+j)) i y ∧ Split a y (φ (T+h+j)) := by
      obtain ⟨D,_,w,sp⟩ := hφ (T+h+j)
      have := big (T+h+j)
      obtain ⟨i,l,r⟩ := hM (a+D) ((hT _ (by omega) D sp).trans (Nat.le_add_left _ _))
      exact ⟨i,a+D,⟨l,r,by rw [w,show a+d+D = a+D+d by omega],sp.1⟩,sp⟩
    choose i y hy sp using ch
    obtain ⟨n,_,ft⟩ := K.list C (φ (T+h+8)+1) 0 (List.ofFn i)
    have ch (j : Fin 9) := ft (i j) (List.mem_ofFn.mpr ⟨j,rfl⟩)
    choose D hD using ch
    have le (j : Fin 9) : φ (T+h+j) ≤ φ (T+h+8) := mono.monotone (by have := j.2; omega)
    have sp' (j : Fin 9) : Split a (y j+D j) (φ (T+h+j)) := by
      have s := ((hD j).sh.inner (hy j).lo (Nat.le_add_right _ d) (hy j).hi).bits
      have := le j
      refine ⟨(sp j).1.trans (truncBits (by omega) s),fun e => (sp j).2 ?_⟩
      exact e.trans (truncBits (by omega) s).symm
    obtain ⟨u,v,uv⟩ := nine (f := fun j => y j+D j) fun u v e => by
      have h1 := sp' u
      have h2 := sp' v
      dsimp only at e
      rw [← e] at h2
      have := mono.injective (split_unique h1 h2)
      exact Fin.ext (by omega)
    have pl (j : Fin 9) : Pl a d h n (y j+D j) := by
      have := big (T+h+j)
      have := le j
      have h1 := hy j
      exact Pl.fit ⟨h1.lo,h1.hi,h1.word,truncBits (by omega) h1.bits⟩ ((hD j).down (by omega))
    exact ⟨n,_,_,pl u,pl v,uv⟩
  · push Not at unb
    obtain ⟨M,hM⟩ := unb
    obtain ⟨all,-⟩ := bounded C hM
    have ex (i y : ℕ) (e : Pl a d M i y) : Ex a d i y := fun p => ⟨e.lo,e.hi,e.word,all i y e p⟩
    let S (i : ℕ) := ∃ y, Ex a d i y
    have add {i j : ℕ} (h1 : S i) (h2 : S j) : S (i+j) := by
      obtain ⟨y,h1⟩ := h1
      obtain ⟨z,h2⟩ := h2
      obtain ⟨D,_,f⟩ := h2.move ha i
      exact ⟨_,h1.fit f⟩
    have mul {i : ℕ} (h1 : S i) (m : ℕ) : S (m*i) := by
      induction m with
      | zero => rw [Nat.zero_mul]; exact ⟨a,fun _ => ⟨le_rfl,le_rfl,rfl,rfl⟩⟩
      | succ m ih => rw [Nat.succ_mul]; exact add ih h1
    obtain ⟨e,⟨y1,h1⟩,⟨y2,h2⟩⟩ := K M
    have cof (n : ℕ) (hn : e*e ≤ n) : S n := by
      rcases Nat.eq_zero_or_pos e with rfl | e0
      · have := mul ⟨y2,ex _ _ h2⟩ n
        rwa [Nat.zero_add,Nat.mul_one] at this
      · have q := Nat.div_add_mod n e
        have lt := Nat.mod_lt n e0
        have le : e ≤ n/e := (Nat.le_div_iff_mul_le e0).mpr hn
        have := add (mul ⟨y1,ex _ _ h1⟩ (n/e-n%e)) (mul ⟨y2,ex _ _ h2⟩ (n%e))
        rwa [Nat.mul_succ,← Nat.add_assoc,← Nat.add_mul,Nat.sub_add_cancel (by omega),
          Nat.mul_comm,q] at this
    by_cases two : ∃ i y z, Ex a d i y ∧ Ex a d i z ∧ y < z
    · obtain ⟨i,y,z,hy,hz,yz⟩ := two
      have y3 : 3 ≤ y := ((Nat.le_add_right a i).trans (LL ha i)).trans (hy 0).lo |> ha.trans
      have par : y.bodd = z.bodd := by
        have := (hy 1).bits.symm.trans (hz 1).bits
        rw [phs_succ,phs_succ] at this
        exact (List.cons.inj this).1
      have y2 : y+2 ≤ z := by
        rcases Nat.lt_or_ge (y+1) z with c | c
        · exact c
        · obtain rfl : z = y+1 := by omega
          rw [Nat.bodd_succ] at par
          cases y.bodd <;> simp at par
      obtain ⟨w,hw⟩ := cof (2*(e*e+6)) (by omega)
      obtain ⟨D,l1,f1⟩ := hy.move ha (2*(e*e+6))
      obtain ⟨E,l2,f2⟩ := hz.move ha (2*(e*e+6))
      have := wide y3 y2 (e*e+6)
      exact ⟨_,_,_,hw.fit f1 h,hw.fit f2 h,by omega⟩
    · refine (isolated C (fun i y z hy hz => ?_) cof A).elim
      push Not at two
      exact le_antisymm (two i z y hz hy) (two i y z hy hz)

/-! ### Ordered placement -/

lemma place' (ha : 3 ≤ a) (h : Pl a d (q+i) j y) : ∃ D, Fit a d q i (i+j) D ∧
    L a i+D = left^[i] y ∧ R a d i+D = right^[i] (y+d) := by
  obtain ⟨D,s,l,r1,r2⟩ := place ha h
  refine ⟨D,⟨s,r1,r2⟩,l,?_⟩
  have ay : a ≤ y := (LL ha j).trans h.lo |> (Nat.le_add_right _ _).trans
  rcases Nat.eq_or_lt_of_le ay with rfl | lt
  · obtain rfl : D = 0 := by change left^[i] a+D = _ at l; omega
    rfl
  obtain ⟨D',_,r,l'⟩ := lift ha (Nat.le_add_right a d)
    (⟨by omega,by
      rw [show a+(y-a) = y by omega,show a+d+(y-a) = y+d by omega]; exact h.word,by
      rw [show a+(y-a) = y by omega]; exact h.bits⟩ : Shift (q+i) a (a+d) (y-a))
  have l' := l' a le_rfl (Nat.le_add_right a d)
  rw [show a+(y-a) = y by omega] at l'
  rw [show a+d+(y-a) = y+d by omega] at r
  obtain rfl : D = D' := by change left^[i] a+D = _ at l; omega
  exact r

/-- Two bands in the prescribed order, without overlap, in one band. -/
theorem ordered (K : Cons a d) (C : Chain a d) (A : Cut3) (q i j : ℕ) :
    ∃ n D E, Fit a d q i n D ∧ Fit a d q j n E ∧ R a d i+D ≤ L a j+E := by
  have ha : 3 ≤ a := by have := C.lo; omega
  have hd := C.wd
  obtain ⟨n,_,f⟩ := K.list C q 0 [i,j]
  obtain ⟨D,f1⟩ := f i (by simp)
  obtain ⟨E,f2⟩ := f j (by simp)
  obtain ⟨m,y,z,hy,hz,yz⟩ := separated K C A (q+n)
  obtain ⟨F,g1,_,r⟩ := place' ha hy
  obtain ⟨F',g2,l,_⟩ := place' ha hz
  have := clear (show y+d+6 ≤ z by omega) n
  have := f1.hi
  have := f2.lo
  exact ⟨_,_,_,f1.trans g1,f2.trans g2,by omega⟩

/-- Any finite list of bands in the prescribed order, without overlaps, in one
band, keeping any number of mark bits. -/
theorem ordered_list (K : Cons a d) (C : Chain a d) (A : Cut3) (q : ℕ) (e : ℕ → ℕ) (m : ℕ) :
    ∃ n, ∃ D : ℕ → ℕ, (∀ s < m, Fit a d q (e s) n (D s)) ∧
      ∀ s, s+1 < m → R a d (e s)+D s ≤ L a (e (s+1))+D (s+1) := by
  induction m with
  | zero => exact ⟨0,fun _ => 0,by simp,by simp⟩
  | succ m ih =>
    obtain ⟨n,D,h1,h2⟩ := ih
    obtain ⟨n',E,E',f1,f2,o⟩ := ordered K C A q n (e m)
    refine ⟨n',fun s => if s < m then D s+E else E',fun s hs => ?_,fun s hs => ?_⟩
    · dsimp only
      by_cases c : s < m
      · rw [ite_eq_left c]; exact (h1 s c).trans f1
      · rw [ite_eq_right c]; obtain rfl : s = m := by omega
        exact f2
    · dsimp only
      rw [ite_eq_left (show s < m by omega)]
      by_cases c : s+1 < m
      · rw [ite_eq_left c]; have := h2 s c; omega
      · rw [ite_eq_right c]; obtain rfl : s+1 = m := by omega
        have := (h1 s (by omega)).hi
        omega

/-! ### Transitivity -/

/-- Any two recurrent words occur in order, without overlap, in a recurrent word. -/
def Joins := ∀ V W, Rec V → Rec W → ∃ U, Rec (V++U++W)

/-- Topological transitivity of `XR` for positive shifts. -/
def PosTrans := ∀ U V : Set (ℤ → Bool), IsOpen U → IsOpen V → (U ∩ XR).Nonempty →
  (V ∩ XR).Nonempty → ∃ n : ℤ, 0 < n ∧ ∃ x ∈ XR, x ∈ U ∧ TT.zsh n x ∈ V

lemma XR_shift (m : ℤ) (x : ℤ → Bool) : TT.zsh m x ∈ XR ↔ x ∈ XR :=
  OM.inv_all (FS.pt_inv Rec) m x

lemma three_parts {x : ℤ → Bool} {V U W : List Bool}
    (h : TT.wd x 0 (V++U++W).length = V++U++W) : TT.wd x 0 V.length = V ∧
      TT.wd x (V.length+U.length) W.length = W := by
  rw [List.length_append,List.length_append,TT.wd_add,TT.wd_add] at h
  have h1 := List.append_inj h (by simp)
  refine ⟨(List.append_inj h1.1 (by simp)).1,?_⟩
  have h2 := h1.2
  rwa [show (0:ℤ)+((V.length+U.length:ℕ):ℤ) = V.length+U.length by push_cast; ring] at h2

theorem posTrans_iff (C : Chain a d) : PosTrans ↔ Joins := by
  constructor
  · intro T V W hV hW
    obtain ⟨x,hx,ex⟩ := rec_point C hV
    obtain ⟨y,hy,ey⟩ := rec_point C hW
    obtain ⟨n,n0,z,hz,zV,zW⟩ := T {x | TT.wd x 0 V.length = V}
      {x | TT.wd x V.length W.length = W} (FG.isClopen_wd _ _ fun w => w = V).isOpen
      (FG.isClopen_wd _ _ fun w => w = W).isOpen ⟨x,ex,hx⟩
      ⟨TT.zsh (-V.length) y,by
        change TT.wd (TT.zsh _ y) _ _ = _
        rw [TT.wd_zsh,add_neg_cancel]; exact ey,(XR_shift _ y).mpr hy⟩
    change TT.wd z 0 V.length = V at zV
    change TT.wd (TT.zsh n z) V.length W.length = W at zW
    rw [TT.wd_zsh] at zW
    refine ⟨TT.wd z V.length n.toNat,?_⟩
    have := hz 0 (V.length+n.toNat+W.length)
    rw [TT.wd_add,TT.wd_add,zV,zero_add,zero_add,
      show ((V.length+n.toNat:ℕ):ℤ) = V.length+n by omega,zW] at this
    exact this
  · intro J U V oU oV ⟨x,xU,hx⟩ ⟨y,yV,hy⟩
    obtain ⟨m,hm⟩ := OM.exists_cylinder (oU.mem_nhds xU)
    obtain ⟨n,hn⟩ := OM.exists_cylinder (oV.mem_nhds yV)
    obtain ⟨M,hM⟩ := J _ _ (hx (-(m+1:ℕ)) (2*(m+1))) (hy (-(n+1:ℕ)) (2*(n+1)))
    obtain ⟨z,hz,e⟩ := rec_point C hM
    obtain ⟨e1,e2⟩ := three_parts e
    rw [TT.length_wd] at e1 e2
    rw [TT.length_wd] at e2
    have w1 : TT.zsh (m+1:ℕ) z ∈ U := hm (agree (n := m+1) (by
      rw [TT.wd_zsh,neg_add_cancel]; exact e1) (by omega) (by omega))
    have w2 : TT.zsh ((2*(m+1):ℕ)+M.length+(n+1:ℕ)) z ∈ V := hn (agree (n := n+1) (by
      rw [TT.wd_zsh]; convert e2 using 2; ring) (by omega) (by omega))
    refine ⟨(m+1:ℕ)+M.length+(n+1:ℕ),by omega,_,(XR_shift _ z).mpr hz,w1,?_⟩
    rw [TT.zsh_zsh]
    convert w2 using 2
    push_cast; ring

/-- The equivalence of the note: (1) in both forms, (2), (3) and (4). -/
theorem transitive_iff (C : Chain a d) (A : Cut3) : List.TFAE [PosTrans, Joins,
    ∀ p ≥ 1, ∃ Z, Rec Z ∧ wd a d p <:+: Z ∧ wd a d (p+1) <:+: Z,
    Cons a d,
    (∃ D, Pers a d D) ∧ ∀ p g, (∀ i, Age a d p i → g ∣ i) → g = 1] := by
  have ha : 3 ≤ a := by have := C.lo; omega
  tfae_have 1 ↔ 2 := posTrans_iff C
  tfae_have 2 → 3 := fun J p _ => by
    obtain ⟨U,h⟩ := J _ _ ((rec_in C).mpr ⟨p,self_in a d p⟩) ((rec_in C).mpr ⟨p+1,self_in a d _⟩)
    exact ⟨_,h,⟨[],U++wd a d (p+1),by simp⟩,⟨wd a d p++U,[],by simp⟩⟩
  tfae_have 3 → 4 := fun h p => by
    obtain ⟨Z,hZ,h1,h2⟩ := h (p+1) (by omega)
    obtain ⟨n,hn⟩ := (rec_in C).mp hZ
    have key (i : ℕ) (w : wd a d i <:+: Z) : ∃ m, n = i+m ∧ Age a d i m := by
      obtain ⟨c,l,r,e⟩ := hn.sub w
      rw [wd,length_seg] at r e
      obtain ⟨_,D,_,f⟩ := occ ha l r e
      obtain ⟨m,e,y,h,_⟩ := f.age ha
      exact ⟨m,e,Age.down ⟨y,h⟩ (by omega)⟩
    obtain ⟨m,e,A1⟩ := key _ h1
    obtain ⟨m',e',A2⟩ := key _ h2
    refine ⟨m',A2.down (by omega),?_⟩
    rw [show m'+1 = m by omega]
    exact A1.down (by omega)
  tfae_have 4 ↔ 5 := cons_gcd ha
  tfae_have 4 → 2 := fun K V W hV hW => by
    obtain ⟨i,c,l,r,e⟩ := (rec_in C).mp hV
    obtain ⟨j,c',l',r',e'⟩ := (rec_in C).mp hW
    obtain ⟨n,D,E,f,f',o⟩ := ordered K C A 0 i j
    have h1 := (f.sh.inner l (by omega) r).word
    have h2 := (f'.sh.inner l' (by omega) r').word
    rw [e] at h1
    rw [e'] at h2
    have := f.lo
    have := f'.hi
    refine ⟨seg (c+V.length+D) (c'+E),(rec_in C).mpr ⟨n,c+D,by omega,?_,?_⟩⟩
    all_goals
      have s : V++seg (c+V.length+D) (c'+E)++W = seg (c+D) (c'+W.length+E) := by
        rw [← seg_append (show c+D ≤ c'+E by omega) (by omega),
          ← seg_append (show c+D ≤ c+V.length+D by omega) (by omega),← h1,← h2]
      rw [s,length_seg]
    · omega
    · rw [show c+D+(c'+W.length+E-(c+D)) = c'+W.length+E by omega]
  tfae_finish

#print axioms ordered_list
#print axioms transitive_iff
end Kol.Band
