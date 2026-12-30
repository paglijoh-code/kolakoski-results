import RpLoss

/-! split-recovery-path: one path chosen before all finite requests. -/
namespace Kol.Rp
open Kol.OM Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.EndsTest
open Kol.Ages hiding one
open Kol.RO Kol.FC Kol.MR Kol.Pairs Kol.Place Function
variable {a b c x y z i j k q r s t d m n L M N B : ℕ} {f g : ℕ → ℕ × ℕ}

lemma P_up (h : 2 ≤ x) : x+1 ≤ P x := by
  have := P_growth h
  have := P_mono h
  have : P 2 = 3 := by decide
  omega

/-- Iterated whole expansion of a marked word. -/
lemma P_it (ab : a ≤ b) (h : At (r+j) a b c) : At r (P^[j] a) (P^[j] b) (P^[j] c) ∧
    P^[j] c+(P^[j] b-P^[j] a) = P^[j] (c+(b-a)) := by
  induction j generalizing a b c with
  | zero => exact ⟨h,rfl⟩
  | succ j ih =>
    obtain ⟨u,v⟩ := P_at ab h
    obtain ⟨p,q⟩ := ih (P_mono ab) u
    rw [v] at q
    exact ⟨p,q⟩

/-- The interval (x,y] contains every band word of the bands up to t, with every mark up to t. -/
def All (t x y : ℕ) := ∀ i ≤ t, ∀ a b, Bd i a b → ∃ c, x ≤ c ∧ c+(b-a) ≤ y ∧ At t a b c

lemma All.mono (h : All t x y) (le : r ≤ t) (l : a ≤ x) (u : y ≤ b) : All r a b := by
  intro i hi v w hw
  obtain ⟨c,c1,c2,c3⟩ := h i (hi.trans le) v w hw
  exact ⟨c,l.trans c1,c2.trans u,c3.weaken le⟩

lemma All.copy (h : All t a b) (g : At t a b c) : All t c (c+(b-a)) := by
  intro i hi v w hw
  obtain ⟨d,d1,d2,d3⟩ := h i hi v w hw
  have := hw.le
  have p := g.sub d1 (Nat.le_add_right d (w-v)) d2
  exact ⟨c+(d-a),by omega,by omega,d3.trans p⟩

/-- M nonempty intervals in (x,y], in order and disjoint. -/
def Pack (M x y : ℕ) (f : ℕ → ℕ × ℕ) := ∀ i < M, x ≤ (f i).1 ∧ (f i).1 < (f i).2 ∧ (f i).2 ≤ y ∧
  ∀ j < i, (f j).2 ≤ (f i).1

lemma Pack.mono (h : Pack M x y f) (le : N ≤ M) (l : a ≤ x) (u : y ≤ b) : Pack N a b f :=
  fun i hi => let g := h i (hi.trans_le le); ⟨l.trans g.1,g.2.1,g.2.2.1.trans u,g.2.2.2⟩

/-! ### Multiplicity with exact marks -/

/-- One exact finite split gives a band copy whose mark first differs at the prescribed place. -/
lemma split_copy (h : Bd i a b) (sp : Sp (i+r) y) (r1 : 1 ≤ r) : ∃ d, (∃ I, Bd I d (d+(b-a))) ∧
    At r a b d ∧ phs (r+1) d ≠ phs (r+1) a := by
  obtain ⟨y3,e,ne⟩ := sp
  have y5 : 5 ≤ y := by
    by_contra! l
    obtain rfl : y = 4 := by omega
    have := truncBits (show 1 ≤ i+r by omega) e
    rw [one,one] at this
    exact absurd this (by decide)
  obtain ⟨p,I,B⟩ := cut_copy (r := r) (i := i) y5 (by rwa [Nat.add_comm])
  have := h.lo
  have := h.le
  have := h.hi
  have := B.lo
  have := B.hi
  refine ⟨left^[i] y+(a-aa i),⟨I,by omega,by omega,by omega⟩,p.sub h.lo h.le h.hi,fun g => ?_⟩
  have w := Kol.Place.At.back p h.lo h.le h.hi g
  exact ne (by have := ((pads le_rfl le_rfl y3.le i (r+1)).1 w).bits
               rwa [show r+1+i = i+r+1 by omega] at this)

/-- Many band copies with pairwise different finite marks. -/
lemma many_marks (S : Unb) (h : Bd i a b) (q K : ℕ) : ∃ F : Finset ℕ, F.card = K ∧ ∃ Q ≥ q+1, ∃ I0,
    (∀ d ∈ F, (∃ I ≤ I0, Bd I d (d+(b-a))) ∧ At q a b d ∧ phs Q d ≠ phs Q a) ∧
    ∀ d ∈ F, ∀ e ∈ F, phs Q d = phs Q e → d = e := by
  induction K with
  | zero => exact ⟨∅,rfl,q+1,le_rfl,0,by simp,by simp⟩
  | succ K ih =>
    obtain ⟨F,card,Q,hQ,I0,p1,p2⟩ := ih
    obtain ⟨t,ht,y,sp⟩ := S (i+Q)
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show i ≤ t by omega)
    obtain ⟨d,⟨I,dI⟩,d2,d3⟩ := split_copy h sp (by omega)
    have dQ : phs Q d = phs Q a := truncBits (by omega) d2.bits
    have nd : d ∉ F := fun m => (p1 d m).2.2 dQ
    refine ⟨insert d F,by rw [Finset.card_insert_of_notMem nd,card],r+1,by omega,max I0 I,?_,?_⟩
    · intro e he
      rcases Finset.mem_insert.1 he with rfl | he
      · exact ⟨⟨I,le_max_right _ _,dI⟩,d2.weaken (by omega),d3⟩
      · obtain ⟨⟨J,J1,J2⟩,e2,e3⟩ := p1 e he
        exact ⟨⟨J,J1.trans (le_max_left _ _),J2⟩,e2,fun g => e3 (truncBits (by omega) g)⟩
    · intro e he e' he' g
      have g' : phs Q e = phs Q e' := truncBits (by omega) g
      rcases Finset.mem_insert.1 he with rfl | hf <;> rcases Finset.mem_insert.1 he' with rfl | hf'
      · rfl
      · exact ((p1 e' hf').2.2 (g'.symm.trans dQ)).elim
      · exact ((p1 e hf).2.2 (g'.trans dQ)).elim
      · exact p2 e hf e' hf' g'

/-- **Multiplicity**: many disjoint marked copies of one band word in one late row. -/
theorem mult (S : Unb) (h : Bd i a b) (ab : a < b) (q M N : ℕ) : ∃ n ≥ N, ∃ f : ℕ → ℕ, ∀ i < M,
    Kol.u n ≤ f i ∧ f i+(b-a) ≤ Kol.u (n+1) ∧ At q a b (f i) ∧ ∀ j < i, f j+(b-a) ≤ f i := by
  classical
  obtain ⟨F,card,Q,hQ,I0,p1,p2⟩ := many_marks S h q (M*(b-a))
  obtain ⟨D,DN,H⟩ := placement S Q I0 0 N
  have ex : ∀ d ∈ F, ∃ c, Kol.u D ≤ c ∧ c+(b-a) ≤ Kol.u (D+1) ∧ At Q d (d+(b-a)) c := by
    intro d hd
    obtain ⟨⟨I,I1,I2⟩,-⟩ := p1 d hd
    obtain ⟨c,c1,c2,c3⟩ := H Q le_rfl I I1 _ _ (I2.inn Q) 0 le_rfl
    rw [Nat.add_sub_cancel_left] at c2
    exact ⟨c,c1,c2,c3⟩
  choose! φ φ1 φ2 φ3 using ex
  have inj : Set.InjOn φ F := fun d hd e he g => p2 d hd e he (by
    rw [← (φ3 d hd).bits,← (φ3 e he).bits,g])
  have cd : (F.image φ).card = M*(b-a) := by rw [Finset.card_image_of_injOn inj,card]
  let σ := (F.image φ).orderEmbOfFin cd
  have good (v : Fin (M*(b-a))) : Kol.u D ≤ σ v ∧ σ v+(b-a) ≤ Kol.u (D+1) ∧ At q a b (σ v) := by
    obtain ⟨d,hd,e⟩ := Finset.mem_image.1 ((F.image φ).orderEmbOfFin_mem cd v)
    have q2 := φ3 d hd
    change φ d = σ v at e
    rw [e] at q2
    refine ⟨e ▸ φ1 d hd,e ▸ φ2 d hd,(p1 d hd).2.1.trans (q2.weaken (by omega))⟩
  have gap' (v : Fin (M*(b-a))) (w : ℕ) (l : v.1 ≤ w) :
      ∀ hw : w < M*(b-a), σ v+(w-v.1) ≤ σ ⟨w,hw⟩ := by
    induction w, l using Nat.le_induction with
    | base => intro _; simp
    | succ w l ih =>
      intro hw
      have a1 := ih (by omega)
      have a2 : σ ⟨w,by omega⟩ < σ ⟨w+1,hw⟩ := σ.strictMono (Fin.mk_lt_mk.2 (Nat.lt_succ_self w))
      omega
  have gap (v w : Fin (M*(b-a))) (l : v ≤ w) : σ v+(w.1-v.1) ≤ σ w := gap' v w.1 l w.2
  have w0 : 0 < b-a := by omega
  have ix {i : ℕ} (hi : i < M) : i*(b-a) < M*(b-a) := Nat.mul_lt_mul_of_pos_right hi w0
  refine ⟨D,DN,fun i => if h : i < M then σ ⟨i*(b-a),ix h⟩ else 0,fun i hi => ?_⟩
  obtain ⟨g1,g2,g3⟩ := good ⟨i*(b-a),ix hi⟩
  simp only [hi,dite_true]
  refine ⟨g1,g2,g3,fun j hj => ?_⟩
  simp only [hj.trans hi,dite_true]
  have e : j*(b-a)+(b-a) ≤ i*(b-a) := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
  have := gap ⟨j*(b-a),ix (hj.trans hi)⟩ ⟨i*(b-a),ix hi⟩ (Fin.mk_le_mk.2 (by omega))
  dsimp only at this
  omega

/-- Many disjoint intervals in one late row, each carrying the whole request through t steps. -/
theorem rich (S : Unb) (t N : ℕ) : ∃ n ≥ N, ∃ f, Pack t (Kol.u n) (Kol.u (n+1)) f ∧
    ∀ i < t, ∀ j < t, All t (P^[j] (f i).1) (P^[j] (f i).2) := by
  obtain ⟨D,D2,H⟩ := placement S t t t 2
  have big (j : ℕ) (hj : j ≤ t) : All t (Kol.u (D+j)) (Kol.u (D+j+1)) :=
    fun i hi a b h => H t le_rfl i hi a b (h.inn t) j hj
  have lt : Kol.u D < Kol.u (D+1) := by
    rw [u_succ]; exact P_up (by have := u_ge D; omega)
  obtain ⟨n,nN,f,hf⟩ := mult S (row_bd D2) lt (t+t) t N
  refine ⟨n,nN,fun i => (f i,f i+(Kol.u (D+1)-Kol.u D)),fun i hi => ?_,fun i hi j hj => ?_⟩
  · obtain ⟨p1,p2,-,p4⟩ := hf i hi
    exact ⟨p1,by dsimp only; omega,p2,p4⟩
  · obtain ⟨-,-,p3,-⟩ := hf i hi
    obtain ⟨g1,g2⟩ := P_it (r := t) (j := j) lt.le (p3.weaken (by omega))
    rw [row_image,row_image,show D+1+j = D+j+1 by omega] at g1 g2
    have := (big j hj.le).copy g1
    rw [g2] at this
    exact this

/-! ### The path -/

/-- The site z carries every request t at arbitrarily late ages. -/
def Suf (z : ℕ) := ∀ t, ∃ n ≥ t, ∃ f, Pack t (P^[n] (z-1)) (P^[n] z) f ∧
  ∀ i < t, ∀ j < t, All t (P^[j] (f i).1) (P^[j] (f i).2)

theorem suf_root (S : Unb) : Suf 3 := by
  intro t
  obtain ⟨n,h1,f,h2⟩ := rich S t t
  have e : P^[n] (3-1) = Kol.u n := rfl
  have e' : P^[n] 3 = Kol.u (n+1) := by
    have := row_image 1 n
    rwa [show Kol.u 1 = 3 by decide,Nat.add_comm] at this
  exact ⟨n,h1,f,by rw [e,e']; exact h2⟩

/-- A path of sites: one child is chosen at each step, starting at site 3. -/
structure Path (z : ℕ → ℕ) : Prop where
  zero : z 0 = 3
  lo : ∀ b, P (z b-1) < z (b+1)
  hi : ∀ b, z (b+1) ≤ P (z b)

/-- A sufficient site has a sufficient child. -/
theorem suf_child (h : Suf z) (z1 : 1 ≤ z) : ∃ y, P (z-1) < y ∧ y ≤ P z ∧ Suf y := by
  have pz : P z = P (z-1)+val (Kol.k (z-1)) := by
    have := P_succ (z-1); rwa [Nat.sub_add_cancel z1] at this
  have v1 : 1 ≤ val (Kol.k (z-1)) ∧ val (Kol.k (z-1)) ≤ 2 := by
    unfold val; split <;> omega
  -- the two candidate children
  let C := P (z-1)+1
  have key (t : ℕ) : (∃ n ≥ t, ∃ f, Pack t (P^[n] (C-1)) (P^[n] C) f ∧
      ∀ i < t, ∀ j < t, All t (P^[j] (f i).1) (P^[j] (f i).2)) ∨
      (∃ n ≥ t, ∃ f, Pack t (P^[n] (P z-1)) (P^[n] (P z)) f ∧
      ∀ i < t, ∀ j < t, All t (P^[j] (f i).1) (P^[j] (f i).2)) := by
    obtain ⟨n,hn,f,hf,Hf⟩ := h (2*t+1)
    obtain ⟨n,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
    rw [iterate_succ_apply,iterate_succ_apply] at hf
    by_cases c : ∀ i < t, (f i).2 ≤ P^[n] C
    · refine Or.inl ⟨n,by omega,f,fun i hi => ?_,fun i hi j hj =>
        (Hf i (by omega) j (by omega)).mono (by omega) le_rfl le_rfl⟩
      obtain ⟨p1,p2,-,p4⟩ := hf i (by omega)
      exact ⟨p1,p2,c i hi,p4⟩
    · push Not at c
      obtain ⟨i0,i1,i2⟩ := c
      refine Or.inr ⟨n,by omega,fun i => f (t+i),fun i hi => ?_,fun i hi j hj =>
        (Hf (t+i) (by omega) j (by omega)).mono (by omega) le_rfl le_rfl⟩
      obtain ⟨-,p2,p3,p4⟩ := hf (t+i) (by omega)
      refine ⟨?_,p2,p3,fun j hj => p4 (t+j) (by omega)⟩
      dsimp only
      have := p4 i0 (by omega)
      have := P_iter_mono n (show P z-1 ≤ C by unfold C; omega)
      omega
  by_cases c : Suf C
  · exact ⟨C,Nat.lt_succ_self _,by unfold C; omega,c⟩
  · refine ⟨P z,by omega,le_rfl,fun t => ?_⟩
    unfold Suf at c
    push Not at c
    obtain ⟨t0,ht0⟩ := c
    rcases key (max t t0) with ⟨n,h1,f,h2,h3⟩ | ⟨n,h1,f,h2,h3⟩
    · obtain ⟨i,hi,j,hj,no⟩ := ht0 n (by omega) f (h2.mono (le_max_right _ _) le_rfl le_rfl)
      exact (no ((h3 i (by omega) j (by omega)).mono (le_max_right _ _) le_rfl le_rfl)).elim
    · exact ⟨n,by omega,f,h2.mono (le_max_left _ _) le_rfl le_rfl,fun i hi j hj =>
        (h3 i (by omega) j (by omega)).mono (le_max_left _ _) le_rfl le_rfl⟩

lemma Path.ge {z : ℕ → ℕ} (h : Path z) (b : ℕ) : b+3 ≤ z b := by
  induction b with
  | zero => rw [h.zero]
  | succ b ih => have := h.lo b; have := P_up (show 2 ≤ z b-1 by omega); omega

/-- **One path chosen before all finite requests.** -/
theorem path_exists (S : Unb) : ∃ z, Path z ∧ ∀ b, Suf (z b) := by
  classical
  have ex : ∀ z : {z // Suf z ∧ 1 ≤ z}, ∃ y : {z // Suf z ∧ 1 ≤ z}, P (z.1-1) < y.1 ∧ y.1 ≤ P z.1 := by
    rintro ⟨z,h,z1⟩
    obtain ⟨y,y1,y2,y3⟩ := suf_child h z1
    exact ⟨⟨y,y3,by omega⟩,y1,y2⟩
  choose φ φ1 φ2 using ex
  let w := fun b => φ^[b] ⟨3,suf_root S,by omega⟩
  have e (b : ℕ) : w (b+1) = φ (w b) := iterate_succ_apply' _ _ _
  exact ⟨fun b => (w b).1,⟨rfl,fun b => by rw [e]; exact φ1 _,fun b => by rw [e]; exact φ2 _⟩,
    fun b => (w b).2.1⟩

/-- Later sites of the path lie in the expansions of earlier ones. -/
lemma Path.nest {z : ℕ → ℕ} (h : Path z) (b m n : ℕ) :
    P^[m+n] (z b-1) ≤ P^[n] (z (b+m)-1) ∧ P^[n] (z (b+m)) ≤ P^[m+n] (z b) := by
  induction m generalizing n with
  | zero => rw [Nat.zero_add]; exact ⟨le_rfl,le_rfl⟩
  | succ m ih =>
    obtain ⟨i1,i2⟩ := ih (n+1)
    rw [iterate_succ_apply] at i1 i2
    rw [show m+1+n = m+(n+1) by omega,← Nat.add_assoc b m 1]
    have := h.lo (b+m)
    exact ⟨i1.trans (P_iter_mono n (by omega)),(P_iter_mono n (h.hi _)).trans i2⟩

/-- Site z_b lies in the actual row b. -/
lemma Path.row {z : ℕ → ℕ} (h : Path z) (b : ℕ) : Kol.u b ≤ z b-1 ∧ z b ≤ Kol.u (b+1) := by
  have := h.nest 0 b 0
  rw [Nat.zero_add,h.zero] at this
  have e' : P^[b] 3 = Kol.u (b+1) := by
    have := row_image 1 b
    rwa [show Kol.u 1 = 3 by decide,Nat.add_comm] at this
  exact ⟨this.1,this.2.trans e'.le⟩

lemma Path.image {z : ℕ → ℕ} (h : Path z) (b n : ℕ) :
    Kol.u (b+n) ≤ P^[n] (z b-1) ∧ P^[n] (z b) ≤ Kol.u (b+n+1) := by
  obtain ⟨r1,r2⟩ := h.row b
  have a1 := P_iter_mono n r1
  have a2 := P_iter_mono n r2
  rw [row_image] at a1 a2
  rw [show b+n+1 = b+1+n by omega]
  exact ⟨a1,a2⟩

lemma Path.bd {z : ℕ → ℕ} (h : Path z) (b2 : 2 ≤ b) : Bd b (z b-1) (z b) := by
  have r := h.row b
  have w := row_bd b2
  exact ⟨w.lo.trans r.1,by omega,r.2.trans w.hi⟩

/-- **The claim**, for an arbitrary finite list of marked band words (q,x,y): the same intervals and
times work for every earlier site of the path, and the expanded intervals stay disjoint. -/
theorem requests {z : ℕ → ℕ} (hz : Path z) (hs : ∀ b, Suf (z b)) (B : ℕ) (R : List (ℕ × ℕ × ℕ))
    (hR : ∀ v ∈ R, ∃ i, Bd i v.2.1 v.2.2) (L M N : ℕ) : ∃ n > max N B, ∃ f,
    (∀ b ≤ B, Pack M (P^[n-b] (z b-1)) (P^[n-b] (z b)) f) ∧
    (∀ j, ∀ i < M, ∀ i' < i, P^[j] (f i').2 ≤ P^[j] (f i).1) ∧
    ∀ i < M, ∀ j < L, ∀ v ∈ R, ∃ c, P^[j] (f i).1 ≤ c ∧ c+(v.2.2-v.2.1) ≤ P^[j] (f i).2 ∧
      At v.1 v.2.1 v.2.2 c := by
  have bound : ∃ t, ∀ v ∈ R, v.1 ≤ t ∧ ∃ i ≤ t, Bd i v.2.1 v.2.2 := by
    clear hs hz
    induction R with
    | nil => exact ⟨0,by simp⟩
    | cons v R ih =>
      obtain ⟨t,ht⟩ := ih fun w hw => hR w (List.mem_cons_of_mem _ hw)
      obtain ⟨i,hi⟩ := hR v List.mem_cons_self
      refine ⟨max t (max v.1 i),fun w hw => ?_⟩
      rcases List.mem_cons.1 hw with rfl | hw
      · exact ⟨by omega,i,by omega,hi⟩
      · obtain ⟨h1,j,h2,h3⟩ := ht w hw
        exact ⟨by omega,j,by omega,h3⟩
  obtain ⟨t,ht⟩ := bound
  obtain ⟨n,hn,f,h1,h2⟩ := hs B (t+L+M+N+B+1)
  refine ⟨B+n,by omega,f,fun b hb => ?_,fun j i hi i' hi' => ?_,fun i hi j hj v hv => ?_⟩
  · have := hz.nest b (B-b) n
    rw [Nat.add_sub_cancel' hb,show B-b+n = B+n-b by omega] at this
    exact h1.mono (by omega) this.1 this.2
  · exact P_iter_mono j ((h1 i (by omega)).2.2.2 i' hi')
  · obtain ⟨v1,k,k1,k2⟩ := ht v hv
    obtain ⟨c,c1,c2,c3⟩ := h2 i (by omega) j (by omega) k (by omega) _ _ k2
    exact ⟨c,c1,c2,c3.weaken (by omega)⟩

/-- **Recovery of maximal rank**: M disjoint intervals stay high through L steps, inside every
earlier site of the path. -/
theorem recovery (T : Top s) {z : ℕ → ℕ} (hz : Path z) (hs : ∀ b, Suf (z b)) (B L M N : ℕ) :
    ∃ n > max N B, ∃ f, (∀ b ≤ B, Pack M (P^[n-b] (z b-1)) (P^[n-b] (z b)) f) ∧
      ∀ i < M, ∀ j < L, High s (P^[j] (f i).1) (P^[j] (f i).2) := by
  obtain ⟨i,g⟩ := T.hit
  obtain ⟨n,hn,f,h1,-,h3⟩ := requests hz hs B [(0,Kol.u i,Kol.u (i+1))]
    (by simpa using ⟨i,row_bd (two_le g)⟩) L M N
  refine ⟨n,hn,f,h1,fun k hk j hj => ?_⟩
  obtain ⟨c,c1,c2,c3⟩ := h3 k hk j hj _ List.mem_cons_self
  dsimp only at c2 c3
  rw [Place.row,← c3.word] at g
  exact High.mono g c1 (by omega) c2

/-- Every site of the path has arbitrarily long common high runs. -/
theorem site_runs (T : Top s) {z : ℕ → ℕ} (hz : Path z) (hs : ∀ b, Suf (z b)) (B L N : ℕ) :
    ∃ n ≥ N, ∀ b ≤ B, ∀ j < L, Hi s P P (z b-1) (z b) (n-b+j) := by
  obtain ⟨n,hn,f,h1,h2⟩ := recovery T hz hs B L 1 N
  refine ⟨n,by omega,fun b hb j hj => ?_⟩
  obtain ⟨p1,p2,p3,-⟩ := h1 b hb 0 one_pos
  have g := h2 0 one_pos j hj
  unfold Hi
  rw [Nat.add_comm,iterate_add_apply,iterate_add_apply]
  exact g.mono (P_iter_mono j p1) (P_iter_mono j p2.le) (P_iter_mono j p3)

/-- At a finite split t ≥ 7 rows t-1 and t do not have maximal rank. -/
theorem split_rows (S : Unb) (T : Top s) {w : List Bool} (sm : DB.Smooth w)
    (om : ¬ ∃ a, seg a (a+w.length) = w) (t7 : 7 ≤ t) (sp : ∃ y, Sp t y) :
    ¬ InB s (Place.row (t-1)) ∧ ¬ InB s (Place.row t) := by
  obtain ⟨R,top,run,low⟩ := maximum S sm om
  have e : R ≤ s+1 := by
    obtain ⟨D,-,h⟩ := run 1 0
    have h := h 0 one_pos
    by_contra! l
    exact T.top _ (lt_rk.1 (by rw [h]; exact l))
  obtain ⟨l1,l2⟩ := low t t7 sp
  exact ⟨fun g => by have := lt_rk.2 g; omega,fun g => by have := lt_rk.2 g; omega⟩

/-- **Loss at splits**: the descendants of z_B in rows t-1 and t are low when t > B+1. -/
theorem split_loss (S : Unb) (T : Top s) {w : List Bool} (sm : DB.Smooth w)
    (om : ¬ ∃ a, seg a (a+w.length) = w) {z : ℕ → ℕ} (hz : Path z) (t7 : 7 ≤ t) (tB : B+1 < t)
    (sp : ∃ y, Sp t y) : ¬ Hi s P P (z B-1) (z B) (t-1-B) ∧ ¬ Hi s P P (z B-1) (z B) (t-B) := by
  obtain ⟨l1,l2⟩ := split_rows S T sm om t7 sp
  have e1 := hz.image B (t-1-B)
  have e2 := hz.image B (t-B)
  rw [show B+(t-1-B) = t-1 by omega] at e1
  rw [show B+(t-B) = t by omega] at e2
  have := P_iter_mono (t-1-B) (Nat.sub_le (z B) 1)
  have := P_iter_mono (t-B) (Nat.sub_le (z B) 1)
  exact ⟨fun g => l1 (High.mono g e1.1 (by omega) e1.2),fun g => l2 (High.mono g e2.1 (by omega) e2.2)⟩

/-- Every site loses maximal rank infinitely often. -/
theorem site_low (S : Unb) (T : Top s) {z : ℕ → ℕ} (hz : Path z) (b N : ℕ) :
    ∃ n ≥ N, ¬ Hi s P P (z b-1) (z b) n := by
  obtain ⟨r,hr,h⟩ := low_rows S T (N+b)
  have e := hz.image b (r-b)
  rw [show b+(r-b) = r by omega] at e
  have := P_iter_mono (r-b) (Nat.sub_le (z b) 1)
  exact ⟨r-b,by omega,fun g => h (High.mono g e.1 (by omega) e.2)⟩

/-- A first low age after a long high run, arbitrarily late. -/
theorem site_first (S : Unb) (T : Top s) {z : ℕ → ℕ} (hz : Path z) (hs : ∀ b, Suf (z b))
    (b L N : ℕ) : ∃ a ≥ N, (∀ i < L, Hi s P P (z b-1) (z b) (a+i)) ∧
      ¬ Hi s P P (z b-1) (z b) (a+L) := by
  refine first_loss (site_low S T hz b) (fun L N => ?_) L N
  obtain ⟨n,hn,h⟩ := site_runs T hz hs b L (N+b)
  exact ⟨n-b,by omega,fun i hi => h b le_rfl i hi⟩

/-! ### Phase information after a loss -/

/-- Equal marks through q+1 digits give the same high ages through q. -/
lemma same_past (ab : a ≤ b) (h : At q a b c) (hm : m ≤ q) :
    Hi s P P c (c+(b-a)) m ↔ Hi s P P a b m := by
  obtain ⟨g1,g2⟩ := P_it (r := 0) (j := m) ab (h.weaken (by omega))
  unfold Hi High
  rw [← g2,g1.word]

/-- **Comparators after a loss.** -/
theorem comparators (S : Unb) (T : Top s) {z : ℕ → ℕ} (hz : Path z) (hs : ∀ b, Suf (z b))
    (B2 : 2 ≤ B) (q L : ℕ) : ∃ a ≥ 1, ∃ y : ℕ → ℕ,
    (∀ k, a ≤ k → k < a+L → P^[k] (z B-1) < y k ∧ y k ≤ P^[k] (z B) ∧
      Kol.k (y k-1) = Kol.k (z B-1) ∧ phs q (y k-1) = phs q (z B-1) ∧
      ∀ m ≤ q, (Hi s P P (y k-1) (y k) m ↔ Hi s P P (z B-1) (z B) m)) ∧
    ∀ N, ∃ f ≥ N, a+L ≤ f ∧ (∀ i, f-(a+L) ≤ i → i < f → Hi s P P (z B-1) (z B) i) ∧
      ¬ Hi s P P (z B-1) (z B) f ∧ ∀ k, a ≤ k → k < a+L →
        Hi s P P (z B-1) (z B) (f-k) ∧ ¬ Hi s P P (y k-1) (y k) (f-k) := by
  have zb := hz.ge B
  obtain ⟨n,hn,f,h1,-,h3⟩ := requests hz hs B [(q,z B-1,z B)] (by simpa using ⟨B,hz.bd B2⟩) L 1 B
  have p := h1 B le_rfl 0 one_pos
  have ex : ∀ k, n-B ≤ k → k < n-B+L → ∃ c, P^[k] (z B-1) ≤ c ∧ c+1 ≤ P^[k] (z B) ∧
      At q (z B-1) (z B) c := by
    intro k k1 k2
    obtain ⟨c,c1,c2,c3⟩ := h3 0 one_pos (k-(n-B)) (by omega) _ List.mem_cons_self
    dsimp only at c2 c3
    have e1 := P_iter_mono (k-(n-B)) p.1
    have e2 := P_iter_mono (k-(n-B)) p.2.2.1
    rw [← iterate_add_apply,Nat.sub_add_cancel k1] at e1 e2
    exact ⟨c,by omega,by omega,c3⟩
  choose! φ φ1 φ2 φ3 using ex
  refine ⟨n-B,by omega,fun k => φ k+1,fun k k1 k2 => ?_,fun N => ?_⟩
  · have g := φ3 k k1 k2
    have l := g.letter le_rfl (show z B-1 < z B by omega)
    rw [Nat.sub_self,Nat.add_zero] at l
    refine ⟨Nat.lt_succ_of_le (φ1 k k1 k2),φ2 k k1 k2,l,g.bits,fun m hm => ?_⟩
    have := same_past (s := s) (Nat.sub_le (z B) 1) g hm
    rwa [show z B-(z B-1) = 1 by omega] at this
  · obtain ⟨a,ha,g1,g2⟩ := site_first S T hz hs B (n-B+L) N
    have run (i : ℕ) (i1 : a ≤ i) (i2 : i < a+(n-B+L)) : Hi s P P (z B-1) (z B) i := by
      have := g1 (i-a) (by omega)
      rwa [Nat.add_sub_cancel' i1] at this
    refine ⟨a+(n-B+L),by omega,by omega,fun i i1 i2 => run i (by omega) i2,g2,fun k k1 k2 =>
      ⟨run _ (by omega) (by omega),fun g => g2 ?_⟩⟩
    have e1 := P_iter_mono (a+(n-B+L)-k) (φ1 k k1 k2)
    have e2 := P_iter_mono (a+(n-B+L)-k) (φ2 k k1 k2)
    rw [← iterate_add_apply,Nat.sub_add_cancel (by omega)] at e1 e2
    exact High.mono g e1 (P_iter_mono _ (Nat.sub_le _ 1)) e2

end Kol.Rp
