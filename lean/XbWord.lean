import XbRuns
import EsOne
import SrTower

/-! exact-birth, Lemma 4: a word that is born at height d has a bounded number of places in the
tiles of height d; and the form of Lemma 3(b) for the letters above a word that is born earlier. -/
namespace Kol.Xb
open Kol.TT Kol.TZ Kol.FG List
variable {x y : ℤ → Bool}

/-- The word w occurs in a tile of height n. -/
def Oc (n : ℕ) (w : List Bool) : Prop := ∃ v ∈ KS n, w <:+: Wty v

/-- The word w is born at height d. -/
def Born (d : ℕ) (w : List Bool) : Prop := Oc d w ∧ ∀ n < d, ¬Oc n w

lemma Oc_succ {n : ℕ} {w : List Bool} (h : Oc n w) : Oc (n+1) w := by
  obtain ⟨v,hv,h⟩ := h
  rcases v with _ | ⟨c,s⟩
  · rw [mem_KS] at hv; simp at hv
  · exact ⟨false :: c :: s,mem_KS.2 (by rw [length_cons,mem_KS.1 hv]),h⟩

lemma Oc_mono {n m : ℕ} (h : n ≤ m) {w : List Bool} (o : Oc n w) : Oc m w := by
  induction m, h using Nat.le_induction with
  | base => exact o
  | succ m _ ih => exact Oc_succ ih

lemma born_iff {d : ℕ} {w : List Bool} : Born (d+1) w ↔ Oc (d+1) w ∧ ¬Oc d w :=
  ⟨fun h => ⟨h.1,h.2 d (by omega)⟩,fun h => ⟨h.1,fun _ hn o => h.2 (Oc_mono (by omega) o)⟩⟩

/-- Every type and every place in it occur at a point. -/
lemma pick {n : ℕ} {v : List Bool} (hv : v ∈ KS n) {j : ℕ} (hj : j < Lty v) :
    ∃ x ∈ Xs, kz n x = v ∧ tl n x = -(j:ℤ) := by
  have h : 0 < nu.real (Of n v 0) := by rw [nu_Of n v hv]; positivity
  have e : nu (Xs ∩ Of n v 0) = nu (Of n v 0) := by
    refine MeasureTheory.measure_congr ?_
    filter_upwards [ae_Xs nu_mem] with x hx
    exact ⟨fun h => h.2,fun h => ⟨hx,h⟩⟩
  have ne : (Xs ∩ Of n v 0).Nonempty := by
    refine MeasureTheory.nonempty_of_measure_ne_zero (μ := nu) (fun z => ?_)
    rw [e] at z
    rw [MeasureTheory.Measure.real,z] at h
    simp at h
  obtain ⟨x,hx,h1,h2⟩ := ne
  have h1 : kz n x = v := h1
  have h2 : tl n x = 0 := by simpa using h2
  have l := ln_int n hx
  rw [h1,h2] at l
  have q : tl n x ≤ (j:ℤ) ∧ (j:ℤ) < th n x := by omega
  exact ⟨zsh j x,zsh_mem_Xs hx j,(kz_zsh n hx q).trans h1,by rw [(tile_zsh n hx q).1,h2]; ring⟩

/-- The word on some sites of a cell is the word at the corresponding place of the tile. -/
lemma wd_drop {n : ℕ} (hx : x ∈ Xs) {a : ℤ} {l : ℕ} (h1 : tl n x ≤ a) (h2 : a+l ≤ th n x) :
    wd x a l <+: (Wty (kz n x)).drop (a-tl n x).toNat := by
  have e : (th n x-tl n x).toNat = (a-tl n x).toNat+(l+(th n x-a-l).toNat) := by omega
  rw [← wd_tile n hx,e,wd_add,drop_left' (length_wd ..),wd_add,
    show tl n x+((a-tl n x).toNat:ℤ) = a by omega]
  exact prefix_append _ _

lemma wd_at {n : ℕ} (hx : x ∈ Xs) {j : ℕ} (hj : tl n x = -(j:ℤ)) {w : List Bool}
    (h : w <+: (Wty (kz n x)).drop j) : (w.length:ℤ) ≤ th n x ∧ wd x 0 w.length = w := by
  have l := ln_int n hx
  have p := (tl_nonpos_th_pos n hx).2
  have a := h.length_le
  rw [length_drop] at a
  change w.length ≤ Lty (kz n x)-j at a
  have b : (w.length:ℤ) ≤ th n x := by omega
  refine ⟨b,?_⟩
  have c := wd_drop hx (n := n) (a := 0) (l := w.length) (by omega) (by omega)
  rw [show (0-tl n x).toNat = j by omega] at c
  exact (prefix_of_prefix_length_le c h (length_wd ..).le).eq_of_length (length_wd ..)

/-! ### One row up -/
/-- The length of the first run. -/
def hr (w : List Bool) : ℕ := (DB.rl w).headD 0

lemma up_step {n : ℕ} (hx : x ∈ Xs) {w : List Bool} (h : (w.length:ℤ) ≤ th (n+1) x)
    (e : wd x 0 w.length = w) (r : 3 ≤ (DB.rl w).length) :
    (tl (n+1) x ≤ (hr w:ℤ) ∧ (hr w:ℤ) < th (n+1) x) ∧ zsh (hr w) x 0 = !w.headD false ∧
      dig (zsh (hr w) x) ≠ 2 ∧ inn w ≠ [] ∧ DD (zsh (hr w) x) 0 = (inn w).headD false ∧
      wd (DD (zsh (hr w) x)) 0 (inn w).length = inn w ∧
      ((inn w).length:ℤ) ≤ th n (DD (zsh (hr w) x)) := by
  have hN := noTri_of_mem_Xs hx
  have p0 := tl_nonpos_th_pos (n+1) hx
  rcases w with _ | ⟨c,w⟩
  · simp [DB.rl] at r
  set k := w.length with hk
  have e : wd x 0 (k+1) = c :: w := e
  obtain ⟨q,hq⟩ := exists_inRun hN (0+k)
  rcases rl_wd hN (inRun_zero hN) k q hq with ⟨-,a⟩ | ⟨a,i,j,b,-,hi⟩
  · rw [e] at a; rw [a] at r; simp at r
  rw [e] at b
  rw [b,length_cons,length_append,length_map,length_wd,length_singleton] at r
  have hh : hr (c :: w) = i := by rw [hr,b]; rfl
  rw [zero_add,sub_zero] at hi
  have run : InRun x (hr (c :: w)) 1 := by
    rw [hh,hi]
    exact ⟨le_rfl,Sg_mono hN (by omega)⟩
  have i0 : (0:ℤ) < i := by rw [hi]; exact (inRun_zero hN).2
  have ik : (i:ℤ) ≤ 0+k := by
    rw [hi]; exact ((Sg_mono hN).monotone (show 1 ≤ q by omega)).trans hq.1
  have hc : tl (n+1) x ≤ (hr (c :: w):ℤ) ∧ (hr (c :: w):ℤ) < th (n+1) x := by
    rw [length_cons] at h; push_cast at h; rw [hh]; omega
  have m := idx_mem hx run hc
  have mq := idx_mem hx (m := n) hq (by rw [length_cons] at h; push_cast at h; omega)
  have hD := DD_mem_Xs hx
  have inw : inn (c :: w) = wd (DD (zsh (hr (c :: w)) x)) 0 (q-1).toNat := by
    have := inn_wd hN (show (0:ℤ) ≤ 0+k by omega) (inRun_zero hN) hq
    rw [show ((0:ℤ)+k-0+1).toNat = k+1 by omega,e] at this
    rw [this,run.DD_eq hN,wd_zsh,sub_zero]
  have lw : (inn (c :: w)).length = (q-1).toNat := by rw [inw,length_wd]
  have ne : inn (c :: w) ≠ [] := fun z => by rw [z,length_nil] at lw; omega
  refine ⟨hc,?_,?_,ne,?_,by rw [lw]; exact inw.symm,?_⟩
  · have a := run.letter hN
    have b : x 0 = c := by
      have := congrArg (fun l => l.headD false) e
      rw [Nat.add_comm,wd_add,wd_one] at this
      exact this
    rw [zsh_apply,zero_add,a,b]; simp
  · rw [Ne,dig_eq_two_iff,run.st_eq hN]
    have : st x+rs (hd x) 1 = hr (c :: w) := by rw [hh,hi]; rfl
    omega
  · rw [inw]
    obtain ⟨t,ht⟩ : ∃ t, (q-1).toNat = 1+t := ⟨(q-2).toNat,by omega⟩
    rw [ht,wd_add,wd_one]; rfl
  · rw [lw,run.DD_eq hN,(tile_zsh n hD m).2]; omega

/-- The point p rows above the word w at site 0. -/
def YY : ℕ → List Bool → (ℤ → Bool) → (ℤ → Bool)
  | 0,_,x => x
  | p+1,w,x => YY p (inn w) (DD (zsh (hr w) x))

lemma YY_mem (p : ℕ) (w : List Bool) (hx : x ∈ Xs) : YY p w x ∈ Xs := by
  induction p generalizing w x with
  | zero => exact hx
  | succ p ih => exact ih _ (DD_mem_Xs (zsh_mem_Xs hx _))

/-- The word and the cell p rows up determine the cell and the place of the word. -/
lemma det (p n : ℕ) {w : List Bool} (hx : x ∈ Xs) (hy : y ∈ Xs)
    (h : (w.length:ℤ) ≤ th (n+p) x) (h' : (w.length:ℤ) ≤ th (n+p) y)
    (e : wd x 0 w.length = w) (e' : wd y 0 w.length = w)
    (r : ∀ i < p, 3 ≤ (DB.rl (inn^[i] w)).length)
    (k : kz n (YY p w x) = kz n (YY p w y)) (t : tl n (YY p w x) = tl n (YY p w y)) :
    kz (n+p) x = kz (n+p) y ∧ tl (n+p) x = tl (n+p) y := by
  induction p generalizing w x y with
  | zero => exact ⟨k,t⟩
  | succ p ih =>
    obtain ⟨a1,a2,a3,a4,a5,a6,a7⟩ := up_step (n := n+p) hx h e (r 0 (by omega))
    obtain ⟨b1,b2,b3,-,b5,b6,b7⟩ := up_step (n := n+p) hy h' e' (r 0 (by omega))
    have hx' := zsh_mem_Xs hx (hr w); have hy' := zsh_mem_Xs hy (hr w)
    have i := ih (DD_mem_Xs hx') (DD_mem_Xs hy') a7 b7 a6 b6
      (fun i hi => by have := r (i+1) (by omega); rwa [Function.iterate_succ_apply] at this) k t
    have d : DD (zsh (hr w) x) 0 = DD (zsh (hr w) y) 0 := a5.trans b5.symm
    have ad := ((Dk.addr_iff_key (n+p) (DD_mem_Xs hx') (DD_mem_Xs hy')).2 i).2
    have dg : dig (zsh (hr w) x) = dig (zsh (hr w) y) := by
      rw [(Dk.dig_spec hx').2,(Dk.dig_spec hy').2] at d
      revert a3 b3 d
      unfold Dk.lt
      generalize dig (zsh (hr w) x) = u
      generalize dig (zsh (hr w) y) = v
      revert u v; decide
    have key := (Dk.addr_iff_key (n+p+1) hx' hy').1
      ⟨a2.trans b2.symm,by rw [TZ.addr_succ,TZ.addr_succ,dg,ad]⟩
    rw [kz_zsh (n+p+1) hx a1,kz_zsh (n+p+1) hy b1,(tile_zsh (n+p+1) hx a1).1,
      (tile_zsh (n+p+1) hy b1).1] at key
    exact ⟨key.1,by have := key.2; change tl (n+p+1) x = tl (n+p+1) y; omega⟩

/-! ### The rows below a word -/
lemma E_infix {u w : List Bool} (h : u <:+: w) (b : Bool) : ∃ c, E b u <:+: E c w := by
  obtain ⟨s,t,rfl⟩ := h
  refine ⟨b ^^ s.length.bodd,?_⟩
  rw [append_assoc,E_append,Bool.xor_assoc,Bool.xor_self,Bool.xor_false,E_append]
  exact ⟨_,_,(append_assoc ..)⟩

lemma wd_run (hx : x ∈ Xs) {a b : ℤ} (h : a ≤ b) : ∃ c, wd x a (b-a+1).toNat <:+:
    E c (wd (DD x) (ka x a) (ka x b-ka x a+1).toNat) := by
  have hN := noTri_of_mem_Xs hx
  have ha := ka_run hN a; have hb := ka_run hN b
  have r := run_mono hN ha hb h
  set z := Sg x (ka x a) with hz
  have rz : InRun x z (ka x a) := ⟨le_rfl,Sg_mono hN (by omega)⟩
  refine ⟨zsh z x 0,?_⟩
  have key := wd_rs (noTri_hd (hN.zsh z)) (isRS_hd (hN.zsh z)) (ka x b-ka x a+1).toNat
  have s0 : st (zsh z x) = 0 := by rw [rz.st_eq hN]; change Sg x (ka x a)-z = 0; omega
  have hh : hd (zsh z x) = zsh z x := by rw [hd,s0,zsh_zero]
  have rs' : rs (hd (zsh z x)) (((ka x b-ka x a+1).toNat:ℕ):ℤ) = Sg x (ka x b+1)-z := by
    rw [rz.hd_eq hN,rs_shift (noTri_hd hN) (isRS_hd hN),
      show ka x a+(((ka x b-ka x a+1).toNat:ℕ):ℤ) = ka x b+1 by omega]
    unfold Sg at *; omega
  rw [rs',show Dz (hd (zsh z x)) = DD (zsh z x) from rfl,rz.DD_eq hN,wd_zsh,zero_add,hh,wd_zsh,
    zero_add] at key
  rw [← key]
  have a1 := ha.1; have b1 := hb.2
  change Sg x (ka x a) ≤ a at a1
  change b < Sg x (ka x b+1) at b1
  exact wd_infix x (by omega) (by omega)

lemma below (i : ℕ) (hx : x ∈ Xs) {a b : ℤ} (h : a ≤ b) : ∃ cs : List Bool, cs.length = i ∧
    wd x a (b-a+1).toNat <:+:
      Wf (wd (DD^[i] x) (up i x a) (up i x b-up i x a+1).toNat) cs := by
  induction i generalizing x a b with
  | zero => exact ⟨[],rfl,infix_rfl⟩
  | succ i ih =>
    have hN := noTri_of_mem_Xs hx
    obtain ⟨cs,hc,u⟩ := ih (DD_mem_Xs hx) (run_mono hN (ka_run hN a) (ka_run hN b) h).1
    obtain ⟨c,v⟩ := wd_run hx h
    obtain ⟨c',w⟩ := E_infix u c
    refine ⟨cs++[c'],by rw [length_append,hc,length_singleton],?_⟩
    rw [DZ.Ray.Wf_app,Function.iterate_succ_apply]
    exact v.trans w

lemma Wf_infix {u w : List Bool} (h : u <:+: w) (cs : List Bool) :
    ∃ ds : List Bool, ds.length = cs.length ∧ Wf u cs <:+: Wf w ds := by
  induction cs using reverseRecOn with
  | nil => exact ⟨[],rfl,h⟩
  | append_singleton cs c ih =>
    obtain ⟨ds,l,i⟩ := ih
    obtain ⟨c',j⟩ := E_infix i c
    refine ⟨ds++[c'],by rw [length_append,length_append,l]; rfl,?_⟩
    rw [DZ.Ray.Wf_app,DZ.Ray.Wf_app]; exact j

lemma Oc_below {n : ℕ} {z cs : List Bool} (h : Oc n z) : Oc (n+cs.length) (Wf z cs) := by
  obtain ⟨v,hv,i⟩ := h
  obtain ⟨ds,l,j⟩ := Wf_infix i cs
  have := mem_KS.1 hv
  rcases v with _ | ⟨c,s⟩
  · simp at this
  · refine ⟨c :: (s++ds),mem_KS.2 (by rw [length_cons,length_append,l]; rw [length_cons] at this; omega),?_⟩
    exact j.trans (by rw [show Wty (c :: (s++ds)) = Wf [c] (s++ds) from rfl,DZ.Ray.Wf_app]; exact infix_rfl)

lemma Oc.sub {n : ℕ} {u w : List Bool} (h : Oc n w) (i : u <:+: w) : Oc n u := by
  obtain ⟨v,hv,j⟩ := h; exact ⟨v,hv,i.trans j⟩

/-- The short words that occur at all occur up to one height. -/
lemma early (l : ℕ) : ∃ J, ∀ w : List Bool, w.length ≤ l → ∀ n, Oc n w → Oc J w := by
  classical
  suffices ∀ s : Set (List Bool), s.Finite → ∃ J, ∀ w ∈ s, ∀ n, Oc n w → Oc J w from
    this {w | w.length ≤ l} (List.finite_length_le Bool l)
  intro s f
  induction s, f using Set.Finite.induction_on with
  | empty => exact ⟨0,fun _ h => h.elim⟩
  | @insert a s _ _ ih =>
    obtain ⟨J,hJ⟩ := ih
    by_cases h : ∃ n, Oc n a
    · obtain ⟨m,hm⟩ := h
      refine ⟨max J m,fun w hw n o => ?_⟩
      rcases hw with rfl | hw
      · exact Oc_mono (le_max_right ..) hm
      · exact Oc_mono (le_max_left ..) (hJ w hw n o)
    · refine ⟨J,fun w hw n o => ?_⟩
      rcases hw with rfl | hw
      · exact (h ⟨n,o⟩).elim
      · exact hJ w hw n o

lemma sum_rl (w : List Bool) : (DB.rl w).sum = w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [DB.rl_cons]
    split_ifs with h
    · rcases w with _ | ⟨b,w⟩
      · simp at h
      · obtain ⟨n,r,e,-⟩ := DB.rl_head b w
        rw [e] at ih ⊢
        simp only [DB.bump,sum_cons,length_cons] at *; omega
    · rw [sum_cons,ih,length_cons]; ring

lemma rl_sum (w : List Bool) (h : ∀ n ∈ DB.rl w, n ≤ 2) : w.length ≤ 2*(DB.rl w).length := by
  rw [← sum_rl w]
  have := List.sum_le_length_nsmul _ 2 h
  rwa [smul_eq_mul,mul_comm] at this

/-- The places of w in the tiles of height d. -/
def places (d : ℕ) (w : List Bool) : Finset (List Bool × ℕ) :=
  (KS d ×ˢ Finset.range (2^(d+1))).filter fun q => w <+: (Wty q.1).drop q.2

/-- **Lemma 4.** -/
theorem lemma_four : ∃ N : ℕ, ∀ d (w : List Bool), w ≠ [] → Born d w → (places d w).card ≤ N := by
  classical
  obtain ⟨J,hJ⟩ := early 12
  refine ⟨2*3^J,fun d w wn born => ?_⟩
  -- the first word of the chain with at most two runs
  have top : (DB.rl (inn^[d] w)).length ≤ 2 := by
    obtain ⟨v,hv,i⟩ := born.1
    have l := mem_KS.1 hv
    rcases v with _ | ⟨c,s⟩
    · simp at l
    have := inn_tile (z := [c]) (ts := s) i
    rw [show s.length = d by simpa using l] at this
    refine (BL.rl_len _).1.trans (this.length_le.trans (by simp))
  have ex : ∃ p, (DB.rl (inn^[p] w)).length ≤ 2 := ⟨d,top⟩
  set p := Nat.find ex with hp
  have pd : p ≤ d := Nat.find_min' ex top
  have pp : (DB.rl (inn^[p] w)).length ≤ 2 := Nat.find_spec ex
  have pl : ∀ i < p, 3 ≤ (DB.rl (inn^[i] w)).length := fun i hi => by
    have := Nat.find_min ex hi; omega
  obtain ⟨n,rfl⟩ : ∃ n, d = n+p := ⟨d-p,by omega⟩
  have key : ∀ q ∈ places (n+p) w, ∃ x ∈ Xs, kz (n+p) x = q.1 ∧ tl (n+p) x = -(q.2:ℤ) ∧
      (w.length:ℤ) ≤ th (n+p) x ∧ wd x 0 w.length = w := by
    intro q hq
    obtain ⟨h1,h2⟩ := Finset.mem_filter.1 hq
    have a := h2.length_le
    rw [length_drop] at a
    have b := length_pos_iff.2 wn
    obtain ⟨x,hx,h3,h4⟩ := pick (Finset.mem_product.1 h1).1 (j := q.2) (by unfold Lty; omega)
    exact ⟨x,hx,h3,h4,wd_at hx h4 (by rwa [h3])⟩
  -- the height of the word above is bounded
  have nJ : n ≤ J := by
    by_contra hn
    obtain ⟨v,hv,i⟩ := born.1
    obtain ⟨s,t,e⟩ := i
    have wl := length_pos_iff.2 wn
    have ll := congrArg length e
    rw [length_append,length_append] at ll
    obtain ⟨x,hx,h3,h4⟩ := pick hv (j := s.length) (by unfold Lty; omega)
    obtain ⟨h5,h6⟩ := wd_at hx h4 (w := w)
      (by rw [h3,← e,append_assoc,drop_left]; exact prefix_append _ _)
    have h0 : (0:ℤ) ≤ (w.length:ℤ)-1 := by omega
    have wl' : ((w.length:ℤ)-1-0+1).toNat = w.length := by omega
    have c := three_a p hx h0
    rw [wl',h6] at c
    have c4 : (inn^[p] w).length ≤ 4 := by
      refine (rl_sum _ ?_).trans (by omega)
      have o : inn^[p] w <:+: Wty (v.take (n+1)) := by
        have l := mem_KS.1 hv
        rcases v with _ | ⟨c,r⟩
        · simp at l
        have l : r.length = n+p := by simpa using l
        have := inn_tile (u := w) (z := Wf [c] (r.take n)) (ts := r.drop n)
          (by rw [← DZ.Ray.Wf_app,take_append_drop]; exact ⟨s,t,e⟩)
        rw [length_drop,l,Nat.add_sub_cancel_left] at this
        exact this
      have ne : v.take (n+1) ≠ [] := by
        have l := mem_KS.1 hv
        rcases v with _ | ⟨c,r⟩
        · simp at l
        · simp
      exact DB.smooth_infix o (Sr.smooth_Wty ne) 0
    obtain ⟨cs,hc,b⟩ := below p hx h0
    rw [wl',h6] at b
    set z := wd (DD^[p] x) (up p x 0) (up p x ((w.length:ℤ)-1)-up p x 0+1).toNat with hz
    have zl : z.length ≤ 12 := by rw [hz,length_wd]; omega
    have zo : Oc n z := by
      have m0 := up_mem p n hx (z := 0) ⟨(tl_nonpos_th_pos _ hx).1,(tl_nonpos_th_pos _ hx).2⟩
      have m1 := up_mem p n hx (z := (w.length:ℤ)-1)
        ⟨by have := (tl_nonpos_th_pos (n+p) hx).1; omega,by omega⟩
      have mm := (up_mono p hx h0).1
      have hy := Es.it_Xs' p hx
      refine ⟨kz n (DD^[p] x),kz_mem_KS n _,?_⟩
      exact (wd_drop hy m0.1 (by omega)).isInfix.trans (drop_suffix _ _).isInfix
    have o := (Oc_below (cs := cs) (hJ z zl n zo)).sub b
    rw [hc] at o
    exact born.2 (J+p) (by omega) o
  -- the injection
  choose! f f1 f2 f3 f4 f5 using key
  let g : List Bool × ℕ → (_ : List Bool) × ℕ :=
    fun q => ⟨kz n (YY p w (f q)),(-tl n (YY p w (f q))).toNat⟩
  have card : (places (n+p) w).card ≤ ((KS n).sigma fun v => Finset.range (Lty v)).card := by
    refine Finset.card_le_card_of_injOn g (fun q hq => ?_) (fun q hq q' hq' e => ?_)
    · have hy := YY_mem p w (f1 q hq)
      refine Finset.mem_coe.2 (Finset.mem_sigma.2 ⟨kz_mem_KS n _,Finset.mem_range.2 ?_⟩)
      have := tl_nonpos_th_pos n hy
      have := ln_int n hy
      change (-tl n (YY p w (f q))).toNat < Lty (kz n (YY p w (f q)))
      omega
    · have hy := YY_mem p w (f1 q hq); have hy' := YY_mem p w (f1 q' hq')
      have e1 : kz n (YY p w (f q)) = kz n (YY p w (f q')) := congrArg Sigma.fst e
      have e2 : (-tl n (YY p w (f q))).toNat = (-tl n (YY p w (f q'))).toNat :=
        eq_of_heq (Sigma.mk.inj e).2
      have := tl_nonpos_th_pos n hy; have := tl_nonpos_th_pos n hy'
      have r := det p n (f1 q hq) (f1 q' hq') (f4 q hq) (f4 q' hq') (f5 q hq) (f5 q' hq') pl e1
        (by omega)
      rw [f2 q hq,f2 q' hq',f3 q hq,f3 q' hq'] at r
      exact Prod.ext r.1 (by omega)
  refine card.trans ?_
  rw [Finset.card_sigma,Finset.sum_congr rfl fun v _ => Finset.card_range _]
  have e : keysF n = KS n := by ext y; rw [mem_keysF,mem_KS]
  rw [← e,sum_Lty]
  exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) nJ)

/-! ### Lemma 3(b) -/
/-- k bounds the length of the common factors of U and the tiles of height 11. -/
def Cm (U : List Bool) (k : ℕ) : Prop := ∀ u, u <:+: U → Oc 11 u → u.length ≤ k

/-- **Lemma 3(b)**: if the word on [a,b], inside the (n+12)-cell, occurs in a tile of height n+11,
it lies below at most k+8 letters of the row n levels up. -/
theorem three_b {n k : ℕ} (hx : x ∈ Xs) {a b : ℤ} (h : a ≤ b) (h1 : tl (12+n) x ≤ a)
    (h2 : b < th (12+n) x) (c : Cm (Wty (kz 12 (DD^[n] x))) k)
    (o : Oc (11+n) (wd x a (b-a+1).toNat)) :
    up n x b-up n x a+1 ≤ min ((Lty (kz 12 (DD^[n] x)) : ℕ) : ℤ) (k+8) := by
  have hy := Es.it_Xs' n hx
  have ma := up_mem n 12 hx (z := a) ⟨h1,by omega⟩
  have mb := up_mem n 12 hx (z := b) ⟨by omega,h2⟩
  have l := ln_int 12 hy
  refine le_min (by omega) ((three_a n hx h).trans ?_)
  have q : (inn^[n] (wd x a (b-a+1).toNat)).length ≤ k := by
    refine c _ ?_ ?_
    · have i : wd x a (b-a+1).toNat <:+: Wty (kz (12+n) x) :=
        (wd_drop hx h1 (by omega)).isInfix.trans (drop_suffix _ _).isInfix
      have e : kz (12+n) x = kz 12 (DD^[n] x)++(kz (12+n) x).drop 13 := by
        rw [← Es.kz_take n 12 x,add_comm n 12,take_append_drop]
      have := inn_tile (z := Wty (kz 12 (DD^[n] x))) (ts := (kz (12+n) x).drop 13) (u := wd x a (b-a+1).toNat) (by
        rw [show Wf (Wty (kz 12 (DD^[n] x))) ((kz (12+n) x).drop 13) =
            Wty (kz 12 (DD^[n] x)++(kz (12+n) x).drop 13) by
          rw [kz,cons_append]; exact (DZ.Ray.Wf_app ..).symm,← e]
        exact i)
      rwa [length_drop,length_kz,show 12+n+1-13 = n by omega] at this
    · obtain ⟨v,hv,i⟩ := o
      have l := mem_KS.1 hv
      rcases v with _ | ⟨e,r⟩
      · simp at l
      have l : r.length = 11+n := by simpa using l
      have := inn_tile (u := wd x a (b-a+1).toNat) (z := Wf [e] (r.take 11)) (ts := r.drop 11)
        (by rw [← DZ.Ray.Wf_app,take_append_drop]; exact i)
      rw [length_drop,l,Nat.add_sub_cancel_left] at this
      exact ⟨e :: r.take 11,mem_KS.2 (by simp [l]),this⟩
  omega

end Kol.Xb
#print axioms Kol.Xb.lemma_four
#print axioms Kol.Xb.three_b
