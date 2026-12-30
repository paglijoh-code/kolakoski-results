import BcLaw

/-!
# structure/balanced-columns, Section 3: the phases over Z are forks

`Zs` is the set Z of the note: the y in X_K for which both sequences with run lengths y (and a run
start at 0) lie in X_K.

* `realize`: a long window of a two-sided sequence, seen in K, is lifted as often as one likes;
* `phase_fork`: **a phase of a k-start of an element of Z is a fork of length k**;
* `type_len`: the tiles of X_K have the lengths (3).
-/

namespace Kol.Bc
open Finset Filter Topology Oa
open Kol.Strips Kol.DZ Kol.TT Kol.TZ Kol.OM

variable {k : ℕ}

/-- The two-sided sequence z, seen from 0, agrees with K, seen from p, on [-N,N). -/
def Near (z : ℤ → Bool) (N p : ℕ) : Prop :=
  N ≤ p ∧ ∀ i : ℤ, -(N : ℤ) ≤ i → i < N → Kol.k ((p : ℤ)+i).toNat = z i

lemma near_seg {z : ℤ → Bool} {N p : ℕ} (h : Near z N p) {a : ℤ} {n b : ℕ} (ha : -(N : ℤ) ≤ a)
    (hn : a+n ≤ N) (hb : (b : ℤ) = p+a) : seg b (b+n) = wd z a n := by
  rw [← TT.ofFn_k]
  refine congrArg List.ofFn (funext fun i => ?_)
  rw [← h.2 (a+i) (by omega) (by omega)]
  congr 1; omega

lemma step_up {z : ℤ → Bool} (hz : z ∈ Xs) (h0 : IsRS z 0) (n : ℕ) :
    ∃ N, 1 ≤ N ∧ ∀ p, Near z N p → ∃ q, P q = p ∧ q.bodd = z 0 ∧ Near (Dz z) n q := by
  have hN := noTri_of_mem_Xs hz
  set r := rs z (-(n : ℤ)) with hr
  have r0 : r ≤ 0 := by
    have := (strictMono_rs hN h0).monotone (show -(n : ℤ) ≤ 0 by omega)
    rwa [rs_zero] at this
  set v := wd (Dz z) (-(n : ℤ)) (n+n) with hv
  set y := zsh r z with hy
  have yX : y ∈ Xs := zsh_mem_Xs hz _
  have y0 : IsRS y 0 := isRS_zsh.2 (by rw [zero_add]; exact isRS_rs hN h0 _)
  have yD : Dz y = zsh (-(n : ℤ)) (Dz z) := Dz_shift hN h0 _
  have lv : v.length = n+n := length_wd _ _ _
  have sh : rs y n = -r := by
    have := cu_shift (h := 1) hz ⟨h0,trivial⟩ (-(n : ℤ)) n
    change rs y n = rs z (-(n : ℤ)+n)-r at this
    rw [this,neg_add_cancel,rs_zero,zero_sub]
  have len : valsum (wd (Dz z) (-(n : ℤ)) n) = (-r).toNat := by
    have := congrArg List.length (TT.wd_rs (noTri_of_mem_Xs yX) y0 n)
    rw [length_wd,length_E,sh,yD,wd_zsh,zero_add] at this
    exact this.symm
  have F : wd z (r-1) (Fr (y 0) v).length = Fr (y 0) v := by
    rw [wd_Fr_iff hN,sub_add_cancel]
    refine ⟨y0,by simp [hy],?_⟩
    rw [← hy,yD,wd_zsh,zero_add,lv]
  refine ⟨(-r).toNat+1+(Fr (y 0) v).length,by omega,fun p hp => ?_⟩
  set L := (Fr (y 0) v).length with hL
  have L2 : v.length+2 ≤ L := by
    rw [hL,Fr,Fx,List.length_cons,List.length_append,length_E,valsum_eq]; simp
  obtain ⟨b,hb⟩ : ∃ b : ℕ, (b : ℤ) = p+(r-1) := ⟨((p : ℤ)+(r-1)).toNat,by have := hp.1; omega⟩
  have g := near_seg hp (a := r-1) (n := L) (by omega) (by omega) hb
  rw [F] at g
  have e : Fr (y 0) v = Breaks.pad (y 0) v := by simp [Fr,Fx,Breaks.pad]
  rw [e,show b+L = (b+L-1)+1 by omega] at g
  obtain ⟨x,hx,-,h2⟩ := Breaks.decode (by omega) g
  rw [lv] at h2
  have s1 : seg x (x+n) = wd (Dz z) (-(n : ℤ)) n := by
    have := congrArg (List.take n) h2
    rw [← seg_append (show x ≤ x+n by omega) (show x+n ≤ x+(n+n) by omega),hv,wd_add,
      List.take_left' (by rw [length_seg]; omega),List.take_left' (length_wd _ _ _)] at this
    exact this
  have Pq : P (x+n) = p := by
    rw [P_eq_add (show x ≤ x+n by omega),s1,len,hx]; omega
  refine ⟨x+n,Pq,?_,by omega,fun i i1 i2 => ?_⟩
  · have := hp.2 0 (by omega) (by omega)
    rw [add_zero,Int.toNat_natCast,← Pq,k_P] at this
    exact this
  · obtain ⟨j,hj⟩ : ∃ j : ℕ, (j : ℤ) = n+i := ⟨((n : ℤ)+i).toNat,by omega⟩
    have := congrArg (fun w => w.getD j false) h2
    rw [FC.seg_getD (by omega),hv,wd,List.getD_eq_getElem _ _ (by simp; omega),List.getElem_ofFn]
      at this
    rw [show (((x+n : ℕ) : ℤ)+i).toNat = x+j by omega,this]
    congr 1
    dsimp only
    omega

/-- **Going up in K** m times from a long window of z. -/
theorem realize : ∀ (m : ℕ) {z : ℤ → Bool} (_ : z ∈ Xs) (_ : St m z) (n : ℕ),
    ∃ N, 1 ≤ N ∧ ∀ p, Near z N p →
      ∃ x, P^[m] x = p ∧ phs m x = DZ.kp m z ∧ Near (Dz^[m] z) n x
  | 0, z, _, _, n => ⟨n+1,by omega,fun p hp => ⟨p,rfl,rfl,by have := hp.1; omega,
      fun i i1 i2 => hp.2 i (by omega) (by omega)⟩⟩
  | m+1, z, hz, hS, n => by
    obtain ⟨N₁,-,h1⟩ := realize m (Dz_mem_Xs hz hS.1) hS.2 n
    obtain ⟨N,N0,h2⟩ := step_up hz hS.1 N₁
    refine ⟨N,N0,fun p hp => ?_⟩
    obtain ⟨q,q1,q2,q3⟩ := h2 p hp
    obtain ⟨x,x1,x2,x3⟩ := h1 q q3
    refine ⟨x,by rw [Function.iterate_succ_apply',x1,q1],?_,x3⟩
    rw [Kol.phs_snoc m x,x2]
    change _++[(P^[m] x).bodd] = _
    rw [x1,q2]; rfl

/-- The windows of an element of X_K occur in K arbitrarily far to the right. -/
lemma near_exists {z : ℤ → Bool} (hz : z ∈ FC.Yh) (N B : ℕ) : ∃ p ≥ B, Near z N p := by
  obtain ⟨q,hq⟩ := hz (-((B+N : ℕ) : ℤ)) (B+N+N)
  refine ⟨q+B+N,by omega,by omega,fun i i1 i2 => ?_⟩
  obtain ⟨j,hj⟩ : ∃ j : ℕ, (j : ℤ) = B+N+i := ⟨((B : ℤ)+N+i).toNat,by omega⟩
  have := congrArg (fun w => w.getD j false) hq
  rw [FC.seg_getD (by omega),wd,List.getD_eq_getElem _ _ (by simp; omega),List.getElem_ofFn] at this
  rw [show (((q+B+N : ℕ) : ℤ)+i).toNat = q+j by omega,← this]
  congr 1
  dsimp only
  push_cast; omega

lemma Yh_Xs {z : ℤ → Bool} (h : z ∈ FC.Yh) : z ∈ Xs := Yh_sub_Xs h

/-- The phase of a k-start of an element of X_K occurs in K arbitrarily far to the right. -/
lemma phase_often {z : ℤ → Bool} (hz : z ∈ FC.Yh) (hS : St k z) : often k (DZ.kp k z) := by
  intro B
  obtain ⟨N,-,h⟩ := realize k (Yh_Xs hz) hS 0
  obtain ⟨p,hp,hn⟩ := near_exists hz N (P^[k] B)
  obtain ⟨x,x1,x2,-⟩ := h p hn
  exact ⟨x,(RO.P_strictMono.iterate k).le_iff_le.1 (by rw [x1]; exact hp),x2⟩

/-- A type of a k-tile of X_K is a type of a k-tile of K. -/
lemma type_real {z : ℤ → Bool} (hz : z ∈ FC.Yh) {e : Ed k} (h : z ∈ Ty e) :
    ∃ x, e = (fz k x,Kol.k x) := by
  obtain ⟨N,-,g⟩ := realize k (Yh_Xs hz) h.1 1
  obtain ⟨p,-,hn⟩ := near_exists hz N 0
  obtain ⟨x,-,x2,x3⟩ := g p hn
  refine ⟨x,Prod.ext (Subtype.ext (h.2.1.symm.trans x2.symm)) ?_⟩
  have := x3.2 0 (by omega) (by omega)
  rw [add_zero,Int.toNat_natCast] at this
  exact h.2.2.symm.trans this.symm

/-- **The lengths (3)** for the tiles of X_K. -/
lemma type_len {z : ℤ → Bool} (hz : z ∈ FC.Yh) {e : Ed k} (h : z ∈ Ty e) {j : ℕ} (hj : j ≤ k) :
    (el 1 2 j e : ℝ) ≤ 2*(5/3)^j := by
  obtain ⟨x,rfl⟩ := type_real hz h
  rw [el_K hj]; linarith [len_le j x]

/-- The set Z of the note. -/
def Zs : Set (ℤ → Bool) := {y | ∃ x ∈ FC.Yh, IsRS x 0 ∧ OM.cpl x ∈ FC.Yh ∧ Dz x = y}

lemma Zs_Yh : Zs ⊆ FC.Yh := by
  rintro _ ⟨x,hx,h0,-,rfl⟩; exact OM.Dz_mem_Yh hx h0

/-- **Phases over Z are forks.** -/
theorem phase_fork {y : ℤ → Bool} (hy : y ∈ Zs) (hS : St k y) : DZ.kp k y ∈ branches k := by
  obtain ⟨x,hx,h0,hc,rfl⟩ := hy
  have a : child (x 0) (DZ.kp k (Dz x)) ∈ V (k+1) := recurring.2 (phase_often (k := k+1) hx ⟨h0,hS⟩)
  have c0 : IsRS (OM.cpl x) 0 := fun e => h0 (by simpa [OM.cpl] using e)
  have b : child (!x 0) (DZ.kp k (Dz x)) ∈ V (k+1) := by
    have := recurring.2 (phase_often (k := k+1) hc ⟨c0,by rw [Dz_cpl]; exact hS⟩)
    rw [DZ.kp,Dz_cpl] at this
    exact this
  rw [branches,mem_inter,side_iff,side_iff]
  cases e : x 0 <;> rw [e] at a b
  · exact ⟨a,b⟩
  · exact ⟨b,a⟩

end Kol.Bc
#print axioms Kol.Bc.phase_fork
#print axioms Kol.Bc.type_len
