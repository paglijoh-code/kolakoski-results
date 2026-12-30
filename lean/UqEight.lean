import UqTrans
import UqShort

/-!
# structure/unique-or-repeated, Lemmas 4 and 5

* `Iz h y z k`: site z of y lies in the k-th h-cell, counted from the h-cell of site 0.
* `core`: the induction of Lemmas 4 and 5. Two rows carry a common word; in the second one all touched letters end
  in one h-cell.
* `eight`: a word of birth height at most h touches at most eight h-cells.
-/

namespace Kol.Uq
open MeasureTheory Set TT Dk FG Filter Topology
open TZ hiding lt

def Iz : ℕ → (ℤ → Bool) → ℤ → ℤ → Prop
  | 0,_,z,k => z = k
  | h+1,y,z,k => ∃ K : ℤ, InRun y z K ∧ Iz h (DD y) K k

lemma Ix.iz {h : ℕ} {y : ℤ → Bool} {i k : ℕ} (H : Ix h y i k) : Iz h y i k := by
  induction h generalizing y i with
  | zero => exact congrArg _ H
  | succ h ih => obtain ⟨K,a,b⟩ := H; exact ⟨K,a,ih b⟩

lemma mono_add {f : ℤ → ℤ} (hf : StrictMono f) {a b : ℤ} (h : a ≤ b) : f a+(b-a) ≤ f b := by
  induction b,h using Int.leInduction with
  | base => simp
  | succ b _ ih => have := hf (show b < b+1 by omega); omega

lemma run_near {y : ℤ → Bool} (hy : NoTri y) {z w K L : ℤ} (h : InRun y z K) (g : InRun y w L) (le : z ≤ w) :
    0 ≤ L-K ∧ L-K ≤ w-z := by
  have mo := strictMono_rs (noTri_hd hy) (isRS_hd hy)
  have h1 := h.1; have h2 := h.2; have g1 := g.1; have g2 := g.2
  have a : K ≤ L := by
    by_contra c
    have := mo.monotone (show L+1 ≤ K by omega)
    omega
  refine ⟨by omega,?_⟩
  rcases a.eq_or_lt with e | l
  · omega
  · have := mono_add mo (show K+1 ≤ L by omega); omega

lemma run_step {y : ℤ → Bool} (hy : NoTri y) {z K L : ℤ} (h : InRun y z K) (g : InRun y (z+1) L) :
    (L = K ∧ y (z+1) = y z) ∨ (L = K+1 ∧ y (z+1) ≠ y z) := by
  have a := run_near hy h g (by omega)
  have p := h.letter hy
  have q := g.letter hy
  rcases (show L = K ∨ L = K+1 by omega) with rfl | rfl
  · exact .inl ⟨rfl,by rw [p,q]⟩
  · refine .inr ⟨rfl,?_⟩
    rw [p,q,Int.bodd_add]
    cases y 0 <;> cases K.bodd <;> decide

lemma run_start {y : ℤ → Bool} (hy : NoTri y) {z K : ℤ} (h : InRun y z K) (g : InRun y (z-1) (K-1)) :
    DD y K = decide (y (z+1) = y z) := by
  have e : z = st y+rs (hd y) K := by
    have a := h.1; have b := g.2
    rw [sub_add_cancel] at b; omega
  have r : rs (hd y) (K+1) = rs (hd y) K+val (DD y K) := rs_succ_eq (noTri_hd hy) (isRS_hd hy) K
  obtain ⟨L,hL⟩ := exists_inRun hy (z+1)
  have b := hL.1; have c := hL.2
  rcases run_step hy h hL with ⟨rfl,f⟩ | ⟨rfl,f⟩
  · rw [r] at c
    cases d : DD y L
    · rw [d] at c; simp only [val,Bool.false_eq_true,ite_false] at c; push_cast at c; omega
    · simp [f]
  · rw [r] at b
    cases d : DD y K
    · simp [f]
    · rw [d] at b; simp only [val,ite_true] at b; push_cast at b; omega

/-- The runs of a common word are counted alike in both rows. -/
lemma align {y y' : ℤ → Bool} (hy : NoTri y) (hy' : NoTri y') {c c' K K' : ℤ} {N : ℕ}
    (e : ∀ j : ℕ, j ≤ N → y (c+j) = y' (c'+j)) (h : InRun y c K) (h' : InRun y' c' K') (t : ℕ) (ht : t ≤ N)
    {L L' : ℤ} (g : InRun y (c+t) L) (g' : InRun y' (c'+t) L') : L-K = L'-K' := by
  induction t generalizing L L' with
  | zero =>
    rw [Nat.cast_zero,add_zero] at g g'
    have := run_near hy h g le_rfl
    have := run_near hy' h' g' le_rfl
    omega
  | succ t ih =>
    obtain ⟨M,hM⟩ := exists_inRun hy (c+t)
    obtain ⟨M',hM'⟩ := exists_inRun hy' (c'+t)
    have i := ih (by omega) hM hM'
    have p := e t (by omega)
    have q := e (t+1) ht
    push_cast at q g g'
    rw [← add_assoc] at q g g'
    rw [← add_assoc] at q
    have a := run_step hy hM g
    have b := run_step hy' hM' g'
    rw [p,q] at a
    rcases a with ⟨a,a'⟩ | ⟨a,a'⟩ <;> rcases b with ⟨b,b'⟩ | ⟨b,b'⟩
    · omega
    · exact absurd a' b'
    · exact absurd b' a'
    · omega

lemma cell_near (h : ℕ) {y : ℤ → Bool} (hy : y ∈ Xs) {a b k l : ℤ} (A : Iz h y a k) (B : Iz h y b l)
    (le : a ≤ b) : 0 ≤ l-k ∧ l-k ≤ b-a := by
  induction h generalizing y a b with
  | zero => have A : a = k := A; have B : b = l := B; omega
  | succ h ih =>
    obtain ⟨K,p,q⟩ := A
    obtain ⟨L,r,s⟩ := B
    have := run_near (noTri_of_mem_Xs hy) p r le
    have := ih (DD_mem_Xs hy) q s (by omega)
    omega

/-- Lemma 4: at most four runs are touched on one side. -/
lemma fringe {y : ℤ → Bool} (hy : y ∈ Xs) {a c K L : ℤ} (h : InRun y a K) (g : InRun y c L) (le : c-a ≤ 4) :
    L-K ≤ 3 := by
  by_contra co
  have nt := noTri_of_mem_Xs hy
  have mo := strictMono_rs (noTri_hd nt) (isRS_hd nt)
  have r (j : ℤ) : rs (hd y) (j+1) = rs (hd y) j+val (DD y j) := rs_succ_eq (noTri_hd nt) (isRS_hd nt) j
  have r1 := r (K+1); have r2 := r (K+1+1); have r3 := r (K+1+1+1)
  have m := mo.monotone (show K+1+1+1+1 ≤ L by omega)
  have h2 := h.2; have g1 := g.1
  have v1 := vb (DD y (K+1)); have v2 := vb (DD y (K+1+1)); have v3 := vb (DD y (K+1+1+1))
  have f1 : DD y (K+1) = false := vf (by omega)
  have f2 : DD y (K+1+1) = false := vf (by omega)
  have f3 : DD y (K+1+1+1) = false := vf (by omega)
  refine noTri_of_mem_Xs (DD_mem_Xs hy) (K+1) ⟨by rw [f1,f2],?_⟩
  rw [f2,show K+1+2 = K+1+1+1 by ring,f3]

theorem core (h : ℕ) {y y' : ℤ → Bool} (hy : y ∈ Xs) (hy' : y' ∈ Xs) {a c b a' c' b' k l m : ℤ} (N : ℕ)
    (ac : a ≤ c) (ac4 : c-a ≤ 4) (db : c+N ≤ b) (db4 : b-(c+N) ≤ 4) (ac' : a' ≤ c') (db' : c'+N ≤ b')
    (e : ∀ j : ℕ, j ≤ N → y (c+j) = y' (c'+j)) (al : (a = c ∧ b = c+N) ∨ (a' < c' ∧ c'+N < b'))
    (A : Iz h y a k) (B : Iz h y b l) (A' : Iz h y' a' m) (B' : Iz h y' b' m) : l-k ≤ 7 := by
  induction h generalizing y y' a c b a' c' b' N with
  | zero =>
    have A : a = k := A; have B : b = l := B; have A' : a' = m := A'; have B' : b' = m := B'
    omega
  | succ h ih =>
    obtain ⟨Ka,ha,A⟩ := A
    obtain ⟨Kb,hb,B⟩ := B
    obtain ⟨Ka',ha',A'⟩ := A'
    obtain ⟨Kb',hb',B'⟩ := B'
    have nt := noTri_of_mem_Xs hy
    have nt' := noTri_of_mem_Xs hy'
    obtain ⟨Kc,hc⟩ := exists_inRun nt c
    obtain ⟨Kd,hd'⟩ := exists_inRun nt (c+N)
    obtain ⟨Kc',hc'⟩ := exists_inRun nt' c'
    obtain ⟨Kd',hd''⟩ := exists_inRun nt' (c'+N)
    have f1 := fringe hy ha hc ac4
    have f2 := fringe hy hd' hb db4
    have n1 := run_near nt ha hc ac
    have n2 := run_near nt hd' hb db
    have n3 := run_near nt hc hd' (by omega)
    have n1' := run_near nt' ha' hc' ac'
    have n2' := run_near nt' hd'' hb' db'
    have al' := align nt nt' e hc hc' N le_rfl hd' hd''
    by_cases sm : Kd-Kc ≤ 1
    · have := cell_near h (DD_mem_Xs hy) A B (by omega); omega
    · obtain ⟨M,hM⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ Kd-Kc-2 by omega)
      refine ih (DD_mem_Xs hy) (DD_mem_Xs hy') (a := Ka) (c := Kc+1) (b := Kb) (a' := Ka') (c' := Kc'+1)
        (b' := Kb') M (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
        (.inr ⟨by omega,by omega⟩) A B A' B'
      intro j hj
      have mo := strictMono_rs (noTri_hd nt) (isRS_hd nt)
      have m1 := mo.monotone (show Kc+1 ≤ Kc+1+j by omega)
      have m2 := mo (show Kc+1+j < Kd by omega)
      have m3 := mo (show Kc+1+j < Kc+1+j+1 by omega)
      have m4 := mo (show Kc+1+j-1 < Kc+1+j by omega)
      have c2 := hc.2; have d1 := hd'.1
      obtain ⟨t,ht⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ st y+rs (hd y) (Kc+1+j)-c-1 by omega)
      have z1 : InRun y (c+(t+1:ℕ)) (Kc+1+j) := ⟨by push_cast; omega,by push_cast; omega⟩
      have z0 : InRun y (c+t) (Kc+1+j-1) := ⟨by omega,by rw [sub_add_cancel]; omega⟩
      obtain ⟨L1,g1⟩ := exists_inRun nt' (c'+(t+1:ℕ))
      obtain ⟨L0,g0⟩ := exists_inRun nt' (c'+t)
      have b1 := align nt nt' e hc hc' (t+1) (by omega) z1 g1
      have b0 := align nt nt' e hc hc' t (by omega) z0 g0
      obtain rfl : L1 = Kc'+1+j := by omega
      obtain rfl : L0 = Kc'+1+j-1 := by omega
      have s1 := run_start nt z1 (by rw [show c+((t+1:ℕ):ℤ)-1 = c+t by push_cast; ring]; exact z0)
      have s2 := run_start nt' g1 (by rw [show c'+((t+1:ℕ):ℤ)-1 = c'+t by push_cast; ring]; exact g0)
      have e1 := e (t+1) (by omega)
      have e2 := e (t+1+1) (by omega)
      rw [s1,s2,e1,show c+((t+1:ℕ):ℤ)+1 = c+((t+1+1:ℕ):ℤ) by push_cast; ring,e2]
      push_cast; rw [add_assoc c' (t+1) 1]

lemma cell_zero (h : ℕ) {y : ℤ → Bool} (hy : y ∈ Xs) {z : ℤ} (g : tl h y ≤ z ∧ z < th h y) : Iz h y z 0 := by
  induction h generalizing y z with
  | zero => simp only [tl,th] at g; exact (by omega : z = 0)
  | succ h ih =>
    obtain ⟨K,hK⟩ := exists_inRun (noTri_of_mem_Xs hy) z
    exact ⟨K,hK,ih (DD_mem_Xs hy) ((idx_iff hy hK).1 g)⟩

/-- **Lemma 5.** A word of birth height at most h touches at most eight h-cells. -/
theorem eight {h : ℕ} {y : ℤ → Bool} (hy : y ∈ Xs) {i k : ℕ} (b : Br h (wd y 0 (i+1))) (H : Ix h y i k) : k ≤ 7 := by
  obtain ⟨c,ts,l,u,v,e⟩ := b
  have ks : c::ts ∈ KS h := mem_KS.2 (by simp [l])
  have pos : 0 < nu.real {x | kz h x = c::ts} := by rw [nu_kz ks]; exact HH_pos ks
  obtain ⟨x,hx,hk⟩ : ∃ x ∈ Xs, kz h x = c::ts := by
    by_contra co
    push Not at co
    have : nu {x | kz h x = c::ts} = 0 := by
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [ae_Xs nu_mem] with x hx; exact co x hx
    rw [Measure.real,this] at pos; simp at pos
  have t := wd_tile h hx
  rw [hk,show Wty (c::ts) = W c ts from rfl,← e] at t
  have len := congrArg List.length t
  simp only [length_wd,List.length_append] at len
  have tb := tl_nonpos_th_pos h hx
  have w : wd x (tl h x+u.length) (i+1) = wd y 0 (i+1) := by
    rw [len,Nat.add_assoc,wd_add,wd_add] at t
    rw [List.append_assoc] at t
    have t1 := (List.append_inj t (by simp)).2
    exact (List.append_inj t1 (by simp)).1
  have lt (j : ℕ) (hj : j ≤ i) : y (0+j) = x (tl h x+u.length+j) := by
    have := congrArg (fun q => q[j]?) w
    simp only [wd] at this
    rw [List.getElem?_ofFn,List.getElem?_ofFn] at this
    have p : j < i+1 := by omega
    simpa [p] using this.symm
  have := core h hy hx (a := 0) (c := 0) (b := i) (a' := tl h x+u.length) (c' := tl h x+u.length)
    (b' := tl h x+u.length+i) i le_rfl (by omega) (by omega) (by omega) le_rfl le_rfl lt
    (.inl ⟨rfl,by omega⟩) (cell_zero h hy (tl_nonpos_th_pos h hy)) H.iz
    (cell_zero h hx ⟨by omega,by omega⟩) (cell_zero h hx ⟨by omega,by omega⟩)
  omega

end Kol.Uq
