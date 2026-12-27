import BhMass
import LlSpread

/-! balanced-hull, section 3: histories, positions of descendants, and the functions F_n. -/
namespace Kol.Bh
open List Set MeasureTheory Filter Topology Kol.TT Kol.TZ Kol.FG Kol.DZ
open Kol.OM (MinSub)

variable {H A A' : Sh BX} {c : ℕ → Sh BX} {ω ω' : ℕ → Bool} {x y z u v h h' : ℤ → Bool}
  {a b k m : ℤ} {j n l : ℕ} {e : Bool}

open Classical in
/-- The letter of the step to A': the wished letter b if it is allowed, and the other one if not. -/
noncomputable def ch (A' : Sh BX) (b : Bool) (z : ℤ → Bool) : Bool := if z ∈ Al A' b then b else !b

/-- The history of y with the wishes ω; at a locked step the wish has no influence. -/
noncomputable def hist (c : ℕ → Sh BX) (ω : ℕ → Bool) (y : ℤ → Bool) : ℕ → ℤ → Bool
  | 0 => y
  | j+1 => lf (ch (c (j+1)) (ω j) (hist c ω y j)) (hist c ω y j)

/-- Where the descendants of place k start after j steps. -/
noncomputable def pos' (c : ℕ → Sh BX) (ω : ℕ → Bool) (y : ℤ → Bool) : ℕ → ℤ → ℤ
  | 0 => fun k => k
  | j+1 => fun k => rs (hist c ω y (j+1)) (pos' c ω y j k)

lemma ch_mem (s : T A' = A) (hz : z ∈ A.1) (b : Bool) : z ∈ Al A' (ch A' b z) := by
  unfold ch
  split_ifs with q
  · exact q
  · obtain ⟨e,he⟩ := lift_or A' (by rwa [s])
    rcases Bool.eq_or_eq_not e b with rfl | rfl
    · exact absurd he q
    · exact he

lemma ch_free (s : T A' = A) (hs : DZ.Sym A'.1) (hz : z ∈ A.1) (b : Bool) : ch A' b z = b := by
  unfold ch
  rw [ite_eq_left]
  exact lift_both hs (by rwa [s]) b

lemma al_locked (s : T A' = A) (hm : MinSub A'.1) (hs : ¬ DZ.Sym A'.1) (hz : z ∈ A.1) (b e : Bool) :
    z ∈ Al A' e ↔ e = ch A' b z := by
  obtain ⟨β,h1,-⟩ := lemma94 s hm hs
  have k := (h1 z hz _).1 (ch_mem s hz b)
  rw [k]; exact h1 z hz e

lemma ch_congr (q : ∀ e, y ∈ Al A' e ↔ z ∈ Al A' e) (b : Bool) : ch A' b y = ch A' b z := by
  unfold ch
  by_cases w : y ∈ Al A' b
  · rw [ite_eq_left w,ite_eq_left ((q b).1 w)]
  · rw [ite_eq_right w,ite_eq_right fun t => w ((q b).2 t)]

lemma hist_mem (C : Chain H c) (hy : y ∈ (c 0).1) : ∀ j, hist c ω y j ∈ (c j).1
  | 0 => hy
  | j+1 => ch_mem (C.step j) (hist_mem C hy j) _

lemma mem_X (hy : y ∈ A.1) : y ∈ Xs := BX.sub (A.2.sub hy)

lemma lf_ok (hy : y ∈ Xs) (e : Bool) : NoTri (lf e y) ∧ IsRS (lf e y) 0 ∧ lf e y 0 = e :=
  ⟨noTri_of_mem_Xs (lf_mem hy e).1,(lf_mem hy e).2.1,(lf_mem hy e).2.2⟩

lemma pos_mono (C : Chain H c) (hy : y ∈ (c 0).1) : ∀ j, StrictMono (pos' c ω y j)
  | 0 => strictMono_id
  | j+1 => by
    have q := lf_ok (mem_X (hist_mem (ω := ω) C hy j)) (ch (c (j+1)) (ω j) (hist c ω y j))
    exact (strictMono_rs q.1 q.2.1).comp (pos_mono C hy j)

lemma pos_zero : ∀ j, pos' c ω y j 0 = 0
  | 0 => rfl
  | j+1 => by change rs _ (pos' c ω y j 0) = 0; rw [pos_zero j,rs_zero]

lemma hist_congr (q : ∀ i < j, ω i = ω' i) :
    hist c ω y j = hist c ω' y j ∧ pos' c ω y j = pos' c ω' y j := by
  induction j with
  | zero => exact ⟨rfl,rfl⟩
  | succ j ih =>
    obtain ⟨p,r⟩ := ih fun i hi => q i (by omega)
    have t : hist c ω y (j+1) = hist c ω' y (j+1) := by
      change lf (ch _ (ω j) (hist c ω y j)) (hist c ω y j) = lf (ch _ (ω' j) (hist c ω' y j)) _
      rw [p,q j (by omega)]
    refine ⟨t,funext fun k => ?_⟩
    change rs (hist c ω y (j+1)) (pos' c ω y j k) = rs (hist c ω' y (j+1)) (pos' c ω' y j k)
    rw [t,r]

/-- Reading an expansion from another run. -/
lemma lf_zsh (hy : h ∈ Xs) (e : Bool) (m : ℤ) :
    lf (e ^^ m.bodd) (zsh m h) = zsh (rs (lf e h) m) (lf e h) := by
  obtain ⟨n,s,l⟩ := lf_ok hy e
  have q : zsh (rs (lf e h) m) (lf e h) ∈ Q (e ^^ m.bodd) :=
    ⟨(OM.inv_all BX.inv _ _).2 (lf_mem hy e).1,isRS_zsh.2 (by simpa using isRS_rs n s m),by
      rw [zsh_apply,zero_add,letter_rsZ n s,l]⟩
  have := lf_Dz q
  rwa [Dz_shift n s,Dz_lf hy] at this

/-- Common letters on an interval give common expansions. -/
lemma lf_agree (hy : h ∈ Xs) (hy' : h' ∈ Xs) (a0 : a ≤ 0) (b0 : 0 ≤ b)
    (q : ∀ k, a ≤ k → k < b → h k = h' k) (e : Bool) :
    (∀ k, a ≤ k → k ≤ b → rs (lf e h) k = rs (lf e h') k) ∧
      ∀ k, rs (lf e h) a ≤ k → k < rs (lf e h) b → lf e h k = lf e h' k := by
  obtain ⟨n,s,l⟩ := lf_ok hy e
  obtain ⟨n',s',l'⟩ := lf_ok hy' e
  have r : ∀ k, a ≤ k → k ≤ b → rs (lf e h) k = rs (lf e h') k := fun k =>
    rs_congr n s n' s' (fun k p1 p2 => by rw [Dz_lf hy,Dz_lf hy']; exact q k p1 p2) a0 b0
  refine ⟨r,fun k k1 k2 => ?_⟩
  obtain ⟨i,i1,i2⟩ := exists_idx (rs_lt_succ n s) k
  have m := strictMono_rs n s
  have b1 : i < b := m.lt_iff_lt.1 (i1.trans_lt k2)
  have b2 : a < i+1 := m.lt_iff_lt.1 (k1.trans_lt i2)
  rw [((inRun_iff s).2 ⟨i1,i2⟩ : InRun (lf e h) k i).letter n,
    ((inRun_iff s').2 ⟨r i (by omega) (by omega) ▸ i1,r (i+1) (by omega) (by omega) ▸ i2⟩ :
      InRun (lf e h') k i).letter n',l,l']

/-- Two histories with the same letters agree on the descendants of a common word. -/
lemma agree (C : Chain H c) (hu : u ∈ (c 0).1) (hv : v ∈ (c 0).1) (a0 : a ≤ 0) (b0 : 0 ≤ b)
    (q : ∀ k, a ≤ k → k < b → u k = v k) (j : ℕ)
    (s : ∀ i < j, ch (c (i+1)) (ω i) (hist c ω u i) = ch (c (i+1)) (ω i) (hist c ω v i)) :
    (∀ k, a ≤ k → k ≤ b → pos' c ω u j k = pos' c ω v j k) ∧
      ∀ k, pos' c ω u j a ≤ k → k < pos' c ω u j b → hist c ω u j k = hist c ω v j k := by
  induction j with
  | zero => exact ⟨fun _ _ _ => rfl,q⟩
  | succ j ih =>
    obtain ⟨p,g⟩ := ih fun i hi => s i (by omega)
    have mu := (pos_mono (ω := ω) C hu j).monotone
    have z := pos_zero (c := c) (ω := ω) (y := u) j
    have t := lf_agree (mem_X (hist_mem (ω := ω) C hu j)) (mem_X (hist_mem (ω := ω) C hv j))
      (z ▸ mu a0) (z ▸ mu b0) g (ch (c (j+1)) (ω j) (hist c ω u j))
    have e : hist c ω v (j+1) =
        lf (ch (c (j+1)) (ω j) (hist c ω u j)) (hist c ω v j) := by rw [s j (by omega)]; rfl
    refine ⟨fun k k1 k2 => ?_,fun k k1 k2 => ?_⟩
    · change rs (hist c ω u (j+1)) (pos' c ω u j k) = rs (hist c ω v (j+1)) (pos' c ω v j k)
      rw [e,← p k k1 k2]
      exact t.1 _ (mu k1) (mu k2)
    · rw [e]; exact t.2 k k1 k2

open Classical in
/-- The operator T_j of the note, on functions of the next member. -/
noncomputable def tr (A' : Sh BX) (φ : (ℤ → Bool) → ℤ) (y : ℤ → Bool) : ℤ :=
  ∑ e : Bool, if y ∈ Al A' e then φ (lf e y)+(if y 0 = true then φ (zsh 1 (lf e y)) else 0) else 0

/-- F_n for the chain from member j on. -/
noncomputable def F (c : ℕ → Sh BX) : ℕ → ℕ → (ℤ → Bool) → ℤ
  | 0, _ => fun _ => 1
  | n+1, j => tr (c (j+1)) (F c n (j+1))

open Classical in
/-- T_j read at place m of h. -/
lemma tr_zsh (hy : h ∈ Xs) (m : ℤ) (φ : (ℤ → Bool) → ℤ) : tr A' φ (zsh m h) =
    ∑ e : Bool, if h ∈ Al A' e then φ (zsh (rs (lf e h) m) (lf e h))+
      (if h m = true then φ (zsh (rs (lf e h) m+1) (lf e h)) else 0) else 0 := by
  let f (e : Bool) : ℤ := if zsh m h ∈ Al A' e then φ (lf e (zsh m h))+
    (if zsh m h 0 = true then φ (zsh 1 (lf e (zsh m h))) else 0) else 0
  have r : ∑ e, f e = ∑ e, f (e ^^ m.bodd) := by
    cases m.bodd <;> simp [add_comm]
  change ∑ e, f e = _
  rw [r]
  refine Finset.sum_congr rfl fun e _ => ?_
  have i : zsh m h ∈ Al A' (e ^^ m.bodd) ↔ h ∈ Al A' e := by
    change lf _ _ ∈ A'.1 ↔ lf e h ∈ A'.1
    rw [lf_zsh hy]; exact OM.inv_all A'.2.inv _ _
  simp only [f,i,lf_zsh hy,zsh_zsh,zsh_apply,zero_add,add_comm (1 : ℤ)]

/-- If the letters of two points agree in all histories, so do the functions F_n at each place
of their common word. -/
theorem same (C : Chain H c) (hu : u ∈ (c 0).1) (hv : v ∈ (c 0).1) (a0 : a ≤ 0) (b0 : 0 ≤ b)
    (q : ∀ k, a ≤ k → k < b → u k = v k)
    (d : ∀ ω j e, hist c ω u j ∈ Al (c (j+1)) e ↔ hist c ω v j ∈ Al (c (j+1)) e) (n : ℕ) :
    ∀ j ω m, pos' c ω u j a ≤ m → m < pos' c ω u j b →
      F c n j (zsh m (hist c ω u j)) = F c n j (zsh m (hist c ω v j)) := by
  classical
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro j ω m m1 m2
    have hU := mem_X (hist_mem (ω := ω) C hu j)
    have hV := mem_X (hist_mem (ω := ω) C hv j)
    have g := agree C hu hv a0 b0 q j fun i _ => ch_congr (d ω i) (ω i)
    change tr _ _ _ = tr _ _ _
    rw [tr_zsh hU,tr_zsh hV]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [← d ω j e,← g.2 m m1 m2]
    by_cases s : hist c ω u j ∈ Al (c (j+1)) e
    swap
    · simp only [s,ite_false]
    simp only [s,ite_true]
    let ω' := Function.update ω j e
    have w (i : ℕ) (hi : i < j) : ω' i = ω i := Function.update_of_ne (by omega) _ _
    have we : ω' j = e := Function.update_self _ _ _
    have pu := hist_congr (c := c) (y := u) w
    have pv := hist_congr (c := c) (y := v) w
    have eu : hist c ω' u (j+1) = lf e (hist c ω u j) := by
      change lf (ch _ (ω' j) (hist c ω' u j)) (hist c ω' u j) = _
      rw [pu.1,we,ch,ite_eq_left s]
    have ev : hist c ω' v (j+1) = lf e (hist c ω v j) := by
      change lf (ch _ (ω' j) (hist c ω' v j)) (hist c ω' v j) = _
      rw [pv.1,we,ch,ite_eq_left ((d ω j e).1 s)]
    have mu := (pos_mono (ω := ω) C hu j).monotone
    have z := pos_zero (c := c) (ω := ω) (y := u) j
    have r := (lf_agree hU hV (z ▸ mu a0) (z ▸ mu b0) g.2 e).1 m m1 m2.le
    obtain ⟨N,S,-⟩ := lf_ok hU e
    have M := strictMono_rs N S
    have p (k : ℤ) : pos' c ω' u (j+1) k = rs (lf e (hist c ω u j)) (pos' c ω u j k) := by
      change rs (hist c ω' u (j+1)) (pos' c ω' u j k) = _
      rw [eu,pu.2]
    have t1 : rs (lf e (hist c ω u j)) (pos' c ω u j a) ≤ rs (lf e (hist c ω u j)) m := M.monotone m1
    have t2 : rs (lf e (hist c ω u j)) (m+1) ≤ rs (lf e (hist c ω u j)) (pos' c ω u j b) :=
      M.monotone (by omega)
    have t3 := rs_succ_eq N S m
    rw [Dz_lf hU] at t3
    have one := ih (j+1) ω' (rs (lf e (hist c ω u j)) m) (by rw [p]; exact t1)
      (by rw [p]; have := val_pos (hist c ω u j m); omega)
    rw [eu,ev] at one
    rw [← r,one]
    congr 1
    split_ifs with T
    · rw [T] at t3
      have two := ih (j+1) ω' (rs (lf e (hist c ω u j)) m+1) (by rw [p]; omega)
        (by rw [p]; simp only [val_true] at t3; omega)
      rwa [eu,ev] at two
    · rfl

end Kol.Bh
#print axioms Kol.Bh.same
