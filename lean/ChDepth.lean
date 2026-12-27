import ChRec

/-! finitely-many-subsystems, section 5: the number of legal histories (5.4) and the number of
records of depth k (5.8). -/
namespace Kol.CH
open List Kol.ReturnGaps Kol.CX Filter Topology
variable {A : ℕ → Set (List Bool)} {p L i j m n r h q : ℕ} {c e : Bool} {b t u v w z : List Bool}

/-- The legal histories of length h of a word of A(i). -/
noncomputable def nb (A : ℕ → Set (List Bool)) (z : List Bool) (i h : ℕ) : Finset (List Bool) :=
  wn {b | Jt z b ∈ A (i+h)} h

open Classical in
/-- The number of free steps among the h steps from A(i). -/
noncomputable def fr (A : ℕ → Set (List Bool)) (i h : ℕ) : ℕ := Nat.count (fun t => Free A (i+t)) h

variable (H : Chain A p L)
include H

/-- A word of length at least L has 2^m legal histories of length h, m the number of free steps. -/
theorem Chain.histories (hz : z ∈ A i) (l : L ≤ z.length) (h : ℕ) : (nb A z i h).card = 2^fr A i h := by
  classical
  induction h with
  | zero =>
    have : nb A z i 0 = {[]} := by
      ext b; rw [nb,mem_wn,Finset.mem_singleton]
      exact ⟨fun h => length_eq_zero_iff.1 h.1,by rintro rfl; exact ⟨rfl,hz⟩⟩
    rw [this]; simp [fr]
  | succ h ih =>
    have key : (nb A z i (h+1)).card =
        (nb A z i h).card+(if Free A (i+h) then nb A z i h else ∅).card := by
      refine le_antisymm (grow_le (fun w x => x :: w) (fun u hu => ?_) fun w hw h => ?_)
        (grow_ge (fun w x => x :: w) cons_two (fun w hw => ?_) fun w hw => ?_)
      · obtain ⟨l,h⟩ := mem_wn.1 hu
        cases u with
        | nil => simp at l
        | cons x w => exact ⟨w,mem_wn.2 ⟨by simpa using l,H.down h⟩,x,rfl⟩
      · split_ifs with f
        · exact hw
        · exact absurd (mem_wn.1 (h (!true))).2 ((H.two (i+_)).resolve_left f true _
            (l.trans (le_Jt z w)) (mem_wn.1 (h true)).2)
      · obtain ⟨l,h⟩ := mem_wn.1 hw
        obtain ⟨e,he⟩ := (H.lift _ _).1 h
        exact ⟨e,mem_wn.2 ⟨by simp [l],he⟩⟩
      · split_ifs at hw with f
        · obtain ⟨l,h⟩ := mem_wn.1 hw
          exact ⟨hw,fun x => mem_wn.2 ⟨by simp [l],f x _ h⟩⟩
        · simp at hw
    rw [key,fr,Nat.count_succ,pow_add]
    change _ = 2^fr A i h*_
    split_ifs
    · rw [ih]; ring
    · rw [ih]; simp

lemma Chain.free_per (i : ℕ) : Free A (i+p) ↔ Free A i := by
  unfold Free; rw [H.per,show i+p+1 = i+1+p by omega,H.per]

lemma Chain.fr_turn (i : ℕ) : fr A i p = fr A 0 p := by
  classical
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [← ih]
    have a := Nat.count_succ (fun t => Free A (i+t)) p
    rw [Nat.count_succ'] at a
    simp only [H.free_per,Nat.add_zero] at a
    have : fr A (i+1) p = Nat.count (fun t => Free A (i+(t+1))) p := by
      unfold fr; congr 1; funext t; rw [show i+1+t = i+(t+1) by omega]
    rw [this]; unfold fr; omega

lemma Chain.fr_turns (i q : ℕ) : fr A i (p*q) = fr A 0 p*q := by
  classical
  induction q with
  | zero => simp [fr]
  | succ q ih =>
    have : fr A i (p*q+p) = fr A i (p*q)+fr A (i+p*q) p := by
      unfold fr; rw [Nat.count_add]; simp only [Nat.add_assoc]
    have t := H.fr_turn (i+p*q)
    rw [Nat.mul_succ,this,ih,t,Nat.mul_succ]

/-- (5.4) -/
theorem Chain.free_count (i h : ℕ) :
    fr A 0 p*(h/p) ≤ fr A i h ∧ fr A i h ≤ fr A 0 p*(h/p)+fr A 0 p := by
  classical
  have mono : ∀ a b, a ≤ b → fr A i a ≤ fr A i b := fun a b h => Nat.count_monotone _ h
  constructor
  · rw [← H.fr_turns i]; exact mono _ _ (Nat.mul_div_le h p)
  · rw [← Nat.mul_succ,← H.fr_turns i]
    exact mono _ _ (Nat.lt_mul_div_succ h H.pos).le

lemma Chain.layer_ge (h : ℕ) : 2^fr A L h ≤ (layer (Rs A) (h+L)).card := by
  classical
  obtain ⟨v,lv,hv⟩ := H.deep L
  rw [← H.histories hv (by have := le_Mk v; omega) h,
    ← Finset.card_image_of_injective _ (append_left_injective v)]
  refine Finset.card_le_card fun z hz => ?_
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.1 hz
  obtain ⟨l,k⟩ := mem_wn.1 hb
  have k' : Jt (Mk v) b ∈ A (L+h) := k
  rw [Jt_Mk] at k'
  exact mem_layer.2 ⟨by simp [l,lv],_,k'⟩

lemma Chain.layer_le (h : ℕ) :
    (layer (Rs A) (h+L)).card ≤ (wn Set.univ L).card*p*2^(fr A 0 p*(h/p)+fr A 0 p) := by
  classical
  let T := ((wn Set.univ L) ×ˢ Finset.range p).filter fun q => Mk q.1 ∈ A q.2
  have sub : layer (Rs A) (h+L) ⊆ T.biUnion fun q => (nb A (Mk q.1) q.2 h).image (· ++ q.1) := by
    intro z hz
    obtain ⟨l,m⟩ := mem_layer.1 hz
    obtain ⟨b,v,i,e,lv,ip,mv,mb⟩ := H.origin (J := L) m (by omega)
    have lb : b.length = h := by rw [e,length_append] at l; omega
    refine Finset.mem_biUnion.2 ⟨(v,i),Finset.mem_filter.2 ⟨Finset.mem_product.2
      ⟨mem_wn.2 ⟨lv,trivial⟩,Finset.mem_range.2 ip⟩,mv⟩,Finset.mem_image.2 ⟨b,?_,e.symm⟩⟩
    exact mem_wn.2 ⟨lb,lb ▸ mb⟩
  refine (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans ?_)
  have each : ∀ q ∈ T, ((nb A (Mk q.1) q.2 h).image (· ++ q.1)).card ≤
      2^(fr A 0 p*(h/p)+fr A 0 p) := fun q hq => by
    obtain ⟨h1,h2⟩ := Finset.mem_filter.1 hq
    have lq := (mem_wn.1 (Finset.mem_product.1 h1).1).1
    refine Finset.card_image_le.trans ?_
    rw [H.histories h2 (by have := le_Mk q.1; omega)]
    exact Nat.pow_le_pow_right (by norm_num) (H.free_count _ _).2
  refine (Finset.sum_le_card_nsmul _ _ _ each).trans ?_
  rw [smul_eq_mul]
  refine Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans ?_)
  rw [Finset.card_product,Finset.card_range]

omit H in
lemma Wt_card (D : Set (List Bool)) (k : ℕ) : Wt D k 0 = (layer D k).card := by simp [Wt]

/-- (5.8): the number of records of depth k is exp(k(f/p·log 2 + o(1))). -/
theorem Chain.depth_rate : lm (Rs A) 0 = fr A 0 p/p*Real.log 2 ∧
    Tendsto (fun k : ℕ => Real.log (layer (Rs A) k).card/k) atTop (𝓝 (fr A 0 p/p*Real.log 2)) := by
  have lim := lm_limit H.dict le_rfl
  simp only [Wt_card] at lim
  suffices e : lm (Rs A) 0 = fr A 0 p/p*Real.log 2 from ⟨e,e ▸ lim⟩
  have p0 : (0 : ℝ) < p := Nat.cast_pos.2 H.pos
  have sub : Tendsto (fun q : ℕ => p*q+L) atTop atTop :=
    tendsto_atTop_mono (fun q => (Nat.le_mul_of_pos_left q H.pos).trans (Nat.le_add_right _ _)) tendsto_id
  have a := lim.comp sub
  set f := fr A 0 p
  set C := (wn Set.univ L).card*p*2^f with hC
  have t (c : ℝ) : Tendsto (fun q : ℕ => (c+f*Real.log 2*q)/((L : ℝ)+p*q)) atTop
      (𝓝 (f/p*Real.log 2)) := by
    have := tendsto_add_mul_div_add_mul_atTop_nhds c (L : ℝ) (f*Real.log 2) p0.ne'
    rwa [mul_div_right_comm] at this
  have lo (q : ℕ) : 2^(f*q) ≤ (layer (Rs A) (p*q+L)).card := by
    rw [← H.fr_turns L q]; exact H.layer_ge _
  have up (q : ℕ) : (layer (Rs A) (p*q+L)).card ≤ C*2^(f*q) := by
    refine (H.layer_le _).trans (le_of_eq ?_)
    rw [Nat.mul_div_cancel_left _ H.pos,pow_add,hC]; ring
  have C0 : 0 < C := by
    have := (Nat.pos_of_ne_zero (by positivity)).trans_le ((lo 0).trans (up 0))
    by_contra q
    rw [Nat.eq_zero_of_not_pos q] at this; simp at this
  have lg (q : ℕ) : Real.log ((2 : ℝ)^(f*q)) = f*Real.log 2*q := by
    rw [Real.log_pow]; push_cast; ring
  refine tendsto_nhds_unique a (tendsto_of_tendsto_of_tendsto_of_le_of_le (t 0) (t (Real.log C))
    (fun q => ?_) fun q => ?_)
  · change _ ≤ Real.log ((layer (Rs A) (p*q+L)).card)/((p*q+L : ℕ) : ℝ)
    rw [zero_add,← lg,show ((p*q+L : ℕ) : ℝ) = L+p*q by push_cast; ring]
    refine div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ?_) (by positivity)
    exact_mod_cast lo q
  · change Real.log ((layer (Rs A) (p*q+L)).card)/((p*q+L : ℕ) : ℝ) ≤ _
    have c0 : (0 : ℝ) < C := Nat.cast_pos.2 C0
    rw [← lg,← Real.log_mul c0.ne' (by positivity),show ((p*q+L : ℕ) : ℝ) = L+p*q by push_cast; ring]
    refine div_le_div_of_nonneg_right (Real.log_le_log ?_ ?_) (by positivity)
    · exact Nat.cast_pos.2 ((pow_pos (by norm_num) _).trans_le (lo q))
    · exact_mod_cast up q

end Kol.CH
#print axioms Kol.CH.Chain.histories
#print axioms Kol.CH.Chain.free_count
#print axioms Kol.CH.Chain.depth_rate
