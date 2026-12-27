import DkFork

/-! dekking-law, Theorem 3.1: the minimal forbidden words of the smooth language up to length n+1
number s(n) − 2 + E(n). -/
namespace Kol.Dk
open List Kol.CX
variable {a b c e z : Bool} {p q u v w : List Bool} {n : ℕ}

/-- The right-special words with both next letters of the same mass. -/
def FR : Set (List Bool) := {v | R v ∧ Fair v}
/-- s(n), the number of right-special words of length n. -/
noncomputable def sn (n : ℕ) : ℕ := (wn {v | R v} n).card
/-- E(n), the number of fair right-special words of length n. -/
noncomputable def En (n : ℕ) : ℕ := (wn FR n).card

/-- A minimal forbidden word. -/
def MF (w : List Bool) : Prop := ¬ DB.Smooth w ∧ ∀ u, u <:+: w → u ≠ w → DB.Smooth u
/-- M(n), the number of minimal forbidden words of length at most n. -/
noncomputable def Mn (n : ℕ) : ℕ := ∑ j ∈ Finset.range (n+1), (wn {w | MF w} j).card

/-- s(n) is the first difference of the number of smooth words. -/
theorem sn_eq (n : ℕ) : ps (n+1) = ps n+sn n := ps_step n

lemma En_le (n : ℕ) : En n ≤ sn n := by
  refine Finset.card_le_card fun v h => ?_
  obtain ⟨l,h⟩ := mem_wn.1 h
  exact mem_wn.2 ⟨l,h.1⟩

lemma card_congr' {A B : Set (List Bool)} (h : ∀ v, v.length = n → (v ∈ A ↔ v ∈ B)) :
    (wn A n).card = (wn B n).card := by
  congr 1
  ext v
  rw [mem_wn,mem_wn]
  exact and_congr_right fun l => h v l

lemma card_empty' {A : Set (List Bool)} (h : ∀ v, v.length = n → v ∉ A) : (wn A n).card = 0 := by
  rw [Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
  intro v hv
  obtain ⟨l,k⟩ := mem_wn.1 hv
  exact h v l k

lemma sn_succ (n : ℕ) : sn (n+1) = sn n+(wn Str n).card := by
  rw [sn,sn,card_left,card_two]
  congr 1
  · exact card_congr' fun v _ => ⟨fun h => h.elim R_tail R_tail,fun h => (R_left _ v rfl h).1⟩
  · exact card_congr' fun v _ => ⟨fun h => (R_left _ v rfl (R_tail h.1)).2.1 h,fun h => by
      obtain ⟨p,rfl⟩ := h
      exact (R_left _ _ rfl (R_Mk p)).2.2 ⟨p,rfl⟩⟩

lemma str_fr (h : v ∈ Str) : v ∈ FR := by obtain ⟨p,rfl⟩ := h; exact ⟨R_Mk p,strong_fair p⟩

lemma neu_fr (h : v ∈ Neu) : v ∉ FR := by
  obtain ⟨c,p,rfl⟩ := h
  exact fun f => not_both f.1 f.2 (neutral_odd c p)

/-- The words with a fair right-special extension to the left. -/
lemma fair_ext : (true :: v ∈ FR ∨ false :: v ∈ FR) ↔ (v ∈ FR ∧ v ∉ Str) ∨ v ∈ Neu := by
  constructor
  · intro h
    obtain ⟨a,r,f⟩ : ∃ a, R (a :: v) ∧ Fair (a :: v) := by
      rcases h with h | h
      · exact ⟨_,h⟩
      · exact ⟨_,h⟩
    by_cases b : Bi v
    · rcases bi_iff.1 b with ⟨p,rfl⟩ | k
      · exact (not_both r f (after_strong a p)).elim
      · exact Or.inr k
    · have l : ¬ Ls v := fun l => b ⟨R_tail r,l⟩
      rw [Fair,after_plain r l,after_plain r l] at f
      exact Or.inl ⟨⟨R_tail r,f⟩,fun s => b (bi_iff.2 (Or.inl s))⟩
  · have go (r : R v) (h : ∀ a, R (a :: v) → Fair (a :: v)) : true :: v ∈ FR ∨ false :: v ∈ FR :=
      (R_left _ v rfl r).1.imp (fun k => ⟨k,h _ k⟩) fun k => ⟨k,h _ k⟩
    rintro (⟨⟨r,f⟩,s⟩ | ⟨c,p,rfl⟩)
    · refine go r fun a k => ?_
      have l : ¬ Ls v := fun l => (bi_iff.1 ⟨r,l⟩).elim s fun t => neu_fr t ⟨r,f⟩
      rw [Fair,after_plain k l,after_plain k l]; exact f
    · exact go (Bi_Jone c p).1 fun a k => after_neutral k

lemma fair_one : ¬ (true :: v ∈ FR ∧ false :: v ∈ FR) := by
  rintro ⟨h,k⟩
  obtain ⟨p,rfl⟩ := (R_left _ v rfl (R_tail h.1)).2.1 ⟨h.1,k.1⟩
  exact not_both h.1 h.2 (after_strong true p)

lemma En_succ (n : ℕ) : En (n+1)+(wn Str n).card = En n+(wn Neu n).card := by
  have a : En (n+1) = (wn {v | true :: v ∈ FR ∨ false :: v ∈ FR} n).card := by
    rw [En,card_left,card_two,card_empty' (A := _ ∩ _) fun v _ h => fair_one h]
    rfl
  rw [a,card_two {v | true :: v ∈ FR ∨ false :: v ∈ FR} Str n,En,card_two FR Neu n]
  congr 1
  · refine card_congr' fun v _ => ?_
    change (true :: v ∈ FR ∨ false :: v ∈ FR) ∨ v ∈ Str ↔ v ∈ FR ∨ v ∈ Neu
    rw [fair_ext]
    have := @str_fr v
    tauto
  · rw [card_empty' fun v _ h => ?_,card_empty' fun v _ h => ?_]
    · exact neu_fr h.2 h.1
    · rcases fair_ext.1 h.1 with k | k
      · exact k.2 h.2
      · exact neu_fr k (str_fr h.2)

/-- Every smooth word can be continued to the left. -/
lemma smooth_extl (h : DB.Smooth w) : ∃ z, DB.Smooth (z :: w) := by
  obtain ⟨z,k⟩ := smooth_ext (DB.smooth_reverse h)
  refine ⟨z,?_⟩
  have := DB.smooth_reverse k
  simpa using this

/-- The minimal forbidden words are the zeros of the tables of the neutral words. -/
lemma mf_neutral (h : MF (a :: (v ++ [b]))) : v ∈ Neu ∧ m (a :: (v ++ [b])) = 0 := by
  have o : m (a :: (v ++ [b])) = 0 := m_null h.1
  have h1 : DB.Smooth (a :: v) := h.2 _ ⟨[],[b],by simp⟩ fun e => by
    have := congrArg length e; simp at this
  have h2 : DB.Smooth (v ++ [b]) := h.2 _ ⟨[a],[],by simp⟩ fun e => by
    have := congrArg length e; simp at this
  have r : R v := by
    obtain ⟨z,k⟩ := smooth_ext h1
    have hz : z = !b := by
      obtain rfl | hz : z = b ∨ z = !b := by cases z <;> cases b <;> simp
      · exact absurd k h.1
      · exact hz
    have k : DB.Smooth (v ++ [!b]) := hz ▸ DB.smooth_suffix (suffix_cons a _) k
    intro x
    obtain rfl | hx : x = b ∨ x = !b := by cases x <;> cases b <;> simp
    · exact h2
    · exact hx ▸ k
  have l : Ls v := by
    obtain ⟨z,k⟩ := smooth_extl h2
    have hz : z = !a := by
      obtain rfl | hz : z = a ∨ z = !a := by cases z <;> cases a <;> simp
      · exact absurd k h.1
      · exact hz
    have k : DB.Smooth ((!a) :: v) :=
      hz ▸ DB.smooth_prefix (prefix_append (z :: v) [b]) k
    intro x
    obtain rfl | hx : x = a ∨ x = !a := by cases x <;> cases a <;> simp
    · exact h1
    · exact hx ▸ k
  refine ⟨(bi_iff.1 ⟨r,l⟩).resolve_left ?_,o⟩
  rintro ⟨p,rfl⟩
  obtain ⟨s,k⟩ := strong_table p
  rw [k] at o
  have : (0:ℝ) < (1/3)^p.length*(if (a ^^ b) = s then 1/6 else 1/3) := by
    split_ifs <;> positivity
  exact this.ne' o

lemma neutral_mf (h : v ∈ Neu) (o : m (a :: (v ++ [b])) = 0) : MF (a :: (v ++ [b])) := by
  have bi := bi_iff.2 (Or.inr h)
  refine ⟨fun s => (m_pos s).ne' o,fun u i ne => ?_⟩
  obtain ⟨s,t,e⟩ := i
  rcases s with _ | ⟨x,s⟩
  · rcases t.eq_nil_or_concat' with rfl | ⟨t,y,rfl⟩
    · exact absurd (by simpa using e) ne
    · have e' : (u ++ t) ++ [y] = (a :: v) ++ [b] := by simpa using e
      have := (append_inj' e' rfl).1
      exact DB.smooth_prefix ⟨t,this⟩ (bi.2 a)
  · have e' : x = a ∧ s ++ (u ++ t) = v ++ [b] := by simpa using e
    exact DB.smooth_infix ⟨s,t,by rw [append_assoc]; exact e'.2⟩ (bi.1 b)

lemma zero_unique (h : v ∈ Neu) : ∃ a0 b0, ∀ a b, m (a :: (v ++ [b])) = 0 ↔ a = a0 ∧ b = b0 := by
  obtain ⟨c,p,rfl⟩ := h
  obtain ⟨a0,b0,k⟩ := neutral_table c p
  refine ⟨a0,b0,fun a b => ?_⟩
  rw [k]
  split_ifs with g
  · exact ⟨fun _ => g,fun _ => rfl⟩
  · exact ⟨fun e => absurd e (by positivity),fun e => absurd e g⟩

/-- A word of at least two letters, split at both ends. -/
lemma split_ends (h : w.length = n+2) : ∃ a v b, w = a :: (v ++ [b]) ∧ v.length = n := by
  cases w with
  | nil => simp at h
  | cons a t =>
    rcases t.eq_nil_or_concat' with rfl | ⟨v,b,rfl⟩
    · simp at h
    · exact ⟨a,v,b,rfl,by simpa using h⟩

lemma card_MF (n : ℕ) : (wn {w | MF w} (n+2)).card = (wn Neu n).card := by
  refine Finset.card_bij (fun w _ => w.tail.dropLast) (fun w h => ?_) (fun w h w' h' e => ?_)
    fun v h => ?_
  · obtain ⟨l,h⟩ := mem_wn.1 h
    obtain ⟨a,v,b,rfl,lv⟩ := split_ends l
    have := (mf_neutral h).1
    rw [tail_cons,dropLast_concat]
    exact mem_wn.2 ⟨lv,this⟩
  · obtain ⟨l,h⟩ := mem_wn.1 h
    obtain ⟨l',h'⟩ := mem_wn.1 h'
    obtain ⟨a,v,b,rfl,-⟩ := split_ends l
    obtain ⟨a',v',b',rfl,-⟩ := split_ends l'
    simp only [tail_cons,dropLast_concat] at e
    subst e
    obtain ⟨a0,b0,k⟩ := zero_unique (mf_neutral h).1
    obtain ⟨rfl,rfl⟩ := (k _ _).1 (mf_neutral h).2
    obtain ⟨rfl,rfl⟩ := (k _ _).1 (mf_neutral h').2
    rfl
  · obtain ⟨l,h⟩ := mem_wn.1 h
    obtain ⟨a0,b0,k⟩ := zero_unique h
    refine ⟨a0 :: (v ++ [b0]),mem_wn.2 ⟨by simp [l],neutral_mf h ((k _ _).2 ⟨rfl,rfl⟩)⟩,?_⟩
    rw [tail_cons,dropLast_concat]

lemma short_smooth (h : w.length ≤ 1) : DB.Smooth w := by
  match w,h with
  | [],_ => exact DB.smooth_prefix (nil_prefix) (R_nil true)
  | [b],_ => exact R_nil b

lemma Mn_one : Mn 1 = 0 := by
  rw [Mn,Finset.sum_eq_zero_iff]
  intro j hj
  rw [Finset.mem_range] at hj
  exact card_empty' fun v l h => h.1 (short_smooth (by omega))

lemma start : sn 0 = 1 ∧ En 0 = 1 := by
  have (A : Set (List Bool)) (h : [] ∈ A) : (wn A 0).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨[],?_⟩
    ext v
    rw [mem_wn,Finset.mem_singleton,length_eq_zero_iff]
    exact ⟨fun k => k.1,fun k => ⟨k,k ▸ h⟩⟩
  exact ⟨this _ R_nil,this _ (str_fr ⟨[],rfl⟩)⟩

/-- **Theorem 3.1**: M(n+1) = s(n) − 2 + E(n). -/
theorem count_forbidden (n : ℕ) : Mn (n+1)+2 = sn n+En n := by
  induction n with
  | zero => rw [Mn_one,start.1,start.2]
  | succ n ih =>
    have e : Mn (n+1+1) = Mn (n+1)+(wn {w | MF w} (n+2)).card := Finset.sum_range_succ _ _
    rw [e,card_MF,sn_succ]
    have := En_succ n
    omega

/-- The two bounds in Theorem 3.1. -/
theorem forbidden_bounds (n : ℕ) : sn n ≤ Mn (n+1)+2 ∧ Mn (n+1)+2 ≤ 2*sn n := by
  rw [count_forbidden]
  have := En_le n
  omega

#print axioms count_forbidden
#print axioms forbidden_bounds
end Kol.Dk
