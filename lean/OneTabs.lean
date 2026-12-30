import OneRow

/-! one-defect: what the finite search proves. Of all first intervals [a,a] and [a,a+1] with
6 ≤ a ≤ 482, only the eight of the note can start a list up to the next layer. -/
namespace Kol.One
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR Kol.Pairs Kol.RN
variable {a b c d e f x y z w m s u g q hi lo i j n N B M T b' : ℕ}

/-! ### The tables -/

lemma gen_eq (N : ℕ) : ∀ f x w a, gen N f x w a = Kol.RN.gen N f x w a := by
  intro f
  induction f with
  | zero => intros; rfl
  | succ f ih =>
    intro x w a
    unfold gen Kol.RN.gen
    split
    · rfl
    · exact ih _ _ _

lemma letters {a : ByteArray} (h : kbytes N = some a) : Kb a (N+1) := by
  refine kbytes_sound ?_
  unfold kbytes at h
  unfold Kol.RN.kbytes
  rwa [← gen_eq]

lemma ptab_ok {a : ByteArray} (h : Kb a N) : ∀ f x (t : Array ℕ), x+f ≤ N → t.size = x+1 →
    (∀ c ≤ x, t.getD c 0 = P c) → ∀ c ≤ x+f, (ptabGo a f x (P x) t).getD c 0 = P c := by
  intro f
  induction f with
  | zero => exact fun x t _ _ ht c hc => ht c hc
  | succ f ih =>
    intro x t l sz ht c hc
    unfold ptabGo
    dsimp only
    have e : P x+1+(a.get! x).toNat = P (x+1) := by
      rw [h x (by omega),bb_toNat,P_succ]
      cases k x <;> simp [val]
    rw [e]
    refine ih (x+1) _ (by omega) (by rw [Array.size_push,sz]) (fun c hc => ?_) c (by omega)
    rw [Array.getD_eq_getD_getElem?,Array.getElem?_push,sz]
    rcases Nat.eq_or_lt_of_le hc with rfl | l
    · simp
    · rw [ite_eq_right (by omega),← Array.getD_eq_getD_getElem?]
      exact ht c (by omega)

lemma tables {a : ByteArray} (h : kbytes N = some a) : Tab a (ptabGo a N 0 0 #[0]) N := by
  have hk := letters h
  refine ⟨Kb_mono hk (by omega),fun c hc => ?_⟩
  have := ptab_ok (Kb_mono hk (show N ≤ N+1 by omega)) N 0 #[0] (by omega) rfl
    (fun c hc => by obtain rfl : c = 0 := by omega
                    rw [P_zero]; rfl) c (by omega)
  rw [P_zero] at this
  rw [Array.getElem!_eq_getD]
  exact this

/-! ### Layers -/

lemma part_gen (N : ℕ) (h : partN N lo n = true) :
    ∃ a pt, Tab a pt N ∧ tests a pt N lo n = true := by
  unfold partN at h
  rcases e : kbytes N with _ | a
  · rw [e] at h; exact absurd h Bool.false_ne_true
  · rw [e] at h; exact ⟨a,_,tables e,h⟩

lemma size_big : 1001 < size := by unfold size; omega

section
variable {a : ByteArray} {pt : Array ℕ} (t : Tab a pt M)
  (A : ¬ Supply 3 3) (R : Rows Supply B) (U : OneContact) (G : ∀ u ≥ 5, GapBound u)
include t A R U G

lemma layer_ok {last : Bool} {nx : Array Row} (hM : hi+6 < M)
    (IN : last = true ∨ ∀ b, lo ≤ b → right b ≤ left hi →
      Spec (left hi) (right b) (nx.getD (left hi-right b) none0)) :
    ∀ n (L : Array Row), L.size+n = hi+1-lo → lo ≤ hi+1 →
      (∀ c, hi+1-L.size ≤ c → c ≤ hi → Spec hi c (L.getD (hi-c) none0)) →
      ∀ c, lo ≤ c → c ≤ hi → Spec hi c ((layer a pt last nx (left hi) hi n L).getD (hi-c) none0) := by
  intro n
  induction n with
  | zero => exact fun L sz _ h c l u => h c (by omega) u
  | succ n ih =>
    intro L sz lh h
    unfold layer
    refine ih _ (by rw [Array.size_push]; omega) lh fun c l u => ?_
    rw [Array.size_push] at l
    rw [Array.getD_eq_getD_getElem?,Array.getElem?_push]
    split
    · rename_i e
      rw [Option.getD_some,← e,show hi-(hi-c) = c by omega]
      refine row_ok t A R U G hM u (fun d cd dh => h d (by omega) dh) ?_
      rcases IN with r | r
      · exact Or.inl r
      · exact Or.inr (r c (by omega))
    · rw [← Array.getD_eq_getD_getElem?]
      exact h c (by omega) u

lemma run_ok : ∀ T lo hi, inside pt M (T+1) hi = true → ∀ c, lo ≤ c → c ≤ hi →
    Spec hi c ((run a pt (T+1) lo hi).getD (hi-c) none0) := by
  intro T
  induction T with
  | zero =>
    intro lo hi h c l u
    unfold inside at h
    rw [Bool.and_eq_true,decide_eq_true_iff] at h
    unfold run
    rw [ite_eq_right (by omega),t.p hi (by omega)]
    exact layer_ok t A R U G (lo := lo) h.1 (Or.inl rfl) _ #[] (by simp) (by omega)
      (fun c l u => by simp at l; omega) c l u
  | succ T ih =>
    intro lo hi h c l u
    unfold inside at h
    rw [Bool.and_eq_true,decide_eq_true_iff] at h
    unfold run
    rw [ite_eq_right (by omega),t.p hi (by omega),t.p lo (by omega)]
    rw [t.p hi (by omega)] at h
    refine layer_ok t A R U G (lo := lo) h.1 (Or.inr fun b lb rb => ?_) _ #[] (by simp) (by omega)
      (fun c l u => by simp at l; omega) c l u
    have := P_mono lb
    exact ih (P lo+1) (left hi) h.2 (right b) (by unfold right; omega) rb

lemma kill_ok (hx : 5 ≤ x) (xb : b ≤ x+1) (h : kill a pt M x b T = true) :
    ¬ Strip x b (left x) b' := by
  intro s
  have lx := left_grows (show 3 ≤ x by omega)
  unfold kill at h
  simp only [Bool.and_eq_true,decide_eq_true_iff,Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩ := h
  rw [t.p x (by omega)] at h2 h5
  change inside pt M T (b+(left x-b)) = true at h2
  rw [show b+(P x-1-b) = left x by change b+(left x-b) = left x; omega] at h5
  rw [show b+(left x-b) = left x by omega] at h2
  obtain ⟨T,rfl⟩ := Nat.exists_eq_add_of_le' h1
  have sp := run_ok t A R U G T b (left x) h2 b le_rfl (by omega)
  have l0 := lab_le none x (left x)
  have l1 := lab_le (some false) x (left x)
  have l2 := lab_le (some true) x (left x)
  have := sp.bit (m := 5) (w := left x-b) hx s (by omega) le_rfl (by omega)
    ⟨by omega,by omega⟩
  change (((run a pt (T+1) b (left x)).getD (left x-b) none0).u.testBit
    (1600+(left x-b))) = false at h5
  rw [h5] at this
  exact Bool.false_ne_true this

lemma test_ok (hx : 5 ≤ x) (xM : x+1 < M) (xb : b = x ∨ b = x+1) (h : test a pt M x b = true) :
    ¬ Strip x b (left x) b' := by
  intro s
  unfold test at h
  rw [Bool.or_eq_true,Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · rw [Bool.and_eq_true,decide_eq_true_iff,Bool.not_eq_true'] at h
    obtain ⟨rfl,h⟩ := h
    rw [sides_ok t xM (single_sides s.first hx)] at h
    exact Bool.false_ne_true h.symm
  · rw [decide_eq_true_iff,t.p x (by omega)] at h
    have := (list_bound A R U hx (fun u hu => G u (by omega)) s).1
    have := cost_le x (left x)
    change 158 < left x-b at h
    omega
  · exact kill_ok t A R U G hx (by omega) h s

omit t in
lemma part_ok (h : part lo n = true) (l : 5 ≤ lo) (hn : lo+n < 1000) (hx : lo ≤ x)
    (hx' : x < lo+n) (xb : b = x ∨ b = x+1) (no : (x,b) ∉ left8) : ¬ Strip x b (left x) b' := by
  unfold part at h
  obtain ⟨a,pt,t,h⟩ := part_gen size h
  have big := size_big
  generalize size = M at h t big
  unfold tests at h
  rw [List.all_eq_true] at h
  have := h (x-lo) (List.mem_range.mpr (by omega))
  rw [show lo+(x-lo) = x by omega,Bool.and_eq_true,Bool.or_eq_true,Bool.or_eq_true,
    List.contains_iff_mem,List.contains_iff_mem] at this
  refine test_ok t A R U G (by omega) (by omega) xb ?_
  rcases xb with rfl | rfl
  · exact this.1.resolve_left no
  · exact this.2.resolve_left no
end

#print axioms part_ok
end Kol.One
