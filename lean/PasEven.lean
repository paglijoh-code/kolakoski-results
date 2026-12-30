import PasThree
import PasRun

/-!
# density/passage-complete, Proposition 5: the letter shares over {1,b}, b even

Public note `results/density/passage-complete/NOTE.md`. Definitions in `PasCost.lean`; the program
is in `PasProg.lean` and its runs in `PasRun.lean`.

* `get_tab`: the table holds what one letter does.
* `adm_test`: a successful run proves that p/q is an admissible bound for |#b − #1|/length.
* `prop_five`: **Proposition 5**, for all 23 values of b in the table. It trusts the compiler.
-/

namespace Kol.Pas
open List Kol.Oa Kol.Bc

variable {b h : ℕ}

/-- The number of a state, the top level as the lowest bit. -/
def code : List Bool → ℕ
  | [] => 0
  | q::s => 2*code s+(if q then 1 else 0)

lemma code_lt : ∀ s : List Bool, code s < 2^s.length
  | [] => by simp [code]
  | q::s => by
    have := code_lt s
    rw [code,length_cons,pow_succ]; split_ifs <;> omega

/-- The right entry for the word x at the state s. -/
def ent (b : ℕ) (s x : List Bool) : Ent := ⟨code (sh 1 b x s),(Ex 1 b x s).length,Oa.sc (Ex 1 b x s)⟩

lemma ent_app (s x y : List Bool) : ent b s (x++y) = join (ent b s x) (ent b (sh 1 b x s) y) := by
  simp only [ent,join,sh_append,Ex_app,length_append,Bc.sc_append]

lemma ent_cons (q : Bool) (s : List Bool) (a : Bool) :
    ent b (q::s) [a] = up q (ent b s (replicate (vl 1 b a) q)) := by
  have e : (q ^^ [a].length.bodd) = !q := by rw [length_singleton]; cases q <;> rfl
  simp only [ent,up,sh,Ex,code,e,ex_one]
  cases q <;> rfl

lemma rn_eq (t : Tab) (c : Bool) (H : ∀ s : List Bool, s.length = h → get t (code s) c = ent b s [c])
    (s : List Bool) (hs : s.length = h) (m : ℕ) : ∀ x, rn t c m (ent b s x) = ent b s (x++replicate m c) := by
  induction m with
  | zero => intro x; rw [replicate_zero,append_nil]; rfl
  | succ m ih =>
    intro x
    have g : get t (ent b s x).nx c = ent b (sh 1 b x s) [c] := H _ (by rw [Bc.sh_length,hs])
    rw [rn,g,← ent_app,ih,append_assoc,replicate_succ]; rfl

theorem get_tab (hb : 1 ≤ b) (h : ℕ) : ∀ s : List Bool, s.length = h → ∀ a,
    get (tab b h) (code s) a = ent b s [a] := by
  induction h with
  | zero =>
    intro s hs a
    obtain rfl := length_eq_zero_iff.1 hs
    cases a <;> rfl
  | succ h ih =>
    intro s hs a
    rcases s with _ | ⟨q,s⟩
    · simp at hs
    have hs' : s.length = h := by simpa using hs
    have l := code_lt (q::s)
    rw [hs] at l
    have g : (tab b (h+1))[code (q::s)]! = row b (tab b h) (code (q::s)) := by
      rw [getElem!_pos _ _ (by simpa [tab] using l)]
      simp [tab]
    have c1 : (code (q::s)%2 == 1) = q := by cases q <;> simp [code]
    have c2 : code (q::s)/2 = code s := by cases q <;> simp [code]; omega
    unfold get
    rw [g,ent_cons]
    unfold row
    simp only [c1,c2,ih s hs' q]
    rw [rn_eq _ _ (fun s hs => ih s hs q) s hs']
    cases a
    · rfl
    · change up q (ent b s (replicate 1 q++replicate (b-1) q)) = up q (ent b s (replicate b q))
      rw [replicate_append_replicate,Nat.add_sub_cancel' hb]

lemma okay_get (t : Tab) (p q : ℕ) (v : Array ℤ) (n : ℕ) (h : okay t p q v n = true) :
    ∀ s < n, ∀ a, v[s]!+wt p q (get t s a) ≤ v[(get t s a).nx]! := by
  induction n with
  | zero => intro s hs; omega
  | succ n ih =>
    simp only [okay] at h
    split_ifs at h with c
    simp only [Bool.and_eq_true,decide_eq_true_eq] at c
    intro s hs a
    rcases Nat.lt_succ_iff_lt_or_eq.1 hs with l | rfl
    · exact ih h s l a
    · cases a
      · exact c.1
      · exact c.2

/-- What a successful run says: potentials exist. -/
theorem of_test {d p q : ℕ} (hb : 1 ≤ b) (h : test b d p q = true) : ∃ V : ℕ → ℤ,
    ∀ s : List Bool, s.length = d → ∀ x : List Bool,
      V (code s)+(q*Oa.sc (Ex 1 b x s)-p*(Ex 1 b x s).length) ≤ V (code (sh 1 b x s)) := by
  replace h : okay (tab b d) p q (relax (tab b d) p q (2^d) 20000 false
    (Array.replicate (2^d) 0)) (2^d) = true := h
  generalize relax _ _ _ _ _ _ _ = v at h
  have k := okay_get _ p q v _ h
  refine ⟨fun n => v[n]!,fun s hs x => ?_⟩
  induction x generalizing s with
  | nil =>
    have e : ∀ s : List Bool, sh 1 b [] s = s ∧ Ex 1 b [] s = [] := fun s => ⟨Bc.sh_nil s,by
      induction s with
      | nil => rfl
      | cons q s ih => exact ih⟩
    rw [(e s).1,(e s).2]; simp [Oa.sc]
  | cons a x ih =>
    have i := ih (sh 1 b [a] s) (by rw [Bc.sh_length,hs])
    have j := k (code s) (hs ▸ code_lt s) a
    rw [get_tab hb d s hs] at j
    simp only [ent,wt] at j
    rw [show a::x = [a]++x from rfl,sh_append,Ex_app,Bc.sc_append,length_append]
    push_cast at i j ⊢
    linarith

/-- A successful run proves the bound p/q. -/
theorem adm_test {d p q : ℕ} (hb : 1 < b) (hd : 1 ≤ d) (hq : 0 < q) (h : test b d p q = true) :
    (p/q : ℝ) ∈ Adm 1 b 1 true := by
  obtain ⟨V,hV⟩ := of_test hb.le h
  have q0 : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨B,hB⟩ : ∃ B : ℤ, ∀ n < 2^d, |V n| ≤ B := by
    obtain ⟨B,hB⟩ := ((Finset.range (2^d)).image fun n => |V n|).bddAbove
    exact ⟨B,fun n hn => hB (by simpa using ⟨n,hn,rfl⟩)⟩
  refine (adm_levels le_rfl hb hd).2 ⟨2*B/q,fun s hs x _ => ?_⟩
  have k := hV s hs x
  have b1 := (abs_le.1 (hB _ (hs ▸ code_lt s))).1
  have b2 := (abs_le.1 (hB _ (hs ▸ (Bc.sh_length (a := 1) (b := b) x s ▸ code_lt (sh 1 b x s))))).2
  have k' : (q : ℝ)*Oa.sc (Ex 1 b x s)-p*(Ex 1 b x s).length ≤ 2*B := by
    have : (q : ℤ)*Oa.sc (Ex 1 b x s)-p*(Ex 1 b x s).length ≤ 2*B := by linarith
    exact_mod_cast this
  obtain ⟨u,e,rfl⟩ : ∃ u e, s = u++[e] :=
    ⟨s.dropLast,s.getLast (by rintro rfl; simp at hs; omega),(dropLast_append_getLast _).symm⟩
  rw [Ex_snoc] at k'
  rw [cost_top (r := 1) x u [e] le_rfl,cost_one,le_div_iff₀ q0]
  have e1 : (((eps true*Oa.sc (ex 1 b e (Ex 1 b x u)) : ℤ) : ℝ)-p/q*(ex 1 b e (Ex 1 b x u)).length)*q =
      q*Oa.sc (ex 1 b e (Ex 1 b x u))-p*(ex 1 b e (Ex 1 b x u)).length := by
    simp only [eps,ite_true,one_mul]; field_simp
  rw [e1]; exact k'

/-- The share of a letter, from the bound for the difference. -/
lemma share_of {β : ℝ} (hb : 1 < b) (h : β ∈ Adm 1 b 1 true) : ∃ C : ℝ, ∀ w, Sm 1 b w → w ≠ [] →
    ∀ c, |(w.count c : ℝ)/w.length-1/2| ≤ β/2+C/(2*w.length) := by
  obtain ⟨C,hC⟩ := (adm_iff le_rfl hb).1 h
  refine ⟨C,fun w hw w0 c => ?_⟩
  have p : (0 : ℝ) < w.length := by exact_mod_cast length_pos_iff.2 w0
  have e : 2*(w.count c : ℝ) = w.length+eps c*Oa.sc w := by exact_mod_cast sc_count c w
  have e1 : (w.count c : ℝ)/w.length-1/2 = eps c*Oa.sc w/(2*w.length) := by
    field_simp; linarith
  have e2 : β/2+C/(2*w.length) = (β*w.length+C)/(2*w.length) := by field_simp
  rw [e1,e2,abs_div,abs_mul,eps_one,one_mul,abs_of_pos (show (0 : ℝ) < 2*w.length by linarith)]
  exact div_le_div_of_nonneg_right (hC w hw) (by linarith)

/-- The table: b and δ_b. -/
def shares : List (ℕ × ℚ) := [(2,84/10^5),(4,41/10^5),(6,33/10^7),(8,356/10^4),(10,65/10^9),
  (12,14/10^5),(14,12/10^7),(16,245/10^4),(18,59/10^8),(20,26/10^5),(22,18/10^9),(24,180/10^4),
  (26,40/10^9),(28,49/10^6),(30,23/10^8),(32,141/10^4),(34,33/10^9),(36,58/10^6),(38,27/10^8),
  (40,115/10^4),(42,55/10^10),(44,51/10^6),(46,17/10^8)]

/-- **Proposition 5**. -/
theorem prop_five : ∀ t ∈ shares, ∃ C : ℝ, ∀ w, Sm 1 t.1 w → w ≠ [] →
    ∀ c, |(w.count c : ℝ)/w.length-1/2| ≤ t.2+C/(2*w.length) := by
  have key {b d p q : ℕ} {δ : ℚ} (h : test b d p q = true) (hb : 1 < b) (hd : 1 ≤ d) (hq : 0 < q)
      (e : δ = p/q/2) : ∃ C : ℝ, ∀ w, Sm 1 b w → w ≠ [] →
      ∀ c, |(w.count c : ℝ)/w.length-1/2| ≤ δ+C/(2*w.length) := by
    have := share_of hb (adm_test hb hd hq h)
    rw [e]; push_cast; exact this
  intro t ht
  simp only [shares,mem_cons,not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact key run_b2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key run_b4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key run_b6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key run_b8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key run_b10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key run_b12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key run_b14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key run_b16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key run_b18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key run_b20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key run_b22 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key run_b24 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key run_b26 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key run_b28 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key run_b30 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key run_b32 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key run_b34 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key run_b36 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key run_b38 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key run_b40 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key run_b42 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key run_b44 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key run_b46 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

#print axioms adm_test
#print axioms prop_five
end Kol.Pas
