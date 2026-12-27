import LcHand
import LcDefs

/-! local-comparison, §3.6: a proved checker for the finite certificates of Theorem 4. A cut is a
word in a = g₁, b = g₁⁻¹, d = g₂⁻¹g₁². -/
namespace Kol.Lc.Ck
open List

/-! ### Meaning -/

def ap : G → Ray → Ray
  | .a => g false
  | .b => fun y => C (g false (C y))
  | .d => dd
def act (w : W) (y : Ray) : Ray := w.foldr ap y

@[simp] lemma act_nil (y : Ray) : act [] y = y := rfl
@[simp] lemma act_cons (x : G) (w : W) (y : Ray) : act (x::w) y = ap x (act w y) := rfl
lemma act_app (u w : W) (y : Ray) : act (u++w) y = act u (act w y) := foldr_append

lemma act_push (x : G) (w : W) (y : Ray) : act (push x w) y = ap x (act w y) := by
  cases x <;> (cases w with
    | nil => rfl
    | cons z w =>
      cases z <;> first
        | rfl
        | (simp only [push,act_cons,ap]; first
            | rw [g_inv]
            | rw [inv_g]
            | rw [dd_dd]))
lemma act_pushs (u w : W) (y : Ray) : act (pushs u w) y = act u (act w y) := by
  induction u with
  | nil => rfl
  | cons x u ih => change act (push x (pushs u w)) y = _; rw [act_push,ih]; rfl

lemma g2_eq (y : Ray) : g true y = g false (g false (dd y)) := by
  have h : C (g true (C (g false (g false (dd y))))) = y := dd_dd y
  have := congrArg (g true) h
  rw [g_C_g,C_C] at this
  exact this.symm
lemma g2_inv (y : Ray) : C (g true (C y)) = dd (C (g false (C (C (g false (C y)))))) := by
  unfold dd; rw [g_inv,g_inv]
lemma a_eq (y : Ray) : a y = g false (dd y) := by rw [a,g2_eq,inv_g]

lemma one_act (x : G) (i : Bool) (u : Ray) :
    ap x (co i u) = co (one x i).1 (act (one x i).2 u) := by
  cases x <;> cases i <;> simp only [one,act_cons,act_nil,ap]
  · simp
  · rw [g1t,← g2_eq]
  · rw [← g2_inv]; simp
  · simp
  · unfold dd; simp
  · rw [← a_eq]; unfold dd a; simp

lemma sec_act (w : W) (i : Bool) (u : Ray) :
    act w (co i u) = co (sec w i).1 (act (sec w i).2 u) := by
  induction w with
  | nil => rfl
  | cons x w ih => rw [act_cons,ih,one_act,sec,act_pushs]

/-- One step on rays. -/
def mv (s : St) (y : Ray) : Ray := if s.1 then g s.2 y else C (g s.2 (C y))
lemma stp_act (s : St) (w : W) (y : Ray) : act (stp s w) y = mv s (act w y) := by
  rw [stp,act_pushs]
  obtain ⟨r,c⟩ := s
  cases r <;> cases c <;> simp only [gen,act_cons,act_nil,ap,mv,ite_true,Bool.false_eq_true,
    ite_false]
  · rw [← g2_inv]
  · rw [← g2_eq]

variable {f : Ray → ℝ} {K : ℝ}
/-- The mass of a letter. -/
noncomputable def V (f : Ray → ℝ) (n : ℕ) (c : Bool) (y : Ray) : ℝ :=
  if c then L f n y else S f n y
lemma V_co (n : ℕ) (c i : Bool) (z : Ray) :
    V f (n+1) c (co i z) = V f n i z+(if c then V f n i (g i z) else 0) := by
  cases c <;> cases i <;> simp [V]
lemma V_pos (h : Mass f) (n : ℕ) (c : Bool) (y : Ray) : 0 < V f n c y := by
  cases c
  · exact h.S_pos n y
  · exact h.L_pos n y
lemma V_refl (h : Mass f) (n : ℕ) (c : Bool) (y : Ray) : V f n c (C (g c y)) = V f n c y := by
  cases c
  · exact h.S_refl n y
  · exact h.L_refl n y

def app : List Bool → Ray → Ray
  | [], t => t
  | i::p, t => co i (app p t)

noncomputable def sm (f : Ray → ℝ) (n : ℕ) (t : Ray) (l : List W) : ℝ :=
  (l.map fun h => S f n (act h t)).sum
lemma sm_app (n : ℕ) (t : Ray) (l m : List W) : sm f n t (l++m) = sm f n t l+sm f n t m := by
  simp [sm]

lemma mass_sm (n : ℕ) (t : Ray) (p : List Bool) : ∀ c g,
    V f (n+p.length) c (act g (app p t)) = sm f n t (mass p c g) := by
  induction p with
  | nil =>
    intro c g
    cases c
    · simp [mass,sm,V,app]
    · simp [mass,sm,V,app,L,act_push,ap,a_eq]
  | cons i p ih =>
    intro c g
    change V f (n+p.length+1) c (act g (co i (app p t))) = _
    rw [sec_act,V_co]
    cases c
    · simp only [Bool.false_eq_true,ite_false,add_zero,mass]; exact ih _ _
    · simp only [ite_true,mass]
      rw [sm_app,← ih,← ih,stp_act]; rfl

noncomputable def pm (f : Ray → ℝ) (n : ℕ) : List St → Ray → ℝ
  | [], _ => 0
  | s::st, y => V f n s.2 (if s.1 then y else mv s y)+pm f n st (mv s y)
noncomputable def PM (f : Ray → ℝ) (n : ℕ) (P : Path) (y : Ray) : ℝ :=
  pm f n P.2 (P.1.foldl (fun y s => mv s y) y)

lemma cross_sm (n : ℕ) (t : Ray) (p : List Bool) (st : List St) : ∀ g,
    pm f (n+p.length) st (act g (app p t)) = sm f n t (cross p g st) := by
  induction st with
  | nil => intro g; simp [pm,cross,sm]
  | cons s st ih =>
    intro g
    rw [cross,sm_app,← mass_sm,← ih,pm,stp_act]
    congr 2
    split
    · rfl
    · rw [stp_act]

lemma mv_ng (s : St) (y : Ray) : mv (ng s) y = C (mv s (C y)) := by
  obtain ⟨r,c⟩ := s; cases r <;> simp [mv,ng]
lemma pm_ng (h : Mass f) (n : ℕ) (st : List St) : ∀ y, pm f n (st.map ng) y = pm f n st (C y) := by
  induction st with
  | nil => intro y; rfl
  | cons s st ih =>
    intro y
    rw [map_cons,pm,pm,ih,mv_ng,C_C]
    congr 1
    obtain ⟨r,c⟩ := s
    cases r
    · simp only [ng,mv,Bool.not_false,ite_true,Bool.false_eq_true,ite_false,C_C]
      exact (V_refl h n c y).symm
    · simp only [ng,mv,Bool.not_true,ite_true,Bool.false_eq_true,ite_false]
      exact V_refl h n c (C y)
lemma fold_ng (st : List St) : ∀ y, (st.map ng).foldl (fun y s => mv s y) y =
    C (st.foldl (fun y s => mv s y) (C y)) := by
  induction st with
  | nil => intro y; simp
  | cons s st ih => intro y; rw [map_cons,foldl_cons,foldl_cons,ih,mv_ng,C_C]

lemma fold_act (st : List St) (y : Ray) : ∀ g,
    act (st.foldl (fun g s => stp s g) g) y = st.foldl (fun y s => mv s y) (act g y) := by
  induction st with
  | nil => intro g; rfl
  | cons s st ih => intro g; rw [foldl_cons,foldl_cons,ih,stp_act]

/-- The ray read in direction q. -/
def sd (q : Bool) (y : Ray) : Ray := if q then y else C y
lemma pw_sm (h : Mass f) (n : ℕ) (t : Ray) (p : List Bool) (q : Bool) (g : W) (P : Path) :
    sm f n t (pw p q g P) = PM f (n+p.length) P (sd q (act g (app p t))) := by
  rw [pw,← cross_sm,fold_act]
  cases q
  · simp only [turn,sd,Bool.false_eq_true,ite_false]
    rw [fold_ng,pm_ng h,C_C]; rfl
  · rfl

/-- The hypothesis H with constant K. -/
def Beg : List Bool → Ray → Prop
  | [], _ => True
  | i::p, y => y 0 = i ∧ Beg p (tl y)
def Hyp (H : Hy) (K : ℝ) (f : Ray → ℝ) : Prop := ∀ n y, Beg H.pre y →
  PM f n H.small y ≤ K*(H.big.map fun P => PM f n P y).sum

lemma okpre_beg (q : Bool) (t : Ray) : ∀ (r p : List Bool) (g : W), okpre q r p g = true →
    Beg r (sd q (act g (app p t))) := by
  intro r
  induction r with
  | nil => intro p g _; trivial
  | cons i r ih =>
    intro p g h
    cases p with
    | nil => simp [okpre] at h
    | cons j p =>
      rw [okpre,Bool.and_eq_true,beq_iff_eq] at h
      rw [app,sec_act]
      have := ih p _ h.2
      cases q
      · exact ⟨by change (!(sec g j).1) = i; simpa using h.1,this⟩
      · exact ⟨by change (sec g j).1 = i; simpa using h.1,this⟩

lemma code_inj : ∀ u w : W, code u = code w → u = w
  | [], [], _ => rfl
  | [], x::w, h => by cases x <;> (simp only [code] at h; omega)
  | x::u, [], h => by cases x <;> (simp only [code] at h; omega)
  | x::u, z::w, h => by
    have : x = z ∧ code u = code w := by
      cases x <;> cases z <;> simp only [code] at h <;> first
        | exact ⟨rfl,by omega⟩
        | omega
    rw [this.1,code_inj u w this.2]

lemma has_mem {c : ℕ} {l : List ℕ} (h : has c l = true) : c ∈ l := by
  induction l with
  | nil => simp [has] at h
  | cons x l ih =>
    rw [has] at h
    split at h
    · rename_i e; rw [Nat.eq_of_beq_eq_true e]; exact mem_cons_self
    · exact mem_cons_of_mem _ (ih h)
lemma sub_mem {kn : List ℕ} {l : List W} (h : sub kn l = true) : ∀ w ∈ l, code w ∈ kn := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [sub] at h
    split at h
    · rename_i e
      intro w hw
      rcases mem_cons.1 hw with rfl | hw
      · exact has_mem e
      · exact ih h w hw
    · cases h

/-- All masses in kn are at most c·X. -/
def Bd (f : Ray → ℝ) (n : ℕ) (t : Ray) (c X : ℝ) (kn : List ℕ) : Prop :=
  ∀ w, code w ∈ kn → S f n (act w t) ≤ c*X

lemma sm_le {n : ℕ} {t : Ray} {X c : ℝ} {kn : List ℕ} (b : Bd f n t c X kn) {l : List W}
    (h : ∀ w ∈ l, code w ∈ kn) : sm f n t l ≤ l.length*c*X := by
  induction l with
  | nil => simp [sm]
  | cons w l ih =>
    have a := b w (h w mem_cons_self)
    have := ih fun w hw => h w (mem_cons_of_mem _ hw)
    simp only [sm,map_cons,sum_cons,length_cons] at this ⊢
    push_cast; linarith
lemma le_sm (h : Mass f) {n : ℕ} {t : Ray} {l : List W} {w : W} (hw : w ∈ l) :
    S f n (act w t) ≤ sm f n t l :=
  List.single_le_sum (by
    intro x hx
    obtain ⟨u,_,rfl⟩ := mem_map.1 hx
    exact (h.S_pos _ _).le) _ (mem_map.2 ⟨w,hw,rfl⟩)

lemma bigs_sm (h : Mass f) (n : ℕ) (t : Ray) (p : List Bool) (q : Bool) (g : W) (l : List Path) :
    sm f n t (bigs p q g l) = (l.map fun P => PM f (n+p.length) P (sd q (act g (app p t)))).sum := by
  induction l with
  | nil => simp [bigs,sm]
  | cons P l ih =>
    rw [bigs,flatMap_cons,sm_app,pw_sm h,map_cons,sum_cons,← ih]; rfl

lemma hyp_T2 (h : Good f) : Hyp T2 1 f := by
  intro n y _
  have := (h.order n y).le
  rw [Lf,Lt] at this
  simpa [T2,PM,pm,mv,V] using this
lemma hyp_SL (h : Good f) : Hyp SL 1 f := by
  intro n y _
  have := (h.S_lt_L n y).le
  simpa [SL,PM,pm,V] using this

lemma pm_nn (h : Mass f) (n : ℕ) (st : List St) : ∀ y, 0 ≤ pm f n st y := by
  induction st with
  | nil => intro y; exact le_rfl
  | cons s st ih => intro y; exact add_nonneg (V_pos h _ _ _).le (ih _)
lemma Hyp.mono {H : Hy} {K K' : ℝ} (h : Mass f) (k : K ≤ K') (H0 : Hyp H K f) : Hyp H K' f :=
  fun n y b => (H0 n y b).trans (mul_le_mul_of_nonneg_right k (List.sum_nonneg (by
    intro x hx
    obtain ⟨P,_,rfl⟩ := mem_map.1 hx
    exact pm_nn h _ _ _)))
lemma hyp_pick {H : Hy} (h : Good f) (k : 1 ≤ K) (H0 : Hyp H K f) (i : ℕ) : Hyp (pick H i) K f := by
  unfold pick
  split
  · exact H0
  split
  · exact (hyp_T2 h).mono h.toMass k
  · exact (hyp_SL h).mono h.toMass k

lemma run_sound (H : Hy) (p : List Bool) (k : 1 ≤ K) (l : List Stp) : ∀ (kn : List ℕ) (c : ℝ),
    0 ≤ c → run H p l kn = true → ∃ R : ℝ, 0 ≤ R ∧ ∀ f, Good f → Hyp H K f → ∀ n t X, 0 ≤ X →
      Bd f n t c X kn → sm f n t (mass p true (stp (false,true) [])) ≤ R*X := by
  induction l with
  | nil =>
    intro kn c c0 hr
    refine ⟨(mass p true (stp (false,true) [])).length*c,by positivity,
      fun f _ _ n t X _ b => sm_le b (sub_mem hr)⟩
  | cons s l ih =>
    obtain ⟨k',g,q,i⟩ := s
    intro kn c c0 hr
    rw [run,Bool.and_eq_true,Bool.and_eq_true] at hr
    obtain ⟨⟨h1,h2⟩,h3⟩ := hr
    set A := bigs (p.drop k') q (dec 250 g) (pick H i).big with hA
    have c1 : 0 ≤ c+K*(A.length*c) := by positivity
    obtain ⟨R,R0,hR⟩ := ih _ _ c1 h3
    refine ⟨R,R0,fun f hf H0 n t X X0 b => hR f hf H0 n t X X0 ?_⟩
    intro w hw
    rcases mem_append.1 hw with hw | hw
    · obtain ⟨u,hu,e⟩ := mem_map.1 hw
      rw [← code_inj _ _ e]
      have a1 := hyp_pick hf k H0 i (n+(p.drop k').length) _ (okpre_beg q t _ _ _ h1)
      rw [← bigs_sm hf.toMass,← pw_sm hf.toMass] at a1
      have a2 := sm_le b (sub_mem h2)
      have a3 : K*sm f n t A ≤ K*(A.length*c*X) := by gcongr
      have a4 := le_sm hf.toMass (n := n) (t := t) hu
      have : 0 ≤ c*X := by positivity
      calc _ ≤ K*(A.length*c*X) := a4.trans (a1.trans a3)
        _ ≤ _ := by linarith
    · have := b w hw
      have : 0 ≤ K*(A.length*c)*X := by positivity
      linarith

lemma cov_sound : ∀ d ps, cov d ps = true → ∀ y, ∃ p ∈ ps, ∃ t, y = app p t := by
  have base {ps : List (List Bool)} (h : ps.any List.isEmpty = true) (y : Ray) :
      ∃ p ∈ ps, ∃ t, y = app p t := by
    obtain ⟨p,hp,e⟩ := any_eq_true.1 h
    exact ⟨p,hp,y,by rw [isEmpty_iff.1 e]; rfl⟩
  have tm (b : Bool) (ps : List (List Bool)) : ∀ p ∈ tails b ps, b::p ∈ ps := by
    induction ps with
    | nil => simp [tails]
    | cons q ps ih =>
      intro p hp
      cases q with
      | nil => exact mem_cons_of_mem _ (ih p hp)
      | cons c q =>
        rw [tails] at hp
        split at hp
        · rename_i e
          rcases mem_cons.1 hp with rfl | hp
          · rw [beq_iff_eq.1 e]; exact mem_cons_self
          · exact mem_cons_of_mem _ (ih p hp)
        · exact mem_cons_of_mem _ (ih p hp)
  intro d
  induction d with
  | zero => intro ps h y; exact base h y
  | succ d ih =>
    intro ps h y
    rw [cov,Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with h | ⟨h1,h2⟩
    · exact base h y
    · obtain ⟨u,rfl⟩ | ⟨u,rfl⟩ := split y
      · obtain ⟨p,hp,t,e⟩ := ih _ h1 u
        exact ⟨_,tm _ _ p hp,t,by rw [e]; rfl⟩
      · obtain ⟨p,hp,t,e⟩ := ih _ h2 u
        exact ⟨_,tm _ _ p hp,t,by rw [e]; rfl⟩

lemma leaf (H : Hy) (e : List Bool × List Stp) (h : chk H e = true) (k : 1 ≤ K) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ f, Good f → Hyp H K f → ∀ n t,
      L f n (C (app e.1 t)) ≤ R*L f n (app e.1 t) := by
  obtain ⟨p,l⟩ := e
  obtain ⟨R,R0,hR⟩ := run_sound (K := K) H p k l _ 1 zero_le_one h
  have B0 : 0 ≤ ∑ j ∈ Finset.range p.length, lowB j := Finset.sum_nonneg fun j _ => lowB_nn j
  refine ⟨R+∑ j ∈ Finset.range p.length, lowB j,add_nonneg R0 B0,fun f hf H0 n t => ?_⟩
  have M := hf.toMass
  have l0 := (M.L_pos n (app p t)).le
  by_cases hn : n < p.length
  · have a := (hf.low n (C (app p t))).1
    rw [C_C] at a
    have := Finset.single_le_sum (fun j _ => lowB_nn j) (Finset.mem_range.2 hn)
    exact a.trans (mul_le_mul_of_nonneg_right (by linarith) l0)
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 hn)
    have a := hR f hf H0 m t (L f (m+p.length) (app p t)) l0 (by
      intro w hw
      obtain ⟨u,hu,e⟩ := mem_map.1 hw
      rw [← code_inj _ _ e]
      have := le_sm M (n := m) (t := t) hu
      rw [← mass_sm] at this
      rw [one_mul]; exact this)
    rw [← mass_sm,stp_act] at a
    have b : V f (m+p.length) true (mv (false,true) (act [] (app p t))) =
        L f (m+p.length) (C (app p t)) := M.L_refl _ _
    rw [b] at a
    exact a.trans (mul_le_mul_of_nonneg_right (by linarith) l0)

/-- **Soundness**: a complete certificate proves (CR), with a constant that depends on K only. -/
theorem sound (H : Hy) (ls : List (List Bool × List Stp)) (d : ℕ)
    (hc : cov d (ls.map Prod.fst) = true) (hk : ls.all (chk H) = true) (K : ℝ) :
    ∃ R : ℝ, ∀ f, Good f → Hyp H K f → CRf R f := by
  have k : (1 : ℝ) ≤ max K 1 := le_max_right _ _
  have h (e : List Bool × List Stp) : ∃ R : ℝ, e ∈ ls → 0 ≤ R ∧ ∀ f, Good f →
      Hyp H (max K 1) f → ∀ n t, L f n (C (app e.1 t)) ≤ R*L f n (app e.1 t) := by
    by_cases q : e ∈ ls
    · obtain ⟨R,h⟩ := leaf H e (all_eq_true.1 hk e q) k; exact ⟨R,fun _ => h⟩
    · exact ⟨0,fun h => absurd h q⟩
  choose R hR using h
  refine ⟨(ls.map R).sum,fun f hf H0 n y => ?_⟩
  obtain ⟨p,hp,t,e⟩ := cov_sound d _ hc (C y)
  obtain ⟨e',he,rfl⟩ := mem_map.1 hp
  have a := (hR e' he).2 f hf (H0.mono hf.toMass (le_max_left _ _)) n t
  rw [← e,C_C] at a
  have b : R e' ≤ (ls.map R).sum := List.single_le_sum (by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_map.1 hx
    exact (hR u hu).1) _ (mem_map.2 ⟨e',he,rfl⟩)
  exact a.trans (mul_le_mul_of_nonneg_right b (hf.L_pos _ _).le)

end Kol.Lc.Ck
#print axioms Kol.Lc.Ck.sound
