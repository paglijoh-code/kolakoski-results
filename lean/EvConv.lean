import EvTree

/-!
# structure/even-spreading, Theorem 1, second half

Every family of 2-adic integers that satisfies (S1) and (S2), together with one bit, belongs to exactly
one element of the closed group.
-/

namespace Kol.Ev
open Fx Rg
open GS (sc0 sc1 aiG ajG)
open DZ.Ray (R cons tl Agr agr_succ eq_of_agr)

/-- Two automorphisms act alike on the strings of n colours. -/
def Near (n : ℕ) (e f : Au) : Prop := ∀ u, Agr n (e.1 u) (f.1 u)

namespace Near
variable {m n : ℕ} {e f h e' f' : Au}
lemma rf : Near n e e := fun _ _ _ => rfl
lemma sy (a : Near n e f) : Near n f e := fun u k hk => (a u k hk).symm
lemma tr (a : Near n e f) (b : Near n f h) : Near n e h := fun u k hk => (a u k hk).trans (b u k hk)
lemma mono (a : Near n e f) (hm : m ≤ n) : Near m e f := fun u => (a u).mono hm
lemma mul (a : Near n e f) (b : Near n e' f') : Near n (e*e') (f*f') := fun u k hk =>
  (a _ k hk).trans ((f.2 n _ _).2 (b u) k hk)
lemma inv (a : Near n e f) : Near n e⁻¹ f⁻¹ := fun u => by
  refine (e.2 n _ _).1 fun k hk => ?_
  show e.1 (e.1⁻¹ u) k = e.1 (f.1⁻¹ u) k
  rw [ai_self,a _ k hk,ai_self]
lemma pw (a : Near n e 1) (k : ℕ) : Near n (e^k) 1 := by
  induction k with
  | zero => rw [pow_zero]; exact rf
  | succ k ih => rw [pow_succ]; simpa using ih.mul a
lemma zp (a : Near n e 1) (k : ℤ) : Near n (e^k) 1 := by
  cases k with
  | ofNat k => simpa using a.pw k
  | negSucc k => rw [zpow_negSucc]; simpa using (a.pw (k+1)).inv
lemma sec (a : Near (n+1) e f) (c : Bool) : p e = p f ∧ Near n (sc c e) (sc c f) := by
  have q : p e = p f := a _ 0 (by omega)
  refine ⟨q,fun u => ?_⟩
  have := a (cons c u)
  rwa [app,app,q,agr_cons] at this
lemma of_sec (q : p e = p f) (a : ∀ c, Near n (sc c e) (sc c f)) : Near (n+1) e f := fun u => by
  rw [← DZ.Ray.cons_tl u,app,app,q,agr_cons]; exact a _ _
lemma sect (v : List Bool) (a : Near (n+v.length) e f) : Near n (sv v e) (sv v f) := by
  induction v generalizing e f with
  | nil => exact a
  | cons c v ih => exact ih (Near.sec (n := n+v.length) a c).2
lemma Xd (he : e ∈ Gb) (hf : f ∈ Gb) (a : Near (2*m+1) e f) : (2:Z2)^m ∣ X e-X f := by
  obtain ⟨g,hg⟩ := hf (2*m+1)
  have := dvd_sub (X_near he (g := g) fun u k hk => (a u k hk).trans (hg u k hk)) (X_near hf hg)
  simpa using this
end Near

lemma sc_pow {e : Au} (h : p e = false) (c : Bool) (k : ℕ) :
    p (e^k) = false ∧ sc c (e^k) = sc c e^k := by
  induction k with
  | zero => exact ⟨by rw [pow_zero]; rfl,by rw [pow_zero,pow_zero,sc_one]⟩
  | succ k ih =>
    constructor
    · rw [pow_succ,p_mul,ih.1,h]; rfl
    · rw [pow_succ,sc_mul,h,Bool.xor_false,ih.2,pow_succ]

/-- The 2ⁿ-th power of an automorphism fixes the strings of n colours. -/
lemma near_two (n : ℕ) (e : Au) : Near n (e^2^n) 1 := by
  induction n generalizing e with
  | zero => exact fun _ k hk => absurd hk (by omega)
  | succ n ih =>
    have q : p (e^2) = false := by rw [pow_two,p_mul]; exact Bool.xor_self _
    rw [pow_succ',pow_mul]
    refine Near.of_sec (sc_pow q false _).1 fun c => ?_
    rw [(sc_pow q c _).2,sc_one]; exact ih _

lemma near_zpow {n : ℕ} (e : Au) {a b : ℤ} (h : (2:ℤ)^n ∣ a-b) : Near n (e^a) (e^b) := by
  obtain ⟨k,hk⟩ := h
  have q : e^a = e^b*(e^2^n)^k := by
    rw [← zpow_natCast,← zpow_mul,← zpow_add]; congr 1; push_cast; linear_combination hk
  rw [q]; simpa using (Near.rf (n := n) (e := e^b)).mul ((near_two n e).zp k)

/-- Limits of sequences of automorphisms. -/
lemma lim_au (e : ℕ → Au) (h : ∀ m n, m ≤ n → Near m (e m) (e n)) : ∃ f : Au, ∀ m, Near m f (e m) := by
  let F : R → R := fun u k => (e (k+1)).1 u k
  let G : R → R := fun u k => (e (k+1)).1⁻¹ u k
  have hF : ∀ m u, Agr m (F u) ((e m).1 u) := fun m u k hk => h (k+1) m (by omega) u k (by omega)
  have hG : ∀ m u, Agr m (G u) ((e m).1⁻¹ u) := fun m u k hk =>
    (h (k+1) m (by omega)).inv u k (by omega)
  refine ⟨⟨⟨F,G,fun u => ?_,fun u => ?_⟩,fun n x y => ?_⟩,hF⟩
  · refine eq_of_agr fun n k hk => ?_
    rw [hG n _ k hk]
    have := ((e n)⁻¹.2 n _ _).2 (hF n u) k hk
    refine this.trans ?_
    show ((e n).1⁻¹ ((e n).1 u)) k = _
    rw [Equiv.Perm.inv_def,Equiv.symm_apply_apply]
  · refine eq_of_agr fun n k hk => ?_
    rw [hF n _ k hk]
    have := ((e n).2 n _ _).2 (hG n u) k hk
    rw [this,ai_self]
  · show Agr n (F x) (F y) ↔ _
    rw [← (e n).2 n x y]
    exact ⟨fun a k hk => (hF n x k hk).symm.trans ((a k hk).trans (hF n y k hk)),
      fun a k hk => (hF n x k hk).trans ((a k hk).trans (hF n y k hk).symm)⟩

lemma lim_mem {e : ℕ → Au} {f : Au} (he : ∀ m, e m ∈ Gb) (h : ∀ m, Near m f (e m)) : f ∈ Gb :=
  fun n => let ⟨g,hg⟩ := he n n; ⟨g,fun u k hk => (h n u k hk).trans (hg u k hk)⟩

lemma lim_ln {e : ℕ → Au} {f : Au} (he : ∀ m, e m ∈ Gb) (h : ∀ m, Near m f (e m)) (v : List Bool)
    {c : Z2} (hc : ∀ m, ∃ N, m ≤ N ∧ (2:Z2)^m ∣ ln v (e (2*N+1+v.length))-c) : ln v f = c := by
  refine eq_of_dvd fun m => ?_
  obtain ⟨N,hN,d⟩ := hc m
  have a := Near.Xd (sv_mem (lim_mem he h) v) (sv_mem (he _) v)
    (Near.sect (n := 2*N+1) v (h (2*N+1+v.length)))
  have := dvd_add ((pow_dvd_pow (2:Z2) hN).trans a) d
  simpa [ln] using this

/-- 2-adic integers are limits of integers. -/
lemma apx (i : Z2) : ∃ a : ℕ → ℤ, ∀ m, (2:Z2)^m ∣ (a m:Z2)-i := by
  refine ⟨fun m => (i.appr m:ℤ),fun m => ?_⟩
  have := PadicInt.appr_spec m i
  rw [Ideal.mem_span_singleton] at this
  rw [← dvd_neg,neg_sub]
  exact_mod_cast this

lemma int_dvd {a : ℤ} {m : ℕ} (h : (2:Z2)^m ∣ (a:Z2)) : (2:ℤ)^m ∣ a := by
  have := PadicInt.norm_int_le_pow_iff_dvd (p := 2) (k := a) (n := m)
  rw [PadicInt.norm_le_pow_iff_mem_span_pow,Ideal.mem_span_singleton] at this
  exact_mod_cast this.1 (by exact_mod_cast h)

lemma apx_near {i : Z2} {a : ℕ → ℤ} (h : ∀ m, (2:Z2)^m ∣ (a m:Z2)-i) {m n : ℕ} (hm : m ≤ n) :
    (2:ℤ)^m ∣ a m-a n := by
  refine int_dvd ?_
  have := dvd_sub (h m) ((pow_dvd_pow (2:Z2) hm).trans (h n))
  push_cast; simpa using this

lemma ajG_zpow {g : GS.G} (hg : g ∈ GS.H) (k : ℤ) : ajG (g^k) = k*ajG g := by
  rw [GS.ajG_mk (zpow_mem hg k),GS.ajG_mk hg]
  show GS.aj (⟨g,hg⟩^k) = _
  simp [GS.aj]

/-- Elements xⁱyʲ with 2-adic exponents. -/
lemma base (i j : Z2) : ∃ g ∈ Gb, p g = false ∧ X (sc false g) = i+2*j ∧ X (sc true g) = 2*i+j := by
  obtain ⟨a,ha⟩ := apx i
  obtain ⟨b,hb⟩ := apx j
  let e : ℕ → Au := fun m => ga (GS.x^a m*GS.y^b m)
  have eH : ∀ m, GS.x^a m*GS.y^b m ∈ GS.H := fun m =>
    mul_mem (zpow_mem GS.x_mem_H _) (zpow_mem GS.y_mem_H _)
  have he : ∀ m, e m ∈ Gb := fun m => ga_mem _
  obtain ⟨f,hf⟩ := lim_au e fun m n hmn => by
    show Near m (ga _) (ga _)
    rw [map_mul,map_mul,map_zpow,map_zpow,map_zpow,map_zpow]
    exact (near_zpow _ (apx_near ha hmn)).mul (near_zpow _ (apx_near hb hmn))
  have ai : ∀ m, aiG (GS.x^a m*GS.y^b m) = a m ∧ ajG (GS.x^a m*GS.y^b m) = b m := fun m => by
    rw [GS.aiG_mul (zpow_mem GS.x_mem_H _) (zpow_mem GS.y_mem_H _),
      GS.ajG_mul (zpow_mem GS.x_mem_H _) (zpow_mem GS.y_mem_H _),
      GS.aiG_zpow GS.x_mem_H,GS.aiG_zpow GS.y_mem_H,ajG_zpow GS.x_mem_H,ajG_zpow GS.y_mem_H,
      GS.aiG_x,GS.aiG_y,GS.ajG_x,GS.ajG_y]
    constructor <;> ring
  refine ⟨f,lim_mem he hf,?_,?_,?_⟩
  · rw [((hf 1).sec false).1]; exact p_ga.2 (eH 1)
  · refine lim_ln he hf [false] fun m => ⟨m,le_rfl,?_⟩
    set N := 2*m+1+[false].length with hN
    have q : ln [false] (e N) = (a N:Z2)+2*(b N:Z2) := by
      show X (sc false (ga _)) = _
      rw [(H_ga (eH N)).2.1,X_ga,(ch_sc (eH N)).1,(ai N).1,(ai N).2]; push_cast; ring
    have := (pow_dvd_pow (2:Z2) (by omega : m ≤ N)).trans (dvd_add (ha N) ((hb N).mul_left 2))
    rw [q]; convert this using 1; ring
  · refine lim_ln he hf [true] fun m => ⟨m,le_rfl,?_⟩
    set N := 2*m+1+[true].length with hN
    have q : ln [true] (e N) = 2*(a N:Z2)+(b N:Z2) := by
      show X (sc true (ga _)) = _
      rw [(H_ga (eH N)).2.2,X_ga,(ch_sc (eH N)).2,(ai N).1,(ai N).2]; push_cast; ring
    have := (pow_dvd_pow (2:Z2) (by omega : m ≤ N)).trans (dvd_add ((ha N).mul_left 2) (hb N))
    rw [q]; convert this using 1; ring

/-- The rules (S1) and (S2) for a family of 2-adic integers. -/
def Tree (L : List Bool → Z2) : Prop :=
  (∀ v, L (v++[false])+L (v++[true]) = 3*L v) ∧
  ∀ v, (L (v++[false]++[true])-L (v++[false]++[false]))+
    (L (v++[true]++[true])-L (v++[true]++[false])) = if od (L v) then 3 else 0

lemma ln_snoc (v : List Bool) (c : Bool) (g : Au) : ln (v++[c]) g = X (sc c (sv v g)) := by
  rw [ln,sv_append]; rfl

/-- **Theorem 1, first half**: the lengths of an element of the closed group obey the two rules, and
the first bit of the section at vc is the parity of the length at v. -/
theorem theorem_one_a {g : Au} (hg : g ∈ Gb) :
    Tree (fun v => ln v g) ∧ ∀ v c, p (sv (v++[c]) g) = od (ln v g) := by
  refine ⟨⟨fun v => ?_,fun v => ?_⟩,fun v c => ?_⟩
  · show ln _ g+ln _ g = 3*ln v g
    rw [ln_snoc,ln_snoc]; exact S_one (sv_mem hg v)
  · have := S_two (sv_mem hg v)
    simp only [ln_snoc,sv_append]
    exact this
  · rw [sv_append]; exact p_sc (sv_mem hg v) c

/-- An element is determined by its first bit and its lengths. -/
theorem uniq {e f : Au} (he : e ∈ Gb) (hf : f ∈ Gb) (q : p e = p f) (h : ∀ v, ln v e = ln v f) :
    e = f := by
  have key : ∀ n, ∀ {e f : Au}, e ∈ Gb → f ∈ Gb → p e = p f → (∀ v, ln v e = ln v f) → Near n e f := by
    intro n
    induction n with
    | zero => exact fun _ _ _ _ _ k hk => absurd hk (by omega)
    | succ n ih =>
      intro e f he hf q h
      refine Near.of_sec q fun c => ih (sc_mem he c) (sc_mem hf c) ?_ fun v => h (c::v)
      rw [p_sc he,p_sc hf]; exact congrArg od (h [])
  exact Subtype.ext (Equiv.ext fun u => eq_of_agr fun n => key n he hf q h u)

lemma three_ne : (3:Z2) ≠ 0 := by exact_mod_cast (by norm_num : (3:ℕ) ≠ 0)

/-- Changing the first bit alone. -/
lemma set_bit {g : Au} (hg : g ∈ Gb) (h : p g = false) (b : Bool) :
    ∃ g' ∈ Gb, p g' = b ∧ ∀ c, sc c g' = sc c g := by
  cases b
  · exact ⟨g,hg,h,fun _ => rfl⟩
  · refine ⟨ga GS.s*g,mul_mem (ga_mem _) hg,by rw [p_mul,s_ga.1,h]; rfl,fun c => ?_⟩
    rw [sc_mul,s_ga.2,one_mul]

lemma exist_n (n : ℕ) : ∀ {L : List Bool → Z2}, Tree L → ∀ b, ∃ g ∈ Gb, p g = b ∧
    ∀ v : List Bool, v.length ≤ n+1 → ln v g = L v := by
  have root : ∀ {L : List Bool → Z2}, Tree L → ∀ {g}, g ∈ Gb → (∀ c, X (sc c g) = L [c]) →
      X g = L [] := fun {L} hL {g} hg h => by
    have a := S_one hg
    have b := hL.1 []
    rw [h,h] at a
    exact mul_left_cancel₀ three_ne (a.symm.trans b)
  induction n with
  | zero =>
    intro L hL b
    obtain ⟨g,hg,q,h0,h1⟩ := base (2*L []-L [false]) (L [false]-L [])
    obtain ⟨g',hg',q',h'⟩ := set_bit hg q b
    have r := hL.1 []
    have s : ∀ c, X (sc c g') = L [c] := fun c => by
      rw [h']
      cases c
      · rw [h0]; ring
      · rw [h1]; simp only [List.nil_append] at r; linear_combination -r
    refine ⟨g',hg',q',fun v hv => ?_⟩
    match v,hv with
    | [],_ => exact root hL hg' s
    | [c],_ => exact s c
    | _::_::_,hv => simp at hv
  | succ n ih =>
    intro L hL b
    have hs : ∀ c, Tree fun v => L (c::v) := fun c =>
      ⟨fun v => hL.1 (c::v),fun v => hL.2 (c::v)⟩
    obtain ⟨u,hu,pu,lu⟩ := ih (hs false) (od (L []))
    obtain ⟨w,hw,pw,lw⟩ := ih (hs true) (od (L []))
    have d := hL.2 []
    have g := glue hu hw (pu.trans pw.symm) (by
      have a := lu [true] (by simp)
      have b := lu [false] (by simp)
      have a' := lw [true] (by simp)
      have b' := lw [false] (by simp)
      show X (sc true u)-X (sc false u)+(X (sc true w)-X (sc false w)) = _
      rw [show X (sc true u) = _ from a,show X (sc false u) = _ from b,
        show X (sc true w) = _ from a',show X (sc false w) = _ from b',pu]
      exact d)
    have k := jn_sc u w
    obtain ⟨g',hg',q',h'⟩ := set_bit g k.1 b
    have s : ∀ (c : Bool) (v : List Bool), v.length ≤ n+1 → ln (c::v) g' = L (c::v) := fun c v hv => by
      show ln v (sc c g') = _
      rw [h']
      cases c
      · rw [k.2.1]; exact lu v hv
      · rw [k.2.2]; exact lw v hv
    refine ⟨g',hg',q',fun v hv => ?_⟩
    match v,hv with
    | [],_ => exact root hL hg' fun c => s c [] (by simp)
    | c::v,hv => exact s c v (by simpa using hv)

lemma near_of {n : ℕ} : ∀ {e f : Au}, e ∈ Gb → f ∈ Gb → p e = p f →
    (∀ v : List Bool, v.length ≤ n → ln v e = ln v f) → Near (n+1) e f := by
  induction n with
  | zero => exact fun _ _ q _ => Near.of_sec q fun _ _ k hk => absurd hk (by omega)
  | succ n ih =>
    intro e f he hf q h
    refine Near.of_sec q fun c => ih (sc_mem he c) (sc_mem hf c) ?_ fun v hv => h (c::v) (by simpa using hv)
    rw [p_sc he,p_sc hf]; exact congrArg od (h [] (by simp))

/-- **Theorem 1, second half**: every such family and every bit belong to exactly one element. -/
theorem theorem_one_b {L : List Bool → Z2} (hL : Tree L) (b : Bool) :
    ∃! g : Au, g ∈ Gb ∧ p g = b ∧ ∀ v, ln v g = L v := by
  choose e he pe le using fun n => exist_n n hL b
  obtain ⟨f,hf⟩ := lim_au e fun m n hmn =>
    (near_of (he m) (he n) ((pe m).trans (pe n).symm) fun v hv => by
      rw [le m v hv,le n v (by omega)]).mono (by omega : m ≤ m+1+1)
  have hm := lim_mem he hf
  refine ⟨f,⟨hm,by rw [((hf 1).sec false).1,pe],fun v => ?_⟩,fun g hg => ?_⟩
  · exact lim_ln he hf v fun m => ⟨m,le_rfl,by rw [le _ v (by omega),sub_self]; exact dvd_zero _⟩
  · refine uniq hg.1 hm (by rw [hg.2.1,((hf 1).sec false).1,pe]) fun v => ?_
    rw [hg.2.2]
    exact (lim_ln he hf v fun m => ⟨m,le_rfl,by rw [le _ v (by omega),sub_self]; exact dvd_zero _⟩).symm

end Kol.Ev
#print axioms Kol.Ev.theorem_one_a
#print axioms Kol.Ev.theorem_one_b
