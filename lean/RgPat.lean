import RgKer

/-!
# structure/decoding-group-random-elements, §3: Lemma 2

The swap patterns of the elements that act trivially on the strings of n digits. `Vk n` is the space V_n
of the patterns at level n, and `Bq n` for odd n the linear map B_n.
-/

namespace Kol.Rg
open Kol.Fx
open GS (sc0 sc1 aiG ajG)

/-- The string u followed by the digit c. -/
def sn {n : ℕ} (u : St n) (c : Bool) : St (n+1) := Fin.snoc (α := fun _ => Bool) u c
/-- The string u after the digit c. -/
def co {n : ℕ} (c : Bool) (u : St n) : St (n+1) := Fin.cons (α := fun _ => Bool) c u

lemma co_sn {n : ℕ} (a : Bool) (u : St n) (c : Bool) : co a (sn u c) = sn (co a u) c :=
  Fin.cons_snoc_eq_snoc_cons (β := Bool) a u c
lemma sn_inj {n : ℕ} {u v : St n} {c d : Bool} (h : sn u c = sn v d) : u = v ∧ c = d := by
  constructor
  · funext i
    have := congrFun h i.castSucc
    rwa [sn,sn,Fin.snoc_castSucc,Fin.snoc_castSucc] at this
  · have := congrFun h (Fin.last n)
    rwa [sn,sn,Fin.snoc_last,Fin.snoc_last] at this
lemma sn_eta {n : ℕ} (z : St (n+1)) : ∃ u c, z = sn u c :=
  ⟨fun i => z i.castSucc,z (Fin.last n),(Fin.snoc_init_self (α := fun _ => Bool) z).symm⟩
lemma co_eta {n : ℕ} (z : St (n+1)) : ∃ c u, z = co c u := ⟨_,_,(Fin.cons_self_tail z).symm⟩

/-- **Swap pattern**: p maps the string uc to u(c + v(u)). -/
def Pat {n : ℕ} (p : Pn (n+1)) (v : St n → Bool) : Prop := ∀ u c, p (sn u c) = sn u (c ^^ v u)

/-- **V_n**: the swap patterns at level n of the elements of S_n. -/
def Vk (n : ℕ) : Set (St n → Bool) := {v | ∃ p ∈ Ga (n+1), Pat p v}

/-- The restriction of a pattern to the half-tree below the digit i. -/
def half {n : ℕ} (i : Bool) (v : St (n+1) → Bool) : St n → Bool := fun u => v (co i u)

/-- **B_n** for odd n. -/
def Bq : (n : ℕ) → (St n → Bool) → Bool
  | 0, _ => false
  | 1, v => v fun _ => false
  | n+2, v => Bq n (half false (half false v)) ^^ Bq n (half false (half true v))

lemma Bq_add : ∀ (n : ℕ) (v w : St n → Bool), Bq n (fun u => v u ^^ w u) = (Bq n v ^^ Bq n w)
  | 0, _, _ => rfl
  | 1, _, _ => rfl
  | n+2, v, w => by
    show (Bq n (fun u => half false (half false v) u ^^ half false (half false w) u) ^^
      Bq n (fun u => half false (half true v) u ^^ half false (half true w) u)) = _
    rw [Bq_add n,Bq_add n,Bq,Bq]
    simp only [Bool.xor_assoc,Bool.xor_left_comm]

lemma pat_mul {n : ℕ} {p q : Pn (n+1)} {v w : St n → Bool} (h : Pat p v) (k : Pat q w) :
    Pat (p*q) fun u => v u ^^ w u := fun u c => by
  show p (q (sn u c)) = _
  rw [k,h,Bool.xor_assoc,Bool.xor_comm (w u)]
lemma pat_inj {n : ℕ} {p q : Pn (n+1)} {v : St n → Bool} (h : Pat p v) (k : Pat q v) : p = q :=
  Equiv.ext fun z => by obtain ⟨u,c,rfl⟩ := sn_eta z; rw [h,k]
lemma pat_fun {n : ℕ} {p : Pn (n+1)} {v w : St n → Bool} (h : Pat p v) (k : Pat p w) : v = w :=
  funext fun u => by
    have := (sn_inj ((h u false).symm.trans (k u false))).2
    simpa using this
lemma pat_one {n : ℕ} : Pat (1 : Pn (n+1)) fun _ => false := fun u c => by
  rw [Bool.xor_false]; rfl

lemma pat_J {n : ℕ} {p q : Pn (n+1)} {v : St (n+1) → Bool} :
    Pat (Jn (n+1) (p,q)) v ↔ Pat p (half false v) ∧ Pat q (half true v) := by
  have key : ∀ a u c, Jn (n+1) (p,q) (sn (co a u) c) = co a ((if a then q else p) (sn u c)) :=
    fun a u c => by rw [← co_sn]; exact Jn_cons _ a (sn u c)
  have inj : ∀ (a : Bool) (z y : St (n+1)), co a z = co a y ↔ z = y := fun a z y =>
    ⟨fun h => (Fin.cons_injective2 h).2,fun h => h ▸ rfl⟩
  constructor
  · intro h
    refine ⟨fun u c => ?_,fun u c => ?_⟩
    · have := h (co false u) c
      rw [key,← co_sn,inj] at this; exact this
    · have := h (co true u) c
      rw [key,← co_sn,inj] at this; exact this
  · rintro ⟨h,k⟩ z c
    obtain ⟨a,u,rfl⟩ := co_eta z
    rw [key,← co_sn,inj]
    cases a
    · exact h u c
    · exact k u c

lemma sn_rs {n : ℕ} (u : DZ.Ray.R) : rs (n+1) u = sn (rs n u) (u n) := by
  obtain ⟨w,c,h⟩ := sn_eta (rs (n+1) u)
  have a : w = rs n u := funext fun i => by
    have := congrFun h i.castSucc
    rw [sn,Fin.snoc_castSucc] at this; exact this.symm
  have b : c = u n := by
    have := congrFun h (Fin.last n)
    rw [sn,Fin.snoc_last] at this; exact this.symm
  rw [h,a,b]

/-- The elements with a pattern are those of the stabiliser. -/
lemma pat_stb {n : ℕ} {g : GS.G} : g ∈ Stb n ↔ ∃ v, Pat (lev (n+1) g) v := by
  constructor
  · intro h
    have a : ∀ u c, ∃ d, lev (n+1) g (sn u c) = sn u d := fun u c => by
      obtain ⟨z,hz⟩ : ∃ z, rs (n+1) z = sn u c := ⟨ex (sn u c),rs_ex _⟩
      have hu : rs n z = u := (sn_inj ((sn_rs z).symm.trans hz)).1
      refine ⟨ac g z n,?_⟩
      rw [← hz,lev_rs,sn_rs,← lev_rs,mem_Stb.1 h,← hu]; rfl
    choose f hf using a
    refine ⟨fun u => f u false,fun u c => ?_⟩
    cases c
    · rw [hf]; simp
    · rw [hf]
      have : f u true ≠ f u false := fun e => by
        have := (lev (n+1) g).injective ((hf u true).trans ((congrArg _ e).trans (hf u false).symm))
        exact absurd (sn_inj this).2 (by decide)
      congr 1
      show f u true = (true ^^ f u false)
      revert this
      generalize f u true = a
      generalize f u false = b
      revert a b; decide
  · rintro ⟨v,h⟩
    refine mem_Stb.2 (Equiv.ext fun u => ?_)
    have a := h u false
    obtain ⟨z,hz⟩ : ∃ z, rs (n+1) z = sn u false := ⟨ex (sn u false),rs_ex _⟩
    have hu : rs n z = u := (sn_inj ((sn_rs z).symm.trans hz)).1
    rw [← hz,lev_rs,sn_rs] at a
    rw [← hu,lev_rs]
    exact (sn_inj a).1.trans hu.symm

lemma mem_Vk {n : ℕ} {v : St n → Bool} : v ∈ Vk n ↔ ∃ g ∈ Stb n, Pat (lev (n+1) g) v := by
  constructor
  · rintro ⟨p,hp,h⟩
    rw [← lev_range] at hp
    obtain ⟨g,rfl⟩ := hp
    exact ⟨g,pat_stb.2 ⟨v,h⟩,h⟩
  · rintro ⟨g,_,h⟩
    exact ⟨_,lev_Ga _ g,h⟩

lemma Vk_add {n : ℕ} {v w : St n → Bool} (h : v ∈ Vk n) (k : w ∈ Vk n) :
    (fun u => v u ^^ w u) ∈ Vk n := by
  obtain ⟨p,hp,a⟩ := h
  obtain ⟨q,hq,b⟩ := k
  exact ⟨_,mul_mem hp hq,pat_mul a b⟩
lemma Vk_zero (n : ℕ) : (fun _ => false) ∈ Vk n := ⟨1,one_mem _,pat_one⟩

/-- **B_n is χ/2^m mod 2** (n = 2m+1). -/
theorem Bq_chi (m : ℕ) : ∀ g ∈ Stb (2*m+1), ∀ v, Pat (lev (2*m+2) g) v →
    (Bq (2*m+1) v = false ↔ (2:ℤ)^(m+1) ∣ aiG g+ajG g) := by
  induction m with
  | zero =>
    intro g hg v hv
    have h := Stb_H hg
    rw [lev_sec _ h] at hv
    have a := (pat_J.1 hv).1
    have b : Bq 1 v = half false v (fun _ => false) := by
      show v _ = v _
      congr 1; funext i; fin_cases i; rfl
    have c : half false v (fun _ => false) = false ↔ sc0 g ∈ GS.H := by
      rw [← mem_H_lev (n := 0)]
      constructor
      · intro e
        have : Pat (1 : Pn 1) (half false v) := by
          have : half false v = fun _ => false := funext fun u => by
            rw [show u = fun _ => false from funext fun i => i.elim0]; exact e
          rw [this]; exact pat_one
        rw [pat_inj a this]; exact one_mem _
      · intro e
        have := Lg_zero e (sn (fun _ => false) false)
        rw [a] at this
        simpa [sn,Fin.snoc] using this
    have d := GS.rho_sec g 1
    have e := GS.chi_H ⟨g,h⟩
    rw [← GS.aiG_mk h,← GS.ajG_mk h] at e
    show Bq 1 v = false ↔ (2:ℤ)^(0+1) ∣ _
    rw [b,c,zero_add,pow_one,← e]
    have f : sc0 g ∈ GS.H ↔ GS.rho ((GS.secG g).left 1) = 1 := Iff.rfl
    rw [f,d]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2)
  | succ m ih =>
    intro g hg v hv
    have h := Stb_H hg
    obtain ⟨s0,s1⟩ := (Stb_succ h).1 hg
    have h0 := Stb_H s0
    have h1 := Stb_H s1
    obtain ⟨t0,r0⟩ := (Stb_succ h0).1 s0
    obtain ⟨t1,r1⟩ := (Stb_succ h1).1 s1
    rw [lev_sec _ h] at hv
    obtain ⟨p0,p1⟩ := pat_J.1 hv
    rw [lev_sec _ h0] at p0
    rw [lev_sec _ h1] at p1
    have i0 := ih _ t0 _ (pat_J.1 p0).1
    have i1 := ih _ t1 _ (pat_J.1 p1).1
    obtain ⟨e1,e2,e3⟩ := sec_sums h h0 h1
    have f0 := (sec_sums h0 (Stb_H t0) (Stb_H r0)).1
    have f1 := (sec_sums h1 (Stb_H t1) (Stb_H r1)).1
    obtain ⟨a,ha⟩ : (2:ℤ)^m ∣ aiG (sc0 (sc0 g))+ajG (sc0 (sc0 g)) :=
      dvd_add ((div_stb m).1 _ t0).1 ((div_stb m).1 _ t0).2
    obtain ⟨b,hb⟩ : (2:ℤ)^m ∣ aiG (sc0 (sc1 g))+ajG (sc0 (sc1 g)) :=
      dvd_add ((div_stb m).1 _ t1).1 ((div_stb m).1 _ t1).2
    have pw : (2:ℤ)^m ≠ 0 := pow_ne_zero _ (by norm_num)
    have tw : ∀ c : ℤ, (2:ℤ)^(m+1) ∣ 2^m*c ↔ 2 ∣ c := fun c => by
      rw [pow_succ]; exact mul_dvd_mul_iff_left pw
    rw [ha,tw] at i0
    rw [hb,tw] at i1
    have co : IsCoprime ((2:ℤ)^(m+1+1)) 9 := IsCoprime.pow_left (by norm_num)
    have k : 9*(aiG g+ajG g) = 2^(m+1)*(a+b) := by
      rw [pow_succ]; linear_combination -3*e1-3*e2+e3-2*f0-2*f1+2*ha+2*hb
    have l : (2:ℤ)^(m+1+1) ∣ aiG g+ajG g ↔ 2 ∣ a+b := by
      have x : (2:ℤ)^(m+1+1) ∣ 9*(aiG g+ajG g) ↔ (2:ℤ)^(m+1+1) ∣ aiG g+ajG g :=
        ⟨fun h => co.dvd_of_dvd_mul_left h,fun h => h.mul_left 9⟩
      rw [← x,k,pow_succ (2:ℤ) (m+1)]
      exact mul_dvd_mul_iff_left (pow_ne_zero _ (by norm_num))
    rw [l]
    show (Bq (2*m+1) (half false (half false v)) ^^ Bq (2*m+1) (half false (half true v))) = false ↔ _
    revert i0 i1
    cases Bq (2*m+1) (half false (half false v)) <;> cases Bq (2*m+1) (half false (half true v)) <;>
      intro i0 i1 <;> simp at i0 i1 ⊢ <;> omega

/-- The patterns at level n+2 are pairs of patterns at level n+1 with an element of N as product. -/
lemma Vk_pair {n : ℕ} {v : St (n+2) → Bool} : v ∈ Vk (n+2) ↔ ∃ p ∈ Ga (n+2), ∃ q ∈ Ga (n+2),
    Pat p (half false v) ∧ Pat q (half true v) ∧ p*q ∈ Nk (n+2) := by
  constructor
  · intro h
    obtain ⟨g,hg,k⟩ := mem_Vk.1 h
    have gH := Stb_H hg
    obtain ⟨s0,s1⟩ := (Stb_succ gH).1 hg
    rw [lev_sec _ gH] at k
    refine ⟨_,lev_Ga _ _,_,lev_Ga _ _,(pat_J.1 k).1,(pat_J.1 k).2,?_⟩
    exact (pair_iff (mem_H_lev.2 (Stb_H s0))).1 (lev_La _ gH)
  · rintro ⟨p,hp,q,hq,h,k,m⟩
    obtain ⟨g,hg,gp⟩ := mem_Vk.1 ⟨p,hp,h⟩
    have pL : p ∈ Lk (n+2) := pat_inj gp h ▸ mem_H_lev.2 (Stb_H hg)
    have := (pair_iff pL).2 m
    exact ⟨Jn _ (p,q),Gp.Lg_le (mem_Lg.2 ⟨_,this,rfl⟩),pat_J.2 ⟨h,k⟩⟩

/-- **Lemma 2: V₀.** -/
theorem lemma_two_zero : Vk 0 = Set.univ := by
  refine Set.eq_univ_of_forall fun v => ?_
  cases h : v (fun _ => false)
  · rw [show v = fun _ => false from funext fun u => by
      rw [← h]; congr 1; funext i; exact i.elim0]
    exact Vk_zero 0
  · refine ⟨aa 1,Gp.a_mem,fun u c => ?_⟩
    rw [show v u = true from by rw [← h]; congr 1; funext i; exact i.elim0]
    funext i
    have := act_zero (n := 0) false (sn u c)
    rw [show i = 0 from Fin.fin_one_eq_zero i]
    refine this.trans ?_
    simp [sn,Fin.snoc]

/-- **Lemma 2: odd levels.** V_{2m+3} = V_{2m+2} × V_{2m+2}. -/
theorem lemma_two_odd (m : ℕ) (v : St (2*m+3) → Bool) :
    v ∈ Vk (2*m+3) ↔ half false v ∈ Vk (2*m+2) ∧ half true v ∈ Vk (2*m+2) := by
  refine Vk_pair.trans ⟨fun ⟨p,hp,q,hq,h,k,_⟩ => ⟨⟨p,hp,h⟩,q,hq,k⟩,?_⟩
  rintro ⟨⟨p,hp,h⟩,q,hq,k⟩
  refine ⟨p,hp,q,hq,h,k,?_⟩
  obtain ⟨g,e⟩ : p*q ∈ (lev (2*m+3)).range := lev_range (2*m+3) ▸ mul_mem hp hq
  have a := pat_mul h k
  rw [← e] at a ⊢
  exact Nk_even m (pat_stb.2 ⟨_,a⟩)

/-- **Lemma 2: even levels.** V_{2m+2} = {(l,r) ∈ V_{2m+1}² : B(l) = B(r)}. -/
theorem lemma_two_even (m : ℕ) (v : St (2*m+2) → Bool) :
    v ∈ Vk (2*m+2) ↔ half false v ∈ Vk (2*m+1) ∧ half true v ∈ Vk (2*m+1) ∧
      Bq (2*m+1) (half false v) = Bq (2*m+1) (half true v) := by
  have key : ∀ p ∈ Ga (2*m+2), ∀ q ∈ Ga (2*m+2), Pat p (half false v) → Pat q (half true v) →
      (p*q ∈ Nk (2*m+2) ↔ Bq (2*m+1) (half false v) = Bq (2*m+1) (half true v)) :=
      fun p hp q hq h k => by
    obtain ⟨g,e⟩ : p*q ∈ (lev (2*m+2)).range := lev_range (2*m+2) ▸ mul_mem hp hq
    have a := pat_mul h k
    rw [← e] at a ⊢
    have hg := pat_stb.2 ⟨_,a⟩
    rw [Nk_odd m hg,← Bq_chi m g hg _ a,Bq_add]
    generalize Bq (2*m+1) (half false v) = a
    generalize Bq (2*m+1) (half true v) = b
    revert a b; decide
  constructor
  · intro w
    obtain ⟨p,hp,q,hq,h,k,j⟩ := Vk_pair.1 w
    exact ⟨⟨p,hp,h⟩,⟨q,hq,k⟩,(key p hp q hq h k).1 j⟩
  · rintro ⟨⟨p,hp,h⟩,⟨q,hq,k⟩,j⟩
    exact Vk_pair.2 ⟨p,hp,q,hq,h,k,(key p hp q hq h k).2 j⟩

/-- **Lemma 2: V₁ = {00,11}.** -/
theorem lemma_two_one (v : St 1 → Bool) : v ∈ Vk 1 ↔ ∃ c, v = fun _ => c := by
  constructor
  · intro w
    obtain ⟨g,hg,h⟩ := mem_Vk.1 w
    have gH := Stb_H hg
    rw [lev_sec _ gH] at h
    obtain ⟨a,b⟩ := pat_J.1 h
    obtain ⟨e,he⟩ := lam_zero (lev_La 1 gH)
    refine ⟨e,funext fun z => ?_⟩
    obtain ⟨c,u,rfl⟩ := co_eta z
    have x := (he (sn u false)).1
    have y := (he (sn u false)).2
    rw [show lev (0+1) (sc0 g) (sn u false) = _ from a u false] at x
    rw [show lev (0+1) (sc1 g) (sn u false) = _ from b u false] at y
    cases c
    · simpa [sn,Fin.snoc,half] using x
    · simpa [sn,Fin.snoc,half] using y
  · rintro ⟨c,rfl⟩
    cases c
    · exact Vk_zero 1
    · refine ⟨(aa 2)⁻¹*bb 2,mul_mem (inv_mem Gp.a_mem) Gp.b_mem,?_⟩
      rw [← Jx]
      have q : ∀ c, Pat (act 1 (eA c)) fun _ => true := fun c u d => by
        funext i
        rw [show i = 0 from Fin.fin_one_eq_zero i]
        refine (act_zero (n := 0) c (sn u d)).trans ?_
        simp [sn,Fin.snoc]
      exact pat_J.2 ⟨q false,q true⟩

/-- **Lemma 2: B_n is not zero** on V_n for odd n. -/
theorem Bq_ne (m : ℕ) : ∃ v ∈ Vk (2*m+1), Bq (2*m+1) v = true := by
  obtain ⟨g,hg,a,_,e,_⟩ := val_stb m
  obtain ⟨v,h⟩ := pat_stb.1 hg
  refine ⟨v,mem_Vk.2 ⟨g,hg,h⟩,?_⟩
  rw [← Bool.not_eq_false,Bq_chi m g hg v h,e,pow_succ]
  intro k
  have := (mul_dvd_mul_iff_left (pow_ne_zero m (by norm_num : (2:ℤ) ≠ 0))).1 k
  omega

#print axioms lemma_two_even
#print axioms lemma_two_odd
#print axioms Bq_ne
end Kol.Rg
