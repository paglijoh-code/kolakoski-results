import RgPat

/-!
# structure/decoding-group-random-elements, §3: Theorem A

The diamond graphs D_m and their cuts. The swap patterns at level 2m+2 are the functions that are
constant on quartets and, as functions of the first 2m digits, cuts of D_m.
-/

namespace Kol.Rg
open Finset
open Kol.Fx

/-- The inner vertices of D_m: for m+1 the two vertices z_i and the inner vertices of the four copies. -/
def Inn : ℕ → Type
  | 0 => Empty
  | m+1 => Bool ⊕ (Bool×Bool×Inn m)

instance : ∀ m, Fintype (Inn m)
  | 0 => inferInstanceAs (Fintype Empty)
  | m+1 => by
    have := instFintypeInn m
    exact inferInstanceAs (Fintype (Bool ⊕ (Bool×Bool×Inn m)))
instance : ∀ m, DecidableEq (Inn m)
  | 0 => inferInstanceAs (DecidableEq Empty)
  | m+1 => by
    have := instDecidableEqInn m
    exact inferInstanceAs (DecidableEq (Bool ⊕ (Bool×Bool×Inn m)))

/-- **The vertices of D_m**: p = `inl false`, q = `inl true` and the inner vertices. -/
abbrev Vx (m : ℕ) := Bool ⊕ Inn m

/-- The copy (i,j) of D_m in D_{m+1}: (i,0) runs from p to z_i, (i,1) from z_i to q. -/
def emb {m : ℕ} (i j : Bool) : Vx m → Vx (m+1)
  | .inl false => if j then .inr (.inl i) else .inl false
  | .inl true => if j then .inl true else .inr (.inl i)
  | .inr x => .inr (.inr (i,j,x))

/-- The starting vertex of an edge. The edges of D_m are the strings of 2m digits: first the copy (i,j),
then the address in it. -/
def src : ∀ m : ℕ, St (2*m) → Vx m
  | 0, _ => .inl false
  | m+1, u => emb (u 0) (u 1) (src m (Fin.tail (Fin.tail (n := 2*m+1) u)))
/-- The end vertex of an edge. -/
def tgt : ∀ m : ℕ, St (2*m) → Vx m
  | 0, _ => .inl true
  | m+1, u => emb (u 0) (u 1) (tgt m (Fin.tail (Fin.tail (n := 2*m+1) u)))

/-- **The cut δσ.** -/
def cut' (m : ℕ) (σ : Vx m → Bool) (u : St (2*m)) : Bool := σ (src m u) ^^ σ (tgt m u)

/-- The function of the strings of 2m+2 digits that is constant on quartets. -/
def lft {m : ℕ} (w : St (2*m) → Bool) : St (2*m+2) → Bool := fun z => w fun i => z (i.castAdd 2)

lemma cut_succ (m : ℕ) (σ : Vx (m+1) → Bool) (i j : Bool) :
    half j (half i (n := 2*m+1) (cut' (m+1) σ)) = cut' m (σ ∘ emb i j) := rfl

lemma lft_half {m : ℕ} (w : St (2*(m+1)) → Bool) (i j : Bool) :
    half j (half i (n := 2*m+3) (lft w)) = lft (half j (half i (n := 2*m+1) w)) := by
  funext z
  show w _ = w _
  congr 1
  funext k
  refine Fin.cases ?_ (fun k => ?_) (k : Fin (2*m+1+1))
  · rfl
  · refine Fin.cases ?_ (fun k => ?_) k
    · rfl
    · rfl

lemma half_ext {n : ℕ} {v w : St (n+1) → Bool} (h : ∀ i, half i v = half i w) : v = w :=
  funext fun z => by obtain ⟨c,u,rfl⟩ := co_eta z; exact congrFun (h c) u

lemma lft_inj {m : ℕ} {v w : St (2*m) → Bool} (h : lft v = lft w) : v = w := funext fun u => by
  have := congrFun h (Fin.append (α := Bool) u fun _ : Fin 2 => false)
  simpa [lft] using this

/-- Gluing functions on the four copies. -/
def glue {m : ℕ} (P Q : Bool) (τ : Bool → Bool → Vx m → Bool) : Vx (m+1) → Bool
  | .inl false => P
  | .inl true => Q
  | .inr (.inl i) => τ i false (.inl true)
  | .inr (.inr (i,j,x)) => τ i j (.inr x)

lemma glue_emb {m : ℕ} {P Q : Bool} {τ : Bool → Bool → Vx m → Bool}
    (h1 : ∀ i, τ i false (.inl false) = P) (h2 : ∀ i, τ i true (.inl false) = τ i false (.inl true))
    (h3 : ∀ i, τ i true (.inl true) = Q) (i j : Bool) : glue P Q τ ∘ emb i j = τ i j := by
  funext x
  rcases x with (_ | _) | x
  · cases j
    · exact (h1 i).symm
    · exact (h2 i).symm
  · cases j
    · rfl
    · exact (h3 i).symm
  · rfl

lemma cut_shift (m : ℕ) (σ : Vx m → Bool) (c : Bool) : cut' m (fun x => σ x ^^ c) = cut' m σ :=
  funext fun u => by
    show ((σ (src m u) ^^ c) ^^ (σ (tgt m u) ^^ c)) = (σ (src m u) ^^ σ (tgt m u))
    generalize σ (src m u) = a
    generalize σ (tgt m u) = b
    revert a b c; decide

/-- **Theorem A**, with the value of B on the halves. -/
theorem theorem_A (m : ℕ) : (∀ v, v ∈ Vk (2*m+2) ↔ ∃ σ, v = lft (cut' m σ)) ∧
    ∀ σ i, Bq (2*m+1) (half i (lft (cut' m σ))) = (σ (.inl false) ^^ σ (.inl true)) := by
  induction m with
  | zero =>
    have b : ∀ σ i, Bq (2*0+1) (half i (lft (cut' 0 σ))) = (σ (.inl false) ^^ σ (.inl true)) :=
      fun σ i => rfl
    refine ⟨fun v => ?_,b⟩
    rw [lemma_two_even 0]
    constructor
    · rintro ⟨h,k,e⟩
      obtain ⟨c,hc⟩ := (lemma_two_one _).1 h
      obtain ⟨d,hd⟩ := (lemma_two_one _).1 k
      rw [hc,hd] at e
      have e' : c = d := e
      refine ⟨fun x => match x with | .inl a => a && c | .inr _ => false,half_ext fun i => ?_⟩
      cases i
      · rw [hc]; funext z; exact (by decide : ∀ c : Bool, c = ((false && c) ^^ (true && c))) c
      · rw [hd,← e']; funext z
        exact (by decide : ∀ c : Bool, c = ((false && c) ^^ (true && c))) c
    · rintro ⟨σ,rfl⟩
      exact ⟨(lemma_two_one _).2 ⟨σ (.inl false) ^^ σ (.inl true),rfl⟩,
        (lemma_two_one _).2 ⟨σ (.inl false) ^^ σ (.inl true),rfl⟩,rfl⟩
  | succ m ih =>
    have b : ∀ σ i, Bq (2*(m+1)+1) (half i (lft (cut' (m+1) σ))) =
        (σ (.inl false) ^^ σ (.inl true)) := fun σ i => by
      show (Bq (2*m+1) (half false (half false (half i (lft (cut' (m+1) σ))))) ^^
        Bq (2*m+1) (half false (half true (half i (lft (cut' (m+1) σ)))))) = _
      rw [lft_half,lft_half,cut_succ,cut_succ,ih.2,ih.2]
      show ((σ (.inl false) ^^ σ (.inr (.inl i))) ^^ (σ (.inr (.inl i)) ^^ σ (.inl true))) = _
      generalize σ (.inl false) = a
      generalize σ (.inl true) = b
      generalize σ (.inr (.inl i)) = c
      revert a b c; decide
    refine ⟨fun v => ?_,b⟩
    have e1 := lemma_two_even (m+1) v
    have e2 := fun i => lemma_two_odd m (half i v)
    refine e1.trans ?_
    constructor
    · rintro ⟨h,k,e⟩
      have q : ∀ i j, half j (half i v) ∈ Vk (2*m+2) := fun i j => by
        cases i
        · cases j
          · exact ((e2 false).1 h).1
          · exact ((e2 false).1 h).2
        · cases j
          · exact ((e2 true).1 k).1
          · exact ((e2 true).1 k).2
      choose τ hτ using fun i j => (ih.1 _).1 (q i j)
      have v1 : ∀ i, Bq (2*(m+1)+1) (half i v) = ((τ i false (.inl false) ^^ τ i false (.inl true)) ^^
          (τ i true (.inl false) ^^ τ i true (.inl true))) := fun i => by
        show (Bq (2*m+1) (half false (half false (half i v))) ^^
          Bq (2*m+1) (half false (half true (half i v)))) = _
        rw [hτ,hτ,ih.2,ih.2]
      rw [v1,v1] at e
      let τ' : Bool → Bool → Vx m → Bool := fun i j x => τ i j x ^^ if j then
        (τ i true (.inl false) ^^ (τ i false (.inl true) ^^ τ i false (.inl false)))
        else τ i false (.inl false)
      let Q := τ' false true (.inl true)
      have g := glue_emb (P := false) (Q := Q) (τ := τ') (fun i => Bool.xor_self _) (fun i => by
          show (τ i true (.inl false) ^^ (τ i true (.inl false) ^^
            (τ i false (.inl true) ^^ τ i false (.inl false)))) =
            (τ i false (.inl true) ^^ τ i false (.inl false))
          rw [← Bool.xor_assoc,Bool.xor_self,Bool.false_xor]) (fun i => by
          cases i
          · rfl
          · show (τ true true (.inl true) ^^ (τ true true (.inl false) ^^
              (τ true false (.inl true) ^^ τ true false (.inl false)))) =
              (τ false true (.inl true) ^^ (τ false true (.inl false) ^^
              (τ false false (.inl true) ^^ τ false false (.inl false))))
            rw [show ∀ a b c d : Bool, (a ^^ (b ^^ (c ^^ d))) = ((d ^^ c) ^^ (b ^^ a)) by decide,
              show ∀ a b c d : Bool, (a ^^ (b ^^ (c ^^ d))) = ((d ^^ c) ^^ (b ^^ a)) by decide]
            exact e.symm)
      refine ⟨glue false Q τ',half_ext fun i => half_ext fun j => ?_⟩
      rw [lft_half,cut_succ,g,hτ]
      exact congrArg lft (cut_shift m _ _).symm
    · rintro ⟨σ,rfl⟩
      have q : ∀ i j, half j (half i (lft (cut' (m+1) σ))) ∈ Vk (2*m+2) := fun i j => by
        rw [lft_half,cut_succ]; exact (ih.1 _).2 ⟨_,rfl⟩
      exact ⟨(e2 false).2 ⟨q _ _,q _ _⟩,(e2 true).2 ⟨q _ _,q _ _⟩,(b σ false).trans (b σ true).symm⟩

/-! ### Counting and the kernel law -/

/-- D_m is connected. -/
lemma conn (m : ℕ) : ∀ σ : Vx m → Bool, (∀ u, σ (src m u) = σ (tgt m u)) → ∀ x, σ x = σ (.inl false) := by
  induction m with
  | zero =>
    rintro σ h ((_ | _) | x)
    · rfl
    · exact (h fun _ => false).symm
    · exact x.elim
  | succ m ih =>
    intro σ h
    have q : ∀ i j x, σ (emb i j x) = σ (emb i j (.inl false)) := fun i j =>
      ih (σ ∘ emb i j) fun u => h (co i (co j u))
    have z : ∀ i, σ (.inr (.inl i)) = σ (.inl false) := fun i => q i false (.inl true)
    rintro ((_ | _) | (i | ⟨i,j,x⟩))
    · rfl
    · exact (q false true (.inl true)).trans (z false)
    · exact z i
    · refine (q i j (.inr x)).trans ?_
      cases j
      · rfl
      · exact z i

/-- |D_m| = 2 + 2(4^m−1)/3. -/
theorem card_Vx (m : ℕ) : 3*Fintype.card (Vx m) = 2*4^m+4 := by
  have : ∀ m, 3*Fintype.card (Inn m)+2 = 2*4^m := fun m => by
    induction m with
    | zero => rfl
    | succ m ih =>
      have : Fintype.card (Inn (m+1)) = 2+2*(2*Fintype.card (Inn m)) := by
        show Fintype.card (Bool ⊕ (Bool×Bool×Inn m)) = _
        rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,Fintype.card_bool]
      rw [this,pow_succ]; omega
  have := this m
  rw [Fintype.card_sum,Fintype.card_bool]; omega

lemma cut_same {m : ℕ} {σ τ : Vx m → Bool} : cut' m σ = cut' m τ ↔ σ = τ ∨ σ = fun x => !τ x := by
  constructor
  · intro h
    have := conn m (fun x => σ x ^^ τ x) fun u => by
      have := congrFun h u
      unfold cut' at this
      revert this
      show _ → (σ (src m u) ^^ τ (src m u)) = (σ (tgt m u) ^^ τ (tgt m u))
      generalize σ (src m u) = a
      generalize σ (tgt m u) = b
      generalize τ (src m u) = c
      generalize τ (tgt m u) = d
      revert a b c d; decide
    cases e : (σ (.inl false) ^^ τ (.inl false))
    · left; funext x
      have := (this x).trans e
      revert this
      show (σ x ^^ τ x) = _ → _
      generalize σ x = a
      generalize τ x = b
      revert a b; decide
    · right; funext x
      have := (this x).trans e
      revert this
      show (σ x ^^ τ x) = _ → _ = !τ x
      generalize σ x = a
      generalize τ x = b
      revert a b; decide
  · rintro (rfl | rfl)
    · rfl
    · have := cut_shift m τ true
      exact (congrArg (cut' m) (funext fun x => (Bool.xor_true (τ x)).symm)).trans this

open Classical in
/-- V_n as a finite set. -/
noncomputable def Vf (n : ℕ) : Finset (St n → Bool) := univ.filter (· ∈ Vk n)
lemma mem_Vf {n : ℕ} {v : St n → Bool} : v ∈ Vf n ↔ v ∈ Vk n := by
  classical
  rw [Vf,mem_filter]; exact and_iff_right (mem_univ _)

/-- Fair bits on the vertices give the uniform law on V_{2m+2}. -/
theorem cut_law (m : ℕ) (f : (St (2*m+2) → Bool) → ℝ) :
    ∑ σ : Vx m → Bool, f (lft (cut' m σ)) = 2*∑ v ∈ Vf (2*m+2), f v := by
  classical
  have im : univ.image (fun σ : Vx m → Bool => lft (cut' m σ)) = Vf (2*m+2) := by
    ext v
    rw [mem_image,mem_Vf,(theorem_A m).1]
    exact ⟨fun ⟨σ,_,h⟩ => ⟨σ,h.symm⟩,fun ⟨σ,h⟩ => ⟨σ,mem_univ _,h.symm⟩⟩
  rw [sum_comp f (fun σ : Vx m → Bool => lft (cut' m σ)),im,mul_sum]
  refine sum_congr rfl fun v hv => ?_
  obtain ⟨τ,rfl⟩ := ((theorem_A m).1 v).1 (mem_Vf.1 hv)
  have : (univ.filter fun σ : Vx m → Bool => lft (cut' m σ) = lft (cut' m τ)) = {τ,fun x => !τ x} := by
    ext σ
    rw [mem_filter,mem_insert,mem_singleton,← cut_same]
    exact ⟨fun h => lft_inj h.2,fun h => ⟨mem_univ _,congrArg lft h⟩⟩
  rw [this,card_pair (fun h => by
    have := congrFun h (.inl false)
    cases q : τ (.inl false) <;> simp [q] at this)]
  exact nsmul_eq_mul 2 _

/-- **|V_{2m+2}| = 2^{(2·4^m+1)/3}.** -/
theorem card_Vf (m : ℕ) : #(Vf (2*m+2)) = 2^((2*4^m+1)/3) := by
  have h := cut_law m fun _ => 1
  rw [sum_const,sum_const,card_univ,Fintype.card_fun,Fintype.card_bool] at h
  have c := card_Vx m
  rw [show Fintype.card (Vx m) = (2*4^m+1)/3+1 by omega,pow_succ] at h
  simp only [nsmul_eq_mul,mul_one] at h
  have h' : 2^((2*4^m+1)/3)*2 = 2*#(Vf (2*m+2)) := by exact_mod_cast h
  omega

/-- The swap pattern of a permutation. -/
def swp {n : ℕ} (p : Pn (n+1)) : St n → Bool := fun u => p (sn u false) (Fin.last n)
open Classical in
/-- **S_n/S_{n+1}**: the elements of Γ_{n+1} that act trivially on the first n digits. -/
noncomputable def Ker (n : ℕ) : Finset (Pn (n+1)) :=
  univ.filter fun p => p ∈ Ga (n+1) ∧ ∀ z, (fun i : Fin n => p z i.castSucc) = fun i => z i.castSucc

lemma pat_swp {n : ℕ} {p : Pn (n+1)} {v : St n → Bool} (h : Pat p v) : swp p = v := funext fun u => by
  rw [swp,h,sn,Fin.snoc_last,Bool.false_xor]

lemma mem_Ker {n : ℕ} {p : Pn (n+1)} : p ∈ Ker n ↔ p ∈ Ga (n+1) ∧ ∃ v, Pat p v := by
  classical
  rw [Ker,mem_filter,and_iff_right (mem_univ _)]
  refine and_congr_right fun hp => ?_
  obtain ⟨g,rfl⟩ : p ∈ (lev (n+1)).range := lev_range (n+1) ▸ hp
  rw [← pat_stb]
  have cs : ∀ u : DZ.Ray.R, (fun i : Fin n => rs (n+1) u i.castSucc) = rs n u := fun u => rfl
  constructor
  · intro h
    refine mem_Stb.2 (Equiv.ext fun z => ?_)
    have := h (rs (n+1) (ex z))
    rw [lev_rs,cs,cs,← lev_rs,rs_ex] at this
    exact this
  · intro h z
    rw [← rs_ex z,lev_rs,cs,cs,← lev_rs,mem_Stb.1 h]; rfl

lemma Ker_sum (n : ℕ) (f : (St n → Bool) → ℝ) : ∑ p ∈ Ker n, f (swp p) = ∑ v ∈ Vf n, f v := by
  refine sum_bij (fun p _ => swp p) (fun p hp => ?_) (fun p hp q hq h => ?_) (fun v hv => ?_)
    fun _ _ => rfl
  · obtain ⟨a,v,h⟩ := mem_Ker.1 hp
    rw [mem_Vf,pat_swp h]; exact ⟨p,a,h⟩
  · obtain ⟨_,v,a⟩ := mem_Ker.1 hp
    obtain ⟨_,w,b⟩ := mem_Ker.1 hq
    rw [pat_swp a,pat_swp b] at h
    exact pat_inj a (h ▸ b)
  · obtain ⟨p,a,h⟩ := mem_Vf.1 hv
    exact ⟨p,mem_Ker.2 ⟨a,v,h⟩,pat_swp h⟩

/-- **|S_{2m+2}/S_{2m+3}| = 2^{(2·4^m+1)/3}.** -/
theorem card_Ker (m : ℕ) : #(Ker (2*m+2)) = 2^((2*4^m+1)/3) := by
  have := Ker_sum (2*m+2) fun _ => 1
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_one] at this
  rw [← card_Vf]; exact_mod_cast this

/-- The number of flipped quartets. -/
def Yq (m : ℕ) (p : Pn (2*m+3)) : ℕ :=
  #{u : St (2*m) | ∀ z : St (2*m+2), (fun i => z (i.castAdd 2)) = u → swp p z = true}
/-- The number of cut edges. -/
def cuts (m : ℕ) (σ : Vx m → Bool) : ℕ := #{u : St (2*m) | cut' m σ u = true}

/-- **Theorem A, the law of Y_m**: under the kernel law the number of flipped quartets is distributed
as the number of cut edges under fair bits. -/
theorem theorem_A_law (m : ℕ) (φ : ℕ → ℝ) : (∑ p ∈ Ker (2*m+2), φ (Yq m p))/#(Ker (2*m+2)) =
    (∑ σ : Vx m → Bool, φ (cuts m σ))/2^Fintype.card (Vx m) := by
  classical
  let Y : (St (2*m+2) → Bool) → ℕ := fun v =>
    #{u : St (2*m) | ∀ z : St (2*m+2), (fun i => z (i.castAdd 2)) = u → v z = true}
  have y : ∀ σ, Y (lft (cut' m σ)) = cuts m σ := fun σ => by
    refine congrArg card (filter_congr fun u _ => ?_)
    constructor
    · intro h
      have := h (Fin.append (α := Bool) u fun _ : Fin 2 => false) (by funext i; simp)
      simpa [lft] using this
    · rintro h z rfl
      exact h
  have a := Ker_sum (2*m+2) fun v => φ (Y v)
  have b := cut_law m fun v => φ (Y v)
  simp only [y] at b
  have c := card_Vx m
  rw [b,← a,card_Ker,show Fintype.card (Vx m) = (2*4^m+1)/3+1 by omega,pow_succ]
  push_cast
  rw [mul_comm (2^_ : ℝ) 2,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
  rfl

#print axioms theorem_A
#print axioms card_Ker
#print axioms theorem_A_law
end Kol.Rg
