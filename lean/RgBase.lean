import FxRand

/-!
# structure/decoding-group-random-elements, §§2, 4: the finite groups, conditional means and joins

Γ_n is the group by which the two letter maps act on the strings of n digits (G_n of the note), L_n its
subgroup of elements that keep the first digit, and Λ_n the group of the pairs of sections of the
elements of L_{n+1}. The note conditions on the image π(g) in a 2-adic dihedral group. For a function
of the first n digits this is the mean over the cosets of N_n = {v : (1,v) ∈ Λ_n}, here `hat`. So the
whole argument takes place in finite groups.
-/

namespace Kol.Rg
open Finset
open Kol.Fx

variable {n : ℕ}

/-- The permutations of the strings of n digits. -/
abbrev Pn (n : ℕ) := Equiv.Perm (St n)

/-- Γ_n, L_n and Λ_n. -/
abbrev Ga (n : ℕ) : Subgroup (Pn n) := Gp.Gam (aa n) (bb n)
abbrev Lk (n : ℕ) : Subgroup (Pn n) := Gp.Lg (aa n) (bb n)
abbrev La (n : ℕ) : Subgroup (Pn n×Pn n) := Gp.Lam (aa n) (bb n)

/-- N_n: the elements v with (1,v) in Λ_n. -/
def Nk (n : ℕ) : Subgroup (Pn n) := (La n).comap (MonoidHom.inr _ _)
lemma mem_Nk {v : Pn n} : v ∈ Nk n ↔ ((1:Pn n),v) ∈ La n := Iff.rfl
lemma mem_Nk' {v : Pn n} : v ∈ Nk n ↔ (v,(1:Pn n)) ∈ La n :=
  ⟨fun h => Gp.lam_swap h,fun h => Gp.lam_swap h⟩

lemma Nk_conj {g v : Pn n} (hg : g ∈ Ga n) (hv : v ∈ Nk n) : g*v*g⁻¹ ∈ Nk n := by
  obtain ⟨w,hw⟩ := Gp.lam_onto hg
  have := mul_mem (mul_mem (Gp.lam_swap hw) (mem_Nk.1 hv)) (inv_mem (Gp.lam_swap hw))
  rwa [show (g,w).swap*((1:Pn n),v)*((g,w).swap)⁻¹ = ((1:Pn n),g*v*g⁻¹) from
    Prod.ext (by show w*1*w⁻¹ = 1; group) rfl] at this

lemma pair_iff {u v : Pn n} (hu : u ∈ Lk n) : (u,v) ∈ La n ↔ u*v ∈ Nk n := by
  have i := Gp.lam_inv (ss_one n) (expo n) hu
  have e : (u,v) = (u,u⁻¹)*((1:Pn n),u*v) := Prod.ext (mul_one u).symm (by
    show v = u⁻¹*(u*v); group)
  rw [mem_Nk,e,Subgroup.mul_mem_cancel_left _ i]

lemma Nk_Ga {v : Pn n} (h : v ∈ Nk n) : v ∈ Ga n := Gp.lam_fst (Gp.lam_swap h)

open Classical in
/-- The finite sets of the elements. -/
noncomputable def Gf (n : ℕ) : Finset (Pn n) := univ.filter (· ∈ Ga n)
open Classical in
noncomputable def Nf (n : ℕ) : Finset (Pn n) := univ.filter (· ∈ Nk n)
open Classical in
noncomputable def Lf (n : ℕ) : Finset (Pn n×Pn n) := univ.filter (· ∈ La n)
@[simp] lemma mem_Gf {g : Pn n} : g ∈ Gf n ↔ g ∈ Ga n := by simp [Gf]
@[simp] lemma mem_Nf {g : Pn n} : g ∈ Nf n ↔ g ∈ Nk n := by simp [Nf]
@[simp] lemma mem_Lf {p : Pn n×Pn n} : p ∈ Lf n ↔ p ∈ La n := by simp [Lf]
lemma Gf_pos (n : ℕ) : (0:ℝ) < #(Gf n) := by
  have : 0 < #(Gf n) := card_pos.2 ⟨1,mem_Gf.2 (one_mem _)⟩
  exact_mod_cast this
lemma Nf_pos (n : ℕ) : (0:ℝ) < #(Nf n) := by
  have : 0 < #(Nf n) := card_pos.2 ⟨1,mem_Nf.2 (one_mem _)⟩
  exact_mod_cast this

/-- **The mean under the uniform law on Γ_n.** -/
noncomputable def Ex (n : ℕ) (f : Pn n → ℝ) : ℝ := (∑ g ∈ Gf n, f g)/#(Gf n)
/-- **The conditional mean**: the mean over the coset gN_n. -/
noncomputable def hat (n : ℕ) (f : Pn n → ℝ) (g : Pn n) : ℝ := (∑ m ∈ Nf n, f (g*m))/#(Nf n)

lemma Ex_congr {f f' : Pn n → ℝ} (h : ∀ g ∈ Ga n, f g = f' g) : Ex n f = Ex n f' := by
  rw [Ex,Ex,sum_congr rfl fun g hg => h g (mem_Gf.1 hg)]
lemma Ex_mono {f f' : Pn n → ℝ} (h : ∀ g ∈ Ga n, f g ≤ f' g) : Ex n f ≤ Ex n f' := by
  unfold Ex
  exact div_le_div_of_nonneg_right (sum_le_sum fun g hg => h g (mem_Gf.1 hg)) (Gf_pos n).le
lemma Ex_nonneg {f : Pn n → ℝ} (h : ∀ g ∈ Ga n, 0 ≤ f g) : 0 ≤ Ex n f :=
  div_nonneg (sum_nonneg fun g hg => h g (mem_Gf.1 hg)) (Gf_pos n).le
lemma Ex_add (f f' : Pn n → ℝ) : Ex n (fun g => f g+f' g) = Ex n f+Ex n f' := by
  unfold Ex; rw [sum_add_distrib,add_div]
lemma Ex_sub (f f' : Pn n → ℝ) : Ex n (fun g => f g-f' g) = Ex n f-Ex n f' := by
  unfold Ex; rw [sum_sub_distrib,sub_div]
lemma Ex_mul (c : ℝ) (f : Pn n → ℝ) : Ex n (fun g => c*f g) = c*Ex n f := by
  unfold Ex; rw [← mul_sum,mul_div_assoc]
lemma Ex_const (c : ℝ) : Ex n (fun _ => c) = c := by
  unfold Ex; rw [sum_const,nsmul_eq_mul]; exact mul_div_cancel_left₀ _ (Gf_pos n).ne'

lemma hat_mono {f f' : Pn n → ℝ} {g : Pn n} (hg : g ∈ Ga n) (h : ∀ g ∈ Ga n, f g ≤ f' g) :
    hat n f g ≤ hat n f' g := by
  unfold hat
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun m hm => h _ (mul_mem hg (Nk_Ga (mem_Nf.1 hm)))) (Nf_pos n).le
lemma hat_congr {f f' : Pn n → ℝ} {g : Pn n} (hg : g ∈ Ga n) (h : ∀ g ∈ Ga n, f g = f' g) :
    hat n f g = hat n f' g :=
  le_antisymm (hat_mono hg fun g q => (h g q).le) (hat_mono hg fun g q => (h g q).ge)
lemma hat_add (f f' : Pn n → ℝ) (g : Pn n) :
    hat n (fun g => f g+f' g) g = hat n f g+hat n f' g := by
  unfold hat; rw [sum_add_distrib,add_div]
lemma hat_sub (f f' : Pn n → ℝ) (g : Pn n) :
    hat n (fun g => f g-f' g) g = hat n f g-hat n f' g := by
  unfold hat; rw [sum_sub_distrib,sub_div]
lemma hat_mul (c : ℝ) (f : Pn n → ℝ) (g : Pn n) : hat n (fun g => c*f g) g = c*hat n f g := by
  unfold hat; rw [← mul_sum,mul_div_assoc]
lemma hat_const (c : ℝ) (g : Pn n) : hat n (fun _ => c) g = c := by
  unfold hat; rw [sum_const,nsmul_eq_mul]; exact mul_div_cancel_left₀ _ (Nf_pos n).ne'
lemma hat_nonneg {f : Pn n → ℝ} {g : Pn n} (hg : g ∈ Ga n) (h : ∀ g ∈ Ga n, 0 ≤ f g) :
    0 ≤ hat n f g := by
  have := hat_mono hg h; rwa [hat_const] at this

/-- The conditional mean depends on the coset only. -/
lemma hat_coset (f : Pn n → ℝ) (g : Pn n) {m : Pn n} (hm : m ∈ Nk n) :
    hat n f (g*m) = hat n f g := by
  unfold hat
  congr 1
  refine sum_nbij' (fun k => m*k) (fun k => m⁻¹*k) (fun k hk => ?_) (fun k hk => ?_)
    (fun k _ => by group) (fun k _ => by group) (fun k _ => by rw [mul_assoc])
  · exact mem_Nf.2 (mul_mem hm (mem_Nf.1 hk))
  · exact mem_Nf.2 (mul_mem (inv_mem hm) (mem_Nf.1 hk))
lemma hat_coset' (f : Pn n → ℝ) {g m : Pn n} (hg : g ∈ Ga n) (hm : m ∈ Nk n) :
    hat n f (m*g) = hat n f g := by
  have := hat_coset f g (Nk_conj (inv_mem hg) hm)
  rwa [show g*(g⁻¹*m*g⁻¹⁻¹) = m*g by group] at this

/-- Translation of the mean. -/
lemma Ex_shift (f : Pn n → ℝ) {m : Pn n} (hm : m ∈ Ga n) : Ex n (fun g => f (g*m)) = Ex n f := by
  unfold Ex
  congr 1
  refine sum_nbij' (fun k => k*m) (fun k => k*m⁻¹) (fun k hk => ?_) (fun k hk => ?_)
    (fun k _ => by group) (fun k _ => by group) (fun k _ => rfl)
  · exact mem_Gf.2 (mul_mem (mem_Gf.1 hk) hm)
  · exact mem_Gf.2 (mul_mem (mem_Gf.1 hk) (inv_mem hm))
lemma Ex_inv (f : Pn n → ℝ) : Ex n (fun g => f g⁻¹) = Ex n f := by
  unfold Ex
  congr 1
  exact sum_nbij' (fun k => k⁻¹) (fun k => k⁻¹) (fun k hk => mem_Gf.2 (inv_mem (mem_Gf.1 hk)))
    (fun k hk => mem_Gf.2 (inv_mem (mem_Gf.1 hk))) (fun k _ => inv_inv k) (fun k _ => inv_inv k)
    (fun k _ => rfl)

/-- E[f·φ] = E[f̂·φ] when φ depends on the coset only. -/
lemma Ex_hat (f φ : Pn n → ℝ) (h : ∀ g, ∀ m ∈ Nk n, φ (g*m) = φ g) :
    Ex n (fun g => hat n f g*φ g) = Ex n fun g => f g*φ g := by
  have a : ∀ g, hat n f g*φ g = (∑ m ∈ Nf n, f (g*m)*φ (g*m))/#(Nf n) := fun g => by
    unfold hat
    rw [div_mul_eq_mul_div,sum_mul]
    congr 1
    exact sum_congr rfl fun m hm => by rw [h g m (mem_Nf.1 hm)]
  have b : Ex n (fun g => hat n f g*φ g) = (∑ m ∈ Nf n, Ex n fun g => f (g*m)*φ (g*m))/#(Nf n) := by
    simp only [a]
    unfold Ex
    rw [← sum_div,← sum_div,sum_comm]
    ring
  rw [b,sum_congr rfl fun m hm => Ex_shift (fun g => f g*φ g) (Nk_Ga (mem_Nf.1 hm)),sum_const,
    nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (Nf_pos n).ne'
lemma Ex_hat_one (f : Pn n → ℝ) : Ex n (hat n f) = Ex n f := by
  have := Ex_hat f (fun _ => 1) fun _ _ _ => rfl
  simpa only [mul_one] using this

/-- The conditional mean at the inverse. -/
lemma hat_inv (f : Pn n → ℝ) {g : Pn n} (hg : g ∈ Ga n) :
    hat n f g⁻¹ = hat n (fun g => f g⁻¹) g := by
  unfold hat
  congr 1
  refine sum_nbij' (fun k => g⁻¹*k⁻¹*g) (fun k => g*k⁻¹*g⁻¹) (fun k hk => ?_) (fun k hk => ?_)
    (fun k _ => by group) (fun k _ => by group) (fun k _ => by congr 1; group)
  · have := Nk_conj (inv_mem hg) (inv_mem (mem_Nf.1 hk))
    rw [inv_inv] at this; exact mem_Nf.2 this
  · exact mem_Nf.2 (Nk_conj hg (inv_mem (mem_Nf.1 hk)))

/-! ### Joins -/

/-- **The join**: the function R(u)S(v) of the sections u, v of an element of L_{n+1}. -/
noncomputable def jo (R S : Pn n → ℝ) (w : Pn (n+1)) : ℝ :=
  ∑ p ∈ Lf n, if Jn n p = w then R p.1*S p.2 else 0
lemma jo_J (R S : Pn n → ℝ) {p : Pn n×Pn n} (h : p ∈ La n) : jo R S (Jn n p) = R p.1*S p.2 := by
  unfold jo
  rw [sum_eq_single p (fun q _ hq => ite_eq_right fun e => hq (Jn_inj n e))
    (fun q => absurd (mem_Lf.2 h) q),ite_eq_left rfl]
lemma jo_off (R S : Pn n → ℝ) {w : Pn (n+1)} (h : w ∉ Lk (n+1)) : jo R S w = 0 :=
  sum_eq_zero fun p hp => ite_eq_right fun e => h (mem_Lg.2 ⟨p,mem_Lf.1 hp,e⟩)

open Classical in
/-- The second sections that go with u. -/
noncomputable def Fb (u : Pn n) : Finset (Pn n) := univ.filter fun v => (u,v) ∈ La n
@[simp] lemma mem_Fb {u v : Pn n} : v ∈ Fb u ↔ (u,v) ∈ La n := by simp [Fb]

/-- Sums over the pairs. -/
lemma sum_pairs (f : Pn n → Pn n → ℝ) : ∑ p ∈ Lf n, f p.1 p.2 =
    ∑ u ∈ Gf n, ∑ v ∈ Fb u, f u v := by
  rw [sum_sigma']
  refine sum_nbij' (fun p => ⟨p.1,p.2⟩) (fun q => (q.1,q.2)) (fun p hp => ?_) (fun q hq => ?_)
    (fun p _ => rfl) (fun q _ => rfl) (fun p _ => rfl)
  · exact mem_sigma.2 ⟨mem_Gf.2 (Gp.lam_fst (mem_Lf.1 hp)),mem_Fb.2 (mem_Lf.1 hp)⟩
  · exact mem_Lf.2 (mem_Fb.1 (mem_sigma.1 hq).2)
lemma card_fibre {u : Pn n} (h : u ∈ Ga n) :
    #(Fb u) = #(Nf n) := by
  obtain ⟨w,hw⟩ := Gp.lam_onto h
  symm
  refine card_nbij' (fun k => w*k) (fun v => w⁻¹*v) (fun k hk => ?_) (fun v hv => ?_)
    (fun k _ => by group) (fun v _ => by group)
  · have := mul_mem hw (mem_Nk.1 (mem_Nf.1 hk))
    rw [show (u,w)*((1:Pn n),k) = (u,w*k) from Prod.ext (mul_one u) rfl] at this
    exact mem_Fb.2 this
  · have := mul_mem (inv_mem hw) (mem_Fb.1 hv)
    rw [show (u,w)⁻¹*(u,v) = ((1:Pn n),w⁻¹*v) from Prod.ext (inv_mul_cancel u) rfl] at this
    exact mem_Nf.2 this
lemma card_Lf (n : ℕ) : (#(Lf n):ℝ) = #(Gf n)*#(Nf n) := by
  have a := sum_pairs (n := n) fun _ _ => 1
  have b : ∑ u ∈ Gf n, ∑ v ∈ Fb u, (1:ℝ) = ∑ u ∈ Gf n, (#(Nf n):ℝ) :=
    sum_congr rfl fun u hu => by rw [sum_const,card_fibre (mem_Gf.1 hu),nsmul_eq_mul,mul_one]
  rw [b,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one] at a
  exact a

/-- |Γ_{n+1}| = 2|Λ_n|. -/
lemma card_Gf (n : ℕ) : (#(Gf (n+1)):ℝ) = 2*#(Lf n) := by
  classical
  let L := (Lf n).image (Jn n)
  have hL : ∀ g, g ∈ L ↔ g ∈ Lk (n+1) := fun g => by
    rw [mem_Lg]; simp [L]
  have e : Gf (n+1) = L ∪ L.image (aa (n+1)*·) := by
    ext g
    rw [mem_union,mem_image (f := (aa (n+1)*·)),mem_Gf,hL]
    constructor
    · intro q
      rcases Gp.dich (ss_one _) q with r | r
      · exact Or.inl r
      · exact Or.inr ⟨_,(hL _).2 r,mul_inv_cancel_left _ _⟩
    · rintro (q | ⟨l,q,rfl⟩)
      · exact Gp.Lg_le q
      · exact mul_mem Gp.a_mem (Gp.Lg_le ((hL _).1 q))
  have d : Disjoint L (L.image (aa (n+1)*·)) := by
    rw [disjoint_left]
    intro g q r
    obtain ⟨l,hl,rfl⟩ := mem_image.1 r
    exact aa_not ((Subgroup.mul_mem_cancel_right _ ((hL _).1 hl)).1 ((hL _).1 q))
  rw [e,card_union_of_disjoint d,card_image_of_injective _ (mul_right_injective _),
    card_image_of_injective _ (Jn_inj n)]
  push_cast; ring

/-- A function that vanishes off L_{n+1} has mean ½ of the mean over the pairs. -/
lemma Ex_pairs (f : Pn (n+1) → ℝ) (h : ∀ g ∉ Lk (n+1), f g = 0) :
    Ex (n+1) f = (∑ p ∈ Lf n, f (Jn n p))/(2*(#(Gf n)*#(Nf n))) := by
  classical
  unfold Ex
  rw [card_Gf,card_Lf]
  congr 1
  rw [← sum_image (s := Lf n) (g := Jn n) (f := f) fun p _ q _ e => Jn_inj n e]
  symm
  refine sum_subset (fun g hg => ?_) fun g _ hg => h g fun q => ?_
  · obtain ⟨p,hp,rfl⟩ := mem_image.1 hg
    exact mem_Gf.2 (Gp.Lg_le (mem_Lg.2 ⟨p,mem_Lf.1 hp,rfl⟩))
  · obtain ⟨p,hp,rfl⟩ := mem_Lg.1 q
    exact hg (mem_image_of_mem _ (mem_Lf.2 hp))

/-- **The mean of a join.** -/
theorem Ex_jo (R S : Pn n → ℝ) (hR : ∀ g ∉ Lk n, R g = 0) :
    Ex (n+1) (jo R S) = Ex n (fun g => R g*hat n (fun g => S g⁻¹) g)/2 := by
  rw [Ex_pairs _ fun g => jo_off R S,sum_congr rfl fun p hp => jo_J R S (mem_Lf.1 hp),
    sum_pairs fun u v => R u*S v]
  have key : ∀ u ∈ Gf n, ∑ v ∈ Fb u, R u*S v =
      R u*(hat n (fun g => S g⁻¹) u*#(Nf n)) := fun u hu => by
    by_cases q : u ∈ Lk n
    · rw [← mul_sum,← hat_inv S (mem_Gf.1 hu),hat,div_mul_cancel₀ _ (Nf_pos n).ne']
      congr 1
      refine sum_nbij' (fun v => u*v) (fun k => u⁻¹*k) (fun v hv => ?_) (fun k hk => ?_)
        (fun v _ => by group) (fun k _ => by group) (fun v _ => by congr 1; group)
      · exact mem_Nf.2 ((pair_iff q).1 (mem_Fb.1 hv))
      · refine mem_Fb.2 ((pair_iff q).2 ?_)
        rw [mul_inv_cancel_left]; exact mem_Nf.1 hk
    · rw [hR u q]; simp
  rw [sum_congr rfl key]
  unfold Ex
  have := Gf_pos n
  have := Nf_pos n
  rw [sum_congr rfl fun u _ => (mul_assoc (R u) _ (#(Nf n):ℝ)).symm,← sum_mul]
  field_simp

#print axioms Ex_jo
end Kol.Rg
