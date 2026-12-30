import EsDef

/-! even-stretches, (2.1), its consequences and Proposition 4. -/
namespace Kol.Es
open Kol.Sr Finset Kol.FG

section general
variable (v : Bool → ℕ)

lemma ct_real (w y u : List Bool) :
    (ct v w y u:ℝ) = ∑ i ∈ range w.length, if ty v w y i = u then (1:ℝ) else 0 := by
  unfold ct; rw [card_filter]; push_cast; rfl

/-- The counts in a word that is cut in two. The second part has the column that is there. -/
lemma ct_append (a b y u : List Bool) :
    (ct v (a++b) y u:ℝ) = ct v a y u+ct v b (Od.g v a y) u := by
  rw [ct_real,ct_real,ct_real,List.length_append,sum_range_add]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.1 hi
    unfold ty
    rw [List.getD_append _ _ _ _ hi,List.take_append_of_le_length hi.le]
  · refine sum_congr rfl fun i _ => ?_
    unfold ty
    rw [List.getD_append_right _ _ _ _ (by omega),Nat.add_sub_cancel_left,List.take_length_add_append,
      Od.g_append]

/-- The mean of the sum of the squares of counts c_u, divided by the length. -/
noncomputable def Phi (n : ℕ) (S : Finset (List Bool)) (c : List Bool → List Bool → List Bool → ℝ)
    (w : List Bool) : ℝ := 1/(w.length:ℝ)*av n fun y => ∑ u ∈ S, (c w y u)^2

variable {v}
lemma sq_split {a b p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    1/(p+q)*(a+b)^2 ≤ 1/p*a^2+1/q*b^2 := by
  have : 1/p*a^2+1/q*b^2-1/(p+q)*(a+b)^2 = (a*q-b*p)^2/(p*q*(p+q)) := by field_simp; ring
  have : 0 ≤ (a*q-b*p)^2/(p*q*(p+q)) := by positivity
  linarith

lemma Phi_append (n : ℕ) (S : Finset (List Bool)) {c : List Bool → List Bool → List Bool → ℝ}
    (hc : ∀ a b y u, c (a++b) y u = c a y u+c b (Od.g v a y) u) {a b : List Bool} (ha : a ≠ []) (hb : b ≠ []) :
    Phi n S c (a++b) ≤ Phi n S c a+Phi n S c b := by
  have pa : (0:ℝ) < a.length := by exact_mod_cast List.length_pos_iff.2 ha
  have pb : (0:ℝ) < b.length := by exact_mod_cast List.length_pos_iff.2 hb
  unfold Phi
  rw [← av_inv (φ := Od.g v a) (fun y => Od.length_g _ _) (fun _ _ => Od.g_inj _)
    fun y => ∑ u ∈ S, (c b y u)^2,← av_mul,← av_mul,← av_mul,← av_add]
  refine av_mono fun y _ => ?_
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  rw [hc,List.length_append]; push_cast
  exact sq_split pa pb
end general

/-- Expanding a word that is cut in two. -/
lemma run_two (v : Bool → ℕ) (a b s : List Bool) :
    run (Od.X v) (a++b) s = run (Od.X v) a s ++ run (Od.X v) b (Od.g v a s) := by
  induction s generalizing a b with
  | nil => rfl
  | cons c s ih => rw [run_cons,run_cons,Od.X_append,ih,Od.g,run_cons]

/-- The rule of the note: X val is E, and the tile of the string t is the word Wty t. -/
lemma tile_eq (t : List Bool) : tile (Od.X val) t = Wty t := by
  cases t with
  | nil => rfl
  | cons r a =>
    change run (Od.X val) [r] a = Wf [r] a
    generalize [r] = w
    induction a generalizing w with
    | nil => rfl
    | cons c a ih => rw [run_cons,ih,Od.X_E]; rfl

/-- **[SR, (1.3)]**: the tiles of height d have the total length 2·3^d. -/
theorem tot_eq (d : ℕ) : tot (Od.X val) d = 2*3^d := by
  have := sum_Lty d
  unfold tot
  simp only [tile_eq]
  have e : keysF d = KS d := by ext y; rw [mem_keysF,mem_KS]
  rw [← e]; exact this

lemma tile_pos {d : ℕ} {t : List Bool} (h : t ∈ KS d) : 0 < (tile (Od.X val) t).length := by
  rw [tile_eq]; exact Lty_pos t (by rintro rfl; have := mem_KS.1 h; simp at this)

/-- F(n,d) and Z(n,d) of the note. -/
noncomputable abbrev FF (n d : ℕ) : ℝ := F (Od.X val) n d
noncomputable abbrev ZZ (n d : ℕ) : ℝ := Z (Od.X val) n d

/-- The difference of the counts of the twins (u,1) and (u,2). -/
def dc (v : Bool → ℕ) (w y u : List Bool) : ℝ := (ct v w y (u++[false]):ℝ)-ct v w y (u++[true])

lemma F_Phi (v : Bool → ℕ) (n d : ℕ) : F (Od.X v) n d =
    1/tot (Od.X v) d*∑ t ∈ KS d, Phi n (KS n) (fun w y u => ct v w y u) (tile (Od.X v) t) := by
  unfold F Phi; simp only [prs_eq]
lemma Z_Phi (v : Bool → ℕ) (n d : ℕ) : Z (Od.X v) (n+1) d =
    2^(n+1)/tot (Od.X v) d*∑ t ∈ KS d, Phi (n+1) (KS n) (dc v) (tile (Od.X v) t) := by
  unfold Z Phi dc; simp only [Nat.add_sub_cancel,prs_signed]

lemma Phi_share (n : ℕ) (S : Finset (List Bool)) (c : List Bool → List Bool → List Bool → ℝ)
    {w : List Bool} (h : 0 < w.length) :
    Phi n S c w = w.length*av n fun y => ∑ u ∈ S, (c w y u/w.length)^2 := by
  have : (0:ℝ) < w.length := by exact_mod_cast h
  unfold Phi; rw [← av_mul,← av_mul]
  refine av_congr fun y _ => ?_
  rw [mul_sum,mul_sum]
  exact sum_congr rfl fun u _ => by field_simp

/-- **(2.1)**, first formula: F(n,d) is the mean, under the cell law U, of Σ_u (N_u/|t|)². -/
theorem two_one_F (n d : ℕ) : FF n d = ∑ t ∈ KS d, (Lty t:ℝ)/(2*3^d)*
    av n fun y => ∑ u ∈ KS n, ((ct val (Wty t) y u:ℝ)/Lty t)^2 := by
  rw [FF,F_Phi,tot_eq,mul_sum]
  refine sum_congr rfl fun t ht => ?_
  rw [Phi_share _ _ _ (tile_pos ht),tile_eq]
  change _ = ((Wty t).length:ℝ)/_*_
  push_cast; unfold Lty; ring

/-- **(2.1)**, second formula: Z(n,d) = 2ⁿ 𝔼_U Σ_v ((N_{(v,1)}−N_{(v,2)})/|t|)², for n = m+1. -/
theorem two_one_Z (m d : ℕ) : ZZ (m+1) d = 2^(m+1)*∑ t ∈ KS d, (Lty t:ℝ)/(2*3^d)*
    av (m+1) fun y => ∑ u ∈ KS m,
      (((ct val (Wty t) y (u++[false]):ℝ)-ct val (Wty t) y (u++[true]))/Lty t)^2 := by
  rw [ZZ,Z_Phi,tot_eq,mul_sum,mul_sum]
  refine sum_congr rfl fun t ht => ?_
  rw [Phi_share _ _ _ (tile_pos ht),tile_eq]
  unfold Lty dc; push_cast; ring

/-- Equivalently 2^{n+1}F(n,d) = 2ⁿF(n−1,d) + Z(n,d), for n = m+1. -/
theorem two_one_rec (m d : ℕ) : 2^(m+2)*FF (m+1) d = 2^(m+1)*FF m d+ZZ (m+1) d := F_succ _ m d

lemma Phi_nonneg (n : ℕ) (S : Finset (List Bool)) (c : List Bool → List Bool → List Bool → ℝ)
    (w : List Bool) : 0 ≤ Phi n S c w := by
  unfold Phi av
  exact mul_nonneg (by positivity) (div_nonneg (sum_nonneg fun y _ => sum_nonneg fun u _ => sq_nonneg _) (by positivity))

/-- 0 ≤ Z(n,d). -/
theorem Z_nonneg (m d : ℕ) : 0 ≤ ZZ (m+1) d := by
  rw [ZZ,Z_Phi]
  exact mul_nonneg (by positivity) (sum_nonneg fun t _ => Phi_nonneg _ _ _ _)

/-- Z(n,d) ≤ 2ⁿF(n,d). -/
theorem Z_le (m d : ℕ) : ZZ (m+1) d ≤ 2^(m+1)*FF (m+1) d := by
  rw [ZZ,FF,Z_Phi,F_Phi,← mul_assoc,mul_one_div]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => ?_) (by positivity)
  unfold Phi
  refine mul_le_mul_of_nonneg_left (av_mono fun y _ => ?_) (by positivity)
  rw [sum_KS_succ]
  refine sum_le_sum fun u _ => ?_
  unfold dc
  have : (0:ℝ) ≤ (ct val (tile (Od.X val) t) y (u++[false]):ℝ)*ct val (tile (Od.X val) t) y (u++[true]) := by positivity
  nlinarith

lemma sum_len (d : ℕ) : ∑ t ∈ KS d, (Lty t:ℝ)/(2*3^d) = 1 := by
  have := tot_eq d
  unfold tot at this
  simp only [tile_eq] at this
  have : ∑ t ∈ KS d, (Lty t:ℝ) = 2*3^d := by unfold Lty; exact_mod_cast this
  rw [← sum_div,this,div_self (by positivity)]

lemma card_KS' (n : ℕ) : (KS n).card = 2^(n+1) := by
  unfold KS; rw [card_image_of_injective _ List.ofFn_injective]; simp

/-- Always F(n,d) ≥ 2^{−(n+1)}. -/
theorem F_ge (n d : ℕ) : 1/2^(n+1) ≤ FF n d := by
  rw [two_one_F]
  calc (1:ℝ)/2^(n+1) = ∑ t ∈ KS d, (Lty t:ℝ)/(2*3^d)*(1/2^(n+1)) := by rw [← sum_mul,sum_len,one_mul]
    _ ≤ _ := by
      refine sum_le_sum fun t ht => mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← av_const n (1/2^(n+1))]
      refine av_mono fun y hy => ?_
      have p : (0:ℝ) < Lty t := by have := tile_pos ht; rw [tile_eq] at this; exact_mod_cast this
      have s : ∑ u ∈ KS n, (ct val (Wty t) y u:ℝ)/Lty t = 1 := by
        rw [← sum_div,← Nat.cast_sum,ct_sum hy]; exact div_self p.ne'
      have := sq_sum_le_card_mul_sum_sq (s := KS n) (f := fun u => (ct val (Wty t) y u:ℝ)/Lty t)
      rw [s,card_KS'] at this
      rw [div_le_iff₀ (by positivity)]
      push_cast at this; linarith

/-! ### Proposition 4 -/
lemma sum_KS_cons (d : ℕ) (f : List Bool → ℝ) :
    ∑ t ∈ KS (d+1), f t = ∑ t ∈ KS d, (f (false::t)+f (true::t)) := by
  have e : KS (d+1) = ((univ : Finset Bool) ×ˢ KS d).image fun p => p.1::p.2 := by
    ext y; simp only [mem_image,mem_product,mem_univ,true_and,mem_KS,Prod.exists]
    constructor
    · intro hy
      cases y with
      | nil => simp at hy
      | cons b y => exact ⟨b,y,by simpa using hy,rfl⟩
    · rintro ⟨p,b,h,rfl⟩; simp [h]
  rw [e,sum_image,sum_product_right]
  · exact sum_congr rfl fun y _ => by rw [Fintype.sum_bool,add_comm]
  · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ h
    exact Prod.ext (List.cons.inj h).1 (List.cons.inj h).2

/-- The string of the second half of the tile (2; t). -/
def sec : List Bool → List Bool
  | [] => []
  | c :: a => c :: Od.g val [c] a

lemma sum_sec (d : ℕ) (f : List Bool → ℝ) : ∑ t ∈ KS d, f (sec t) = ∑ t ∈ KS d, f t := by
  have m : Set.MapsTo sec (KS d) (KS d) := fun t ht => mem_coe.2 <| mem_KS.2 <| by
    have := mem_KS.1 (mem_coe.1 ht)
    cases t with
    | nil => simp at this
    | cons a t => simpa [sec] using this
  have i : Set.InjOn sec (KS d) := fun s _ t _ h => by
    cases s with
    | nil => cases t with
      | nil => rfl
      | cons b t => simp [sec] at h
    | cons a s => cases t with
      | nil => simp [sec] at h
      | cons b t =>
        simp only [sec,List.cons.injEq] at h
        obtain ⟨rfl,h⟩ := h
        rw [Od.g_inj _ h]
  exact sum_nbij sec m i (surjOn_of_injOn_of_card_le sec m i le_rfl) fun _ _ => rfl

lemma tile_one {d : ℕ} {t : List Bool} (h : t ∈ KS d) :
    tile (Od.X val) (false::t) = tile (Od.X val) t := by
  cases t with
  | nil => have := mem_KS.1 h; simp at this
  | cons c a => rfl
lemma tile_two {d : ℕ} {t : List Bool} (h : t ∈ KS d) :
    tile (Od.X val) (true::t) = tile (Od.X val) t++tile (Od.X val) (sec t) := by
  cases t with
  | nil => have := mem_KS.1 h; simp at this
  | cons c a => exact run_two val [c] [c] a

lemma Phi_step (n d : ℕ) (S : Finset (List Bool)) {c : List Bool → List Bool → List Bool → ℝ}
    (hc : ∀ a b y u, c (a++b) y u = c a y u+c b (Od.g val a y) u) :
    ∑ t ∈ KS (d+1), Phi n S c (tile (Od.X val) t) ≤ 3*∑ t ∈ KS d, Phi n S c (tile (Od.X val) t) := by
  rw [sum_KS_cons]
  have ne : ∀ {t}, t ∈ KS d → tile (Od.X val) t ≠ [] := fun h => List.length_pos_iff.1 (tile_pos h)
  have ms : ∀ {t}, t ∈ KS d → sec t ∈ KS d := fun {t} ht => mem_KS.2 <| by
    have := mem_KS.1 ht
    cases t with
    | nil => simp at this
    | cons a t => simpa [sec] using this
  calc _ ≤ ∑ t ∈ KS d, (Phi n S c (tile (Od.X val) t)+(Phi n S c (tile (Od.X val) t)+
        Phi n S c (tile (Od.X val) (sec t)))) := by
        refine sum_le_sum fun t ht => ?_
        rw [tile_one ht,tile_two ht]
        exact (add_le_add_iff_left _).2 (Phi_append n S hc (ne ht) (ne (ms ht)))
    _ = _ := by
        rw [sum_add_distrib,sum_add_distrib,sum_sec d fun t => Phi n S c (tile (Od.X val) t)]; ring

/-- **Proposition 4**, for F. -/
theorem prop_four_F (n : ℕ) : Antitone (FF n) := by
  refine antitone_nat_of_succ_le fun d => ?_
  rw [FF,FF,F_Phi,F_Phi,tot_eq,tot_eq]
  have := Phi_step n d (KS n) (c := fun w y u => ct val w y u) (ct_append val)
  calc _ ≤ 1/((2*3^(d+1) : ℕ):ℝ)*_ := mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by push_cast; rw [pow_succ]; field_simp

/-- **Proposition 4**, for Z. -/
theorem prop_four_Z (m : ℕ) : Antitone (ZZ (m+1)) := by
  refine antitone_nat_of_succ_le fun d => ?_
  rw [ZZ,ZZ,Z_Phi,Z_Phi,tot_eq,tot_eq]
  have := Phi_step (m+1) d (KS m) (c := dc val) fun a b y u => by
    unfold dc; rw [ct_append,ct_append]; ring
  calc _ ≤ 2^(m+1)/((2*3^(d+1) : ℕ):ℝ)*_ := mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by push_cast; rw [pow_succ (3:ℝ)]; field_simp

end Kol.Es
#print axioms Kol.Es.two_one_F
#print axioms Kol.Es.two_one_Z
#print axioms Kol.Es.F_ge
#print axioms Kol.Es.Z_le
#print axioms Kol.Es.prop_four_F
#print axioms Kol.Es.prop_four_Z
