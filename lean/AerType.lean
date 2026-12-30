import KolakoskiCore.DZRank
import KolakoskiCore.FGRow

/-! Locks (`results/measures/almost-every-row`, Section 3). A subshift `Y` stands for the set of
words of a row; it is directed when any two of its words lie in a common one. A word is an
`l`-marker if the linear function `l` vanishes on the label difference of any two copies of it.
`T Y` is the set of words one level up, so points of `Y` are expansions of points of `T Y`. -/
namespace Kol.Aer
open Kol.TT Kol.TZ Kol.OM Kol.DZ List
variable {B : Base} {Y : Sh B} {y : ℤ → Bool}

/-- The number of 1s, modulo 2. -/
def al (r : Bool × Bool) : Bool := r.1
/-- The number of 2s, modulo 2. -/
def th (r : Bool × Bool) : Bool := r.2
/-- The length, modulo 2. -/
def la (r : Bool × Bool) : Bool := r.1 ^^ r.2

/-- `v` is an `l`-marker of `Y`. -/
def Mk (l : Bool × Bool → Bool) (Y : Set (ℤ → Bool)) (v : List Bool) : Prop :=
  v ∈ Lg Y ∧ ∀ r ∈ Ret Y v, l r = false

/-- `Y` has an `l`-marker: `l` lies in the set `F(Y)` of the note. -/
def HasM (l : Bool × Bool → Bool) (Y : Set (ℤ → Bool)) : Prop := ∃ v, Mk l Y v

lemma la_dv (w : List Bool) : la (dv w) = w.length.bodd := by
  rw [length_count, Nat.bodd_add]; rfl

lemma ne_cases {l : Bool × Bool → Bool} {r : Bool × Bool} (h : ¬ l r = false) : l r = true := by
  cases hh : l r <;> simp_all

/-- A word of the language that contains a marker is a marker. -/
lemma Mk.mono {l : Bool × Bool → Bool} {Z : Set (ℤ → Bool)} {u v : List Bool} (h : Mk l Z u)
    (huv : u <:+: v) (hv : v ∈ Lg Z) : Mk l Z v := by
  refine ⟨hv, ?_⟩
  rintro _ ⟨z, hz, a, n, h1, h2, rfl⟩
  obtain ⟨A, C, rfl⟩ := huv
  have part : ∀ b : ℤ, wd z b (A ++ u ++ C).length = A ++ u ++ C →
      wd z b A.length = A ∧ wd z (b + A.length) u.length = u := by
    intro b hb
    rw [length_append, length_append, wd_add, wd_add] at hb
    exact append_inj (append_inj hb (by simp)).1 (by simp)
  obtain ⟨a1, a2⟩ := part _ h1
  obtain ⟨b1, b2⟩ := part _ h2
  have e : wd z a A.length ++ wd z (a + A.length) n = wd z a n ++ wd z (a + n) A.length := by
    rw [← wd_add, ← wd_add, add_comm]
  rw [a1, b1] at e
  have c (b : Bool) : (wd z (a + A.length) n).count b = (wd z a n).count b := by
    have := congrArg (count b) e
    rw [count_append, count_append] at this; omega
  have := h.2 _ ⟨z, hz, a + A.length, n, a2, by rw [show a + A.length + (n : ℤ) = a + n + A.length by ring]; exact b2, rfl⟩
  rwa [dv, c, c] at this

lemma HasM.both {l l' : Bool × Bool → Bool} {Z : Set (ℤ → Bool)} (hZ : Directed Z) (h : HasM l Z)
    (h' : HasM l' Z) : ∃ v, Mk l Z v ∧ Mk l' Z v := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨u', hu'⟩ := h'
  obtain ⟨V, hV, e, e'⟩ := hZ _ hu.1 _ hu'.1
  exact ⟨V, hu.mono e hV, hu'.mono e' hV⟩

/-- `F(Y)` is closed under sums: any two of the three functions give the third. -/
lemma add_marker {Z : Set (ℤ → Bool)} (hZ : Directed Z) :
    (HasM al Z → HasM th Z → HasM la Z) ∧ (HasM al Z → HasM la Z → HasM th Z) ∧
      (HasM th Z → HasM la Z → HasM al Z) := by
  refine ⟨fun h h' => ?_, fun h h' => ?_, fun h h' => ?_⟩ <;>
  · obtain ⟨v, a, b⟩ := h.both hZ h'
    refine ⟨v, a.1, fun r hr => ?_⟩
    have := a.2 r hr
    have := b.2 r hr
    revert r; rintro ⟨_ | _, _ | _⟩ <;> simp [al, th, la]

/-- For the length the definition is the parity marker of the omission-marker notes. -/
lemma mk_la {Z : Set (ℤ → Bool)} {v : List Bool} : Mk la Z v ↔ Marker Z v := by
  refine and_congr_right fun _ => ⟨fun h => ?_, ?_⟩
  · have key : ∀ z ∈ Z, ∀ (a : ℤ) (n : ℕ), wd z a v.length = v → wd z (a + n) v.length = v →
        Even n := by
      intro z hz a n h1 h2
      have := h _ ⟨z, hz, a, n, h1, h2, rfl⟩
      rw [la_dv, length_wd] at this
      exact bodd_even.1 this
    intro z hz a b h1 h2
    rcases le_total a b with hab | hab
    · have := key z hz a (b - a).toNat h1 (by
        rwa [Int.toNat_of_nonneg (by omega), add_sub_cancel])
      have := (Int.even_natCast _).2 this
      rwa [Int.toNat_of_nonneg (by omega)] at this
    · have := key z hz b (a - b).toNat h2 (by
        rwa [Int.toNat_of_nonneg (by omega), add_sub_cancel])
      have := (Int.even_natCast _).2 this
      rw [Int.toNat_of_nonneg (by omega)] at this
      rwa [← neg_sub, even_neg]
  · rintro h _ ⟨z, hz, a, n, h1, h2, rfl⟩
    rw [la_dv, length_wd, bodd_even]
    have := h z hz _ _ h1 h2
    rwa [add_sub_cancel_left, Int.even_natCast] at this

/-! ### Copies of `v` and of its framed expansions -/

/-- The copies of the framed expansion `v^c` in a point are the copies of `v` one level up whose
first run has the letter `c`. -/
lemma occ (hN : NoTri y) (h0 : IsRS y 0) {c : Bool} {v : List Bool} {a : ℤ} :
    wd y a (Fr c v).length = Fr c v ↔
      ∃ m, a + 1 = rs y m ∧ wd (Dz y) m v.length = v ∧ c = (y 0 ^^ m.bodd) := by
  rw [wd_Fr_iff hN]
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨m, hm⟩ := exists_rs_eq hN h0 (m := a + 1) (by simpa using isRS_zsh.1 h1)
    refine ⟨m, hm, ?_, ?_⟩
    · rwa [hm, Dz_shift hN h0, wd_zsh, zero_add] at h3
    · rw [← h2, hm, letter_rsZ hN h0]
  · rintro ⟨m, hm, h1, h2⟩
    rw [hm]
    refine ⟨isRS_zsh.2 (by simpa using isRS_rs hN h0 m), by rw [letter_rsZ hN h0, h2], ?_⟩
    rwa [Dz_shift hN h0, wd_zsh, zero_add]

lemma rs_mono (hN : NoTri y) (h0 : IsRS y 0) : StrictMono (rs y) :=
  strictMono_int_of_lt_succ (rs_lt_succ hN h0)

/-- The framed expansion as a window. -/
lemma fr_eq (hN : NoTri y) (h0 : IsRS y 0) (m : ℤ) (n : ℕ) :
    wd y (rs y m - 1) ((rs y (m + n) - rs y m).toNat + 2) =
      Fr (y 0 ^^ m.bodd) (wd (Dz y) m n) := by
  have h := (occ hN h0 (c := y 0 ^^ m.bodd) (v := wd (Dz y) m n) (a := rs y m - 1)).2
    ⟨m, by ring, by rw [length_wd], rfl⟩
  have hr : IsRS (zsh (rs y m) y) 0 := isRS_zsh.2 (by simpa using isRS_rs hN h0 m)
  have e := congrArg length (wd_Fx (hN.zsh (rs y m)) hr n)
  rw [length_wd, Dz_shift hN h0, wd_zsh, zero_add, rs_shift hN h0, zsh_apply, zero_add,
    letter_rsZ hN h0] at e
  rw [← h]
  congr 1
  rw [Fr, length_cons, ← e]

lemma hd_mem {x : ℤ → Bool} (hx : x ∈ Y.1) : hd x ∈ Y.1 := (inv_all Y.2.inv _ _).2 hx

/-- Two copies of `v^c` come from two copies of `v` at an even distance, and the parity of their
distance is the parity of the number of 1s between the copies of `v`. -/
lemma ret_down {c : Bool} {v : List Bool} {r : Bool × Bool} (hr : r ∈ Ret Y.1 (Fr c v)) :
    ∃ s ∈ Ret (T Y).1 v, la s = false ∧ la r = al s := by
  obtain ⟨x, hx, a, n, h1, h2, rfl⟩ := hr
  have hN := Y.2.noTri x hx
  have hNy := noTri_hd hN
  have h0 := isRS_hd hN
  have sh : ∀ b l, wd x b l = wd (hd x) (b - st x) l := by
    intro b l; rw [hd, wd_zsh, sub_add_cancel]
  rw [sh, occ hNy h0] at h1 h2
  obtain ⟨m, p1, p2, p3⟩ := h1
  obtain ⟨m', q1, q2, q3⟩ := h2
  have hm : m ≤ m' := (rs_mono hNy h0).le_iff_le.1 (by omega)
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hm)
  obtain rfl : m' = m + k := by omega
  obtain ⟨d1, d2⟩ := dv_wd hNy h0 m k
  refine ⟨_, ⟨Dz (hd x), ⟨x, hx, rfl⟩, m, k, p2, q2, rfl⟩, ?_, ?_⟩
  · rw [la, d2]
    rw [p3] at q3
    have : (m + (k : ℤ)).bodd = (m.bodd ^^ k.bodd) := by simp [Int.bodd_add]
    rw [this] at q3
    revert q3; cases hd x 0 <;> cases m.bodd <;> cases k.bodd <;> simp
  · rw [la_dv, length_wd, al, d1, ← p1, ← q1]
    have : a + n - st x + 1 = (a - st x + 1) + (n : ℤ) := by ring
    rw [this, Int.bodd_add]
    generalize (a - st x + 1).bodd = b
    simp only [Int.bodd_coe]
    cases b <;> cases n.bodd <;> rfl

/-- Two copies of `v` at an even distance give two copies of one of the words `v^c`. -/
lemma ret_up {v : List Bool} {s : Bool × Bool} (hs : s ∈ Ret (T Y).1 v) (h : la s = false) :
    ∃ c, ∃ r ∈ Ret Y.1 (Fr c v), Fr c v ∈ Lg Y.1 ∧ la r = al s := by
  obtain ⟨_, ⟨x, hx, rfl⟩, m, k, h1, h2, rfl⟩ := hs
  have hN := Y.2.noTri x hx
  have hNy := noTri_hd hN
  have h0 := isRS_hd hN
  rw [la_dv, length_wd] at h
  obtain ⟨d1, d2⟩ := dv_wd hNy h0 m k
  have hm := (rs_mono hNy h0).monotone (show m ≤ m + (k : ℤ) by omega)
  have o1 := (occ hNy h0 (c := hd x 0 ^^ m.bodd) (v := v) (a := rs (hd x) m - 1)).2
    ⟨m, by ring, h1, rfl⟩
  have o2 := (occ hNy h0 (c := hd x 0 ^^ m.bodd) (v := v) (a := rs (hd x) (m + k) - 1)).2
    ⟨m + k, by ring, h2, by simp [Int.bodd_add, h]⟩
  refine ⟨_, _, ⟨hd x, hd_mem hx, rs (hd x) m - 1, (rs (hd x) (m + k) - rs (hd x) m).toNat, o1, ?_,
    rfl⟩, ⟨_, hd_mem hx, _, o1⟩, ?_⟩
  · rw [Int.toNat_of_nonneg (by omega)]
    rw [show rs (hd x) m - 1 + (rs (hd x) (m + k) - rs (hd x) m) = rs (hd x) (m + k) - 1 by ring]
    exact o2
  · rw [la_dv, length_wd, al]
    change _ = (dv (wd (Dz (hd x)) m k)).1
    rw [d1, ← Int.bodd_coe, Int.toNat_of_nonneg (by omega), sub_eq_add_neg, Int.bodd_add,
      Int.bodd_neg]

/-- Two copies of `v` at an odd distance give both words `v^c`. -/
lemma ret_odd {v : List Bool} {s : Bool × Bool} (hs : s ∈ Ret (T Y).1 v) (h : la s = true)
    (c : Bool) : Fr c v ∈ Lg Y.1 := by
  obtain ⟨_, ⟨x, hx, rfl⟩, m, k, h1, h2, rfl⟩ := hs
  have hN := Y.2.noTri x hx
  have hNy := noTri_hd hN
  have h0 := isRS_hd hN
  rw [la_dv, length_wd] at h
  by_cases hc : c = (hd x 0 ^^ m.bodd)
  · exact ⟨_, hd_mem hx, _, (occ hNy h0 (a := rs (hd x) m - 1)).2 ⟨m, by ring, h1, hc⟩⟩
  · refine ⟨_, hd_mem hx, _, (occ hNy h0 (a := rs (hd x) (m + k) - 1)).2 ⟨m + k, by ring, h2, ?_⟩⟩
    have : (m + (k : ℤ)).bodd = !m.bodd := by simp [Int.bodd_add, h]
    rw [this]
    revert hc; cases c <;> cases hd x 0 <;> cases m.bodd <;> simp

/-- Every word of `Y` lies in a framed expansion. -/
lemma frame {w : List Bool} (hw : w ∈ Lg Y.1) : ∃ c v, w <:+: Fr c v ∧ Fr c v ∈ Lg Y.1 := by
  obtain ⟨x, hx, h⟩ := (Lg_iff_zero Y.2.inv).1 hw
  have hN := Y.2.noTri x hx
  have hNy := noTri_hd hN
  have h0 := isRS_hd hN
  obtain ⟨m, h1, h2⟩ := exists_inRun hN 0
  have grow : ∀ j : ℕ, rs (hd x) m + j ≤ rs (hd x) (m + j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have := rs_lt_succ hNy h0 (m + j)
      rw [add_assoc] at this; push_cast; omega
  have e := fr_eq hNy h0 m (w.length + 2)
  have g := grow (w.length + 2)
  refine ⟨_, _, ?_, e ▸ wd_mem_Lg (hd_mem hx) _ _⟩
  rw [← e]
  have : w = wd (hd x) (0 - st x) w.length := by
    rw [hd, wd_zsh, sub_add_cancel]; exact h.symm
  rw [this, length_wd]
  have h3 := rs_succ_eq hNy h0 m
  have h4 : val (Dz (hd x) m) ≤ 2 := by cases Dz (hd x) m <;> simp [val]
  push_cast at g ⊢
  exact FG.wd_infix _ (by omega) (by push_cast; omega)

/-- If `v` is a parity marker one level up, only one of the two words `v^c` occurs. -/
lemma one_c (hD : Directed Y.1) {v : List Bool} (hv : Mk la (T Y).1 v) {c c' : Bool}
    (h : Fr c v ∈ Lg Y.1) (h' : Fr c' v ∈ Lg Y.1) : c = c' := by
  obtain ⟨V, hV, e, e'⟩ := hD _ h _ h'
  obtain ⟨x, hx, hxV⟩ := (Lg_iff_zero Y.2.inv).1 hV
  have hN := Y.2.noTri x hx
  have hNy := noTri_hd hN
  have h0 := isRS_hd hN
  have hocc : ∀ w, w <:+: V → ∃ a : ℤ, wd (hd x) a w.length = w := by
    rintro w ⟨A, C, rfl⟩
    refine ⟨A.length - st x, ?_⟩
    rw [length_append, length_append, wd_add, wd_add, zero_add] at hxV
    rw [hd, wd_zsh, sub_add_cancel]
    exact (append_inj (append_inj hxV (by simp)).1 (by simp)).2
  obtain ⟨a, ha⟩ := hocc _ e
  obtain ⟨b, hb⟩ := hocc _ e'
  obtain ⟨m, -, m2, m3⟩ := (occ hNy h0).1 ha
  obtain ⟨n, -, n2, n3⟩ := (occ hNy h0).1 hb
  have := (mk_la.1 hv).2 (Dz (hd x)) ⟨x, hx, rfl⟩ _ _ m2 n2
  obtain ⟨t, ht⟩ := this
  have : n = m + (t + t) := by omega
  rw [m3, n3, this]
  simp [Int.bodd_add]

lemma directed_T (hD : Directed Y.1) : Directed (T Y).1 := by
  intro u hu v hv
  obtain ⟨c, hc⟩ := mem_Lg_T.1 hu
  obtain ⟨d, hd⟩ := mem_Lg_T.1 hv
  obtain ⟨V, hV, hu', hv'⟩ := hD _ hc _ hd
  obtain ⟨x, hx, hxV⟩ := (Lg_iff_zero Y.2.inv).1 hV
  have hO : ∀ w c, Fr c w <:+: V → ∃ b : ℤ, wd (DD x) b w.length = w := by
    intro w c hw
    have : w ∈ Lg (T (Ob ⟨x, Y.2.sub hx⟩)).1 :=
      mem_Lg_T.2 ⟨c, Lg_infix hw (mem_Lg_Ob.2 ⟨0, hxV⟩)⟩
    rw [← Ob_DZ1] at this
    exact mem_Lg_Ob.1 this
  obtain ⟨b, hb⟩ := hO u c hu'
  obtain ⟨b', hb'⟩ := hO v d hv'
  exact directed_aux (show DD x ∈ (T Y).1 from ⟨x, hx, rfl⟩) hb hb'

lemma directed_iter (hD : Directed Y.1) (n : ℕ) : Directed (T^[n] Y).1 := by
  induction n with
  | zero => exact hD
  | succ n ih => rw [Function.iterate_succ_apply']; exact directed_T ih

/-! ### Lemma 2 -/

/-- **Lemma 2(a)**: `Y` is closed under complement iff there is no parity marker one level up. -/
theorem two_a (hD : Directed Y.1) : Sym Y.1 ↔ ¬ HasM la (T Y).1 := by
  constructor
  · rintro hY ⟨v, hv⟩
    exact absurd (one_c hD hv (Fr_mem_of_sym hY hv.1 false) (Fr_mem_of_sym hY hv.1 true)) (by simp)
  · intro h
    refine sym_iff.2 fun w hw => ?_
    obtain ⟨c, v, e, hv⟩ := frame hw
    have hvT := mem_Lg_T.2 ⟨c, hv⟩
    have : ∃ r ∈ Ret (T Y).1 v, la r = true := by
      by_contra hcon
      push Not at hcon
      exact h ⟨v, hvT, fun r hr => by simpa using hcon r hr⟩
    obtain ⟨r, hr, hl⟩ := this
    refine Lg_infix (v := cw (Fr c v)) ?_ (by rw [cw_Fr]; exact ret_odd hr hl _)
    exact e.map _

/-- **Lemma 2(b)**. -/
theorem two_b (h : HasM al (T Y).1 ∨ HasM th (T Y).1) : HasM la Y.1 := by
  have key : ∀ v, v ∈ Lg (T Y).1 → (∀ r ∈ Ret (T Y).1 v, la r = false → al r = false) →
      HasM la Y.1 := by
    intro v hv H
    obtain ⟨c, hc⟩ := mem_Lg_T.1 hv
    refine ⟨_, hc, fun r hr => ?_⟩
    obtain ⟨s, h1, h2, h3⟩ := ret_down hr
    rw [h3]; exact H s h1 h2
  rcases h with ⟨v, hv, H⟩ | ⟨v, hv, H⟩
  · exact key v hv fun r hr _ => H r hr
  · refine key v hv fun r hr h => ?_
    have := H r hr
    revert h this; obtain ⟨a, b⟩ := r
    cases a <;> cases b <;> simp [la, al, th]

/-- **Lemma 2(c)**. -/
theorem two_c (hD : Directed Y.1) (h1 : HasM la (T Y).1) (h2 : HasM la Y.1) :
    HasM al (T Y).1 ∧ HasM th (T Y).1 := by
  obtain ⟨u, hu⟩ := h1
  obtain ⟨w, hw⟩ := h2
  obtain ⟨c, v, e, hv⟩ := frame hw.1
  obtain ⟨d, hd'⟩ := mem_Lg_T.1 hu.1
  obtain ⟨V, hV, e1, e2⟩ := hD _ hv _ hd'
  obtain ⟨x, hx, hxV⟩ := (Lg_iff_zero Y.2.inv).1 hV
  have hN := Y.2.noTri x hx
  have hNy := noTri_hd hN
  have h0 := isRS_hd hN
  have hocc : ∀ w, w <:+: V → ∃ a : ℤ, wd (hd x) a w.length = w := by
    rintro w ⟨A, C, rfl⟩
    refine ⟨A.length - st x, ?_⟩
    rw [length_append, length_append, wd_add, wd_add, zero_add] at hxV
    rw [hd, wd_zsh, sub_add_cancel]
    exact (append_inj (append_inj hxV (by simp)).1 (by simp)).2
  obtain ⟨a, ha⟩ := hocc _ e1
  obtain ⟨b, hb⟩ := hocc _ e2
  obtain ⟨m, -, m2, m3⟩ := (occ hNy h0).1 ha
  obtain ⟨n, -, n2, n3⟩ := (occ hNy h0).1 hb
  -- a word one level up that contains both, in the right place
  obtain ⟨p, N, p1, p2, p3, p4⟩ : ∃ (p : ℤ) (N : ℕ), p ≤ m ∧ p ≤ n ∧ m + v.length ≤ p + N ∧
      n + u.length ≤ p + N :=
    ⟨min m n, (max (m + v.length) (n + u.length) - min m n).toNat, by omega, by omega, by omega,
      by omega⟩
  set q := wd (Dz (hd x)) p N
  have mo := (rs_mono hNy h0).monotone
  have hq := fr_eq hNy h0 p N
  have hqL : Fr (hd x 0 ^^ p.bodd) q ∈ Lg Y.1 := hq ▸ wd_mem_Lg (hd_mem hx) _ _
  have huq : u <:+: q := by
    rw [← n2]; exact FG.wd_infix _ p2 (by omega)
  have hvq : Fr c v <:+: Fr (hd x 0 ^^ p.bodd) q := by
    rw [m3, ← m2, ← hq, ← fr_eq hNy h0 m v.length]
    have a1 := mo p1
    have a2 := mo p3
    have a3 := mo (show m ≤ m + (v.length : ℤ) by omega)
    have a4 := mo (show p ≤ p + (N : ℤ) by omega)
    exact FG.wd_infix _ (by omega) (by push_cast; omega)
  have k1 : Mk la (T Y).1 q := hu.mono huq (mem_Lg_T.2 ⟨_, hqL⟩)
  have k2 : Mk la Y.1 (Fr (hd x 0 ^^ p.bodd) q) := hw.mono (e.trans hvq) hqL
  have k3 : ∀ r ∈ Ret (T Y).1 q, al r = false := by
    intro r hr
    obtain ⟨c', r', g1, g2, g3⟩ := ret_up hr (k1.2 r hr)
    obtain rfl := one_c hD k1 hqL g2
    rw [← g3]; exact k2.2 _ g1
  refine ⟨⟨q, k1.1, k3⟩, q, k1.1, fun r hr => ?_⟩
  have h1 := k3 r hr
  have h2 := k1.2 r hr
  revert h1 h2; obtain ⟨a, b⟩ := r
  cases a <;> cases b <;> simp [la, al, th]

/-- **Lemma 2(d)**: below a row of type A1 or A2 (no parity marker) the next row up has type 0 or
P. -/
theorem two_d (h : ¬ HasM la Y.1) : ¬ HasM al (T Y).1 ∧ ¬ HasM th (T Y).1 :=
  ⟨fun k => h (two_b (.inl k)), fun k => h (two_b (.inr k))⟩

/-! ### Lemma 1 -/

lemma exists_inB_zero (Y : Sh B) : ∃ V ∈ Lg Y.1, InB 0 V := by
  obtain ⟨x, hx⟩ := Y.2.ne
  have hT := Y.2.noTri x hx 0
  refine ⟨wd x 0 3, wd_mem_Lg hx 0 3, ?_⟩
  have e : wd x 0 3 = [x 0, x 1, x 2] := by simp [wd, List.ofFn_succ]
  rw [e, InB]
  norm_num at hT
  revert hT
  cases x 0 <;> cases x 1 <;> cases x 2 <;> simp

/-- The row has type 0: no marker of any kind. -/
def Type0 (Y : Set (ℤ → Bool)) : Prop := ¬ HasM al Y ∧ ¬ HasM th Y ∧ ¬ HasM la Y

lemma rank_of_type0 (hD : Directed Y.1) (h : Type0 Y.1) (s : ℕ) : ∃ V ∈ Lg Y.1, InB s V := by
  induction s with
  | zero => exact exists_inB_zero Y
  | succ s ih =>
    obtain ⟨v, hv, hs⟩ := ih
    by_contra hcon
    push Not at hcon
    rcases exists_functional fun r hr r' hr' => dependent_returns hD hs hcon hr hr' with k | k | k
    · exact h.2.2 ⟨v, hv, k⟩
    · exact h.1 ⟨v, hv, k⟩
    · exact h.2.1 ⟨v, hv, k⟩

/-- **Lemma 1.** If `n` steps up there is no marker, the row contains all tiles of height `n`. -/
theorem one {n : ℕ} (hD : Directed Y.1) (h : Type0 (T^[n] Y).1) : Y ∈ Tl B n := by
  obtain ⟨V, hV, hs⟩ := rank_of_type0 (directed_iter hD n) h (2 ^ n - 1)
  have e0 : (above n Y).1 0 = T^[n] Y := by simp [above]
  have en : (above n Y).1 (0 + n) = Y := by simp [above]
  have := tiles_of_rank (above n Y) (i := 0) (e0 ▸ hV) hs
  rwa [en] at this

end Kol.Aer
