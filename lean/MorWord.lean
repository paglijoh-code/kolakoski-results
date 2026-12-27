import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Powers of a nonerasing substitution on a finite alphabet: bounded and growing letters, a power
that is idempotent in every respect that matters, bounded gaps between growing letters, and the
minimal languages below the language of a letter. -/
namespace Kol.Mor
open List
variable {α β : Type} {σ : α → List α} {k m n N : ℕ} {a b c d : α} {u v w x : List α}

/-- The m-th power of a substitution, on words. -/
def it (σ : α → List α) (m : ℕ) (w : List α) : List α := (fun w => w.flatMap σ)^[m] w

lemma it_zero : it σ 0 w = w := rfl
lemma it_succ : it σ (m+1) w = it σ m (w.flatMap σ) := rfl
lemma it_succ' : it σ (m+1) w = (it σ m w).flatMap σ := Function.iterate_succ_apply' _ _ _
lemma it_add : it σ (m+n) w = it σ m (it σ n w) := Function.iterate_add_apply _ _ _ _

lemma it_app : it σ m (u ++ v) = it σ m u ++ it σ m v := by
  induction m generalizing u v with
  | zero => rfl
  | succ m ih => rw [it_succ,flatMap_append,ih]; rfl

lemma it_nil : it σ m [] = [] := by
  induction m with
  | zero => rfl
  | succ m ih => exact ih

lemma it_flat (w : List α) : it σ m w = w.flatMap fun b => it σ m [b] := by
  induction w with
  | nil => exact it_nil
  | cons b w ih => rw [show b :: w = [b] ++ w from rfl,it_app,ih,flatMap_append,flatMap_singleton]

lemma it_one (b : α) : it σ 1 [b] = σ b := flatMap_singleton _ _

lemma it_step (b : α) : it σ (m+1) [b] = (σ b).flatMap fun c => it σ m [c] := by
  rw [it_succ,flatMap_singleton,it_flat]

lemma it_infix (h : u <:+: v) : it σ m u <:+: it σ m v := by
  obtain ⟨s,t,rfl⟩ := h
  exact ⟨it σ m s,it σ m t,by rw [it_app,it_app]⟩

lemma one_infix (h : b ∈ w) : [b] <:+: w := by
  obtain ⟨s,t,rfl⟩ := append_of_mem h
  exact ⟨s,t,by simp⟩

lemma flat_infix {g : α → List β} (h : b ∈ w) : g b <:+: w.flatMap g := by
  obtain ⟨s,t,rfl⟩ := append_of_mem h
  exact ⟨s.flatMap g,t.flatMap g,by simp⟩

lemma flat_len {g : α → List β} {M : ℕ} (h : ∀ b ∈ w, (g b).length ≤ M) :
    (w.flatMap g).length ≤ w.length*M := by
  induction w with
  | nil => simp
  | cons b w ih =>
    rw [flatMap_cons,length_append,length_cons,Nat.succ_mul]
    have := h b mem_cons_self
    have := ih fun c hc => h c (mem_cons_of_mem _ hc)
    omega

lemma it_mono (ne : ∀ b, σ b ≠ []) (w : List α) : Monotone fun m => (it σ m w).length := by
  refine monotone_nat_of_le_succ fun m => ?_
  rw [it_succ']
  induction it σ m w with
  | nil => simp
  | cons b w ih =>
    rw [flatMap_cons,length_append,length_cons]
    have := length_pos_iff.2 (ne b)
    omega

lemma it_pow (N m : ℕ) (w : List α) : it (fun b => it σ N [b]) m w = it σ (m*N) w := by
  induction m with
  | zero => rw [Nat.zero_mul]; rfl
  | succ m ih => rw [it_succ',ih,← it_flat,← it_add,Nat.succ_mul,Nat.add_comm]

lemma it_rev (m : ℕ) (w : List α) :
    it (fun b => (σ b).reverse) m w.reverse = (it σ m w).reverse := by
  induction m with
  | zero => rfl
  | succ m ih => rw [it_succ',ih,it_succ',reverse_flatMap]; rfl

/-- The factors of the images of one letter. -/
def Fa (σ : α → List α) (a : α) : Set (List α) := {w | ∃ m, w <:+: it σ m [a]}

lemma fa_inf (h : u <:+: v) (hv : v ∈ Fa σ a) : u ∈ Fa σ a := by
  obtain ⟨m,hm⟩ := hv; exact ⟨m,h.trans hm⟩

lemma it_up (ha : a ∈ σ a) (h : m ≤ n) : it σ m [a] <:+: it σ n [a] := by
  induction n, h using Nat.le_induction with
  | base => exact infix_rfl
  | succ n _ ih =>
    refine ih.trans ?_
    rw [it_succ,flatMap_singleton]
    exact it_infix (one_infix ha)

lemma fa_im (h : w ∈ Fa σ a) (m : ℕ) : it σ m w ∈ Fa σ a := by
  obtain ⟨k,hk⟩ := h
  exact ⟨m+k,by rw [it_add]; exact it_infix hk⟩

lemma fa_big (ha : a ∈ σ a) (h : w ∈ Fa σ a) (m : ℕ) : ∃ u ∈ Fa σ a, w <:+: it σ m u := by
  obtain ⟨k,hk⟩ := h
  exact ⟨it σ k [a],⟨k,infix_rfl⟩,by
    rw [← it_add]; exact hk.trans (it_up ha (Nat.le_add_left _ _))⟩

lemma fa_pow (ha : a ∈ σ a) (hN : 1 ≤ N) : Fa (fun b => it σ N [b]) a = Fa σ a := by
  ext w; constructor
  · rintro ⟨m,h⟩; rw [it_pow] at h; exact ⟨_,h⟩
  · rintro ⟨m,h⟩
    exact ⟨m,by rw [it_pow]; exact h.trans (it_up ha (Nat.le_mul_of_pos_right m hN))⟩

/-! ### Words inside a concatenation of tiles -/

lemma cover_pre {g : α → List β} {w : List β} (u : List α) (h : w <+: u.flatMap g) :
    w = [] ∨ ∃ v c p, v ++ [c] <+: u ∧ p <+: g c ∧ w = v.flatMap g ++ p := by
  induction u generalizing w with
  | nil => exact Or.inl (prefix_nil.1 h)
  | cons c u ih =>
    rw [flatMap_cons] at h
    rcases prefix_or_prefix_of_prefix h (prefix_append (g c) (u.flatMap g)) with q | ⟨y,rfl⟩
    · exact Or.inr ⟨[],c,w,⟨u,rfl⟩,q,rfl⟩
    · rcases ih ((prefix_append_right_inj _).1 h) with rfl | ⟨v,e,p,⟨t,ht⟩,hp,rfl⟩
      · exact Or.inr ⟨[],c,g c ++ [],⟨u,rfl⟩,by rw [append_nil],rfl⟩
      · exact Or.inr ⟨c :: v,e,p,⟨t,by rw [← ht]; rfl⟩,hp,by rw [flatMap_cons,append_assoc]⟩

/-- A word in a concatenation of tiles lies in one tile, or it is an end of a tile, some full
tiles, and a beginning of a tile. -/
lemma cover {g : α → List β} {w : List β} (u : List α) (h : w <:+: u.flatMap g) :
    w = [] ∨ (∃ b ∈ u, w <:+: g b) ∨ ∃ b v c s p, b :: (v ++ [c]) <:+: u ∧ s <:+ g b ∧ p <+: g c ∧
      w = s ++ (v.flatMap g ++ p) := by
  induction u with
  | nil => exact Or.inl (infix_nil.1 h)
  | cons b u ih =>
    rw [flatMap_cons,infix_append_iff] at h
    rcases h with h | h | ⟨s,l,rfl,hs,hl⟩
    · exact Or.inr (Or.inl ⟨b,mem_cons_self,h⟩)
    · rcases ih h with h | ⟨c,hc,h⟩ | ⟨b',v,c,s,p,h1,h2⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨c,mem_cons_of_mem _ hc,h⟩)
      · exact Or.inr (Or.inr ⟨b',v,c,s,p,h1.trans (suffix_cons _ _).isInfix,h2⟩)
    · rcases cover_pre u hl with rfl | ⟨v,c,p,⟨t,ht⟩,hp,rfl⟩
      · exact Or.inr (Or.inl ⟨b,mem_cons_self,by rw [append_nil]; exact hs.isInfix⟩)
      · exact Or.inr (Or.inr ⟨b,v,c,s,p,⟨[],t,by rw [← ht]; simp⟩,hs,hp,rfl⟩)

/-! ### Words of bounded letters -/

/-- The word has no growing letter. -/
def Nb (gr : α → Bool) (w : List α) : Prop := ∀ y ∈ w, gr y = false

variable {gr : α → Bool} {C M H A : ℕ}

lemma Nb.sub (h : Nb gr v) (i : u <:+: v) : Nb gr u := fun y hy => h y (i.subset hy)

lemma nb_short (hx : x <+: v ++ d :: w) (nx : Nb gr x) (gd : gr d = true) : x.length ≤ v.length := by
  by_contra! q
  have h : v ++ [d] <+: v ++ d :: w := ⟨w,by simp⟩
  have := prefix_of_prefix_length_le h hx (by simpa using q)
  have := nx d (this.subset (by simp))
  rw [gd] at this; exact Bool.noConfusion this

lemma pre_len {g : α → List α} (h1 : ∀ b ∈ w, gr b = false → (g b).length ≤ C)
    (h2 : ∀ b ∈ w, gr b = true → ∃ y ∈ g b, gr y = true)
    (h3 : ∀ b ∈ w, gr b = true → ∀ x, x <+: g b → Nb gr x → x.length ≤ H)
    (hx : x <+: w.flatMap g) (nx : Nb gr x) : x.length ≤ w.length*C+H := by
  induction w generalizing x with
  | nil => rw [prefix_nil.1 hx]; simp
  | cons b w ih =>
    rw [flatMap_cons] at hx
    rw [length_cons,Nat.succ_mul]
    rcases prefix_or_prefix_of_prefix hx (prefix_append (g b) (w.flatMap g)) with q | ⟨y,rfl⟩
    · cases e : gr b
      · have := h1 b mem_cons_self e
        have := q.length_le
        omega
      · have := h3 b mem_cons_self e x q nx
        omega
    · have e : gr b = false := by
        by_contra e
        obtain ⟨z,hz,gz⟩ := h2 b mem_cons_self (by simpa using e)
        have := nx z (mem_append_left _ hz)
        rw [gz] at this; exact Bool.noConfusion this
      have := h1 b mem_cons_self e
      have := ih (fun b hb => h1 b (mem_cons_of_mem _ hb)) (fun b hb => h2 b (mem_cons_of_mem _ hb))
        (fun b hb => h3 b (mem_cons_of_mem _ hb)) ((prefix_append_right_inj _).1 hx)
        (nx.sub (suffix_append _ _).isInfix)
      rw [length_append]; omega

lemma inf_len {g : α → List α} (h1 : ∀ b ∈ w, gr b = false → (g b).length ≤ C)
    (h2 : ∀ b ∈ w, gr b = true → ∃ y ∈ g b, gr y = true)
    (h3 : ∀ b ∈ w, gr b = true → ∀ x, x <+: g b → Nb gr x → x.length ≤ H)
    (h4 : ∀ b ∈ w, gr b = true → ∀ x, x <:+ g b → Nb gr x → x.length ≤ H)
    (h5 : ∀ b ∈ w, gr b = true → ∀ x, x <:+: g b → Nb gr x → x.length ≤ A) (CH : C ≤ H)
    (hA : 2*H+w.length*C ≤ A) (hx : x <:+: w.flatMap g) (nx : Nb gr x) : x.length ≤ A := by
  induction w generalizing x with
  | nil => rw [infix_nil.1 hx]; simp
  | cons b w ih =>
    rw [length_cons,Nat.succ_mul w.length] at hA
    rw [flatMap_cons,infix_append_iff] at hx
    rcases hx with q | q | ⟨s,l,rfl,hs,hl⟩
    · cases e : gr b
      · have := h1 b mem_cons_self e
        have := q.length_le
        omega
      · exact h5 b mem_cons_self e x q nx
    · exact ih (fun b hb => h1 b (mem_cons_of_mem _ hb)) (fun b hb => h2 b (mem_cons_of_mem _ hb))
        (fun b hb => h3 b (mem_cons_of_mem _ hb)) (fun b hb => h4 b (mem_cons_of_mem _ hb))
        (fun b hb => h5 b (mem_cons_of_mem _ hb)) (by omega) q nx
    · have a1 : s.length ≤ H := by
        cases e : gr b
        · exact (hs.length_le.trans (h1 b mem_cons_self e)).trans CH
        · exact h4 b mem_cons_self e s hs (nx.sub (prefix_append _ _).isInfix)
      have a2 := pre_len (fun b hb => h1 b (mem_cons_of_mem _ hb))
        (fun b hb => h2 b (mem_cons_of_mem _ hb)) (fun b hb => h3 b (mem_cons_of_mem _ hb)) hl
        (nx.sub (suffix_append _ _).isInfix)
      rw [length_append]; omega

/-- What the prefixes of the images of growing letters need. -/
structure Half (σ : α → List α) (gr : α → Bool) (S : Set α) (C M : ℕ) : Prop where
  ne : ∀ b, σ b ≠ []
  cl : ∀ b ∈ S, ∀ c ∈ σ b, c ∈ S
  ln : ∀ b, (σ b).length ≤ M
  bd : ∀ b, gr b = false → ∀ m, (it σ m [b]).length ≤ C
  bb : ∀ b, gr b = false → Nb gr (σ b)
  gg : ∀ b, gr b = true → ∃ c ∈ σ b, gr c = true
  idem : ∀ b, gr b = false → it σ 2 [b] = it σ 1 [b]
  fst : ∀ b, (it σ 2 [b]).find? gr = (σ b).find? gr
  np : ∀ d ∈ S, ∀ W : List α, W ≠ [] → ∃ n, ∀ m, ¬ (replicate n W).flatten <:+: it σ m [d]

lemma Half.first {S : Set α} (h : Half σ gr S C M) (gc : gr c = true) :
    ∃ v d t, σ c = v ++ d :: t ∧ Nb gr v ∧ gr d = true ∧ (σ c).find? gr = some d := by
  obtain ⟨d,hd⟩ := Option.isSome_iff_exists.1 (find?_isSome.2 (h.gg c gc))
  obtain ⟨gd,v,t,e,hv⟩ := find?_eq_some_iff_append.1 hd
  exact ⟨v,d,t,e,fun y hy => by simpa using hv y hy,gd,hd⟩

lemma nb_flat (h : ∀ b, gr b = false → Nb gr (σ b)) (hv : Nb gr v) : Nb gr (v.flatMap σ) := by
  intro y hy
  obtain ⟨b,hb,hy⟩ := mem_flatMap.1 hy
  exact h b (hv b hb) y hy

lemma find_nb (hv : Nb gr v) : v.find? gr = none := find?_eq_none.2 fun y hy => by simp [hv y hy]

lemma flat_rep (h : u.flatMap σ = u) (j : ℕ) :
    (replicate j u).flatten.flatMap σ = (replicate j u).flatten := by
  induction j with
  | zero => rfl
  | succ j ih => rw [replicate_succ,flatten_cons,flatMap_append,ih,h]

/-- The bounded letters at the beginning of σ^m(c). -/
theorem Half.front {S : Set α} (h : Half σ gr S C M) (hc : c ∈ S) (gc : gr c = true)
    (hx : x <+: it σ m [c]) (nx : Nb gr x) : x.length ≤ M*C := by
  obtain ⟨v,d,t,e,nv,gd,fd⟩ := h.first gc
  obtain ⟨u,d',t',e',nu,gd',fd'⟩ := h.first gd
  have dS : d ∈ S := h.cl c hc d (by rw [e]; simp)
  obtain rfl : d' = d := by
    have q := h.fst c
    rw [it_succ,flatMap_singleton,show it σ 1 (σ c) = (σ c).flatMap σ from rfl,fd,e,flatMap_append,
      flatMap_cons,find?_append,find?_append,find_nb (nb_flat h.bb nv),fd'] at q
    simpa using q
  have u0 : u = [] := by
    by_contra une
    have id2 : (u.flatMap σ).flatMap σ = u.flatMap σ := by
      have : it σ 2 u = it σ 1 u := by
        rw [it_flat,it_flat (m := 1)]
        exact flatMap_congr fun b hb => h.idem b (nu b hb)
      exact this
    have pw (j : ℕ) : ∃ r, it σ (j+1) [d'] =
        (replicate j (u.flatMap σ)).flatten ++ (u ++ d' :: r) := by
      induction j with
      | zero => exact ⟨t',by rw [it_one,e']; rfl⟩
      | succ j ih =>
        obtain ⟨r,hr⟩ := ih
        refine ⟨t' ++ r.flatMap σ,?_⟩
        rw [it_succ',hr,flatMap_append,flat_rep id2,flatMap_append,flatMap_cons,e',replicate_succ',
          flatten_append]
        simp
    have une' : u.flatMap σ ≠ [] := by
      intro z
      obtain ⟨b,hb⟩ := exists_mem_of_ne_nil u une
      exact h.ne b (flatMap_eq_nil_iff.1 z b hb)
    obtain ⟨n,hn⟩ := h.np d' dS _ une'
    obtain ⟨r,hr⟩ := pw n
    exact hn (n+1) (by rw [hr]; exact (prefix_append _ _).isInfix)
  subst u0
  have st (m : ℕ) : ∃ r, it σ m [d'] = d' :: r := by
    induction m with
    | zero => exact ⟨[],rfl⟩
    | succ m ih =>
      obtain ⟨r,hr⟩ := ih
      exact ⟨t' ++ r.flatMap σ,by rw [it_succ',hr,flatMap_cons,e']; rfl⟩
  cases m with
  | zero =>
    have := nb_short (v := []) (w := []) hx nx gc
    simp at this; simp [this]
  | succ m =>
    obtain ⟨r,hr⟩ := st m
    rw [it_succ,flatMap_singleton,e,it_app,show d' :: t = [d'] ++ t from rfl,it_app,hr,
      cons_append] at hx
    refine (nb_short hx nx gd).trans ?_
    rw [it_flat]
    refine (flat_len fun b hb => h.bd b (nv b hb) m).trans (Nat.mul_le_mul_right _ ?_)
    have := h.ln c
    rw [e,length_append] at this; omega

/-- A substitution that is idempotent in the respects that matter. -/
structure Good (σ : α → List α) (gr : α → Bool) (a : α) (C M : ℕ) : Prop where
  ne : ∀ b, σ b ≠ []
  ln : ∀ b, (σ b).length ≤ M
  bd : ∀ b, gr b = false → ∀ m, (it σ m [b]).length ≤ C
  bb : ∀ b, gr b = false → Nb gr (σ b)
  gg : ∀ b, gr b = true → ∃ c ∈ σ b, gr c = true
  idem : ∀ b, gr b = false → it σ 2 [b] = it σ 1 [b]
  unb : ∀ b, gr b = true → ∀ n, ∃ m, n ≤ (it σ m [b]).length
  ltr : ∀ b c, c ∈ it σ 2 [b] ↔ c ∈ σ b
  fst : ∀ b, (it σ 2 [b]).find? gr = (σ b).find? gr
  lst : ∀ b, (it σ 2 [b]).reverse.find? gr = (σ b).reverse.find? gr
  st : a ∈ σ a
  ag : gr a = true
  C1 : 1 ≤ C

variable (h : Good σ gr a C M)
include h

lemma Good.M1 : 1 ≤ M := (length_pos_iff.2 (h.ne a)).trans_le (h.ln a)

lemma Good.grow (gb : gr b = true) (m : ℕ) : ∃ y ∈ it σ m [b], gr y = true := by
  induction m with
  | zero => exact ⟨b,mem_singleton_self b,gb⟩
  | succ m ih =>
    obtain ⟨y,hy,gy⟩ := ih
    obtain ⟨c,hc,gc⟩ := h.gg y gy
    exact ⟨c,by rw [it_succ']; exact mem_flatMap.2 ⟨y,hy,hc⟩,gc⟩

/-- No word has all its powers in the language. -/
def Np (F : Set (List α)) : Prop := ∀ W : List α, W ≠ [] → ∃ n, (replicate n W).flatten ∉ F

lemma Good.half (np : Np (Fa σ a)) : Half σ gr {b | [b] ∈ Fa σ a} C M where
  ne := h.ne
  cl b hb c hc := fa_inf (one_infix (by rw [it_one]; exact hc)) (fa_im hb 1)
  ln := h.ln
  bd := h.bd
  bb := h.bb
  gg := h.gg
  idem := h.idem
  fst := h.fst
  np d hd W hW := by
    obtain ⟨n,hn⟩ := np W hW
    exact ⟨n,fun m q => hn (fa_inf q (fa_im hd m))⟩

lemma Good.half' (np : Np (Fa σ a)) :
    Half (fun b => (σ b).reverse) gr {b | [b] ∈ Fa σ a} C M := by
  have r (m : ℕ) (b : α) : it (fun b => (σ b).reverse) m [b] = (it σ m [b]).reverse := it_rev m [b]
  refine ⟨fun b => by simpa using h.ne b,fun b hb c hc => (h.half np).cl b hb c (mem_reverse.1 hc),fun b => ?_,fun b gb m => ?_,
    fun b gb y hy => h.bb b gb y (mem_reverse.1 hy),fun b gb => ?_,fun b gb => ?_,fun b => ?_,
    fun d hd W hW => ?_⟩
  · rw [length_reverse]; exact h.ln b
  · rw [r,length_reverse]; exact h.bd b gb m
  · obtain ⟨c,hc,gc⟩ := h.gg b gb; exact ⟨c,mem_reverse.2 hc,gc⟩
  · rw [r,r,h.idem b gb]
  · rw [r]; exact h.lst b
  · obtain ⟨n,hn⟩ := (h.half np).np d hd W.reverse (by simpa using hW)
    refine ⟨n,fun m q => hn m ?_⟩
    rw [r,← reverse_infix,reverse_reverse,reverse_flatten,map_replicate,reverse_replicate] at q
    exact q

/-- Words of bounded letters in the language have bounded length. -/
theorem Good.gap (np : Np (Fa σ a)) (hx : x ∈ Fa σ a) (nx : Nb gr x) : x.length ≤ 3*(M*C) := by
  have M1 := h.M1
  have C1 := h.C1
  have CH : C ≤ M*C := Nat.le_mul_of_pos_left C M1
  have key (m : ℕ) : ∀ c, [c] ∈ Fa σ a → gr c = true → ∀ x, x <:+: it σ m [c] → Nb gr x →
      x.length ≤ 3*(M*C) := by
    induction m with
    | zero =>
      intro c _ _ x hx _
      have : x.length ≤ 1 := hx.length_le
      omega
    | succ m ih =>
      intro c hc _ x hx nx
      rw [it_step] at hx
      have oc (b) (hb : b ∈ σ c) : [b] ∈ Fa σ a := (h.half np).cl c hc b hb
      refine inf_len (H := M*C) (fun b _ gb => h.bd b gb m) (fun b _ gb => h.grow gb m)
        (fun b hb gb x hx nx => (h.half np).front (oc b hb) gb hx nx)
        (fun b hb gb x hx nx => ?_) (fun b hb gb => ih b (oc b hb) gb) CH ?_ hx nx
      · have := (h.half' np).front (m := m) (x := x.reverse) (oc b hb) gb
          (by rw [show [b] = [b].reverse from rfl,it_rev]; exact reverse_prefix.2 hx)
          fun y hy => nx y (mem_reverse.1 hy)
        rwa [length_reverse] at this
      · have := Nat.mul_le_mul_right C (h.ln c)
        omega
  obtain ⟨m,hm⟩ := hx
  exact key m a ⟨0,infix_rfl⟩ h.ag x hm nx

/-! ### Minimal languages below the language of the letter -/

lemma Good.ltrs (j : ℕ) (b c : α) : c ∈ it σ (j+1) [b] ↔ c ∈ σ b := by
  induction j generalizing c with
  | zero => rw [it_one]
  | succ j ih =>
    rw [it_succ',mem_flatMap]
    simp only [ih]
    rw [← h.ltr b c,it_succ,flatMap_singleton]
    exact mem_flatMap.symm

lemma Good.trans (h1 : c ∈ σ b) (h2 : d ∈ σ c) : d ∈ σ b := by
  rw [← h.ltr,it_succ,flatMap_singleton]; exact mem_flatMap.2 ⟨c,h1,h2⟩

omit h in
/-- A factor-closed set of words with bounded returns, inside the coded language. -/
structure Low (T : Set (List β)) (F : Set (List α)) (τ : α → β) : Prop where
  inf : ∀ u v, u <:+: v → v ∈ T → u ∈ T
  ret : ∀ w ∈ T, ∃ N, ∀ v ∈ T, N ≤ v.length → w <:+: v
  long : ∀ n, ∃ v ∈ T, n ≤ v.length
  sub : ∀ v ∈ T, ∃ w ∈ F, v = w.map τ

variable {T : Set (List β)} {τ : α → β} {G : ℕ} (t : Low T (Fa σ a) τ)
  (gap : ∀ x ∈ Fa σ a, Nb gr x → x.length ≤ G)
include t

include gap in
lemma Good.tile [Finite α] (m : ℕ) : ∃ c, gr c = true ∧ [c] ∈ Fa σ a ∧ (it σ m [c]).map τ ∈ T := by
  obtain ⟨L,hL⟩ := (Set.finite_range fun b => (it σ m [b]).length).bddAbove
  have hL (b : α) : (it σ m [b]).length ≤ L := hL ⟨b,rfl⟩
  obtain ⟨v,hv,l⟩ := t.long ((G+2)*L+1)
  obtain ⟨w,hw,rfl⟩ := t.sub v hv
  rw [length_map] at l
  obtain ⟨u,hu,i⟩ := fa_big h.st hw m
  rw [it_flat] at i
  rcases cover u i with rfl | ⟨b,-,q⟩ | ⟨b,v,c,s,p,q,hs,hp,rfl⟩
  · simp at l
  · have := q.length_le.trans (hL b)
    have : (G+2)*L = G*L+2*L := by ring
    omega
  · by_cases e : ∃ y ∈ v, gr y = true
    · obtain ⟨y,hy,gy⟩ := e
      have iv : v <:+: u := ((prefix_append v [c]).isInfix.trans (suffix_cons b _).isInfix).trans q
      refine ⟨y,gy,fa_inf ((one_infix hy).trans iv) hu,t.inf _ _ (IsInfix.map τ ?_) hv⟩
      exact (flat_infix (g := fun b => it σ m [b]) hy).trans ((prefix_append _ p).isInfix.trans (suffix_append s _).isInfix)
    · have nv : Nb gr v := fun y hy => by
        by_contra q; exact e ⟨y,hy,by simpa using q⟩
      have hv := gap v (fa_inf (((prefix_append v [c]).isInfix.trans
        (suffix_cons b _).isInfix).trans q) hu) nv
      have a1 := hs.length_le.trans (hL b)
      have a2 := hp.length_le.trans (hL c)
      have a3 := (flat_len (w := v) fun b _ => hL b).trans (Nat.mul_le_mul_right L hv)
      rw [length_append,length_append] at l
      have : (G+2)*L = G*L+2*L := by ring
      omega

include gap in
/-- A letter all of whose images lie in the minimal language, in a closed class. -/
theorem Good.letter [Finite α] : ∃ b, gr b = true ∧ [b] ∈ Fa σ a ∧ (∀ k, (it σ k [b]).map τ ∈ T) ∧
    ∀ e, gr e = true → e ∈ σ b → b ∈ σ e := by
  choose f gf of hf using h.tile t gap
  obtain ⟨c,hc⟩ := Finite.exists_infinite_fiber f
  have hc := Set.infinite_coe_iff.1 hc
  have big (k : ℕ) : ∃ m > k, f m = c := by
    obtain ⟨m,hm,l⟩ := hc.exists_gt k; exact ⟨m,l,hm⟩
  have gc : gr c = true := by obtain ⟨m,-,rfl⟩ := big 0; exact gf m
  have oc : [c] ∈ Fa σ a := by obtain ⟨m,-,rfl⟩ := big 0; exact of m
  let R (d : α) : Set α := {e | gr e = true ∧ e ∈ σ d}
  have sub {d e : α} (q : e ∈ R d) : R e ⊆ R d := fun y hy => ⟨hy.1,h.trans q.2 hy.2⟩
  obtain ⟨d,hd,mn⟩ := Set.exists_min_image (R c) (fun d => (R d).ncard) (Set.toFinite _) (by
    obtain ⟨e,he,ge⟩ := h.gg c gc; exact ⟨e,ge,he⟩)
  have same (e : α) (q : e ∈ R d) : R e = R d :=
    Set.eq_of_subset_of_ncard_le (sub q) (mn e (sub hd q)) (Set.toFinite _)
  obtain ⟨b,hb,gb⟩ := h.gg d hd.1
  have bd : b ∈ R d := ⟨gb,hb⟩
  refine ⟨b,gb,fa_inf (one_infix (by rw [it_one]; exact h.trans hd.2 hb)) (fa_im oc 1),
    fun k => ?_,fun e ge he => ?_⟩
  · obtain ⟨m,l,rfl⟩ := big k
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_lt l
    refine t.inf _ _ (IsInfix.map τ ?_) (hf (k+j+1))
    rw [show it σ (k+j+1) [f (k+j+1)] = it σ k (it σ (j+1) [f (k+j+1)]) by
      rw [← it_add,Nat.add_assoc]]
    exact it_infix (one_infix ((h.ltrs j _ b).2 (h.trans hd.2 hb)))
  · have q : e ∈ R d := by rw [← same b bd]; exact ⟨ge,he⟩
    have : b ∈ R e := by rw [same e q]; exact bd
    exact this.2

variable (gb : gr b = true) (hb : ∀ k, (it σ k [b]).map τ ∈ T)
include gb hb

lemma Good.late {v : List β} (hv : v ∈ T) (m : ℕ) : ∃ k ≥ m, v <:+: (it σ k [b]).map τ := by
  obtain ⟨N,hN⟩ := t.ret v hv
  obtain ⟨k,hk⟩ := h.unb b gb N
  refine ⟨max k m,le_max_right _ _,hN _ (hb _) ?_⟩
  rw [length_map]
  exact hk.trans (it_mono h.ne [b] (le_max_left k m))

/-- The minimal language is determined by the letter. -/
theorem Good.eq : T = {v | ∃ k, v <:+: (it σ k [b]).map τ} := by
  ext v; constructor
  · intro hv; obtain ⟨k,-,q⟩ := h.late t gb hb hv 0; exact ⟨k,q⟩
  · rintro ⟨k,q⟩; exact t.inf _ _ q (hb k)

omit t hb in
/-- Images of comparable length. -/
lemma Good.level (irr : ∀ e, gr e = true → e ∈ σ b → b ∈ σ e) (hn : 1 ≤ n) :
    ∃ m, (∀ e, gr e = true → e ∈ σ b → n ≤ (it σ m [e]).length) ∧
      ∀ e, gr e = true → e ∈ σ b → (it σ m [e]).length ≤ M*M*n := by
  classical
  have up {e e' : α} (q : e' ∈ σ e) (m : ℕ) : (it σ m [e']).length ≤ (it σ (m+1) [e]).length := by
    rw [it_succ,flatMap_singleton]; exact (it_infix (one_infix q)).length_le
  have ex : ∃ m, ∀ e, gr e = true → e ∈ σ b → n ≤ (it σ m [e]).length := by
    obtain ⟨m,hm⟩ := h.unb b gb n
    exact ⟨m+1,fun e ge he => hm.trans (up (irr e ge he) m)⟩
  have M1 := h.M1
  have MM : M ≤ M*M := Nat.le_mul_of_pos_left M M1
  have MN : M*M ≤ M*M*n := Nat.le_mul_of_pos_right _ hn
  refine ⟨Nat.find ex,Nat.find_spec ex,fun e ge he => ?_⟩
  rcases q : Nat.find ex with _ | _ | m
  · change 1 ≤ _; omega
  · rw [it_one]; have := h.ln e; omega
  · have := Nat.find_min ex (m := m+1) (by omega)
    push Not at this
    obtain ⟨e₀,g₀,h₀,l⟩ := this
    have := (up (h.trans (irr e₀ g₀ h₀) he) m).trans_lt l
    rw [it_succ',it_succ']
    have a1 := flat_len (w := (it σ m [e]).flatMap σ) fun b _ => h.ln b
    have a2 := flat_len (w := it σ m [e]) fun b _ => h.ln b
    calc _ ≤ _ := a1
      _ ≤ (it σ m [e]).length*M*M := Nat.mul_le_mul_right _ a2
      _ ≤ n*M*M := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this.le)
      _ = _ := by ring

include gap in
/-- Linear complexity. -/
theorem Good.count [Finite α] (ob : [b] ∈ Fa σ a) (irr : ∀ e, gr e = true → e ∈ σ b → b ∈ σ e) :
    ∃ K, ∀ n, 1 ≤ n → ∃ s : Finset (List β), s.card ≤ K*n ∧ ∀ v ∈ T, v.length = n → v ∈ s := by
  classical
  let Q := (finite_length_le α (G+2)).toFinset
  let D := M*M+C
  refine ⟨Q.card*((G+2)*D+1),fun n hn => ?_⟩
  obtain ⟨m,lo,hi⟩ := h.level gb irr hn
  refine ⟨(Q ×ˢ Finset.range ((G+2)*(D*n)+1)).image
    fun q => (((it σ m q.1).drop q.2).take n).map τ,?_,fun v hv l => ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_product,Finset.card_range,Nat.mul_assoc]
    refine Nat.mul_le_mul_left _ ?_
    rw [Nat.add_mul _ 1 n,Nat.mul_assoc (G+2) D n]; omega
  obtain ⟨k,km,q₀⟩ := h.late t gb hb hv m
  obtain ⟨w,hw,rfl⟩ := infix_map_iff.1 q₀
  clear q₀
  rw [length_map] at l
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le km
  rw [it_add,it_flat] at hw
  have cls (e : α) (he : e ∈ it σ j [b]) (ge : gr e = true) : e ∈ σ b := by
    cases j with
    | succ j => exact (h.ltrs j b e).1 he
    | zero =>
      obtain rfl := mem_singleton.1 he
      obtain ⟨c,hc,gc⟩ := h.gg e gb
      exact h.trans hc (irr c gc hc)
  have len (e : α) (he : e ∈ it σ j [b]) : (it σ m [e]).length ≤ D*n := by
    rw [show D*n = M*M*n+C*n from Nat.add_mul _ _ _]
    cases ge : gr e
    · have := h.bd e ge m
      have : C ≤ C*n := Nat.le_mul_of_pos_right _ hn
      omega
    · have := hi e ge (cls e he ge); omega
  have key : ∃ t, t <:+: it σ j [b] ∧ t.length ≤ G+2 ∧ w <:+: it σ m t := by
    rcases cover _ hw with rfl | ⟨c,hc,q⟩ | ⟨c,v,d,s,p,q,hs,hp,rfl⟩
    · simp at l; omega
    · exact ⟨[c],one_infix hc,by simp,q⟩
    · have iv : v <:+: it σ j [b] := ((prefix_append v [d]).isInfix.trans
        (suffix_cons c _).isInfix).trans q
      by_cases e : ∃ y ∈ v, gr y = true
      · obtain ⟨y,hy,gy⟩ := e
        have yb := iv.subset hy
        have i := (flat_infix (g := fun b => it σ m [b]) hy).trans
          ((prefix_append _ p).isInfix.trans (suffix_append s _).isInfix)
        have := lo y gy (cls y yb gy)
        exact ⟨[y],one_infix yb,by simp,by
          rw [← i.eq_of_length_le (by rw [l]; exact this)]⟩
      · have nv : Nb gr v := fun y hy => by
          by_contra q; exact e ⟨y,hy,by simpa using q⟩
        have hv := gap v (fa_inf iv (fa_im ob j)) nv
        refine ⟨c :: (v ++ [d]),q,by simp; omega,?_⟩
        rw [it_flat,flatMap_cons,flatMap_append,flatMap_singleton]
        obtain ⟨s',hs⟩ := hs
        obtain ⟨p',hp⟩ := hp
        exact ⟨s',p',by rw [← hs,← hp]; simp only [append_assoc]⟩
  obtain ⟨t',i,lt,z,r,e⟩ := key
  have total := (flat_len (g := fun b => it σ m [b]) fun e he => len e (i.subset he)).trans
    (Nat.mul_le_mul_right (D*n) lt)
  rw [← it_flat,← e,length_append,length_append] at total
  refine Finset.mem_image.2 ⟨(t',z.length),Finset.mem_product.2 ⟨by simpa [Q] using lt,
    Finset.mem_range.2 (by omega)⟩,?_⟩
  simp only [← e,append_assoc,drop_left,← l,take_left]

end Kol.Mor
