import UqHeight
import UqRun
import FxTab

/-!
# structure/unique-or-repeated, Theorem 3(c): no copy below height 7

`theorem_three_c`: λ_r = β_r = 0 for r ≤ 6. It rests on a run of compiled code (`Pg.run_test`): no word
between two sites of a tile of height at most 6 with equal letters fixes a string of 27 digits.
-/

namespace Kol.Uq
open List hiding cons
open MeasureTheory
open Set hiding prod
open TT Dk FG
open TZ hiding lt
open DZ.Ray (R)
open Kol.Fx (gw)

lemma exA_eq : ∀ (c : Bool) (w r : List Bool), Pg.exA c w r = r.reverse ++ E c w
  | _, [], r => by rw [Pg.exA]; simp
  | c, false::w, r => by rw [Pg.exA,exA_eq]; simp
  | c, true::w, r => by rw [Pg.exA,exA_eq]; simp

lemma evA_eq : ∀ (b : Bool) (w : List Bool), Pg.evA b w = (b ^^ w.length.bodd)
  | b, [] => by rw [Pg.evA]; simp
  | b, _::w => by rw [Pg.evA,evA_eq]; cases b <;> simp

lemma pgo_eq : ∀ (n : ℕ) (w : List Bool), Pg.go n w = Fxp.go n w
  | 0, _ => rfl
  | n+1, w => by
    rw [Pg.go,Fxp.go,pgo_eq n,pgo_eq n,exA_eq,exA_eq,evA_eq,Fx.ev_eq,Fx.ex_eq,Fx.ex_eq]; simp

lemma mem_ends {u w : List Bool} (h : u <:+ w) : u ∈ Pg.ends w := by
  induction w with
  | nil => rw [suffix_nil.1 h]; exact mem_singleton.2 rfl
  | cons a w ih =>
    rw [Pg.ends]
    rcases suffix_cons_iff.1 h with e | e
    · rw [e]; exact mem_cons_self
    · exact mem_cons_of_mem _ (ih e)

lemma mem_begs {u w : List Bool} (h : u <+: w) : u ∈ Pg.begs w := by
  induction w generalizing u with
  | nil => rw [prefix_nil.1 h]; exact mem_singleton.2 rfl
  | cons a w ih =>
    rw [Pg.begs]
    cases u with
    | nil => exact mem_cons_self
    | cons b u =>
      obtain ⟨rfl,k⟩ := cons_prefix_cons.1 h
      exact mem_cons_of_mem _ (mem_map_of_mem (ih k))

lemma mem_tiles (c : Bool) (ts : List Bool) : W c ts ∈ Pg.tiles ts.length := by
  induction ts using List.reverseRecOn with
  | nil => cases c <;> simp [W,Wf,Pg.tiles]
  | append_singleton ts b ih =>
    rw [W,Aer.W_snoc',length_append,length_singleton,Pg.tiles]
    refine mem_flatMap.2 ⟨_,ih,?_⟩
    rw [exA_eq,exA_eq]
    cases b <;> simp [W]

lemma Br.mono {h : ℕ} {w : List Bool} (g : Br h w) {k : ℕ} (hk : h ≤ k) : Br k w := by
  induction hk with
  | refl => exact g
  | step _ ih => exact ih.succ

/-- A word between two sites with equal letters of a tile of height at most 6 fixes no column. -/
theorem low_word {n : ℕ} (hn : 0 < n) {x : ℤ → Bool} {a : ℤ} (e : x a = x (a+n)) (b : Br 6 (wd x a (n+1)))
    (s : R) : gw (wd x a n) s ≠ s := by
  obtain ⟨c,ts,l,i⟩ := b
  obtain ⟨t,p,q⟩ := infix_iff_prefix_suffix.1 i
  refine Fx.nofix_col (n := 27) ((Fx.nofix_iff _ _).2 ?_) s
  rw [← pgo_eq]
  have m : wd x a n ∈ Pg.cand 6 := by
    refine mem_eraseDups.2 (mem_map.2 ⟨wd x a (n+1),mem_filter.2 ⟨mem_flatMap.2 ⟨W c ts,l ▸ mem_tiles c ts,
      mem_flatMap.2 ⟨t,mem_ends q,mem_begs p⟩⟩,?_⟩,by rw [wd_succ]; exact dropLast_concat⟩)
    have h1 : (wd x a (n+1)).getLast? = some (x (a+n)) := by rw [wd_succ]; exact getLast?_concat
    have h2 : (wd x a (n+1)).head? = some (x a) := by
      rw [add_comm,wd_add,wd_one]; rfl
    rw [Pg.ok,h1,h2,e,length_wd]
    simp; omega
  simpa using all_eq_true.1 Pg.run_test _ m

/-- **Theorem 3(c)**, by compiled code: λ_r = β_r = 0 for r ≤ 6. -/
theorem theorem_three_c : ∀ r ≤ 6, lam r = 0 ∧ beta r = 0 := by
  have eq {w : Om} {j : ℤ} (h : w ∈ Cj j) : w.1 j = w.1 0 := by
    have := congrArg Prod.fst h
    have : zsh j w.1 0 = w.1 0 := this
    rwa [zsh_apply,zero_add] at this
  have a : Q (Jr 6) = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [ok_ae] with w o
    rintro ⟨j,j0,a,b,c⟩
    have t := tl_nonpos_th_pos 6 o.1
    rcases lt_or_gt_of_ne j0 with g | g
    · refine low_word (n := (-j).toNat) (by omega) ?_ (Br_cell 6 o.1 a (by push_cast; omega)) _ (Cj_fix_neg g c)
      rw [show j+((-j).toNat:ℤ) = 0 by omega]; exact eq c
    · refine low_word (n := j.toNat) (by omega) ?_ (Br_cell 6 o.1 t.1 (by push_cast; omega)) _ (Cj_fix g c)
      rw [show 0+(j.toNat:ℤ) = j by omega]; exact (eq c).symm
  have b : Q (Bt 6) = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 (ae_of_all _ ?_)
    rintro w ⟨j,⟨g,c,_⟩,b⟩
    refine low_word (n := j.toNat) (by omega) ?_ b _ (Cj_fix g c)
    rw [show 0+(j.toNat:ℤ) = j by omega]; exact (eq c).symm
  exact fun r hr => ⟨theorem_three_b.1 6 (step_null a) r hr,theorem_three_b.2 6 (step_null b) r hr⟩

end Kol.Uq
