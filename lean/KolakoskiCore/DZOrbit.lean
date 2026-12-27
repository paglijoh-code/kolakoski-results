import KolakoskiCore.DZNine
import KolakoskiCore.DZSeven

/-!
# dekking-zero-one §10.4: Theorem 9(iv)

A cycle (9.4) exists if and only if some ray has a finite `(σ, Υ)`-orbit.

* `Cut.key`: the key of a cut is the letter after it with the first letters of its orientation.
* `T7ii_of_finite`, `finite_of_T7iv`, `theorem9iv`.
-/

namespace Kol
namespace DZ
namespace Ray

open List TT TZ OM Set FG MeasureTheory Filter Topology

/-- The `(σ, Υ)`-orbit of `r`. -/
def OrbS (r : R) : Set R := {u | ∃ t, Orb r t u}

/-- The first `h` letters of `s`. -/
def pre (h : ℕ) (s : R) : List Bool := List.ofFn fun i : Fin h => s i

lemma pre_succ (h : ℕ) (s : R) : pre (h + 1) s = pre h s ++ [s h] := by
  rw [pre, List.ofFn_succ_last]; rfl

lemma pre_inj {h : ℕ} {s s' : R} (e : pre h s = pre h s') : ∀ i < h, s i = s' i := fun i hi =>
  congrFun (List.ofFn_injective e) ⟨i, hi⟩

lemma Cut.key {z : ℕ → ℤ → Bool} {s : R} (h : Cut z s) (n : ℕ) :
    St n (z n) ∧ Dz^[n] (z n) = z 0 ∧ kp n (z n) = pre n s := by
  induction n with
  | zero => exact ⟨trivial, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hq := h.lift n
    have hd := h.der n
    exact ⟨⟨hq.2.1, by rwa [hd]⟩, by rw [Function.iterate_succ_apply, hd, h2],
      by rw [kp, hd, h3, pre_succ, hq.2.2]⟩

/-- Keys are locally constant. -/
lemma key_nhds (n : ℕ) (y : ℤ → Bool) : ∀ᶠ y' in 𝓝 y,
    (St n y' ↔ St n y) ∧ kp n y' = kp n y ∧ Dz^[n] y' 0 = Dz^[n] y 0 := by
  have h0 : ∀ (y : ℤ → Bool) (i : ℤ), ∀ᶠ y' in 𝓝 y, y' i = y i := fun y i =>
    ((isOpen_discrete {y i}).preimage (continuous_apply (A := fun _ : ℤ => Bool) i)).mem_nhds rfl
  induction n generalizing y with
  | zero => filter_upwards [h0 y 0] with y' h; exact ⟨Iff.rfl, rfl, h⟩
  | succ n ih =>
    filter_upwards [h0 y 0, h0 y (0 - 1), continuous_Dz.continuousAt.eventually (ih (Dz y))]
      with y' h1 h2 h3
    refine ⟨?_, by rw [kp, kp, h1, h3.2.1], h3.2.2⟩
    rw [St, St, IsRS, IsRS, h1, h2, h3.1]

/-- The starts of row `j + h` in the descendant interval of a root come from cuts of row `j`. -/
lemma Em.start {b : ℕ → Bool} {x : ℕ → ℤ → Bool} (hE : Em b x) (j h : ℕ) :
    ∀ m : ℤ, 0 ≤ m → m ≤ (Wt b (j + h)).length → St h (zsh m (x (j + h))) →
      ∃ e : ℤ, 0 ≤ e ∧ e ≤ (Wt b j).length ∧ m = mv (fun k => x (j + k)) e h := by
  induction h with
  | zero => exact fun m h1 h2 _ => ⟨m, h1, h2, rfl⟩
  | succ h ih =>
    intro m h1 h2 hS
    have hN := hE.noTri (j + h)
    have hR := hE.rs0 (j + h)
    have hm := strictMono_rs hN hR
    have hS : St (h + 1) (zsh m (x (j + h + 1))) := hS
    obtain ⟨e', rfl⟩ := exists_rs_eq hN hR (by simpa using isRS_zsh.1 hS.1)
    have h2 : rs (x (j + h + 1)) e' ≤ (Wt b (j + h + 1)).length := h2
    rw [← Ray.Em.rs_len hE] at h2
    have h3 := hS.2
    rw [Dz_shift hN hR, hE.der] at h3
    obtain ⟨e, h4, h5, h6⟩ := ih e' (hm.le_iff_le.1 (by rwa [rs_zero])) (hm.le_iff_le.1 h2) h3
    exact ⟨e, h4, h5, by rw [h6]; rfl⟩

/-- **Theorem 9(iv), ⟸**: the keys of a deep centred row are letters with members of the orbit. -/
theorem T7ii_of_finite {r : R} (hr : (OrbS r).Finite) : T7ii := by
  classical
  obtain ⟨a₀, -, r', hr', h01⟩ := bounded_start r
  obtain ⟨z, hz⟩ := exists_tr r'
  obtain ⟨b, x, hE, hG⟩ := hz.root h01
  let S : Set (Bool × R) := univ ×ˢ OrbS r
  have hS : S.Finite := finite_univ.prod hr
  -- keys in the descendant interval
  have key : ∀ N h : ℕ, h ≤ N → ∀ m : ℤ, 0 ≤ m → m ≤ (Wt b N).length → St h (zsh m (x N)) →
      ∃ s ∈ S, (Dz^[h] (zsh m (x N)) 0, kp h (zsh m (x N))) = (s.1, pre h s.2) := by
    intro N h hh m h1 h2 hSt
    obtain ⟨j, rfl⟩ : ∃ j, N = j + h := ⟨N - h, by omega⟩
    obtain ⟨e, h3, h4, rfl⟩ := Ray.Em.start hE j h m h1 h2 hSt
    obtain ⟨ρ, h5, h6⟩ := (hG j e h3 h4).2
    have hC := (Ray.Em.cut hE j).mv e
    have he : (fun k => (fun k => x (j + k)) (k + 1) (mv (fun k => x (j + k)) e (k + 1))) = ρ := by
      funext k
      rw [← (h5.mem k).2.2, ← Rg_succ]
      change _ = zsh _ _ 0
      rw [zsh_apply, zero_add]
    rw [he] at hC
    obtain ⟨-, k1, k2⟩ := hC.key h
    refine ⟨(x j e, ρ), ⟨mem_univ _, _, hr'.trans h6⟩, ?_⟩
    change (Dz^[h] (Mv (fun k => x (j + k)) e h) 0, kp h (Mv (fun k => x (j + k)) e h)) = _
    rw [k1, k2, Mv_zero, zsh_apply, zero_add]; rfl
  -- a limit of centred rows
  let G : ℕ → ℤ → Set (ℤ → Bool) := fun h a => {y | St h (zsh a y) →
    ∃ s ∈ S, (Dz^[h] (zsh a y) 0, kp h (zsh a y)) = (s.1, pre h s.2)}
  have hGc : ∀ h a, IsClosed (G h a) := by
    intro h a
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro y hy
    filter_upwards [(continuous_zsh a).continuousAt.eventually (key_nhds h (zsh a y))] with y' h1
    intro hy'
    refine hy fun h2 => ?_
    obtain ⟨s, h3, h4⟩ := hy' (h1.1.2 h2)
    rw [h1.2.1, h1.2.2] at h4
    exact ⟨s, h3, h4⟩
  let F : ℕ → Set (ℤ → Bool) := fun n =>
    Xs ∩ ⋂ h ∈ {h : ℕ | h ≤ n}, ⋂ a ∈ {a : ℤ | -n ≤ a ∧ a ≤ n}, G h a
  have hFm : ∀ n y, y ∈ F n ↔ y ∈ Xs ∧ ∀ h ≤ n, ∀ a : ℤ, -n ≤ a ∧ a ≤ n → y ∈ G h a := by
    intro n y
    simp only [F, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  have hF : ∀ n, IsClosed (F n) := fun n => isClosed_Xs.inter <| isClosed_biInter fun h _ =>
    isClosed_biInter fun a _ => hGc h a
  have hFne : ∀ n, (F n).Nonempty := by
    intro n
    obtain ⟨i₀, hi₀, h3⟩ := exists_path_to b 7 (x := 3) (by have := len7 b; omega)
    obtain ⟨p, hp1, hp2⟩ := hi₀.extend
    have hm := margin (hp2 (7 + n)) (d := 7) (by norm_num) (by rw [hp1 7 le_rfl, h3])
      (by rw [hp1 7 le_rfl, h3]; exact len7 b) n le_rfl
    have hg := mg_ge n
    refine ⟨zsh (p (7 + n)) (x (7 + n)), (hFm _ _).2 ⟨(inv_all Xs_inv _ _).2 (hE.mem_Xs _),
      fun h hh a ha hSt => ?_⟩⟩
    rw [zsh_zsh] at hSt ⊢
    exact key (7 + n) h (by omega) _ (by omega) (by omega) hSt
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F
    (fun n y hy => (hFm _ _).2 ⟨hy.1, fun h hh a ha => ((hFm _ _).1 hy).2 h (by omega) a
      (by push_cast; omega)⟩) hFne (hF 0).isCompact hF
  have hy' := fun n => (hFm _ _).1 (Set.mem_iInter.1 hy n)
  refine ⟨S.ncard, fun N => ⟨N, le_rfl, y, (hy' 0).1, fun h _ => ?_⟩⟩
  have hsub : K h y ⊆ (fun s : Bool × R => (s.1, pre h s.2)) '' S := by
    rintro _ ⟨a, hSt, rfl⟩
    obtain ⟨s, h1, h2⟩ := (hy' (h + a.natAbs)).2 h (by omega) a (by omega) hSt
    exact ⟨s, h1, h2.symm⟩
  exact (ncard_le_ncard hsub (hS.image _)).trans (ncard_image_le hS)

/-- A set of rays with boundedly many prefixes of arbitrarily large lengths is finite. -/
lemma finite_of_pre {A : Set R} {C : ℕ}
    (H : ∀ H₀, ∃ h ≥ H₀, ∃ S : Set (Bool × List Bool), S.Finite ∧ S.ncard ≤ C ∧
      ∀ u ∈ A, (u 0, pre h (tl u)) ∈ S) : A.Finite := by
  classical
  by_contra hA
  obtain ⟨s, hs, hc⟩ := Set.Infinite.exists_subset_card_eq hA (C + 1)
  have hsep : ∀ u v : R, ∃ k, u ≠ v → u k ≠ v k := fun u v => by
    by_cases h : u = v
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨k, hk⟩ := Function.ne_iff.1 h; exact ⟨k, fun _ => hk⟩
  choose f hf using hsep
  obtain ⟨h, hh, S, hSf, hSc, hS⟩ := H ((s ×ˢ s).sup fun p => f p.1 p.2)
  have hinj : Set.InjOn (fun u : R => (u 0, pre h (tl u))) (s : Set R) := by
    intro u hu v hv e
    by_contra hne
    have h1 := Finset.le_sup (f := fun p : R × R => f p.1 p.2) (Finset.mem_product (p := (u, v)).2 ⟨hu, hv⟩)
    have e1 := congrArg Prod.fst e
    have e2 := pre_inj (congrArg Prod.snd e)
    refine hf u v hne ?_
    rcases Nat.eq_zero_or_pos (f u v) with h0 | h0
    · rw [h0]; exact e1
    · have := e2 (f u v - 1) (by simp only at h1; omega)
      change u (f u v - 1 + 1) = v (f u v - 1 + 1) at this
      rwa [Nat.sub_add_cancel h0] at this
  have h2 := ncard_le_ncard (s := (fun u : R => (u 0, pre h (tl u))) '' s)
    (by rintro _ ⟨u, hu, rfl⟩; exact hS u (hs hu)) hSf
  rw [hinj.ncard_image, Set.ncard_coe_finset, hc] at h2
  omega

/-- The points of a minimal subshift have the same keys. -/
lemma K_minimal {Z : Set (ℤ → Bool)} (hZ : MinSub Z) {x y : ℤ → Bool} (hx : x ∈ Z) (hy : y ∈ Z)
    (n : ℕ) : K n x ⊆ K n y := by
  rintro _ ⟨a, hS, rfl⟩
  obtain ⟨M, hM⟩ := exists_cylinder (key_nhds n (zsh a x))
  obtain ⟨c, hc⟩ := hZ.occurs (wd_mem_Lg ((inv_all hZ.inv a x).2 hx) (-M) (2 * M)) hy
  rw [length_wd] at hc
  have h1 := hM (show wd (zsh (c + M) y) (-M) (2 * M) = _ by
    rw [wd_zsh, show -(M : ℤ) + (c + M) = c by ring]; exact hc)
  exact ⟨c + M, h1.1.2 hS, by rw [h1.2.1, h1.2.2]⟩

/-- **Theorem 9(iv), ⟹.** -/
theorem finite_of_T7iv (H : T7iv) : ∃ r, (OrbS r).Finite := by
  obtain ⟨Z, p, hp, hZ, hLR, -, hT⟩ := H
  obtain ⟨x₀, hx₀⟩ := hZ.ne
  obtain ⟨C, hC⟩ := (hLR.anti (Set.singleton_subset_iff.2 hx₀)).keys_le (Z.2.sub hx₀)
  obtain ⟨z, r, hz, hzZ⟩ := exists_chain (cyc Z p hp hT)
  have hlev : ∀ k, z (p * k) ∈ Z.1 := fun k => by
    have := hzZ (p * k)
    change _ ∈ (T^[(p - 1) * (p * k)] Z).1 at this
    rwa [show (p - 1) * (p * k) = (p - 1) * k * p by ring, T_mul hT] at this
  refine ⟨r, (Set.Finite.biUnion (Finset.range p).finite_toSet
    (t := fun i => {u | ∃ t, t % p = i ∧ Orb r t u}) fun i hi => ?_).subset ?_⟩
  · have hi : i < p := Finset.mem_range.1 hi
    refine finite_of_pre (C := C) fun H₀ => ⟨p * H₀ + (p - i), ?_, K (p * H₀ + (p - i)) x₀,
      finite_K _ _, hC _, ?_⟩
    · have := Nat.le_mul_of_pos_left H₀ (show 0 < p by omega); omega
    · rintro u ⟨t, ht, hu⟩
      obtain ⟨m, hm⟩ := hz.orb hu
      set h := p * H₀ + (p - i) with hh
      obtain ⟨h1, h2, h3⟩ := hm.cut.key h
      have e : h + t = p * (t / p + H₀ + 1) := by
        have := Nat.div_add_mod t p
        rw [mul_add, mul_add, mul_one]; omega
      refine K_minimal hZ (hlev (t / p + H₀ + 1)) hx₀ h ⟨m h, ?_, ?_⟩
      · rw [← e]; exact h1
      · rw [← e]
        change _ = (Dz^[h] ((fun j => zsh (m j) (z (j + t))) h) 0, _)
        rw [h2, (hm.mem 0).2.2]; exact Prod.ext rfl h3.symm
  · rintro u ⟨t, hu⟩
    exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.mod_lt t hp))) ⟨t, rfl, hu⟩

/-- **Theorem 9(iv).** A finite cycle (9.4) exists (equivalently, `X` contains an LR point) if and
only if some ray has a finite `(σ, Υ)`-orbit. -/
theorem theorem9iv : (T7iii ↔ ∃ r, (OrbS r).Finite) ∧ (T7i ↔ ∃ r, (OrbS r).Finite) := by
  have h : T7iv ↔ ∃ r, (OrbS r).Finite :=
    ⟨finite_of_T7iv, fun ⟨_, hr⟩ => (theorem7.out 2 4).1 (T7ii_of_finite hr)⟩
  exact ⟨(theorem7.out 3 4).trans h, (theorem7.out 1 4).trans h⟩

end Ray
end DZ
end Kol
