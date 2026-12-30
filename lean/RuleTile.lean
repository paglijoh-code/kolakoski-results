import RuleGrp
import RuleRun
import CxSmooth
import KolakoskiCore.DZGrow
import KolakoskiCore.ChvatalCert

/-! rule-modulo-eight, Corollary 3: what the check of the tiles says about smooth words. -/
namespace Kol.Ru
open List
variable {n : ℕ} {a b : Tr} {f g : List Bool → List Bool} {u r : ℕ}

lemma stp_lt (u x) : stp u x < 8 := Nat.mod_lt _ (by norm_num)

lemma st_lt : ∀ (w : List Bool) {u : ℕ}, u < 8 → st u w < 8
  | [], _, h => h
  | x :: w, u, _ => st_lt w (stp_lt u x)

lemma stp_two (h : u < 8) (x) : stp u x%2 = u%2 := by
  unfold stp; cases x <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega

lemma st_two : ∀ (w : List Bool) {u : ℕ}, u < 8 → st u w%2 = u%2
  | [], _, _ => rfl
  | x :: w, u, h => (st_two w (stp_lt u x)).trans (stp_two h x)

lemma st_append (v w : List Bool) (u : ℕ) : st u (v++w) = st (st u v) w := by
  induction v generalizing u with
  | nil => rfl
  | cons x v ih => exact ih _

lemma row_append (v w : List Bool) (u : ℕ) : row u (v++w) = row u v+row (st u v) w := by
  induction v generalizing u with
  | nil => simp [row,st]
  | cons x v ih => simp only [cons_append,row,st,ih]; ring

lemma cnt_append (v w : List Bool) (r u : ℕ) :
    cnt r u (v++w) = cnt r u v+cnt r (st u v) w := by
  induction v generalizing u with
  | nil => simp [cnt,st]
  | cons x v ih => simp only [cons_append,cnt,st,ih]; ring

lemma cnt_le (r : ℕ) : ∀ (w : List Bool) (u : ℕ), cnt r u w ≤ w.length
  | [], _ => le_rfl
  | x :: w, u => by
    have := cnt_le r w (stp u x)
    simp only [cnt,length_cons]; split <;> omega

lemma row_eq : ∀ (w : List Bool) (u : ℕ), row u w = cnt 0 u w+65536*cnt 1 u w+65536^2*cnt 2 u w+
    65536^3*cnt 3 u w+65536^4*cnt 4 u w+65536^5*cnt 5 u w+65536^6*cnt 6 u w+65536^7*cnt 7 u w
  | [], _ => rfl
  | x :: w, u => by
    have h := stp_lt u x
    have e := row_eq w (stp u x)
    simp only [row,cnt,e]
    generalize stp u x = v at h ⊢
    interval_cases v <;> norm_num <;> ring

lemma digit (w : List Bool) (h : w.length < 65536) (u : ℕ) (hr : r < 8) :
    row u w/65536^r%65536 = cnt r u w := by
  rw [row_eq]
  have c0 := cnt_le 0 w u
  have c1 := cnt_le 1 w u
  have c2 := cnt_le 2 w u
  have c3 := cnt_le 3 w u
  have c4 := cnt_le 4 w u
  have c5 := cnt_le 5 w u
  have c6 := cnt_le 6 w u
  have c7 := cnt_le 7 w u
  interval_cases r <;> norm_num <;> omega

lemma ent_get (w : List Bool) (h : u < 8) : (ent w).getD u (0,0) = (row u w,st u w) := by
  simp [ent,List.getD,h]

lemma ent_append (v w : List Bool) : ent (v++w) = comb (ent v) (ent w) := by
  rw [comb,show ent v = (range 8).map fun u => (row u v,st u v) from rfl,map_map]
  conv_lhs => rw [ent]
  refine map_congr_left fun u hu => ?_
  have := ent_get w (st_lt v (List.mem_range.1 hu))
  simp only [Function.comp]
  rw [this,row_append,st_append]

/-- The tree a of height n holds the data of the words f(s), s of length n. -/
def Rep : ℕ → Tr → (List Bool → List Bool) → Prop
  | 0, .lf l e, f => l = (f []).length ∧ e = ent (f [])
  | n+1, .nd a b, f => Rep n a (fun s => f (false :: s)) ∧ Rep n b (fun s => f (true :: s))
  | _, _, _ => False

lemma rep_both : ∀ (n : ℕ) {a b f g}, Rep n a f → Rep n b g →
    Rep n (both a b) fun s => f s++g s
  | 0, .lf _ _, .lf _ _, _, _, h, k => ⟨by rw [h.1,k.1,length_append],by rw [h.2,k.2,ent_append]⟩
  | n+1, .nd _ _, .nd _ _, _, _, h, k => ⟨rep_both n h.1 k.1,rep_both n h.2 k.2⟩

lemma rep_perm : ∀ (n : ℕ) {a f} (c : Bool), Rep n a f → Rep n (perm n c a) fun s => f (Bf [c] s)
  | 0, .lf _ _, _, _, h => h
  | n+1, .nd _ _, _, false, h => ⟨rep_perm n false h.2,rep_perm n true h.1⟩
  | n+1, .nd a b, f, true, h => by
    have e (t : Bool) (s : List Bool) : Bf [true] (t :: s) = (!t) :: Bf [t] (Bf [t] s) := by
      rw [← Bf_append]; cases t <;> rfl
    refine ⟨?_,?_⟩
    · simp only [e]; exact rep_perm n false (rep_perm n false h.2)
    · simp only [e]; exact rep_perm n true (rep_perm n true h.1)

lemma rep_tree : ∀ n : ℕ, Rep n (tree n).1 (W false) ∧ Rep n (tree n).2 (W true)
  | 0 => ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
  | n+1 => by
    obtain ⟨h,k⟩ := rep_tree n
    refine ⟨⟨h,k⟩,?_,?_⟩
    · have := rep_both n h (rep_perm n false h)
      simpa only [W,Kol.Ch.Wf_single_cons,ite_true] using this
    · have := rep_both n k (rep_perm n true k)
      simpa only [W,Kol.Ch.Wf_single_cons,ite_true] using this

lemma rep_sub : ∀ (p : List Bool) {n a f}, Rep (n+p.length) a f → Rep n (sub a p) fun s => f (p++s)
  | [], _, a, _, h => by cases a <;> exact h
  | false :: p, _, .nd _ _, _, h => rep_sub p h.1
  | true :: p, _, .nd _ _, _, h => rep_sub p h.2

lemma rep_ok {K M : ℕ} : ∀ (n : ℕ) {a f}, Rep n a f → oka K M a = true →
    ∀ s : List Bool, s.length = n → okl K M (f s).length (ent (f s)) = true
  | 0, .lf _ _, _, h, k, [], _ => by rw [← h.1,← h.2]; exact k
  | n+1, .nd _ _, _, h, k, false :: s, e =>
    rep_ok n h.1 ((Bool.and_eq_true _ _).mp k).1 s (by simpa using e)
  | n+1, .nd _ _, _, h, k, true :: s, e =>
    rep_ok n h.2 ((Bool.and_eq_true _ _).mp k).2 s (by simpa using e)

lemma ok_spec {K M : ℕ} {w : List Bool} (h : okl K M w.length (ent w) = true)
    (l : w.length < 65536) (hu : u < 8) (hr : r < 8) (e : r%2 = u%2) :
    w.length+K ≤ 88*cnt r u w+M := by
  have := List.all_eq_true.1 (List.all_eq_true.1 h u (List.mem_range.2 hu)) r (List.mem_range.2 hr)
  rw [ent_get w hu,digit w l u hr,Bool.or_eq_true] at this
  rcases this with a | a
  · have := eq_of_beq a; omega
  · exact Nat.le_of_ble_eq_true a

lemma E_two (b : Bool) (w : List Bool) : (E b w).length ≤ 2*w.length := by
  rw [length_E,valsum_eq]; have := List.count_le_length (a := true) (l := w); omega

lemma Wf_two : ∀ (ts w : List Bool), (Wf w ts).length ≤ 2^ts.length*w.length
  | [], w => by simp [Wf]
  | t :: ts, w => by
    have := Wf_two ts (E t w)
    have := Nat.mul_le_mul_left (2^ts.length) (E_two t w)
    simp only [Wf,length_cons,pow_succ]; nlinarith

lemma tile_len (c : Bool) {ts : List Bool} (h : ts.length = 12) : (W c ts).length < 65536 := by
  have := Wf_two ts [c]
  rw [h] at this; simp only [W]; norm_num at this; omega

/-- A tile of a letter 1 with 12 rows. -/
theorem tile_one {ts : List Bool} (h : ts.length = 12) (hu : u < 8) (hr : r < 8)
    (e : r%2 = u%2) : (W false ts).length ≤ 88*cnt r u (W false ts)+47 := by
  have R := (rep_tree 12).1
  have key (p s : List Bool) (hp : p.length = 3) (hs : s.length = 9)
      (k : oka 0 47 (sub (tree 12).1 p) = true) : okl 0 47 (W false (p++s)).length
        (ent (W false (p++s))) = true := rep_ok 9 (rep_sub p (hp ▸ R)) k s hs
  refine ok_spec (K := 0) ?_ (tile_len _ h) hu hr e
  obtain ⟨x,y,z,s,rfl⟩ : ∃ x y z s, ts = x :: y :: z :: s := by
    match ts, h with
    | x :: y :: z :: s, _ => exact ⟨x,y,z,s,rfl⟩
  have hs : s.length = 9 := by simpa using h
  refine key [x,y,z] s rfl hs ?_
  cases x <;> cases y <;> cases z
  exacts [one_111,one_112,one_121,one_122,one_211,one_212,one_221,one_222]

/-- A tile of a letter 2 with 12 rows. -/
theorem tile_two {ts : List Bool} (h : ts.length = 12) (hu : u < 8) (hr : r < 8)
    (e : r%2 = u%2) : (W true ts).length+95 ≤ 88*cnt r u (W true ts) := by
  have R := (rep_tree 12).2
  have key (p s : List Bool) (hp : p.length = 4) (hs : s.length = 8)
      (k : oka 95 0 (sub (tree 12).2 p) = true) : okl 95 0 (W true (p++s)).length
        (ent (W true (p++s))) = true := rep_ok 8 (rep_sub p (hp ▸ R)) k s hs
  refine ok_spec (M := 0) ?_ (tile_len _ h) hu hr e
  obtain ⟨x,y,z,t,s,rfl⟩ : ∃ x y z t s, ts = x :: y :: z :: t :: s := by
    match ts, h with
    | x :: y :: z :: t :: s, _ => exact ⟨x,y,z,t,s,rfl⟩
  have hs : s.length = 8 := by simpa using h
  refine key [x,y,z,t] s rfl hs ?_
  cases x <;> cases y <;> cases z <;> cases t
  exacts [two_1111,two_1112,two_1121,two_1122,two_1211,two_1212,two_1221,two_1222,
    two_2111,two_2112,two_2121,two_2122,two_2211,two_2212,two_2221,two_2222]

lemma Wf_letter (c : Bool) (V ts : List Bool) : Wf (c :: V) ts = W c ts++Wf V (Bf [c] ts) :=
  Wf_append [c] V ts

/-- The bound for the top word V, with the constant A. -/
def Bd (r A : ℕ) (V : List Bool) : Prop := ∀ (ts : List Bool) (u : ℕ), ts.length = 12 → u < 8 →
  r%2 = u%2 → (Wf V ts).length ≤ 88*cnt r u (Wf V ts)+A

lemma Bd.one {A : ℕ} {V : List Bool} (hr : r < 8) (k : Bd r A V) : Bd r (A+47) (false :: V) := by
  intro ts u h hu e
  have a := tile_one h hu hr e
  have b := k (Bf [false] ts) _ (by rw [Bf_length,h]) (st_lt (W false ts) hu)
    (e.trans (st_two _ hu).symm)
  rw [Wf_letter,length_append,cnt_append]; omega

lemma Bd.two {V : List Bool} (hr : r < 8) (k : Bd r 94 V) : Bd r 0 (true :: V) := by
  intro ts u h hu e
  have a := tile_two h hu hr e
  have b := k (Bf [true] ts) _ (by rw [Bf_length,h]) (st_lt (W true ts) hu)
    (e.trans (st_two _ hu).symm)
  rw [Wf_letter,length_append,cnt_append]; omega

lemma Bd.nil : Bd r 0 [] := by
  intro ts u _ _ _; simp [Kol.Ch.Wf_nil]

lemma Bd.mono {A B : ℕ} {V : List Bool} (k : Bd r A V) (h : A ≤ B) : Bd r B V :=
  fun ts u a b c => (k ts u a b c).trans (by omega)

/-- A word of tiles whose top word has no three equal letters. -/
theorem tiles_bound (hr : r < 8) : ∀ V : List Bool, IG.NoTriple V → Bd r 94 V
  | [], _ => Bd.nil.mono (by omega)
  | true :: V, h => ((tiles_bound hr V (BC.noTriple_tail h)).two hr).mono (by omega)
  | [false], _ => (Bd.nil.one hr).mono (by omega)
  | false :: true :: V, h => (((tiles_bound hr V
      (BC.noTriple_tail (BC.noTriple_tail h))).two hr).one hr).mono (by omega)
  | [false,false], _ => (Bd.nil.one hr).one hr
  | false :: false :: true :: V, h => (((tiles_bound hr V
      (BC.noTriple_tail (BC.noTriple_tail (BC.noTriple_tail h)))).two hr).one hr).one hr
  | false :: false :: false :: V, h => absurd ⟨rfl,rfl⟩ h.1

/-- A smooth word is, up to short ends, a word of tiles with n rows. -/
theorem decomp : ∀ (n : ℕ) {w : List Bool}, DB.Smooth w → ∃ p V ts s, ts.length = n ∧
    DB.Smooth V ∧ w = p++Wf V ts++s ∧ p.length+2 ≤ 2*2^n ∧ s.length+2 ≤ 2*2^n
  | 0, w, h => ⟨[],w,[],[],rfl,h,by simp [Wf],by simp,by simp⟩
  | n+1, w, h => by
    obtain ⟨p,V,ts,s,l,hV,e,hp,hs⟩ := decomp n (DZ.smooth_Dw h)
    obtain ⟨b,p',s',hp',hs',e'⟩ := DZ.smooth_form h
    rw [e] at e'
    refine ⟨E b (p'++p),V,ts++[b ^^ (p'++p).length.bodd],
      E (b ^^ (p'++p++Wf V ts).length.bodd) (s++s'),by simp [l],hV,?_,?_,?_⟩
    · rw [e',Wf_snoc,← E_append,← E_append]; simp only [append_assoc]
    · have := E_two b (p'++p)
      rw [length_append] at this; rw [pow_succ]; omega
    · have := E_two (b ^^ (p'++p++Wf V ts).length.bodd) (s++s')
      simp only [length_append] at this ⊢; rw [pow_succ]; omega

/-- Every smooth word has almost |w|/88 sites with the residue r, if r has the right parity. -/
theorem smooth_count {w : List Bool} (h : DB.Smooth w) (hu : u < 8) (hr : r < 8)
    (e : r%2 = u%2) : w.length ≤ 88*cnt r u w+16500 := by
  obtain ⟨p,V,ts,s,l,hV,rfl,hp,hs⟩ := decomp 12 h
  have b := tiles_bound hr V (CX.smooth_nt V hV) ts _ l (st_lt p hu) (e.trans (st_two p hu).symm)
  norm_num at hp hs
  rw [length_append,length_append,cnt_append,cnt_append]; omega

end Kol.Ru
