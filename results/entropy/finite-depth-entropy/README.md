# entropy/finite-depth-entropy

Let X_h be the shift of the two-sided words over {1,2} that can be replaced by their run-length sequence h times without leaving {1,2}, and H_h its topological entropy. These shifts of finite type decrease to the smooth hull, whose entropy is 0. `NOTE.md` proves:
- **Theorem A.** (3/2)^h H_h is strictly increasing. The gap (3/2)H_{h+1} − H_h is exactly the relative entropy rate between the law of maximal entropy of X_h and the law of the run lengths read from a run start under the law of maximal entropy of X_{h+1}.
- **Theorem B.** In every window h ≤ i ≤ 2.585h + 2 some gap is at least 7·10⁻⁷e^{−7.02i}.
- **Theorems C and D.** Doubly exponential lower bounds for the gap at every depth.
- **Proposition 9.** One statement about closed walks in a finite graph would give an exponential bound at every depth. It is open.

**Control.** Over {2,4} the normalised entropy is constant from depth 2 on, so Theorems A–D fail there; the note names the lines that fail.

**Known before.** The weak inequality is immediate, the thermodynamic method is standard, the shifts are known to be of finite type (Fédou–Fici) and the phase graph is known to be connected (Shen).

**Not claimed.** Nothing follows for the Kolakoski sequence K, its density, or the invariant laws of the smooth hull.

**Status.** Proved. Theorems A–C and Proposition 9 were checked by two independent readers, one part each; a third read the whole text blind, including Theorem D, and reran the programs. The repairs are built in. Parts of Theorems C and D that are marked in the note use a published computer-assisted frequency bound.

`check.sh` (Python 3 with NumPy, under a minute) runs three programs: `entropies.py` (Theorem A directly from forbidden words, the entropies for h ≤ 11, the control {2,4}), `walks.py` (Proposition 5, Lemma 6, Theorems B and C on sampled walks) and `diameter.py` (Lemma 7). No proof rests on them.

Companions: `structure/smooth-hull` (invariant measures of the hull itself), `structure/group-structure` (the group of the phase maps and its diameter bounds), `density/tile-theorem` (the frequency bound used in Theorems C and D).
