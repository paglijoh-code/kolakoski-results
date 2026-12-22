# structure/three-predecessors

`NOTE.md` proves that for each n every long enough smooth word v has at most three predecessors of length n, that is, words u of length n with uv smooth, and at most three continuations. "Long enough" means length at least C·n^θ. The value θ = 1.26 is proved by hand; θ = 1.00027 uses a published computer-assisted bound on letter frequencies, and there C is not effective. The bound by three also holds for factors of K. For smooth words three is best possible.

Consequences: at most three words of length n share a follower set, and for smooth words all follower sets are different when the continuations are long enough. One-way communication for the question "does u followed by v belong to the language?" costs about log₂ p(n) bits without coins, at most 2 bits with public coins, and log₂ log₂ n + O(1) bits with private coins. The error bound holds for every input; the only randomness is in the coins.

Not claimed: anything about the density of K, its recurrence, or Dekking's conjecture.

`check.sh` (a few seconds, standard-library Python 3) compares the bound by three with a complete list of smooth words up to length 64 and with a prefix of K, and recomputes the acceptance probabilities and constants. No step of the proof rests on it.
