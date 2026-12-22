# relatives/odd-alphabet-complexity

`NOTE.md` proves that over an alphabet {a,b} of two odd letters the number p(n) of smooth words of length n satisfies p(n) ≥ C·n^{1+t} with an explicit t > log 2/log((a+b)/2). So p(n) grows strictly faster than n^ρ, ρ = log(a+b)/log((a+b)/2), the order conjectured by Cassaigne and Henry (arXiv:2603.10733v6, Conjecture 1.19, following Sing). Over {1,3}, where ρ = 2, p(n) ≥ n^{2.0025}/130 for every n ≥ 1.

Not claimed: the true exponent (over {1,3} the counts suggest about 2.029), any upper bound, or anything about {1,2} and other mixed alphabets, where the conjecture stays open. Over even alphabets the conjecture is a theorem of Cassaigne and Henry.

The proof uses one published inequality of Cassaigne and Henry (the lower half of their Proposition 3.12) and is otherwise self-contained.

`check.sh` (about 20 seconds, standard-library Python 3) verifies the length recursion on explicit words over six odd alphabets, compares a direct count of smooth words with the lower bounds for small n over four odd alphabets, and recomputes the table of exact counts for {1,3}. No step of the proof rests on it.
