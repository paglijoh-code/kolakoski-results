# returns/contact-set

`NOTE.md`: expand a letter 2 by run-length decoding n times, with free choices of colour, and let c_* be the limit of the least length divided by (3/2)^n. Whether c_* > 0 is open. The *contacts* are the choice sequences along which no packing of letters 2 does better than the root alone; every limit of length-minimising choices is one. The note excludes the natural self-similar candidate, shows that up to reflection every contact begins with 11211111, 11211112 or 11212111, bounds chains of contacts under the first returns, proves a lower bound for the measure of discounted contacts, and gives c_* < 0.4988177962. Whether there are finitely many contacts is open.

**Prior art.** A literature search found no earlier treatment of c_* over all choice sequences or of the contact set. The nearest published question is Dekking's, about the single sequence of choices that produces the Kolakoski sequence (quoted in arXiv:1012.5617).

## Checks

`./check.sh` (about one minute, under 1 GB; g++ with OpenMP, Python 3 with numpy) reruns all finite checks except the width-27 certificate. `./check.sh --full` adds that certificate, on which Theorem 4.1 depends (about five minutes on four cores, about 2 GB).
