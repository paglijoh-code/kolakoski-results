# relatives/self-reader-control

`NOTE.md` constructs a word X over {5, 10, 15} that reads itself literally (the lengths of its maximal runs are the letters of X), with bounded powers and zero topological entropy. Every prefix limit and row limit of X has a measurable parity lock (a measurable eigenfunction for the eigenvalue −1), but almost every ergodic component has no parity marker, so the lock is nowhere continuous.

It is a **control example**: exact self-reading together with a measurable lock does not force a continuous lock. A rigidity proof for the Kolakoski sequence must use more, such as its two letters (forced run colours) or its polynomial complexity.

The phenomenon itself (measurable but not continuous eigenvalues in zero-entropy, linearly recurrent systems) is known (Bressaud–Durand–Maass; Durand–Frank–Maass), as are self-reading sequences with externally chosen letters (Boisson–Jamet–Marcovici; Akiyama–Jamet–Marcovici–Trân-Công). The new part is the literal self-reader.

`check.sh` (a few seconds; standard-library Python 3) reruns the finite checks of the construction.
