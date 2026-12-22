`./check.sh` reruns everything (about 2 minutes; Python 3 with NumPy, a C compiler). Data: `data/` (rule lists), programs: `code/`, outputs: `expected/`.
`code/sturm_classes.py` proves the count of 8 classes of the 42 Sturmian rules (Proposition 5.1) from the output of `code/params.py`.
`python3 code/classes.py data/pc126_rules_words.txt data/sturm42_rules_words.txt` (about 12 s, standard library) proves the counts 55 and 63 (Theorem 5.3), together with the certificates of `code/wcert.py`; output in `expected/classes.txt`.
Full commands: `code/rgen N NW` enumerates the 7056 rules; `code/wcert.py -f data/pc_3a.txt` and `code/wcert.py R=6 -f data/pc_3b.txt` are the exact certificates (3b takes about 45 s);
`TCLS_ALL=1 python3 code/tcls.py LIST 300000 100000 24 OUTPREFIX` counts tail classes (needs `TG=<path to compiled tg.c>`).
