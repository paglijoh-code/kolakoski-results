#!/usr/bin/env python3
"""Corollary 8.1, controls.  {1,8k}: the 24-symbol table of relatives/mixed-alphabets (u = tau(v), v = sigma(u)).
The phase at a symbol is the sequence of the first letters below it.  sigma(t) is w^k or w and tau(t) is sigma(t)
read backwards, so the first letters do not depend on k.  Capitals stand for b = 8k, small letters for 1."""
W = dict(t.split(":") for t in """A:abcdabcd B:fghijkle C:CACACACA D:BGBGBGBG E:HIHIHIHI F:JDJDJDJD G:ACACACAC
 H:GBGBGBGB I:efghijkl J:bcdabcda a:A b:e c:B d:a e:C f:d g:D h:m i:E j:n k:F l:f m:b n:c""".split())


def phase(t, down):                      # down = 0: t in u, next map sigma; down = 1: t in v, next map tau
    out = []
    for i in range(48 * 48):
        t = W[t][0] if (down + i) % 2 == 0 else W[t][-1]
        out.append(t.isupper())
    return out


for name, down in (("u", 0), ("v", 1)):
    P = {t: phase(t, down) for t in W}
    first = {}
    for s in W:
        for t in W:
            if s < t and s.isupper() == t.isupper():
                d = next((i + 1 for i, (p, q) in enumerate(zip(P[s], P[t])) if p != q), None)
                first[d] = first.get(d, 0) + 1
    print(f"rows of type {name}: pairs of symbols with the same letter, by the place of the first difference of their phases:",
          ", ".join(f"{d}: {first[d]}" for d in sorted(first, key=lambda d: d or 0)))
