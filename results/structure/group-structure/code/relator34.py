# Computation 6.6 (Section 6.3): an explicit relator of length 34 of G in A, B (a = A^-1, b = B^-1)
# that is not a consequence of the relation s^2 = 1, i.e. is nontrivial in P = C2 * Z.
# Triviality in G is proved by an exact section test: the set of freely reduced section
# words reachable from w is finite and every word in it fixes the root, so w acts trivially
# on every level (induction on the level). Also checked on the level actions for n <= 14.
import numpy as np
INV = {'A':'a','a':'A','B':'b','b':'B'}
SEC = {'A':('A','B'), 'B':('AA','BB'), 'a':('b','a'), 'b':('bb','aa')}   # sections at input bit 0, 1
RELS = ["AbABAbaBBAbaBAbABabaBaBabbABabaBAb",
        "aBAbbaBAbAbaBAbABabABBabABaBabABab",
        "AbAbABBabABAbAbABabaBAbbaBaBabaBaB"]
def red(w):
    st = []
    for c in w:
        if st and st[-1] == INV[c]: st.pop()
        else: st.append(c)
    return ''.join(st)
def section(w, p):            # w acts right to left; every letter flips the root
    c, out = p, []
    for ch in reversed(w):
        out.append(SEC[ch][c]); c ^= 1
    return red(''.join(reversed(out)))
def exact_trivial(w):
    w = red(w); seen = {w}; todo = [w] if w else []
    while todo:
        u = todo.pop()
        if len(u) % 2: return False, len(seen)
        for p in (0, 1):
            v = section(u, p)
            if v and v not in seen:
                seen.add(v); todo.append(v)
    return True, len(seen)
def p_normal_form(w):         # C2 * Z on s, x: A = s x, B = s x^2, a = x^-1 s, b = x^-2 s
    e = [0]                   # x^e0 s x^e1 s ... ; s^2 = 1 cancels
    def ms():
        if len(e) > 1 and e[-1] == 0: e.pop()
        else: e.append(0)
    for c in w:
        if c == 'A': ms(); e[-1] += 1
        elif c == 'B': ms(); e[-1] += 2
        elif c == 'a': e[-1] -= 1; ms()
        else: e[-1] -= 2; ms()
    return e
def level(n):
    A = B = np.array([0])
    for _ in range(n):
        a = len(A)
        A, B = np.r_[a+A, B], np.r_[a+A[A], B[B]]
    return A, B
for w in RELS:
    assert len(w) == 34 and red(w) == w
    ok, nwords = exact_trivial(w)
    nf = p_normal_form(w)
    for n in range(1, 15):
        A, B = level(n); Ai = np.argsort(A); Bi = np.argsort(B)
        g = {'A': A, 'B': B, 'a': Ai, 'b': Bi}
        r = np.arange(2**n)
        for c in w: r = r[g[c]]
        assert (r == np.arange(2**n)).all()
    print(w, "trivial in G:", ok, "(section closure %d words);" % nwords,
          "normal form in C2*Z:", nf, "nontrivial:", nf != [0])
