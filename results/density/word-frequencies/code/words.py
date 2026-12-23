"""words.py : words over {1,2}, derivative, depth, class (phase vector), Dekking's value.  Python 3, standard library.
The class of a word w of depth k is (a, c) with a = w^(k) in {'', '1', '2'} and c = (c_1, ..., c_k), where c_j is the letter that level j writes next
when the expansion of the host letter begins (NOTE.md, Lemma 5)."""
from fractions import Fraction as Fr


def runs(w):
    r, i = [], 0
    while i < len(w):
        j = i
        while j < len(w) and w[j] == w[i]:
            j += 1
        r.append(j-i)
        i = j
    return r


def der(w):
    """run lengths, first and last deleted if 1; None if a run is longer than 2"""
    r = runs(w)
    if any(x > 2 for x in r):
        return None
    if r and r[0] == 1:
        r = r[1:]
    if r and r[-1] == 1:
        r = r[:-1]
    return ''.join(map(str, r))


def smooth(w):
    while w:
        w = der(w)
        if w is None:
            return False
    return True


def smooth_words(L):
    """list S with S[n] = all smooth words of length n, 1 <= n <= L (every factor of a smooth word is smooth)"""
    S = [[], ['1', '2']]
    for _ in range(L-1):
        S.append([u+c for u in S[-1] for c in '12' if smooth(u+c)])
    return S


def comp(w):
    return w.translate(str.maketrans('12', '21'))


def chain(w):
    c = [w]
    while c[-1] not in ('', '1', '2'):
        c.append(der(c[-1]))
    return c


def depth(w):
    return len(chain(w))-1


def mu(w):
    """Dekking's value: (1/3^k) times 1 for w^(k) empty, 1/2 for w^(k) a letter"""
    c = chain(w)
    return (Fr(1) if c[-1] == '' else Fr(1, 2))/3**(len(c)-1)


def word_class(w):
    c = chain(w)
    k = len(c)-1
    o, ph = 0, [0]*k                      # w^(j) starts o letters (o <= 0) after the start of the image of the host letter
    for j in range(k, 0, -1):
        u, v = c[j], c[j-1]
        single = runs(v)[0] == 1
        o1 = o-1 if single else o         # number of the run holding the first run of v, counted from the host run
        ph[j-1] = int(v[0]) if o1 % 2 == 0 else 3-int(v[0])
        o = -sum(map(int, u[:-o] if o else ''))-single
    return c[-1], tuple(ph)
