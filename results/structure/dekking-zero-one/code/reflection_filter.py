"""Theorem 31(c) data (Appendix F): histories of Delta^m-periodic points that a
reflection maps to a nontrivial shift of themselves.

A history is a cyclic list of pairs (c_k, o_k), k mod m, with c_k in {1, 2} and
0 <= o_k < c_{k+1}: z_k(0) = c_k and z_k = S^{o_k} E_{c_k - 1} z_{k+1}.
The site reflection R sends (c_k, o_k) to (c_k, c_{k+1} - 1 - o_k); when every
offset is 0 the cut reflection R' sends (c_k, 0) to (3 - c_k, 0).
For each m we count the histories of least period m, up to rotation, whose
image under R or R' is their rotation by some k with 0 < k < m, and list the k.
Exact enumeration; standard library only; deterministic.
"""
import itertools
import sys


def histories(m):
    for cs in itertools.product((1, 2), repeat=m):
        for offs in itertools.product(*[range(cs[(k + 1) % m]) for k in range(m)]):
            yield tuple(zip(cs, offs))


def rot(h, k):
    return h[k:] + h[:k]


def canon(h):
    return min(rot(h, k) for k in range(len(h)))


def primitive(h):
    return all(rot(h, k) != h for k in range(1, len(h)))


def site_reflection(h):
    m = len(h)
    return tuple((h[k][0], h[(k + 1) % m][0] - 1 - h[k][1]) for k in range(m))


def cut_reflection(h):
    if any(o for _, o in h):
        return None
    return tuple((3 - c, 0) for c, _ in h)


def main(mmax):
    print("m  histories(least period m, up to rotation)  reflection-shift hits  shifts k")
    for m in range(2, mmax + 1):
        seen = set()
        hits = []
        for h in histories(m):
            c = canon(h)
            if c in seen or not primitive(c):
                continue
            seen.add(c)
            for name, f in (("site", site_reflection), ("cut", cut_reflection)):
                r = f(c)
                if r is None:
                    continue
                ks = [k for k in range(1, m) if rot(c, k) == r]
                if ks:
                    hits.append((c, name, ks))
        shifts = sorted({k for _, _, ks in hits for k in ks})
        # Theorem 31(c): 2k = 0 mod m for every hit
        assert all((2 * k) % m == 0 for _, _, ks in hits for k in ks)
        print(f"{m}  {len(seen)}  {len(hits)}  {shifts}")
        if m <= 4:
            for c, name, ks in hits:
                print(f"   {c} {name} k={ks}")
    print("all shifts satisfy 2k = 0 (mod m)")


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 8)
