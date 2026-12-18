#!/usr/bin/env python3
"""tcls.py: tail-equivalence classes of rule fixed points.

x ~ y  iff  x_n = y_{n+c} for all n >= n0 (some c, n0), or the same with y replaced by its complement.
Method:
  1. bin/tg scan N A L: min-hash of the set of length-L factors of x[A..N] and of its complement. A tail-equivalent
     pair has the same unordered pair {mh(x), mh(xbar)} unless a factor near an edge of the window is the minimum,
     so this only proposes candidates (it can split a class, never merge one).
  2. Inside each candidate group, every member is compared with the class representatives found so far: the
     window x[A+1000 .. A+1200] is searched in y (and y-bar); for each occurrence p the shift c = p - (A+1000) is
     accepted if x[A .. N-|c|] equals the shifted y on all >= 1e5 letters. n0 = first index after which they agree.
With TCLS_ALL=1 every rule is compared with every class representative (exhaustive; small sets only).
Usage: tcls.py rules.txt N A L out_prefix     (rules: 'tag w01 w02 w11 w12 [dtab]')
Writes out_prefix.cls: tag class_id rep relation(comp/shift/from) and prints a summary.
"""
import sys, os, subprocess, collections, re
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
TG = os.environ.get('TG', os.path.join(HERE, 'tg'))
import tempfile
SCR = os.environ.get('TCLS_SCRATCH') or tempfile.mkdtemp()
os.makedirs(SCR, exist_ok=True)


def tagkey(t):
    m = re.match(r'[A-Za-z]+(\d+)', t)
    return (0, int(m.group(1)), t) if m else (1, 0, t)


def main():
    path, N, A, L, outp = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
    lines = {}
    for l in open(path):
        f = l.split()
        if not f or f[0].startswith('#'):
            continue
        if len(f) >= 5:
            lines[f[0]] = ' '.join(f[:6] if len(f) >= 6 and f[5].isdigit() else f[:5])
        else:  # 'tag a,b/c,d'
            a, b = f[1].split('/'); w = a.split(',') + b.split(',')
            lines[f[0]] = f"{f[0]} {' '.join(w)}"
    inp = '\n'.join(lines.values()) + '\n'
    res = subprocess.run([TG, 'scan', str(N), str(A), str(L)], input=inp, capture_output=True, text=True).stdout
    info, groups = {}, collections.defaultdict(list)
    for l in res.splitlines():
        f = l.split()
        if f[5] == 'INVALID':
            info[f[0]] = 'INVALID'; continue
        mh = re.search(r'mh=(\w+),(\w+)', l)
        key = tuple(sorted((mh.group(1), mh.group(2))))
        if os.environ.get('TCLS_ALL'):
            key = 'all'
        elif os.environ.get('TCLS_KEY') == 'dens':  # cross-check grouping: symmetric density of 2s to 3 decimals
            d2 = float(re.search(r'd2=([0-9.]+)', l).group(1)); key = round(min(d2, 1 - d2), 3)
        info[f[0]] = l
        groups[key].append(f[0])
    cls = {}  # tag -> (rep, comp, c, n0)
    W0 = A + 1000

    def load(t):
        fn = os.path.join(SCR, t + '.bin')
        subprocess.run([TG, 'dump', str(N), fn], input=lines[t] + '\n', text=True, check=True)
        x = np.frombuffer(open(fn, 'rb').read(), dtype=np.uint8).copy(); os.remove(fn)
        return x

    D = 5000  # admissible shifts |c| <= D; nearest shifts tried first

    def rel(x, y):
        xb = x.tobytes(); win = xb[W0:W0 + 200]
        for comp in (0, 1):
            yy = (3 - y) if comp else y
            yb = yy.tobytes(); cands = []
            p = yb.find(win, max(0, W0 - D), W0 + D + 200)
            while p >= 0:
                cands.append(p - W0); p = yb.find(win, p + 1, W0 + D + 200)
            for c in sorted(cands, key=abs)[:400]:
                lo, hi = A, N - max(c, 0)
                if np.array_equal(x[lo:hi], yy[lo + c:hi + c]):
                    m = max(0, -c)
                    mism = np.nonzero(x[m:lo] != yy[m + c:lo + c])[0]
                    n0 = (m + mism[-1] + 2) if len(mism) else m + 1
                    return comp, c, n0
        return None

    for key, mem in groups.items():
        mem.sort(key=tagkey)
        if len(mem) == 1:
            cls[mem[0]] = (mem[0], 0, 0, 1); continue
        seqs = {}; reps = []
        for t in mem:
            seqs[t] = load(t)
            for r in reps:
                rr = rel(seqs[t], seqs[r])
                if rr:
                    cls[t] = (r,) + rr; break
            else:
                reps.append(t); cls[t] = (t, 0, 0, 1)
        del seqs
    # class ids, representative = smallest tag (K = T1233 wins whenever present, as the smallest valid id in its class)
    byrep = collections.defaultdict(list)
    for t, v in cls.items():
        byrep[v[0]].append(t)
    reps = sorted(byrep, key=tagkey)
    with open(outp + '.cls', 'w') as fo:
        fo.write(f"# tail classes of {path}: N={N} A={A} L={L}; relation: x_n = (comp? bar:) rep_(n+c) for n >= from\n")
        for i, r in enumerate(reps):
            for t in sorted(byrep[r], key=tagkey):
                _, comp, c, n0 = cls[t]
                fo.write(f"{t} C{i} {r} {'bar' if comp else 'id'} c={c} from={n0}\n")
        for t, v in info.items():
            if v == 'INVALID':
                fo.write(f"{t} INVALID\n")
    nval = len(cls)
    sizes = collections.Counter(len(v) for v in byrep.values())
    print(f"{path}: rules {len(lines)}, valid {nval}, tail classes {len(reps)}; class sizes {dict(sorted(sizes.items()))}; "
          f"candidate groups {len(groups)}")


main()
