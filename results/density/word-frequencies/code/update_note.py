"""update_note.py [LOG] [--check] : rewrites the generated blocks of NOTE.md, the tables in expected/ and, with --check, the last part of expected/check.expected from the two certificate lists.
With LOG (output lines of the longer run: "word rows sign ... | d=.. num=.. live=.. longest=.. maxB=.. CERTIFIED") it first rebuilds expected/cert_d24.txt;
lines of the reduced list that LOG does not contain yet are kept from the list with 20 levels."""
import os
import re
import subprocess
import sys

root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
os.chdir(root)
HEAD = open('expected/cert_d20.txt').readline()
read = lambda f: [x.split() for x in open(f) if x[0] != '#']
if len(sys.argv) > 1 and sys.argv[1] != '--check':
    new, sec = {}, 0
    for line in open(sys.argv[1]):
        if line.strip().endswith('CERTIFIED'):
            f = dict(re.findall(r'(\w+)=([\d.]+)', line.split('|')[1]))
            w, r, s = line.split()[:3]
            new[w, 'one' if r == '1' else 'several', s] = [w, r, s, f['d'], f['num'], f['live'], f['longest'], f['maxB']]
            sec += float(f['total'])
    out = [new.get((x[0], 'one' if x[1] == '1' else 'several', x[2]), x) for x in read('expected/cert_d20.txt')]
    open('expected/cert_d24.txt', 'w').write(HEAD+''.join(' '.join(x)+'\n' for x in out))
    print(sum(x[3] == '24' for x in out), 'of', len(out), 'lines with 24 levels;', round(sec), 'seconds in total')
span = lambda v: f'{min(v):,}' if len(v) == 1 else f'{min(v):,} to {max(v):,}'
tab, par = {}, {}
for d in ('20', '24'):
    for opt, name in (([], 'table'), (['--classes'], 'classes'), (['--parity'], 'parity')):
        t = subprocess.run([sys.executable, '-B', 'code/table.py', f'expected/cert_d{d}.txt']+opt, capture_output=True, text=True, check=True).stdout
        open(f'expected/{name}_d{d}.txt', 'w').write(t)
        if name == 'parity':
            par[d] = {tuple(map(int, x[:2])): x[2:] for x in (re.findall(r'[\d.]+', y) for y in t.split('\n')[1:-1])}
        if not opt:
            tab[d] = [re.findall(r'[\d.]+', x) for x in t.split('\n')[1:39]]
main = ['| lengths | smooth words | depth | K: distance, ppm | K: relative | every long smooth word: distance, ppm | relative | with the short list: K, relative | every, relative |', '|---:|---:|---:|---:|---:|---:|---:|---:|---:|']
for lo, hi in ((1, 1), (2, 2), (3, 3), (4, 5), (6, 6), (7, 10), (11, 16), (17, 25), (26, 38)):
    x, y = tab['24'][lo-1:hi], tab['20'][lo-1:hi]
    top = lambda z, i: max((r[i] for r in z), key=float)
    main.append(f"| {lo if lo == hi else f'{lo} to {hi}'} | {sum(int(r[1]) for r in x):,} | ≤ {x[-1][2]} | {top(x, 3)} | {top(x, 4)} % | {top(x, 5)} | {top(x, 6)} % | {top(y, 4)} % | {top(y, 6)} % |")
sys.path.insert(0, 'code')
from words import depth
cert = ['| depth | rows counted | searches (levels) | constants p, ppm | live words per search | longest live word |', '|---|---|---|---|---|---:|']
for name in ('24', '20'):
    L = read(f'expected/cert_d{name}.txt')
    for k in (3, 4, 5, 6):
        for one in (True, False):
            Q = [x for x in L if depth(x[0]) == k and (x[1] == '1') == one]
            if name == '24':
                Q = [x for x in Q if x[3] == '24']
            if Q:
                p, v = [int(x[4]) for x in Q], [int(x[5]) for x in Q]
                cert.append(f"| {k} | {Q[0][1]} | {len(Q)} ({Q[0][3]}) | {span(p)} | {span(v)} | {max(int(x[6]) for x in Q)} |")
half = ['| window length n | K | every long smooth word | with the short list: K | every |', '|---:|---:|---:|---:|---:|']
for n in (4, 6, 8, 10, 12, 16, 20, 25):
    half.append(f"| {n} | {' | '.join(par['24'][1, n]+par['20'][1, n])} |")
note = open('NOTE.md').read()
for key, block in (('table', main), ('certificates', cert), ('parity', half)):
    note, n = re.subn(rf'(<!-- {key}:begin[^>]*-->\n).*?(<!-- {key}:end -->)', lambda m: m.group(1)+'\n'.join(block)+'\n'+m.group(2), note, flags=re.S)
    assert n == 1, key
open('NOTE.md', 'w').write(note)
if '--check' in sys.argv:                 # rewrite the last part of expected/check.expected (about half a minute)
    a = subprocess.run([sys.executable, '-I', '-B', 'code/audit.py', 'expected', '20', '24'], capture_output=True, text=True, check=True).stdout
    old = open('expected/check.expected').read().split('smooth words of length <= ')[0].rsplit('\n', 1)[0]
    open('expected/check.expected', 'w').write(old+'\n'+a)
