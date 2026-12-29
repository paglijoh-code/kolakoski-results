"""Verify the public fields in the production logs. With --replay, recompose
all arcs and independently traverse the longest-lived shard for each sign.
Left-first DFS shares only the forward table after checking every entry.
Run from the root of the bundle with lab/bin/crosscheck already built.
"""
from pathlib import Path
import re, sys, os, subprocess, json, hashlib
from time import monotonic
ev=Path('evidence')
def require(cond, msg):
    if not cond:
        raise ValueError(msg)
def fields(line):
    return dict((k, int(v)) for k,v in re.findall(r'\b(\w+)=(-?\d+)(?=\s|$)', line))
keys='gate live longest max_score unresolved'.split()
def read(sign):
    filename=ev/f'full{sign}.log'
    raw=filename.read_bytes()
    lines=raw.decode().splitlines()
    require(len(lines)==132,'missing or extra output')
    require(fields(lines[0])==dict(trie_internal=207,trie_leaves=62),'trie')
    header=fields(lines[1]); threads=header.pop('threads')
    require(threads>=1 and header==dict(levels=29,rows=29,q=25000,sign=sign,
            right=5,left=6,cap=4096,roots=1<<29,width=4096,blocks=1<<17,
            multiplier=2654435769),'arguments')
    require(len({(header['multiplier']*j)%header['blocks'] for j in range(header['blocks'])})
            ==header['blocks'],'block permutation')
    seed=fields(lines[2])
    target={1:(6,182158523,-1700049,122112),-1:(8,120580405,-6406580,211212)}[sign]
    require(seed==dict(zip(['seed','seed_state','seed_cost','seed_left'],target)),'seed')
    shards=[]
    for i,L in enumerate(lines[3:-1]):
        require(L.startswith(f'shard {1024*i} {1024*(i+1)} '),'missing or overlapping shard')
        rec=fields(L)
        require(set(rec)==set(keys) and rec['unresolved']==0 and
                5<rec['longest']<4096 and 0<rec['max_score'] and
                0<rec['gate']<=62*(1<<22) and rec['live']>0,'bad result')
        shards.append(rec)
    totals={k:(max if k in ('longest','max_score') else sum)(x[k] for x in shards) for k in keys}
    require(lines[-1].startswith('total ') and lines[-1].endswith(' EXHAUSTED')
            and fields(lines[-1])==totals,'bad totals')
    winner=max(range(128),key=lambda k:shards[k]['longest'])
    return dict(sha256=hashlib.sha256(raw).hexdigest(),tested_states=1<<29,
                shards=len(shards),seed=seed,**totals,
                replay_first=winner*1024,replay_shard=shards[winner])

def replay(sign,r):
    filename=ev/f'replay{sign}.log'
    if '--replay' in sys.argv:
        start=monotonic()
        cmd=['lab/bin/crosscheck','29',str(sign),'4096',str(r['replay_first']),'1024']
        print(' '.join(cmd),flush=True)
        with filename.open('w') as out:
            subprocess.run(cmd,check=True,stdout=out,
                           env=dict(os.environ,OMP_NUM_THREADS='4',OMP_STACKSIZE='16M'))
        print(f'replay seconds {monotonic()-start:.1f}',flush=True)
    lines=filename.read_text().splitlines()
    require(len(lines)==2 and fields(lines[0])==dict(arcs=2<<29,levels=29,sign=sign),
            'arc verification')
    i=r['replay_first']
    require(lines[1].startswith(f'shard {i} {i+1024} ') and
            fields(lines[1])==r['replay_shard'],'independent counts disagree')
    print(f'matched all arcs and shard {i} to {i+1024}, sign={sign}',flush=True)

if __name__=='__main__':
    signs=(1,) if '--first' in sys.argv else (1,-1)
    info={s:read(s) for s in signs}
    result=json.dumps(info,indent=2)+'\n'
    print(result,flush=True)
    if '--first' not in sys.argv:
        (ev/'summary.json').write_text(result)
        for s in signs: replay(s,info[s])
        print('all checks passed',flush=True)
