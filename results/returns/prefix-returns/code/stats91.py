import re
from pathlib import Path
for name in ('isolate',):
    x=Path(name+'.log').read_text()
    results=re.findall(r'RESULT (\d+) d=(\d+) rays=(\d+) firstUntested=(-?\d+)',x)
    print(name,len(results))
    assert all(int(ut)==24 or int(rem)==0 for u,d,rem,ut in results)
    print('max final d',max(int(d) for u,d,r,t in results))
    for t in range(int(name=='isolate'),24):
        ds=[]
        for a in x.split('gap ')[1:]:
            found=re.search(' pass t='+str(t)+' d=(\\d+) b=(\\d+)',a)
            if found:ds.append(int(found[1]))
            else:
                d,r=map(int,re.search(r'RESULT \d+ d=(\d+) rays=(\d+)',a).groups())
                assert r==0
                ds.append(d)
        print(t,max(ds),end=' | ')
    print()
