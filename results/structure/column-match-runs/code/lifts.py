from fractions import Fraction as F

v = [None]*17

def visit(w, depth):
    n = len(w) + 1
    if v[depth] is None or n < v[depth]:
        v[depth] = n
    if depth == 16:
        return
    for start in (1, 2):
        b = start
        out = bytearray([3-b])
        for a in w:
            out.append(b)
            if a == 2:
                out.append(b)
            b = 3-b
        out.append(b)
        visit(out, depth+1)

visit(b'', 0)
print('vertices', *v)
for L in (F(14,9)**2, F(1500025,1000000)**2):
    threshold = 1-2/sum((x-y)/L**j for j,(x,y) in enumerate(zip(v,[0]+v)))
    print('L', L, 'threshold', threshold, 'floor ppm', int(10**6*threshold))
