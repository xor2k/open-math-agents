import json
import sys
from itertools import combinations, combinations_with_replacement, permutations, product
from math import gcd, factorial
from functools import cache

V = range(8)
X = [(1, i&1, (i>>1)&1, i>>2) for i in V]
GROUP = [tuple(t ^ sum(X[i][j] << k for k,j in enumerate(p)) for i in V)
         for p in permutations((1,2,3)) for t in V]
def primitive(v):
    g = gcd(*v)
    return tuple(x//g for x in v) if g>1 else tuple(v)

def reduce_rows(rows):
    # Primitive integer reduced rows, with positive pivots
    a = list(rows)
    if not a:
        return (), ()
    piv = []
    for j in range(len(a[0])):
        k = len(piv)
        i = next((i for i in range(k,len(a)) if a[i][j]),None)
        if i is None:
            continue
        r = primitive(a[i])
        if r[j]<0:
            r = tuple(-x for x in r)
        a[i],a[k] = a[k],r
        for m,b in enumerate(a):
            if m!=k and b[j]:
                a[m] = primitive(tuple(r[j]*x-b[j]*y for x,y in zip(b,r)))
        piv.append(j)
    return tuple(a[:len(piv)]), tuple(piv)

def null(rows,n):
    a,piv = reduce_rows(rows)
    scale = 1
    for r,j in zip(a,piv):
        scale *= r[j]
    out = []
    for i in range(n):
        if i not in piv:
            v = [0]*n
            v[i] = scale
            for r,j in zip(a,piv):
                v[j] = -r[i]*(scale//r[j])
            out.append(primitive(v))
    return tuple(out)

def interpolators():
    for B in combinations(V,4):
        rows = [X[i]+tuple(int(i==j) for j in B) for i in B]
        a,p = reduce_rows(rows)
        if p!=(0,1,2,3):
            continue
        s = 1
        for j in range(4):
            s *= a[j][j]
        # s times extrapolation weights
        W = [tuple(sum(x[j]*(s//a[j][j])*a[j][4+k] for j in range(4))
                   for k in range(4)) for x in X]
        yield B,s,W
BASES = list(interpolators())

def enumerate_set(S):
    bases = [(B,s,W) for B,s,W in BASES if set(B)<=set(S)]
    if not bases:
        return set()
    D = sorted(set(S)-set(bases[0][0]))
    d = len(D)
    outside = sorted(set(V)-set(S))
    full = sum(1<<i for i in S)
    # For each basis, linear forms giving scaled plane minus height
    planes = []
    equations = set()
    for B,s,W in bases:
        L = [tuple((w[B.index(j)] if j in B else 0)-s*(i==j)
                   for j in D) for i,w in enumerate(W)]
        planes.append((B,s,L))
        equations.update(reduce_rows([L[i]])[0] for i in S if i not in B)
    flats = [{()}]
    for k in range(d):
        flats.append({r for F in flats[-1] for E in equations
                      if len(r:=reduce_rows(F+E)[0])==k+1})
    spaces = {F:null(F,d) for level in flats for F in level}
    @cache
    def choices(h):
        cells = {}
        for B,s,L in planes:
            errors = [sum(x*y for x,y in zip(L[i],h)) for i in S]
            if min(errors)<0:
                continue
            T = [i for i,e in zip(S,errors) if e==0]
            m = sum(1<<i for i in T)
            if m in cells:
                continue
            F = reduce_rows([L[i] for i in T])[0]
            # use a common denominator for all planes
            ext = tuple(sum(x*y for x,y in zip(L[i],h))*(den//s) for i in outside)
            cells[m] = F,ext
        result = {}
        for ms in combinations_with_replacement(sorted(cells),4):
            if ms[0]|ms[1]|ms[2]|ms[3]!=full:
                continue
            F = reduce_rows(set(r for m in ms for r in cells[m][0]))[0]
            ext = tuple(map(min,zip(*(cells[m][1] for m in ms))))
            result.setdefault(F,[]).append((ms,ext))
        return result
    den = 1
    for _,s,_ in planes:
        den = den*s//gcd(den,s)
    def feasible(F):
        U = spaces[F]
        if len(U)!=1:
            return True
        return F in choices(U[0]) or F in choices(tuple(-x for x in U[0]))
    levels = [[F for F in level if feasible(F)] for level in reversed(flats)]
    found = set()
    for dims in combinations_with_replacement(range(d+1),3):
        n = sum(dims)
        if n>d+1 or dims[1]==0:
            continue
        for Fs in product(*(levels[i] for i in dims)):
            if any(dims[j]==dims[j+1] and Fs[j]>Fs[j+1] for j in (0,1)):
                continue
            cols = sum((spaces[F] for F in Fs),())
            kernel = null(tuple(zip(*cols)),n)
            if len(kernel)!=1:
                continue
            c = kernel[0]
            heights = []
            offset = 0
            for F in Fs:
                H = [0]*d
                for v in spaces[F]:
                    H = [x+c[offset]*y for x,y in zip(H,v)]
                    offset += 1
                if spaces[F] and not any(H):
                    break
                heights.append(H)
            if len(heights)!=3:
                continue
            for sign in (-1,1):
                lists = []
                for F,H in zip(Fs,heights):
                    opts = choices(tuple(sign*x for x in H)).get(F)
                    if not opts:
                        break
                    lists.append(opts)
                if len(lists)!=3:
                    continue
                for triple in product(*lists):
                    masks, exts = zip(*triple)
                    if all(sum(values)>0 for values in zip(*exts)):
                        found.add(tuple(sorted(masks)))
    print(S,list(map(len,levels)),len(found),file=sys.stderr,flush=True)
    return found

def multiplicity(ms):
    num = factorial(len(ms))
    for m in set(ms):
        num //= factorial(ms.count(m))
    return num

# Independent verification in homogeneous behaviour coordinates
def vertex(f,i):
    return X[i] + tuple(z*(f[x]==a) for x in range(3)
                        for a in range(3) for z in X[i])

VERTICES = [(f,i,vertex(f,i)) for f in product(range(4),repeat=3) for i in V]

def check_facet(masks):
    tight, rest = [], []
    for f,i,v in VERTICES:
        hit = all(ms[a] & (1<<i) for ms,a in zip(masks,f))
        (tight if hit else rest).append(v)
    normals = null(tight,40)
    if len(normals)!=1 or not rest:
        raise ArithmeticError("wrong face dimension")
    c = normals[0]
    slacks = [sum(x*y for x,y in zip(c,v)) for v in rest]
    if max(slacks)<0:
        c = tuple(-x for x in c)
    elif min(slacks)<=0:
        raise ArithmeticError("not supporting or incomplete tight set")
    return c

def representatives():
    # Positivity of Alice setting 0, outcome 0 and Bob bit 0 equal to 0
    full = (255,)*4
    positive = ((sum(1<<i for i in V if i&1),255,255,255),full,full)
    yield positive, check_facet(positive)
    total = 3*3*4*2
    for k in range(5,9):
        for S in combinations(V,k):
            if S!=min(tuple(sorted(g[i] for i in S)) for g in GROUP):
                continue
            found = enumerate_set(S)
            stab = [g for g in GROUP if set(g[i] for i in S)==set(S)]
            maps = [[sum(1<<g[i] for i in V if m>>i&1) for m in range(256)]
                    for g in stab]
            for masks in sorted(found):
                mult = multiplicity(masks)
                for ms in masks:
                    mult *= multiplicity(ms)
                total += mult*(len(GROUP)//len(stab))
                orbit = {tuple(sorted(tuple(sorted(p[m] for m in ms))
                                      for ms in masks)) for p in maps}
                if not orbit<=found:
                    raise ArithmeticError("incomplete orbit")
                if masks==min(orbit):
                    yield masks, check_facet(masks)
    print('Labelled facets:',total,file=sys.stderr)

if __name__=='__main__':
    count = sum(1 for _ in representatives())
    print(json.dumps({'interval':[str(count)]*2}))
