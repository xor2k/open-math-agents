"""Exact packing witnesses and rational edge-volume estimates."""
import json
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd


def add(a, b):
    return tuple(x+y for x, y in zip(a, b))


def scale(k, a):
    return tuple(k*x for x in a)


def sub(a, b):
    return add(a, scale(-1, b))


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def cross(a, b):
    x, y, z = a
    u, v, w = b
    return y*w-z*v, z*u-x*w, x*v-y*u


def det(a, b, c):
    return dot(a, cross(b, c))


def edges(t):
    return [sub(p, q) for p, q in combinations(t, 2)]


def packing():
    o, p, q, r, s = [scale(320, v) for v in [
        (2,2,2), (2,-1,-1), (-1,2,-1), (-1,-1,2), (-2,-2,-2)]]
    a, b, c = [scale(3, v) for v in [
        (290,107,-7), (-34,277,135), (94,-83,247)]]
    shift = add(a, (38,5,-25))
    basis = add(a,b), add(b,c), add(c,a)
    vol = abs(det(*basis))
    assert vol > 0
    cell = [(o,p,q,r), (s,p,q,r)]
    cell += [tuple(sub(shift, v) for v in t) for t in cell]
    assert {dot(e,e) for t in cell for e in edges(t)} == {18*320**2}
    filled = sum(Q(abs(det(*(sub(v,t[0]) for v in t[1:]))),6)
                 for t in cell)
    dual = [cross(basis[i-2],basis[i-1]) for i in range(3)]
    for i, t in enumerate(cell):
        for j, u in enumerate(cell):
            if j < i:
                continue
            bounds = [max(abs(dot(n,sub(x,y))) for x in t for y in u)//vol
                      for n in dual]
            es = edges(t)+edges(u)
            axes = set()
            for e, f in combinations(es,2):
                n = cross(e,f)
                g = gcd(*n)
                if g:
                    axes.add(tuple(x//g for x in n))
            tests = [(n,max(dot(n,x) for x in t)-min(dot(n,y) for y in u))
                     for n in axes | {scale(-1,n) for n in axes}]
            for coeff in product(*(range(-h,h+1) for h in bounds)):
                if i == j and not any(coeff):
                    continue
                v = tuple(sum(x*y for x,y in zip(coeff,row)) for row in zip(*basis))
                assert any(dot(n,v) >= h for n,h in tests), (i,j,coeff)
    return filled/vol


def constants():
    # Machin and alternating series
    def atan_sum(n, m):
        return sum(Q((-1)**i, (2*i+1)*n**(2*i+1)) for i in range(m))
    pl, pu = Q('3.1415926'), Q('3.1415927')
    assert pl < 16*atan_sum(5,8)-4*atan_sum(239,5)
    assert pu > 16*atan_sum(5,9)-4*atan_sum(239,4)

    def cosine(x, m):
        term = total = Q(1)
        for i in range(1,m+1):
            term *= -x*x/(2*i*(2*i-1))
            total += term
        return total

    a, b = Q('.19591'), Q('.19592')
    assert cosine(2*pu*a,7) > Q(1,3) > cosine(2*pl*b,8)
    l, u, v = Q('.434'), Q('.354'), Q('.076')
    assert l*l > Q(3,16)
    assert u*u > Q(1,8)
    assert (4*pl*v)**2 > Q(8,9)
    return pl, pu, a, b, l, u, v


def cap(x):
    return (2-3*x+x**3)/4 if x < 1 else Q(0)


def upper():
    pl, pu, a, b, l, u, v = constants()
    D = Q('.032')
    trim = Q('.2')
    S = 4*D
    R = D/3
    assert (S+D)**2 < 2*trim**2/3 and 2*D < trim
    w = Q('.162')
    assert w*w+(l*D/S)**2 < a*a
    length = 6*(1-2*trim)-4*2*D/w
    assert length > 0
    table = [None] + [tuple(map(Q,row)) for row in [
        ('.66','0','.2676'),
        ('.52','.131','.4845'),
        ('.137','.085','.0678'),
        ('.353','.171','.2871'),
        ('.774','.042','.7633')]]
    factor = Q('.94')
    assert factor**2 < Q(8,9)
    radius = factor*Q('.38')*R
    assert 6*a-l*(1/factor+table[5][1])*radius/R > 1
    cost = Q(0)
    for k in range(5,0,-1):
        t,h,x = table[k]
        assert 0 < t < 1 and 0 <= h < t and 0 < x < 1
        m = 1-k*a+l*h
        n = (2*m)//1
        assert n >= 0 and cap(x) >= m-Q(n,2)
        z = h/t
        gap = 1-k*b-u*z-v*z*z-Q(n,2)-cap(x/t)
        r = radius*t
        assert gap > 0 and 6*(a-l*r/S) > 1
        cost += 10*r/(gap*(4*pl/3)*r**3)
        if k > 1:
            radius *= h/(1/factor+table[k-1][1])
    # Tetrahedron volume sqrt(2)/12
    vol = Q('.117852')
    assert 72*vol**2 > 1
    result = vol/(vol+length/cost)
    unit = 10**20
    return Q(-((-result*unit)//1),unit)


if __name__ == '__main__':
    lo, hi = packing(), upper()
    assert 0 < lo < hi < 1
    print(json.dumps({'interval':[str(lo),str(hi)]}))
