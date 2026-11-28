import sys,random,math,cmath,itertools
sys.argv=['x','4','7','0']
exec(open('num2.py').read().split('rnd=random.Random')[0])
rnd=random.Random(5)
x=[rnd.gauss(0,1) for _ in range(nA)]+[rnd.uniform(0,6.3) for _ in range(n*n)]
A=mkA(x[:nA]);Um=mkU(x[nA:]);U=lambda p,a:Um[p][a]
R=range(n)
def det3(a,b,c): return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
row=[[U(p,a) for a in range(3)] for p in R]
W=lambda p,q,r: det3(row[p],row[q],row[r])
u=lambda p,q: U(p,0)*U(q,1)-U(p,1)*U(q,0)
w=lambda q,r: U(q,1)*U(r,2)-U(q,2)*U(r,1)
Z=sum(A[p][q]*A[q][r]*U(p,0)*U(q,1)*U(r,2)*W(p,q,r).conjugate() for p in R for q in R for r in R)
Xa=0.5*sum(A[p][q]**2*abs(u(p,q))**2 for p in R for q in R)
Xb=0.5*sum(A[p][q]**2*abs(w(p,q))**2 for p in R for q in R)
nrm=sum(t*t for t in x[:nA])
print(valdirect(x)*nrm**2, 2*(Xa*Xb-abs(Z)**2))
