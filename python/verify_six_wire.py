"""Exact small cases. Edge order AB AC AD BC BD CD. Standard library only."""
from fractions import Fraction as F
from itertools import product, permutations, combinations
from collections import Counter

edges=list(combinations(range(4),2))
def require(ok,msg):
    if not ok:
        raise ValueError(msg)
def matrix(D):
    d=[[0]*4 for _ in range(4)]
    for (i,j),v in zip(edges,D):
        d[i][j]=d[j][i]=v
    return d

def metric(d):
    return min(map(min,d))>=0 and all(d[i][j]<=d[i][k]+d[k][j] for i,j,k in permutations(range(4),3))

def box(d):
    """Interior of each unit square. Its edges are covered by triangle inequalities."""
    for j,k,l in [(1,2,3),(2,1,3),(3,1,2)]:
        a=d[0][j]**2
        b=d[k][l]**2
        c=d[0][k]**2
        e=d[j][k]**2
        f=d[0][l]**2
        g=d[j][l]**2
        # Maximize -a t²-b s²+z st+p t+q s-c
        z=e+f-c-g
        p=a+c-e
        q=b+c-f
        det=4*a*b-z*z
        u=2*b*p+z*q
        v=2*a*q+z*p
        if 0<u<det and 0<v<det and p*u+q*v>2*c*det:
            return False
    return True

def gram(d):
    a,b,c=(d[0][i]**2 for i in [1,2,3])
    x=a+b-d[1][2]**2
    y=a+c-d[1][3]**2
    z=b+c-d[2][3]**2
    return 4*a*b*c+x*y*z-a*z*z-b*y*y-c*x*x

def peel(d,i):
    # Subtract t/2 from the three incident edges. Use doubled distances.
    end=min(d[i][j]+d[i][k]-d[j][k] for j,k in combinations([r for r in range(4) if r!=i],2))
    def f(t):
        return gram([[0 if u==v else 2*d[u][v]-(t if i in (u,v) else 0)
                      for v in range(4)] for u in range(4)])
    c=f(0)
    if not c:
        return True
    b=(f(1)-f(-1))//2
    a=f(1)-b-c
    vals=[c,f(end)]
    require(vals[1]==a*end**2+b*end+c and f(-3)==9*a-3*b+c,'nonquadratic')
    if a and 0 < -b*(2*a) < end*4*a*a:
        vals.append(F(4*a*c-b*b,4*a))
    return min(vals)<=0<=max(vals)

def sweep():
    count=Counter()
    witness=None
    for D in product(range(7),repeat=6):
        d=matrix(D)
        if not metric(d):
            continue
        ok=box(d)
        bits=sum(peel(d,i) for i in range(4))
        require((bits>=3 if ok else bits==0),D)
        count[(ok,bits)]+=1
        if not ok and witness is None:
            a,b,c=sorted([D[i]+D[5-i] for i in range(3)])
            q=sorted([D[i]**2+D[5-i]**2 for i in range(3)])
            p=sorted([D[i]*D[5-i] for i in range(3)])
            if q[2]<=q[0]+q[1] and p[2]<=p[0]+p[1] and c*c<=a*a+b*b:
                witness=D
    print("Integer sextuples checked:",7**6,"pseudometrics:",sum(count.values()))
    print("Weighted test and number of possible labels:",sorted(count.items()))
    require(witness is not None,'weak test witness')
    print("Passes triangle, unweighted quadrilaterals, Ptolemy and matching tests but fails weighted:",witness)

def nonflat():
    D=[2,2,2,4,3,3]
    d=matrix(D)
    require(metric(d) and box(d) and gram(d)<0,"not flat")
    require(sorted(D[i]+D[5-i] for i in range(3))==[5,5,6],"not tree")
    # Denominators cleared by 20. Second coordinate is in units of sqrt(63).
    xy=[(0,0),(24,0),(-40,0),(5,5)]
    for (i,j),t in zip(edges,D):
        x,y=xy[i]; u,v=xy[j]
        require((x-u)**2+63*(y-v)**2==(20*t-16*(1 in (i,j)))**2,"plane and extra 4/5")
    require(all(t*c==12 for t,c in zip(D,[6,6,6,3,4,4])) and F(12,sum(D))==F(3,4),"dual caps")
    print("Unique non-Euclidean, non-tree optimizer:",D,"4 det(Gram) =",gram(d),"rate 3/4")

def mod25(coeff):
    a=[0]*8
    a[0]=1
    for _ in range(25):
        t=a.pop()
        a.insert(0,0)
        a=[(x-t*c)%5 for x,c in zip(a,coeff)]
    return a

def octic():
    # Compute the parameter-to-octic identity by interpolation in u over the integers.
    # Both sides have degree at most 12.
    g=lambda u:3*u**4-12*u**3+15*u**2-16*u+16
    f=lambda m:m**8-50*m**6+1017*m**4-7720*m**2+1568
    for u in range(-6,7):
        v=2-u
        D=u*v
        N=(1+D)*(2*u+8*v)
        Q=432*u**8-2736*u**7+5436*u**6-2592*u**5-2244*u**4+4224*u**3-9408*u**2+5120*u+4096
        require(N**4-50*N**3*D+1017*N**2*D**2-7720*N*D**3+1568*D**4==g(u)*Q,"elimination")
    coeff=[1568,0,-7720,0,1017,0,-50,0]
    target=[0,3,0,0,0,0,0,0]
    require(mod25(coeff)==target,'Frobenius')
    # alpha^25=3 alpha gives alpha^625=-alpha and alpha^(5^8)=alpha.
    require(coeff[0]%5 and pow(3,2,5)==4 and pow(3,4,5)==1,'orbit')
    l,h=F(153,100),F(154,100)
    for _ in range(96):
        m=(l+h)/2
        if g(m)>0:
            l=m
        else:
            h=m
    require(g(l)>0>g(h),'wrong root')
    d0,d1=h*(2-h),l*(2-l)
    low=(1+1/d1)*(16-6*h)
    high=(1+1/d0)*(16-6*l)
    r,s=F('0.397011040747530'),F('0.397011040747531')
    require(0<(2/s-1)**2<low<high<(2/r-1)**2 and f(2/r-1)>0>f(2/s-1),'enclosure')
    print("Kite: x^25 = 3x mod (5, f), Frobenius orbit 8, 0.397011040747530 < rate < 0.397011040747531")
    same=[]
    for j in [0,2,4,6]:
        tmp=coeff.copy()
        tmp[j]+=1
        if mod25(tmp)==target:
            same.append(j)
        def value(m):
            return m**8+sum(c*m**i for i,c in enumerate(tmp))
        require(not (value(2/r-1)>0>value(2/s-1)),'altered coefficient')
    require(same==[4],'residue blind spot')
    print("The changed x^4 coefficient survives mod 5 alone but fails the rational interval test")
    weak=matrix([1,1,2,2,1,1])
    require(metric(weak) and not box(weak),'Hamming square')
    require(not metric(matrix([1,1,1,3,1,1])),'bad triangle')
    require(not metric(matrix([-1,1,1,1,1,1])),'negative distance')
    print("Seven negative controls rejected")
if __name__=="__main__":
    sweep()
    nonflat()
    octic()
