"""Exact regression cases and cross-checks for the projective algorithm."""
from collections import defaultdict
from decimal import Decimal as D, getcontext
from itertools import combinations, combinations_with_replacement, permutations, product
from random import Random
from exact import F,solve,cmp,sg,acute,candidates,dot,quotient
getcontext().prec=60

def need(ok,msg):
    if not ok:
        raise ValueError(msg)

def dec(v):
    x,y,d=v
    def fd(f):
        return D(f.numerator)/f.denominator
    return fd(x)+fd(y)*D(d).sqrt()

def rat(x,y=1):
    return F(x,y),F(0),0

def same(a,b):
    return cmp(a,b)==cmp(b,a)==0

def cost(row,p):
    return sum(i*j for i,j in zip(row,p))

def homogeneous(S,T):
    # Independent optimization on six normalized chambers. Equal heights.
    h=sum(S[0])
    best=rat(1)
    for i,j,k in permutations(range(3)):
        def support(V,u,v):
            return h*u + max((v-u)*t[j]+v*t[k] for t in V)
        ws={F(0),F(1)}
        for p,q in combinations(S,2):
            if p[j]!=q[j]:
                w=F(q[i]-p[i],p[j]-q[j])
                if 0<w<1:
                    ws.add(w)
        for w in ws:
            u,v=w.as_integer_ratio()
            a=support(S,u,v)
            b=support(T,u,v)
            if not (b or u):
                continue
            r=quotient((a,h),(b,h),2*u*v)
            if cmp(r,best)<0:
                best=r
    return best

def marg(S):
    return tuple(tuple(sorted(c)) for c in zip(*S))

def fixed_tests():
    count=pairs=0
    for h in range(1,7):
        pts=[(x,y,h-x-y) for x in range(h+1) for y in range(h+1-x)]
        for n in range(1,5):
            store=defaultdict(list)
            for P in combinations_with_replacement(pts,n):
                count+=1
                store[marg(P)].append(P)
            for V in store.values():
                for S,T in permutations(V,2):
                    res=solve(S,T)[0]
                    check=homogeneous(S,T)
                    need(same(res,check),"chamber mismatch")
                    need(dec(res)>D("0.8871777730410994"),"floor")
                    pairs+=1
    need((count,pairs)==(53726,2230),"enumeration")
    print("equal marginals: %d multisets, %d ordered pairs, two exact procedures agree"%(count,pairs))
    for h,k in [(3,1),(4,1),(5,2),(10,4),(28,13)]:
        P=[(0,k,h-k)]+[v for i in range(1,k+1) for v in [(i,h-i,0),(h-i,i-1,1)]]
        Q=[(y,x,z) for x,y,z in P]
        val=solve(P,Q)[0]
        u,v=k,h-1
        exact=quotient((h*(u+v)-k*v,h),(h*(u+v)-k*u,h),2*u*v)
        need(same(val,exact) and same(val,solve(Q,P)[0]),"ladder")
        if h==4:
            need(same(val,(F(33,43),F(8,129),6)),"quadratic example")
        print("h=%d k=%d both directions %s"%(h,k,format(dec(val),".16f")))

def mixed():
    S=[(4,0,0),(0,3,0),(0,0,3)]
    T=[(1,1,1)]*2
    v,w=solve(S,T)
    need(same(v,rat(12,11)) and w==(0,((3,0),(4,0),(4,0))),"interior tie")
    need(same(solve(T,S)[0],rat(1,2)),"reverse")
    print("mixed heights: (3,4,4) interior tie, exact 12/11 forward and 1/2 reverse")
    rng=Random(235017)
    grid=[p for p in product(range(13),repeat=3) if acute(p)]
    def row():
        return tuple(rng.randrange(9) for _ in range(3))
    n=0
    for _ in range(192):
        S=[row() for _ in range(rng.randrange(2,8))]
        T=[row() for _ in range(rng.randrange(2,7))]
        r,wit=solve(S,T)
        for d,p in candidates(sorted(set(S))):
            need(all(sg(a,b,d)>=0 for a,b in p),"negative ray")
            sq=[(a*a+b*b*d,2*a*b) for a,b in p]
            x,y=map(sum,zip(*sq))
            need(sg(x,y,d)>0 and all(sg(x-2*a,y-2*b,d)>=0 for a,b in sq),"outside cone")
            n+=1
        for p in grid:
            a=max(cost(v,p) for v in S)
            b=max(cost(v,p) for v in T)
            need(cmp(r,rat(a,b))<=0,"grid refutation")
        need(same(solve(S+S,T+T)[0],r),"duplicates")
        need(same(solve([p[::-1] for p in S],[p[::-1] for p in T])[0],r),"relabel")
    print("192 mixed pairs: %d ray checks, %d integer grid inequalities, duplicate and relabel tests"%(n,len(grid)*192))

def controls():
    n=0
    X=(1,0,0)
    Y=(0,1,0)
    for S,T in [([X],[X,Y]),([X,Y],[X]),([Y,Y],[X]*4),([X,Y],[(0,0,0)]*2),
                ([X,(-1,0,1)],[X,Y]),([X,Y],[X,(1,1)]),([X,(1,0.5,0)],[X,Y])]:
        try:
            solve(S,T)
        except ValueError:
            n+=1
        else:
            raise ValueError("invalid input accepted")
    S=[(4,0,0),(0,3,0),(0,0,3)]
    T=[(1,1,1)]*2
    need(all(11*max(cost(p,d) for p in S)>12*sum(d) for d in [(1,1,0),(1,0,1),(0,1,1),(1,1,1)]),
         "cuts-only negative")
    n+=1
    P=[(0,1,2),(1,2,0),(2,0,1)]
    Q=[(y,x,z) for x,y,z in P]
    need(marg(P)==marg(Q) and same(solve(P,Q)[0],rat(13,14)),"rectangle required")
    n+=1
    need(same(solve([X,X],[X,Y])[0],rat(0)),"zero cut")
    n+=1
    print("controls: %d including zero cut and missing directions"%n)

def signs():
    vals=[(F(x),F(y),d) for x in range(-2,3) for y in range(-2,3) for d in (0,1,2,3,5,8,12)]
    arr=[dec(v) for v in vals]
    for i,u in enumerate(vals):
        for j,v in enumerate(vals):
            delta=arr[i]-arr[j]
            expected=0 if abs(delta)<D('1e-50') else (1 if delta>0 else -1)
            need(cmp(u,v)==expected,"radical comparison")
    print("decimal regression only: %d signed radical comparisons"%(len(vals)**2))
    residues=[(53*x**3-95*x**2+73*x-27)%5 for x in range(5)]
    need(0 not in residues,"cubic reducible mod 5")
    print("cubic residues mod 5:",residues)

if __name__=="__main__":
    signs()
    controls()
    fixed_tests()
    mixed()
