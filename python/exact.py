"""Finite projective search over quadratic numbers. Python 3.9+, stdlib only.

A ray uses three pairs (a,b) for a+b sqrt(d), with a single radicand d.
A returned value uses (a,b,d) with rational coefficients. No root rounding.
"""
from fractions import Fraction as F
from itertools import combinations
from math import gcd, isqrt

def sign(x):
    return int(x > 0) - int(x < 0)

def sg(a, b, d):
    if not b or not d:
        return sign(a)
    if a*b >= 0:
        return sign(b)
    return sign(a)*sign(a*a-b*b*d)

def cmp(u, v):
    """Sign of (a+b sqrt(d)) - c sqrt(e) by one sign-aware squaring."""
    x,b,d = u
    y,c,e = v
    a = x-y
    left = sg(a,b,d)
    right = sign(c)*sign(e)
    if left != right:
        return sign(left-right)
    return left*sg(a*a+b*b*d-c*c*e, 2*a*b, d)

def quotient(u,v,d):
    a,b=u
    x,y=v
    if sg(x,y,d) <= 0:
        raise ValueError("nonpositive denominator")
    z=isqrt(d)
    if z*z==d:
        return F(a+b*z,x+y*z),F(0),0
    k=x*x-y*y*d
    t=F(b*x-a*y,k)
    return F(a*x-b*y*d,k),t,d if t else 0

def primitive(v):
    g=gcd(*v)
    if g==0:
        return (0,0,0)
    if next(x for x in v if x)<0:
        g=-g
    return tuple(x//g for x in v)

def sub(p,q):
    return tuple(x-y for x,y in zip(p,q))

def cross(p,q):
    a,b,c=p
    u,v,w=q
    return (b*w-c*v,c*u-a*w,a*v-b*u)

def acute(v):
    return min(v)>=0 and max(v)>0 and 2*max(v)**2<=sum(x*x for x in v)

def arc(normal):
    # On a cyclic sector use (2uv,v²-u²,v²+u²), 0<=u<=v.
    for i in range(3):
        x,y,z=normal[i:]+normal[:i]
        a,b,c=z-y,2*x,y+z
        if a==0:
            roots=[] if b==0 else [(-c,0,0,b)]
        elif b*b>=4*a*c:
            roots=[(-b,s,b*b-4*a*c,2*a) for s in (1,-1)]
        else:
            roots=[]
        for w,t,d,v in roots:
            if v<0:
                w,t,v=-w,-t,-v
            if sg(w,t,d)<0 or sg(v-w,-t,d)<0:
                continue
            j=w*w+t*t*d
            l=2*w*t
            p=((2*w*v,2*t*v),(v*v-j,-l),(v*v+j,l))
            yield d,p[-i:]+p[:-i]

def candidates(S):
    direct={(1,1,0),(1,0,1),(0,1,1)}
    normals=set()
    for x,y in combinations(S,2):
        normals.add(primitive(sub(x,y)))
    for x,y,z in combinations(S,3):
        p=primitive(cross(sub(x,y),sub(x,z)))
        if acute(p):
            direct.add(p)
    for p in sorted(direct):
        yield 0,tuple((x,0) for x in p)
    for f in sorted(normals):
        yield from arc(f)

def dot(row,p):
    x,y,z=row
    (a,b),(c,d),(e,f)=p
    return x*a+y*c+z*e,x*b+y*d+z*f

def peak(P,d,p):
    u,v=dot(P[0],p)
    for row in P[1:]:
        a,b=dot(row,p)
        if sg(a-u,b-v,d)>0:
            u,v=a,b
    return u,v

def validate(R):
    if len(R)<2 or any(len(row)!=3 or any(type(x) is not int or x<0 for x in row) for row in R):
        raise ValueError("need two or more nonnegative integer triples")
    return sorted(set(tuple(row) for row in R))

def solve(S,T):
    S,T=validate(S),validate(T)
    if sum(any(axis) for axis in zip(*T))<2:
        raise ValueError("target must use two or more matchings")
    ans=None
    for d,p in candidates(S):
        val=quotient(peak(S,d,p),peak(T,d,p),d)
        if ans is None or cmp(val,ans)<0:
            ans=val
            witness=(d,p)
    return ans,witness

if __name__=="__main__":
    import json,sys
    S,T=json.load(sys.stdin)
    (a,b,d),w=solve(S,T)
    print("r = (%s) + (%s) sqrt(%d)" % (a,b,d))
    print("ray [D,[[u,v],...]] meaning u+v sqrt(D):", json.dumps(w))
