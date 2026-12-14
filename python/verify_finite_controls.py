"""Independent F2 checks for two four-dimensional central legs."""
from collections import deque
from itertools import product

def require(test):
    if not test:
        raise ValueError('failed subspace control')

def subspaces():
    partial={frozenset({0})}
    for v in range(1,16):
        partial |= {u | {x^v for x in u} for u in partial}
    return partial

def move(blocks,bits,transvections):
    # A tag permutation only moves the whole block. A bit action can be
    # specific to a block, independently of every other block.
    if blocks==2:
        yield tuple(((x&3)<<2)|(x>>2) for x in range(16))
    for m,j in product(range(blocks),range(bits)):
        pairs=[(u,u+(1<<j)) for u in range(4)
               if u>>bits==m and not u&(1<<j)]
        for shear in range(1+transvections):
            table=[]
            for x in range(16):
                y=x
                for a,b in pairs:
                    if shear:
                        y^=((x>>a)&1)<<b
                    elif (x>>a^x>>b)&1:
                        y^=(1<<a)|(1<<b)
                table.append(y)
            yield tuple(table)

def orbit(w,actions):
    seen={w}
    todo=deque([w])
    while todo:
        a=todo.popleft()
        for f in actions:
            b=frozenset(f[x] for x in a)
            if b not in seen:
                todo.append(b)
                seen.add(b)
    return seen

def dim(w):
    return len(w).bit_length()-1

if __name__=='__main__':
    spaces=subspaces()
    require(len(spaces)==67)
    for blocks,bits in [(1,2),(2,1)]:
        actions=list(move(blocks,bits,1))
        require(all(set(g)==set(range(16)) for g in actions))
        require(sum(len(orbit(w,actions))==1 for w in spaces)==2)
        checks=0
        for w in spaces:
            if dim(w)>2:
                continue
            images=orbit(w,actions)
            for u in spaces:
                require(2*sum(dim(u & a) for a in images)<=len(images)*dim(u))
                checks+=1
        # The invariant all-ones line invalidates halving if shears are omitted.
        line=frozenset({0,15})
        require(orbit(line,list(move(blocks,bits,0)))=={line})
        require(2*dim(line & line)>dim(line))
        require(len(orbit(line,actions))>1)
        print('F2 tags=%d axes=%d spaces=%d averages=%d swap-only control rejected'%
              (blocks,bits,len(spaces),checks))
