"""Static exact pair covers for 8 odd-LITA factors on a directed triangle."""
from functools import cache
from itertools import product

def sign(z):return 1 if next(u for u in z if u)>0 else -1

def canon(z):
    s=sign(z);return tuple(s*u for u in z)

def balanced(z,m):
    # X_{2j+1}=-X_{2j} at the marked destination; 1-based signed tokens.
    return tuple((-x+(-1 if x<0 else 1)) if m&(1<<i) and abs(x)%2==0 else x for i,x in enumerate(z))

@cache
def target_set(mode,mask):
    Z=[]
    for b in (0,1):
        c=3*b+1;a=3-b;h=2+b
        Z.append(canon(balanced((c,c,c),mask)))
        T=((-c,a,h),(a,h,-c),(h,-c,a))[mode]
        Z.extend(canon(balanced(T[s:]+T[:s],mask)) for s in range(3))
    return tuple(sorted(set(Z)))

@cache
def plan(mode,mask):
    assert mode in (0,1,2) and 1<=mask<8
    Z=target_set(mode,mask)
    Q=tuple(tuple(canon(tuple(q if i!=j else 0 for i,q in enumerate(z))) for j in range(3)) for z in Z)
    size,U=min((len(set(U)),U) for U in product(*Q));assert len(Z)==8 and size==4
    return {z:(u,u.index(0)) for z,u in zip(Z,U,strict=True)}

if __name__=='__main__':
    for mode in range(3):
        for mask in range(1,8):
            X=plan(mode,mask)
            for T,(Q,j) in X.items():
                Z=tuple(q if i!=j else 0 for i,q in enumerate(T));s=sign(Z)
                assert tuple(s*q if i!=j else T[j] for i,q in enumerate(Q))==T
            print(mode,mask,len(X),len({U for U,j in X.values()}),flush=True)

def tri_pattern(mode,b,shift=0):
    c=3*b+1;a=3-b;h=2+b
    T=((-c,a,h),(a,h,-c),(h,-c,a))[mode]
    return tuple(T[(i-shift)%3] for i in range(3))

@cache
def forest(mode,mask,drop_A=False,drop_B=False):
    """Parent links have unit sign plus one cached one-arc difference."""
    U=set(target_set(mode,mask));F={};formed=0
    assert not (drop_A or drop_B) or mask==7
    if drop_A:U.remove(canon(balanced(tri_pattern(mode,1,2),mask)))
    if drop_B:U.remove(canon(balanced(tri_pattern(mode,0,0),mask)))
    expected=len(U)
    while U:
        x=min(U);U.remove(x);Q=canon(x[:2]+(0,));F[x]=(None,1,Q,2);formed+=1
        queue=[x]
        for v in queue:
            for z in sorted(U):
                for s in (1,-1):
                    J=[i for i in range(3) if z[i]!=s*v[i]]
                    if len(J)==1:
                        U.remove(z);queue.append(z);F[z]=(v,s,None,J[0]);break
    assert len(F)==expected and formed==(1 if (drop_A or drop_B) else (1<<(3-mask.bit_count())))
    return F

if __name__=='__main__':
    for p in range(3):
        for b in range(1,8):
            flags=((False,False),) if b<7 else ((False,False),(True,False),(False,True),(True,True))
            for da,db in flags:
                R=forest(p,b,da,db);components=sum(v[0] is None for v in R.values())
                for z,(v,s,q,j) in R.items():
                    if v is None:
                        D=z[:j]+(0,)+z[j+1:];assert canon(D)==q
                    else:assert j in range(3) and all(z[i]==s*v[i] for i in range(3) if i!=j)
                print('forest',p,f'{b:03b}',int(da),int(db),'targets',len(R),'roots',components,'local ops',len(R)+components,flush=True)

def compact(z,marks):
    """marks[j] uses bit0 for Y1=-Y0 and bit1 for Y3=-Y2 at arc j."""
    return tuple((-x+(-1 if x<0 else 1)) if abs(x)%2==0 and m&(1<<(abs(x)//2-1)) else x for x,m in zip(z,marks,strict=True))

@cache
def partial_forest(mode,marks,drop_A=False,drop_B=False,cube_pivots=False):
    X={canon(compact((3*b+1,)*3,marks)) for b in (0,1)}
    X|={canon(compact(tri_pattern(mode,b,s),marks)) for b in (0,1) for s in range(3)}
    assert len(X)==8
    if drop_A:X.remove(canon(compact((4,4,4) if cube_pivots else tri_pattern(mode,1,2),marks)))
    if drop_B:X.remove(canon(compact((1,1,1) if cube_pivots else tri_pattern(mode,0,0),marks)))
    R={}
    while X:
        w=min(X);X.remove(w);R[w]=(None,1,canon(w[:2]+(0,)),2);Q=[w]
        for p in Q:
            for z in sorted(X):
                for s in (1,-1):
                    J=[j for j in range(3) if z[j]!=s*p[j]]
                    if len(J)==1:
                        X.remove(z);Q.append(z);R[z]=(p,s,None,J[0]);break
    return R
