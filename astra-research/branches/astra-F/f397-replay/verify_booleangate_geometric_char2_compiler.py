from pathlib import Path
from itertools import product,combinations
import json,random

root=Path(__file__).parent.parent
a={};exec((Path(__file__).parent/'extract_port_schur_equations.py').read_text().split("if __name__")[0],a)
b={};exec((root/'f394-replay/scout_multiway_boolean_port_gadget.py').read_text().split('def main():')[0],b)
c={};exec((root/'f389-replay/verify_multiway_prime_profile_compiler.py').read_text().split('case=[]; exch=0;')[0],c)
d=a['Schur'];fmt=a['fmt'];base=[list(row) for row in a['A']];u=list(a['u']);u7=u+[0]
A=[row+[int(i==5)] for i,row in enumerate(base)]+[[0,0,0,0,0,1,0]]
fields_theory=[]
five=[
    ((0,1,2,3,4),(0,2),(1,4),{(1,3):'t+1'}),
    ((0,1,2,3,5),(0,1),(3,5),{(3,2):'t'}),
    ((0,1,2,4,5),(0,1),(4,5),{(4,2):'t+1'}),
    ((0,1,3,4,5),(0,1),(3,5),{(3,4):'d',(3,0):'td+t+ad+d'}),
    ((0,2,3,4,5),(0,2),(4,5),{(3,0):'t'}),
    ((1,2,3,4,5),(1,2),(4,5),{(3,1):'t+1'})
]
for S,R,C,need in five:
    _,_,delta,Es=d(S,2,R,C);assert fmt(delta)=='1'
    for pos,x in need.items():assert fmt(Es[pos])==x
R,C=(0,1,3),(2,4,5)
_,_,delta,Es=d(tuple(range(6)),3,R,C);assert fmt(delta)=='t'
assert [fmt(Es[z]) for z in [(2,0),(2,1),(4,0)]]==['ta+tc+t','tb+tc+t+c','t^2e+tae+te+t']
assert [a['fmt'](a['T'][i][j]) for i in R for j in C]==['t','1','1','t','0','1','t','0','0']
assert [int(i==5) for i in R]==[0,0,0] and int(5 not in R)==1

# Local exact exhaustive validation at F2 and F4 independently of the symbolic table.
profile4,wit4=b['profile'](A,u7)
assert profile4==[3,3,4,4,5]
def prof2(A,u):
    n=len(u);best=[n+1]*(3);best[2]=n;j=0
    for ds in product((0,1,4),repeat=n):
        S=[i for i in range(n)if ds[i]<4];delta=n-len(S)
        X=[[ds[i] if i==j else A[i][j] for j in S]for i in S]
        if not any(u[i] for i in S):best[2]=min(best[2],delta+c['rank'](X,2));continue
        i=next(i for i in S if u[i]);T=[j for j in S if j!=i]
        Z=[[(ds[x] if x==y else A[x][y])^(u[x]*A[i][y])^(u[y]*A[x][i])^(u[x]*u[y]*ds[i])for y in T]for x in T]
        H=[A[i][x]^(u[x]*ds[i])for x in T]
        r,sol=b['R']([row+[h]for row,h in zip(Z,H)],len(T),True)
        s=2 if sol is None else ds[i]^(sum(x*y for x,y in zip(sol,H))%2)
        best[s]=min(best[s],delta+r+2*(s==2));j+=1
    return best,j
profile2,probe_checks=prof2(A,u7);assert profile2==[3,3,5]

# Find a genuine larger-field counterexample to removing the extra leaf.
# This is a separate falsification fixture, not evidence for the symbolic lower.
_,add,mul=c['field'](2,3,(1,1,0))
iv={x:row.index(1) for x,row in enumerate(mul) if x}
def rank8(X):
    C=[list(row) for row in X];r=0
    for j in range(len(C[0])):
        k=next((k for k in range(r,len(C)) if C[k][j]),None)
        if k is None:continue
        C[k],C[r]=C[r],C[k];C[r]=[mul[x][iv[C[r][j]]] for x in C[r]]
        for k in range(r+1,len(C)):
            a=C[k][j];C[k]=[x^mul[a][y]for x,y in zip(C[k],C[r])]
        r+=1
        if r==len(C):break
    return r
bare8=None
for t,z in product(range(2,8),range(2,8)):
    if mul[t^1][mul[z][z]]^mul[t][z]^t:continue
    c0=z^t; a0=c0^1; e0=iv[z]; f0=z^1; d0=t^mul[t][iv[mul[t^1][z]]]; b0=mul[iv[t]][mul[t][c0]^t^c0]
    D=(a0,b0,c0,d0,e0,f0)
    B=[[D[i] if i==j else base[i][j]^(t*u[i]*u[j]) for j in range(6)]for i in range(6)]
    assert rank8(B)==3 and rank8([row+[u[i]]for i,row in enumerate(B)])==4
    K=[row+[int(i==5)]for i,row in enumerate(B)]+[[0,0,0,0,0,1,0]]
    assert rank8(K)>=4
    bare8=dict(t=t,z=z,shifted_diagonal=D);break
assert bare8 is not None

rng=random.Random(397)
def opt(G,maydelete):
    n=len(G);best=n+1;arg=None
    for ds in product((0,1,2) if maydelete else (0,1),repeat=n):
        S=[i for i in range(n)if ds[i]!=2]; delta=n-len(S)
        B=[[ds[i] if i==j else G[i][j]for j in S]for i in S]
        s=delta+c['rank'](B,2)
        if s<best:best,arg=s,ds
    return best,arg
def pendant(G):
    n=len(G);return [row+[int(i==j) for j in range(n)]for i,row in enumerate(G)] + [[int(i==j)for j in range(n)]+[0]*n for i in range(n)]
def compose(G,D):
    # Realize the actual 4-survivor Gram on each 7-site gadget.
    n=len(G);S=[[0,2,3,6]if x==0 else [1,3,4,6]for x in D]
    B=[[0]*(4*n)for _ in range(4*n)]
    for v,w,i,j in product(range(n),range(n),range(4),range(4)):
        x,y=S[v][i],S[w][j]
        if v==w:
            if x!=y:B[4*v+i][4*w+j]=A[x][y]
            else:B[4*v+i][4*w+j]=D[v]*u7[x]
        else:B[4*v+i][4*w+j]=G[v][w]*u7[x]*u7[y]
    return c['rank'](B,2)

end_to_end=0
for n in (2,3,4,5):
    E=list(combinations(range(n),2))
    hits=product(range(2),repeat=len(E)) if n<=4 else (tuple(rng.randrange(2) for _ in E)for _ in range(24))
    for mask in hits:
        G=[[0]*n for _ in range(n)]
        for (i,j),v in zip(E,mask):G[i][j]=G[j][i]=v
        f,_=opt(G,True)
        H=pendant(G);w,D=opt(H,False)
        assert w==n+f and compose(H,D)==w
        assert 6*n+compose(H,D)==7*n+f;end_to_end+=1

out=dict(status='PASS',five_set_symbolic_minors=7,six_set_symbolic_pivot_and_minors=12,F2_profile=profile2,F4_profile=profile4,F2_enumerated_states=3**7,F4_enumerated_states=5**7,F8_bare_gadget_counterexample=bare8,pendant_and_integrated_completion_fixtures=end_to_end)
Path(__file__).with_name('result.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out))

