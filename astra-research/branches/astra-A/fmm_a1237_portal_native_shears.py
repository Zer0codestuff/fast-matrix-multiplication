"""Independent native shear enumeration from pinned numeric/chart data (no remote program imported)."""
from pathlib import Path
from fractions import Fraction as Q
import itertools as it, collections as co, json, gzip, math, sys
PATH=Path('A1236/portal_input')
A=json.load(gzip.open(PATH/'twelve-chart.json.gz','rt'))
G=json.loads((PATH/'graph-and-faces.json').read_text())
AX=A['axes']
P=1000003
TAPE=[[{}for _ in range(3)] for _ in range(153)]
for ex,terms in A['tape']:
    for (i,h,k),v in terms:
        TAPE[i][h].setdefault(k,[]).append((tuple(ex),Q(v)))
def px(C,t):
    return sum(c*math.prod(Q(z)**j for z,j in zip(t,e)if j)for e,c in C)
def evaluation(t):
    q=1-Q(t[6])**2
    return [[{k:v/q for k,C in d.items()if (v:=px(C,t))}for d in W]for W in TAPE]
def pm(x,p=P):
    return x.numerator*pow(x.denominator,-1,p)%p
def ray(U):
    c=U[min(U)]
    return tuple(sorted((k,v/c)for k,v in U.items()))
def add(U,V,c):
    for k,v in V.items():
        w=U.get(k,0)+c*v
        if w:U[k]=w
        else:U.pop(k,None)
def canonical_diff(S,D):
    for i,W in D.items():
        for h in (1,2):
            k=min(S[i][h]); c=W[h].get(k,0)/S[i][h][k]
            add(W[h],S[i][h],-c);add(W[0],S[i][0],c)
    return {(i,h,k):v for i,W in D.items()for h,U in enumerate(W)for k,v in U.items()if v}
def labels(S,p=P):
    piv={}
    def append(W):
        R={k:c for k,v in W.items()if (c:=pm(v,p))}
        while R:
            k=min(R)
            v=R[k]
            if k not in piv:
                inv=pow(v,-1,p)
                piv[k]={i:w*inv%p for i,w in R.items()}
                return True
            for i,w in piv[k].items():
                a=(R.get(i,0)-v*w)%p
                if a:R[i]=a
                else:R.pop(i,None)
        return False
    for h in range(3):
        j=(h+1)%3
        for a,b in it.product(range(6),repeat=2):
            D={}
            for i,Q0 in enumerate(S):
                W=[{}, {}, {}]
                W[h]={6*(k//6)+b:x for k,x in Q0[h].items()if k%6==a}
                W[j]={6*a+k%6:-x for k,x in Q0[j].items()if k//6==b}
                D[i]=W
            append(canonical_diff(S,D))
    assert len(piv)==105
    L=[]; all_labels=[]
    for h in range(3):
        a,b=(h+1)%3,(h+2)%3
        D=co.defaultdict(list)
        for i,Q0 in enumerate(S):D[ray(Q0[h])].append(i)
        for d in D.values():
            for i,j in it.permutations(d,2):
                U,V=S[i],S[j]; k=min(U[h]); r=U[h][k]/V[h][k]
                D1={i:[{}, {}, {}],j:[{}, {}, {}]}
                D1[i][a]=U[a].copy();D1[i][a].clear();add(D1[i][a],V[a],1/r)
                D1[j][b]={k:-v for k,v in U[b].items()}
                tag=(h,i,j);all_labels.append(tag)
                if append(canonical_diff(S,D1)):L.append(tag)
    assert len(L)==48 and len(piv)==153
    return L,all_labels
def shear(S,tag,t, verify=True):
    h,i,j=tag;a,b=(h+1)%3,(h+2)%3;U,V=S[i],S[j];k=min(U[h]);g=U[h][k]/V[h][k]
    if verify: assert ray(U[h])==ray(V[h]),tag
    add(U[a],V[a],t);add(V[b],U[b],-g*t)
def trace(D):
    A,B,C=D
    return sum(a*B.get(i%6*6+k,0)*C.get(k*6+i//6,0)
               for i,a in A.items()for k in range(6))
def slope(S,tag):
    h,i,j=tag
    U=S[i].copy()
    U[(h+1)%3]=S[j][(h+1)%3]
    return trace(U)
def rankmod(cols,p):
    piv={}
    for j,d in enumerate(cols):
        R={k:c for k,v in d.items()if (c:=pm(v,p))}
        while R:
            k=min(R); v=R[k]
            if k not in piv:
                iv=pow(v,-1,p);piv[k]={i:a*iv%p for i,a in R.items()};break
            for i,a in piv[k].items():
                b=(R.get(i,0)-v*a)%p
                if b:R[i]=b
                else:R.pop(i,None)
    return len(piv)
def paired(S,h):
    a,b=(h+1)%3,(h+2)%3
    return [{36*k+l:v*w for k,v in D[a].items()for l,w in D[b].items()}for D in S]
def brent(S):
    B=co.defaultdict(Q)
    for D in S:
        for i,j,k in it.product(*D):
            B[i,j,k]+=D[0][i]*D[1][j]*D[2][k]
    want={(6*i+j,6*j+k,6*k+i)for i,j,k in it.product(range(6),repeat=3)}
    assert {k:v for k,v in B.items()if v}==dict.fromkeys(want,1)
    return 36**3
def extra_same_rays(S):
    for h in range(3):
        H=co.defaultdict(list)
        for i,D in enumerate(S):H[ray(D[h])].append(i)
        for D in H.values():
            for i,j in it.permutations(D,2): yield h,i,j
def dump_tape(path,S,data):
    data['formula']=[[[[k,str(v)] for k,v in sorted(U.items())]for U in W]for W in S]
    with Path(path).open('x')as f:json.dump(data,f);f.write('\n')
def pilot():
    B=evaluation(A['base']);L,_=labels(B)
    assert L==labels(B,1000033)[0]
    assert L[0]==(0,2,107) and L[21]==(1,145,6),(L[0],L[21])
    old=tuple(map(trace,B)); C=co.Counter(); H=[]
    for f,W in enumerate(G['maximal_faces']):
        W=set(W)
        u=[(Q((-1)**f,2+f%7)if j==54 else Q(5+i%8,8+f%5))if j in W else Q(j!=54)for i,j in enumerate(AX)]
        d=1-u[6]**2; S=evaluation(u)
        assert tuple(map(trace,S))==old
        for r,param in [(21,u[6]**2/d),(0,-(u[-1]-1)**2/u[-1])]:
            if slope(S,L[r]):C['mandatory_slope']+=1
            shear(S,L[r],param)
        for r in G['schedule']:
            if r in W:
                k=slope(S,L[r])
                if k:C['listed_slope']+=1
                shear(S,L[r],Q((-1)**r,2+r%7))
        ranks=tuple(rankmod(paired(S,j),P)for j in range(3));C[str(ranks)]+=1
        check=brent(S)
        C['brent_coefficients']+=check
        news=[]
        for tag in extra_same_rays(S):
            d=slope(S,tag)
            if d:news.append((tag,d))
        if news:
            C['face_with_nonzero_current-shear_trace_slope']+=1
            if len(H)<6:
                tag,v=news[0];r=-trace(S[tag[1]])/v
                shear(S,tag,r);assert trace(S[tag[1]])==0;brent(S)
                trial=dict(face=f,tag=tag,parameter=str(r),slope=str(v),old_trace_hist=dict(co.Counter(map(str,old))),new_trace_hist=dict(co.Counter(map(str,map(trace,S)))))
                dump_tape(f'A1236/portal-face-{f}-zero-trace-witness.json',S,trial)
                H.append({k:v for k,v in trial.items()if k!='formula'})
        if f%12==11: print('completed',f+1,dict(C),flush=True)
    data=dict(counters=dict(C),labels=L,tested_faces=144,witnesses=H)
    with Path('FMM-A1237-native-faces-trace-and-paired-pilot.json').open('x')as f:json.dump(data,f,indent=2);f.write('\n')
if __name__=='__main__': pilot()
