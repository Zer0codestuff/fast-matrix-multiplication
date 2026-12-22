"""Global fixed-pair linear repair on pole-compensated 154 and generic portal153."""
from pathlib import Path
from fractions import Fraction as Q
import collections as co,itertools as it,random,json,sys
import fmm_a1237_portal_native_shears as m
from fmm_a1238_portal_parallel_exact_rebase import dependencies
P=m.P
def load(path):
    D=json.loads(Path(path).read_text());U=[[{k:Q(v)for k,v in V}for V in F]for F in D['formula']]
    return U
def columns(S,mask):
    R=[];W=(36*36,36,1)
    for i,(F,h) in enumerate(zip(S,mask)):
        a,b=(h+1)%3,(h+2)%3
        D={W[a]*j+W[b]*k:u*v for j,u in F[a].items()for k,v in F[b].items()}
        R.extend({W[h]*j+k:v for k,v in D.items()}for j in range(36))
    return R
def project(K,slot):
    return [{i%36:q for i,q in B.items()if i//36==slot} for B in K if any(i//36==slot for i in B)]
def rankprojection(v,U):
    if not v:return False
    V=[{i:Q(v)for i,v in R.items()}for R in v]
    A=len(dependencies(V,P)[0])
    B=len(dependencies(V+[U],P)[0])
    return A==B
def reconstruct(S,mask,K,slots):
    want={}
    for i in slots:
        for j,c in S[i][mask[i]].items():want[36*i+j]=-c
    A=[{i:v for i,v in R.items()if i//36 in slots}for R in K]
    R=dependencies(A+[want])[1]
    cert=next((x for x in R if x.get(len(K))),None)
    if not cert:return None
    d=cert.pop(len(K))
    delta={}
    for i,v in cert.items():m.add(delta,K[i],-v/d)
    T=[[V.copy()for V in W]for W in S]
    for i,F in enumerate(T):
        m.add(F[mask[i]],{j:v for k,v in delta.items()if k//36==i for j in [k%36]},1)
    U=[F for F in T if all(F)]
    assert len(U)<=len(S)-len(slots)
    m.brent(U)
    return U
def favorable_edges(S):
    E=[]
    for h in range(3):
        F=co.defaultdict(list)
        for i,W in enumerate(S):F[m.ray(W[h])].append(i)
        for R in F.values():
            for i,j in it.permutations(R,2):E.append((i,j,(h+1)%3,(h+2)%3))
    return E
def masks(S,N):
    rng=random.Random(1272)
    for h in range(3):yield [h]*len(S),'same'
    E=favorable_edges(S)
    for i in range(N):
        A=[rng.randrange(3)for F in S]
        if i%2:
            C={}
            F=E.copy();rng.shuffle(F)
            for x,y,a,b in F:
                if x not in C and y not in C:
                    C[x]=a;C[y]=b
            for j,h in C.items():A[j]=h
        yield A,'favor' if i%2 else 'random'
def main():
    H=[]
    for source in sys.argv[1:] or ('A1236/selected-two-pole-154-exact-seed.json',):
        S=load(source);m.brent(S)
        C=co.Counter();cand=[]
        for it0,(a,kind) in enumerate(masks(S,96)):
            Q=columns(S,a);pv,K=dependencies(Q,P);null=len(K)
            C[str((kind,null))]+=1
            if null:
                J=[i for i,F in enumerate(S)if rankprojection(project(K,i),F[a[i]])]
                if J:
                    exact=dependencies(Q)[1]
                    for r in (2,1):
                        for V in it.combinations(J,r):
                            W=reconstruct(S,a,exact,V)
                            if W is not None:
                                Z=dict(source=source,iteration=it0,kind=kind,slots=V,mask=a,n=len(W));cand.append(Z.copy())
                                m.dump_tape(f'A1236/linear-policy-{Path(source).stem}-{it0}-{len(cand)}-exact-{len(W)}.json',W,Z)
                                print('exact',Z,flush=True)
                                if len(W)<=152:raise SystemExit('verified product reduction to at most 152')
            if it0%16==15:print(source,it0+1,dict(C),'candidates',len(cand),flush=True)
        H.append(dict(source=source,counts=dict(C),candidates=cand))
    with Path('FMM-A1272-one-axis-per-slot-exact-linear-surgery-result.json').open('x')as file:json.dump(H,file,separators=(',',':'));file.write('\n')
if __name__=='__main__':main()
