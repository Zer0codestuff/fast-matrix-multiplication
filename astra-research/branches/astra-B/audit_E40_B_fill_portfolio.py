"""Exact affine zero-cohort selection for the complete odd E40 B row space."""
from collections import defaultdict,Counter
from fractions import Fraction as F
from random import Random
from functools import cache
from pathlib import Path
import sys,json,time
from E37_odd_deleted_row_fill import tkey,multi_ghost
from compile_E35_odd_steiner import build_map, raw_module, rebase, explicit_completion, drops,trace,live,E,HERE,N,System
from complete_fmm_crop import rows
from audit_E38_exact_pair_union import apply

def run(cert,trials=8,clean=True):
    start=time.monotonic();Z=json.loads(cert.read_text());a,b,n=Z['shape'];assert n%2==1;d=n//2;P,Q=rebase(n);Fill,S=explicit_completion(n,(0,1));M=raw_module(n,False)
    KK=Z['cuts'];projections=tuple((p,d,tuple(d+j for j in q)) for p,q in enumerate(KK));old=drops(d,(0,1),True)
    if clean:
        for k in (4,11):old.remove(('edge',(2,3),k));old.add(('edge',(1,2),k))
    tags=[(k,w,h) for f,T in trace(M,d) for (k,w,h) in T if (k,w,h) not in old];I={tkey(t):i for i,t in enumerate(tags)};anchor=(1,2) if clean else None
    if not clean:raise ValueError('portfolio baseline uses the verified clean A fill')
    Ap,H=multi_ghost(I,d,tuple(KK[0]),True)
    A0,V0=build_map(n,0,S,Fill,P,Q,True,True,old,tuned=True,external=True,project=projections,gamma_anchor=anchor)
    A1,V1=build_map(n,0,S,Fill,P,Q,True,True,old,tuned=True,external=True,project=projections,gamma_anchor=anchor,row_ghost=True)
    C,O=build_map(n,2,S,Fill,P,Q,True,True,old,tuned=True,external=True,project=projections);AR=rows(A0);CR=rows(C)
    AA=[sum((u*N(A0,V0[i]) for i,u in H[h*d+j].items()),A0.zero) if j<d else A0.zero for h in range(len(KK[0])) for j in range(b)]
    @cache
    def adjusted(i):
        if i<0:return -adjusted(-i)
        if not i:return A0.zero
        if i<=A0.n:return A0.atom(i-1)
        if i<=A1.n:return AA[i-A0.n-1]
        k,x,y=A1.code[i];return adjusted(x)+adjusted(y) if k=='A' else adjusted(x)*y
    support=[i for i in range(len(tags)) if i not in set(Ap) and CR(O[i]) and AR(adjusted(V1[i]).x)];print('survivors A,C',len(support),flush=True)
    B,U0=build_map(n,1,S,Fill,P,Q,True,True,old,tuned=True,external=True,project=projections)
    BB,U1=build_map(n,1,S,Fill,P,Q,True,True,old,tuned=True,external=True,project=projections,row_ghost=True)
    @cache
    def Df(i):
        if i<0:return {p:-v for p,v in Df(-i).items()}
        if i<=B.n:return {}
        if i<=BB.n:return {i-B.n-1:F(1)}
        k,x,y=BB.code[i]
        if k=='S':return {j:v*y for j,v in Df(x).items()}
        return apply(dict(Df(x)),Df(y),F(1))
    R0=rows(B);groups=defaultdict(list);quiet=0;fixed=0
    for i in support:
        L=Df(U1[i]);R=R0(U0[i]);
        if not L:
            if not R:fixed+=1
            continue
        z=L[min(L)];l=tuple((j,w/z) for j,w in sorted(L.items()));r=tuple((j,-w/z) for j,w in sorted(R.items()));groups[l,r].append(i)
    V=[(dict(L),dict(R),len(J),J) for (L,R),J in groups.items()];protect=[i for i,D in enumerate(V) if not D[1]];normal=[i for i,D in enumerate(V) if D[1]];G={j:i for i,(_,_,_,J) in enumerate(V) for j in J};E0=[I[tkey(t)] for t in Z['pivots'][len(KK[0])*(d-1):]];base=[G[i] for i in E0 if i in G]
    dim=BB.n-B.n;print('groups',len(V),'weights',dict(Counter(k for x,y,k,j in V)),'protect',len(protect),'fixed',fixed,'ghost variables',dim,'reference archive',Z['rank'],flush=True)
    B0=System()
    for i in protect:
        A0,D,k,_=V[i];assert B0.add(A0,D,i)[0]>=0
    menus=[base,sorted(normal,key=lambda j:(-V[j][2],len(V[j][0]),j)),sorted(normal,key=lambda j:(-V[j][2],len(V[j][1]),len(V[j][0]),j))];best=None;random=Random(519700+n)
    def evaluate(P):
        H=P.solution(dim);Z=[]
        for i,(l,r,w,J) in enumerate(V):
            X=dict(r)
            for k,v in l.items():apply(X,H[k],-v)
            if not X:Z.extend(J)
        return H,Z
    out=[]
    for i in range(trials):
        if i<len(menus):cand=menus[i]
        else:
            cand=normal[:];random.shuffle(cand);cand.sort(key=lambda j:-V[j][2]);
        D=B0.copy();keep=[]
        for j in [*cand,*base,*normal]:
            A0,R,w,_=V[j];ans,_=D.add(A0,R,j)
            if ans>0:keep.append(j)
            if len(D.R)==dim:break
        H,killed=evaluate(D);q=(len(killed),-sum(map(len,H)));rec=dict(trial=i,killed_affine=len(killed),new_rank=len(support)-fixed-len(killed),physical_coefficients=-q[1],added_independent=len(keep));out.append(rec);print(rec,'elapsed',round(time.monotonic()-start,1),flush=True)
        if best is None or q>best[0]:best=(q,H,killed,keep)
    q,H,killed,keep=best;obj=dict(shape=Z['shape'],cutlists=KK,clean_gamma=clean,scope='E40 two cuts, all A+C-zero tags fixed exactly; optimize affine B fill only; cubic pair corrections not included.',
         rank=len(support)-fixed-len(killed),value_baseline=out[0],reference_standard_rank=Z['rank'],protected_prior_count=sum(V[i][2] for i in protect),protected_rank=len(B0.R),candidate_group_histogram=dict(Counter(k for x,y,k,j in V)),
         formulas=[[(p,str(w)) for p,w in sorted(x.items())] for x in H],sources=[cert.name],case_results=out,chosen_tags=[[tags[j] for j in V[i][3]] for i in keep],exact_killed_tags=[tags[i] for i in killed],seconds=time.monotonic()-start)
    (HERE/f'E40-B-FILL-PORTFOLIO-n{n}-k{len(KK[0])}l{len(KK[1])}.json').write_text(json.dumps(obj,indent=2)+'\n')
if __name__=='__main__':run(Path(sys.argv[1]),int(sys.argv[2]) if len(sys.argv)>2 else 8)
