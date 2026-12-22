#!/usr/bin/env python3
'''Weighted exact one-coset checks for the 140 unresolved centerless extensions.'''
from pathlib import Path
from itertools import product,combinations
from collections import Counter
from fractions import Fraction as Q
import argparse,json,subprocess,time
from fmm_a2171_joint_nonnative_cores_union import chart,embed
from fmm_a2039_KW_rational_conic_reduction import load
from fmm_a2143_open_subtotal_compact_witnesses import coord
from fmm_a2018_KW25_binary_full_shell import tensor
from fmm_a2172_joint26_complete_binary_dyad_saturation import outer,segre
from fmm_a2027_KW_nonuniform_sections import nullspace,components
from fmm_a2036_KW_mixed_bank_lazy_circuits import analyze
from fmm_a1992_KW_rank153_F2_mod4_audit import inds,rank


def main():
 p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--ms',type=int,default=500);p.add_argument('--tag',default='scan0');p.add_argument('--one',nargs=3,type=int);Q0=p.parse_args();started=time.monotonic()
 src,F=next(load());Z=json.load(open('FMM-A2150-actual-rational-compact-cores-result.json'));assert src==Z[0]['source']==Z[1]['source'];F0=[[[Q(v.get(i,0))for i in range(36)]for v in t]for t in F];U=sorted(set(Z[0]['active']+Z[1]['active']));V=[[F0[i]for i in U]]
 for k,name in [(0,'FMM-A2166-alt23-scan0-r22-verified-Q.json'),(1,'FMM-A2157-r17-alternate-chart-lift-result-TERNARY-EXACT-0.json'),(1,'FMM-A2177-scan0-landing0-r17-exact-10.json')]:V.append([F0[i]for i in U if i not in set(Z[k]['active'])]+embed(chart(name),Z[k]['bases']))
 def enc(v):
    assert all(x.denominator%2 for x in v)
    return sum((x.numerator&1)<<i for i,x in enumerate(v))
 M=[[tuple(map(enc,t))for t in T]for T in V];A=[coord([t[h]for t in M[0]])for h in range(3)];d=[k for f,k in A]
 G=[[[A[h][0](v[h])for h in range(3)]for v in T]for T in M];reft=tensor(G[0]);assert all(tensor(T)==reft for T in G)
 BP=[]
 for h in range(3):
    v=[]
    for t in M[0]:
        x=t[h]
        if rank(v+[x])>len(v):v.append(x)
    assert len(v)==d[h];BP.append(v)
 R=json.load(open('FMM-A2182-scan0-joint26-one-exterior-result.json'));O=[];best=26;P0=[]
 for W in R['rows']:
    h=W['axis'];a,b=(h+1)%3,(h+2)%3;X=sorted({(t[a],t[b])for S in G for t in S});H,n,Qd=segre(X,d[a],d[b]);E=set(H);E0={outer(x,y,d[b])for x,y in H}|{0};E2={x^y for x,y in combinations(E0,2)}|{0};
    for Z0 in W['tested']:
        x,y=Z0['seed'];C0,_,_=segre(X+[(x,y)],d[a],d[b]);L=sorted(set(C0)-E);assert len(L)==Z0['new'];pairs=[(i,j)for i,j in combinations(L,2)if outer(*i,d[b])^outer(*j,d[b])not in E2];P0.append((len(pairs),h,x,y,L,pairs,H))
 print('exception classes',Counter((h,bool(k))for k,h,*z in P0),'discordant pair totals',sum(k for k,*v in P0),flush=True);P0.sort(key=lambda t:(-t[0],-len(t[4])))
 for score,h,x,y,L,pairs,H in P0:
    if Q0.one and [h,x,y]!=Q0.one:continue
    if time.monotonic()-started>Q0.seconds:break
    a,b=(h+1)%3,(h+2)%3;B={(u,v):[0]*len(G)for u,v in H+L};
    for i,T in enumerate(G):
        for t in T:B[t[a],t[b]][i]^=t[h]
    T=[];P=[]
    for (u,v),Y in B.items():
        q=[0]*3;q[a]=u;q[b]=v;q[h]=Y[0];T.append(q);P.append(Y)
    K=nullspace([outer(t[a],t[b],d[b])for t in T]);C=components(K,T);W=[]
    for I,K0 in C:
        bi=min(range(len(G)),key=lambda i:sum(bool(P[j][i])for j in I));
        for j in I:T[j][h]=P[j][bi]
        row={i:sum((v>>i&1)<<j for j,v in enumerate(K0))for i in I};E=Counter((row[i],T[i][h])for i in I);base=sum(not T[j][h]for j in I)
        n0=(len(E),base+1,3000000,Q0.ms,*(v for (k,y0),w in E.items()for v in (k,y0,w)))
        p=subprocess.run(['./fmm_a2044_KW_weighted_rank_defect'],input=' '.join(map(str,n0))+'\n',text=True,capture_output=True,check=True);lab,*ans=p.stdout.strip().splitlines();info=list(map(int,lab.split()));W.append([len(I),len(K0),base,info]);
        if info[0]==2:
            E0=[tuple(map(int,t.split()))for t in ans];Y,fail=analyze(E0,list(range(len(E0))));assert not fail
            for i in I:
                x0=row[i];y0=T[i][h]
                for j in sorted(Y,reverse=True):
                    if x0>>j&1:a0,b0,_=Y[j];x0^=a0;y0^=b0
                T[i][h]=y0
    T0=[t for t in T if all(t)];assert tensor(T0)==reft;w=len(T0)
    rec=dict(axis=h,seed=[x,y],dyads=len(L),discordant=score,rank=w,blocks=W);O.append(rec)
    if w<best:
        best=w;lift=[]
        for t in T0:
            S=[]
            for i,v in enumerate(t):
                k=0
                for j in inds(v):k^=BP[i][j]
                S.append(k)
            lift.append(S)
        Full=lift+[[enc(v)for v in t]for i,t in enumerate(F0)if i not in set(U)]
        assert len(Full)==127+w and tensor(Full)=={(6*i+j,6*j+k,6*k+i)for i,j,k in product(range(6),repeat=3)}
        name=f'FMM-A2183-{Q0.tag}-6square-r{len(Full)}-verified-F2.txt';Path(name).write_text('6 6 6 '+str(len(Full))+'\n'+'\n'.join(' '.join(map(str,t))for t in Full)+'\n');print('ACTUAL VERIFIED',rec,name,flush=True);break
    if len(O)%15==0:print('done',len(O),'statuses',Counter(tuple(e[-1][0]for e in o['blocks'])for o in O),flush=True)
 stats=Counter((o['axis'],all(z[-1][0]==0 for z in o['blocks']))for o in O);print('closed statuses',sorted(stats.items()),'best',best,flush=True)
 Path(f'FMM-A2183-{Q0.tag}-joint26-centerless-exact-result.json').write_text(json.dumps(dict(source=src,d=d,best=best,checked=O,total_classes=len(P0),pair_conflicts=sum(k for k,*z in P0)),separators=(',',':'))+'\n')
if __name__=='__main__':main()
