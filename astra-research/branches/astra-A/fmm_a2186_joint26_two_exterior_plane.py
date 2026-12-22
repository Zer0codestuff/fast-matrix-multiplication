#!/usr/bin/env python3
'''Two distinct exterior quotient directions; exact linear-section and width tests.'''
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
from fmm_a2181_joint26_one_exterior_coset import basis
from fmm_a2027_KW_nonuniform_sections import nullspace,components
from fmm_a2036_KW_mixed_bank_lazy_circuits import analyze
from fmm_a1992_KW_rank153_F2_mod4_audit import inds,rank

def centres(values,E):
    if not values:return None
    u=min(values)
    return {u^s for s in E if all((t^u^s)in E for t in values)}

def section(X):
    if any(t is not None and not t for t in X):return False
    if any(t is None for t in X):return True
    A,B,C=sorted(X,key=len)
    return any(a^b in C for a,b in product(A,B))

def bank_test(G,H,h,d,ms):
    a,b=(h+1)%3,(h+2)%3;B={(u,v):[0]*len(G)for u,v in H}
    for i,T in enumerate(G):
        for t in T:B[t[a],t[b]][i]^=t[h]
    T=[];P=[]
    for (u,v),Y in B.items():
        q=[0]*3;q[a]=u;q[b]=v;q[h]=Y[0];T.append(q);P.append(Y)
    K=nullspace([outer(t[a],t[b],d[b])for t in T]);C=components(K,T);W=[]
    for I,K0 in C:
        bi=min(range(len(G)),key=lambda i:sum(bool(P[j][i])for j in I));
        for j in I:T[j][h]=P[j][bi]
        if len(K0)>63:W.append([len(I),len(K0),0,[1,'dimension']]);continue
        row={i:sum((v>>i&1)<<j for j,v in enumerate(K0))for i in I};E=Counter((row[i],T[i][h])for i in I);base=sum(not T[j][h]for j in I)
        n0=(len(E),base+1,3000000,ms,*(v for (k,y0),w in E.items()for v in (k,y0,w)))
        p=subprocess.run(['./FMM-A2185-weighted-rank-defect-64.bin'],input=' '.join(map(str,n0))+'\n',text=True,capture_output=True,check=True);lab,*ans=p.stdout.strip().splitlines();info=list(map(int,lab.split()));W.append([len(I),len(K0),base,info]);
        if info[0]==2:
            E0=[tuple(map(int,t.split()))for t in ans];Y,fail=analyze(E0,list(range(len(E0))));assert not fail
            for i in I:
                x0=row[i];y0=T[i][h]
                for j in sorted(Y,reverse=True):
                    if x0>>j&1:a0,b0,_=Y[j];x0^=a0;y0^=b0
                T[i][h]=y0
    T0=[t for t in T if all(t)];return T0,W

def main():
 p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--ms',type=int,default=120);p.add_argument('--sample',type=int,default=360);p.add_argument('--tag',default='scan0');Q0=p.parse_args();u=time.monotonic()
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
 R=json.load(open('FMM-A2182-scan0-joint26-one-exterior-result.json'));P=[]
 for W in R['rows']:
    h=W['axis'];a,b=(h+1)%3,(h+2)%3;F1=sorted({(t[a],t[b])for S in G for t in S});H,n,Qd=segre(F1,d[a],d[b]);E=set(H);E0={outer(x,y,d[b])for x,y in H}|{0};E2={x^y for x,y in combinations(E0,2)}|{0};red=basis([outer(x,y,d[b])for x,y in F1]);L0={};
    for Z0 in W['tested']:
        x,y=Z0['seed'];C0,_,_=segre(F1+[(x,y)],d[a],d[b]);L=sorted(set(C0)-E);assert len(L)==Z0['new'];pairs=sum(outer(*i,d[b])^outer(*j,d[b])not in E2 for i,j in combinations(L,2));L0[red(outer(x,y,d[b]))]=(pairs,(x,y),L)
    seen=set()
    for x,y in combinations(L0,2):
        q=tuple(sorted((x,y,x^y)))
        if q in seen:continue
        seen.add(q);P.append((L0[x][0]+L0[y][0]+(L0[x^y][0]if x^y in L0 else 0),h,x,y,L0[x][1],L0[y][1],F1,H,red,E0))
 P.sort(key=lambda t:(-t[0],t[1],t[2],t[3]));print('candidate planes from centerless native lines',len(P),flush=True);O=[];cnt=0;central=0;best=26
 for score,h,x,y,v,w,F1,H,red,E0 in P[:Q0.sample]:
    if time.monotonic()-u>Q0.seconds:break
    a,b=(h+1)%3,(h+2)%3;C0,_,_=segre(F1+[v,w],d[a],d[b]);groups=[set()for _ in range(4)];jx={0:0,x:1,y:2,x^y:3};
    for k,l in C0:
        z=outer(k,l,d[b]);groups[jx[red(z)]].add(z)
    if section([centres(S,E0)for S in groups[1:]]):central+=1;continue
    T,R=bank_test(G,C0,h,d,Q0.ms);assert tensor(T)==reft;w0=len(T);cnt+=1;
    C=dict(axis=h,score=score,seed=[v,w],rank=w0,coset_counts=list(map(len,groups)),blocks=R);O.append(C)
    if w0<best:
        best=w0;lift=[]
        for t in T:
            S=[]
            for i,v in enumerate(t):
                k=0
                for j in inds(v):k^=BP[i][j]
                S.append(k)
            lift.append(S)
        Full=lift+[[enc(v)for v in t]for i,t in enumerate(F0)if i not in set(U)]
        assert len(Full)==127+w0 and tensor(Full)=={(6*i+j,6*j+k,6*k+i)for i,j,k in product(range(6),repeat=3)}
        name=f'FMM-A2186-{Q0.tag}-6square-r{len(Full)}-verified-F2.txt';Path(name).write_text('6 6 6 '+str(len(Full))+'\n'+'\n'.join(' '.join(map(str,t))for t in Full)+'\n');print('ACTUAL VERIFIED',C,name,flush=True);break
    if cnt%30==0:print('done',cnt,'closed',sum(all(z[-1][0]==0 for z in o['blocks'])for o in O),'best',best,flush=True)
 stats=Counter((o['axis'],all(z[-1][0]==0 for z in o['blocks']))for o in O);print('closed statuses',sorted(stats.items()),'center',central,'best',best,flush=True)
 Path(f'FMM-A2186-{Q0.tag}-joint26-two-exterior-result.json').write_text(json.dumps(dict(source=src,d=d,best=best,checked=O,total_classes=len(P),central=central),separators=(',',':'))+'\n')
if __name__=='__main__':main()
