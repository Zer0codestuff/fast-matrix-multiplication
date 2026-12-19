"""One- and two-defect incident mask pricing on exact (possibly uneven) outer stencils."""
from pathlib import Path
from itertools import product, permutations,combinations
import json,time,sys
from regroup_E35_band_matched import leaves,HERE,E
sys.path.insert(0,str(E))
from compare_E35_ragged_band_lift import e35_two
from replay_E51_coupled_51x62x62 import RULES,winograd_certificate
from scout_E35_outer_band_shears import check,modify,support,read,ROOT,widths

def r1(d):
    n=2*d+1
    return (2*n**3+21*n*n+28*n-33)//6-2*d*(d+1)-4*d-1
def weak(d,w):return 2*min(w,d)+int(w>=d)
def local(L,outer,U):
    K=tuple(min(max(U[i][a]for a,b in outer[i]),max(U[i][b]for a,b in outer[(i+2)%3]))for i in range(3));X=tuple(sorted(K));full=L[X]
    previous=contender=full;mode=None;repair=()
    def band(k,j):
        if j==(k+1)%3:
            h=max(U[j][b]for a,b in outer[k]if U[k][a]>=K[k])
        else:
            assert k==(j+1)%3
            h=max(U[j][a]for a,b in outer[j]if U[k][b]>=K[k])
        return max(0,K[j]-h)
    if X[-1]%2 and X[0]>=8 and X[0]==X[1]==X[2]-1:
        d=X[-1]//2;k=K.index(X[-1]);i,j=(k+1)%3,(k+2)%3
        a,b=band(k,i),band(k,j);previous=contender=min(full,e35_two(2*d+1)-max(d*a+weak(d,b),d*b+weak(d,a)))
    elif X[-1]%2 and X[0]>=8 and X[1]==X[2]==X[0]+1:
        d=X[-1]//2;s=K.index(X[0]);i,j=(s+1)%3,(s+2)%3
        for a,b in [(i,j),(j,i)]:
            v,w=band(a,b),band(b,s)
            R=r1(d)-d*(v+w)-d*int(w==2*d)
            if R<contender:
                contender=R;mode=(s,a,b);repair=(v,w)
    return previous,contender,dict(leaf=K,axis_to_native=mode,high_mask_widths=repair,prior=previous,rank=contender)if contender<previous else None
def run():
    t0=time.monotonic();L=leaves();base=dict(L)
    P=json.loads((E/'F03-OUTER-COMMON-GROUPING-cap64-mode1.json').read_text())
    for W in (*P['wins'],*json.loads((E/'F06-RAGGED-VS-PUBLISHED-HOMOGENEOUS-cap64-plus-F05.json').read_text())['largest']):
        q=tuple(sorted(W['dims']));base[q]=min(base[q],W['rank'])
    for W in json.loads((HERE/'B-E35-STRONG-RAGGED-BAND-REMATCH-CAP64-broad-placements.json').read_text())['wins']:
        q=tuple(W['shape']);base[q]=min(base[q],W['rank'])
    R=[('Strassen',(2,2,2),RULES),('Winograd',(2,2,2),winograd_certificate()['outer_signs'])]
    R=[(f,Q,tuple((a,b,(c[0],c[2],c[1],c[3]))for a,b,c in T))for f,Q,T in R]
    lib={r['file']:r for r in json.loads((ROOT/'.local/ref/renew/solven.json').read_text())['schemes']if r.get('file')}
    chosen=['known/section4/2x3x4-r20-perminov_cr58_cn82_ZT_reduced-a9fd3b4.json','known/section5/3x4x5-r48-perminov_ZT-cd8003c.json','known/section7/2x3x7-r35-perminov_ZT_v2-129ebee.json']
    for f in chosen:
        S=lib[f];Q=tuple(S['format']);T=tuple(tuple(tuple(int(v)for v in V)for V in W)for W in read(Q,S))
        R.append((f,Q,T))
    seen=set();cases=0;pot={};options={}
    for f,Q,T in R:
        G=support(T,Q);check(T,Q)
        if max(Q)==2:
            for d in range(4,23):
                n=2*d+1
                for a,b in product(range(1,d+1),repeat=2):
                    for db in (1,2):
                        if n-db<1:continue
                        W=((2*d,2*d-b),(n,n-db),(n-a,n))
                        for P0 in product(*[[(u,v),(v,u)]if u!=v else[(u,v)]for u,v in W]):
                            D=tuple(map(sum,P0))
                            if max(D)<=96:seen.add((f,G,D,P0))
        else:
            for d in range(4,16):
                for k in range(3):
                    N=tuple(2*d+(i!=k)for i in range(3))
                    ds=[(q*(n-1)+1,q*n,q*n+1)for q,n in zip(Q,N,strict=True)]
                    for D in product(*ds):
                        if max(D)>96:continue
                        for V in product(*(widths(n,q)for n,q in zip(D,Q,strict=True))):seen.add((f,G,D,V))
    for f,G,D,W in sorted(seen,key=lambda t:(t[0],t[2],t[3])):
        s=tuple(sorted(D));A=pot.setdefault(s,[base[s],base[s],None,None]);cases+=1
        Z=[local(L,T,W)for T in G];o=sum(a for a,b,c in Z);n=sum(b for a,b,c in Z)
        if o<A[0]:A[0]=o;A[2]=dict(outer=f,shape=D,widths=W)
        if n<A[1]:A[1]=n;A[3]=dict(outer=f,shape=D,widths=W,repairs=[dict(j=i,**q)for i,(a,b,q)in enumerate(Z)if q])
    W=[]
    for s,(o,n,A,B)in pot.items():
        if n<o:W.append(dict(sorted_shape=s,old=o,new=n,gain=o-n,**B))
    W.sort(key=lambda t:(-t['gain'],t['sorted_shape']))
    Q=dict(strassen_winograd_unbalanced=True,published_balanced_sources=chosen,target_shapes=len(pot),cases=cases,improved=len(W),results=W,secs=time.monotonic()-t0)
    (HERE/'B-E35-ONE-DEFECT-OUTER-FRONTIER-cap96.json').write_text(json.dumps(Q,indent=2)+'\n')
    print({k:v if k!='results'else v[:8]for k,v in Q.items()},flush=True)
if __name__=='__main__':run()
