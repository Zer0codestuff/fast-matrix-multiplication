"""Matched structured arithmetic to assess gauges on the same one-defect masked tensor."""
from pathlib import Path
from fractions import Fraction as F
import gzip,sys,json,time,subprocess,hashlib
from itertools import product
from sympy import Matrix
from complete_fmm_crop import rows
from install_E51_column_aggregate import normalize,write
from compile_E35_odd_steiner import build_map,rebase,explicit_completion,drops
from compile_E35_punctured_band_cost import substitute
from evaluate_mod_fmm import live
HERE=Path(__file__).resolve().parent

def array(A):
    return [tuple((i,F(v))for i,v in enumerate(R)if v)for R in A]
from e12_circuit import Tape
from collections import defaultdict

def separated_substitute(S,O,m,n,H,A,mask,axis,weight_group):
    T=Tape(m*n)
    Z=[[T.zero if i*n+j in mask else T.atom(i*n+j)for j in range(n)]for i in range(m)]
    def accumulate(W):
        if not weight_group:return sum((x*v for x,v in W),T.zero)
        H=defaultdict(list)
        for x,v in W:
            if not x.x:continue
            H[abs(v)].append(x if v>0 else -x)
        return sum((sum(V,T.zero)*c for c,V in H.items()),T.zero)
    if axis==0:
        G=[[accumulate((Z[i][j],a)for i,a in H[x])for j in range(n)]for x in range(m)]
        C=[accumulate((G[x][j],b)for j,b in A[y])for x in range(m)for y in range(n)]
    else:
        G=[[accumulate((Z[i][j],b)for j,b in A[y])for y in range(n)]for i in range(m)]
        C=[accumulate((G[i][y],a)for i,a in H[x])for x in range(m)for y in range(n)]
    V=[T.zero,*C];assert len(V)==S.n+1
    def atom(j):return V[j]if j>=0 else -V[-j]
    for k,i,j in S.code[S.n+1:]:V.append(atom(i)+atom(j)if k=='A'else atom(i)*j)
    return T,[atom(u).x for u in O]

def run(name):
    t0=time.monotonic();f=Path(name);J=json.loads(f.read_text());a,b,c=K=tuple(J['shape']);assert a+1==b==c
    d=a//2;n=b;source=J['source_rank']
    masks=[frozenset(J.get(k+'_holes',[]))for k in 'ABC'];assert any(masks)
    root=f.name.removesuffix('-certificate.json')+'-phasewise-separated';results=[]
    expected=J['rank'];P,Q=rebase(n);Fill,S=explicit_completion(n,(0,));assert tuple(S)==K
    d0=drops(d,(0,),True)
    R=[[build_map(n,k,S,Fill,P,Q,True,True,d0,tuned=True,fused=v)for v in (False,True)]for k in range(3)]
    def inv(X):return [[F(str(z))for z in R]for R in zip(*Matrix(X).inv().tolist())]
    for mode in ('same_masks_no_gauge','structured_gauge'):
        I=[[[F(i==j)for j in range(k)]for i in range(k)]for k in K]
        if mode=='structured_gauge':
            G=[J['short_basis_G0'],J.get('inner_basis',J.get('inner_basis_G1',I[1])),J['long_basis_G2']]
            G=[[[F(v)for v in R]for R in X]for X in G]
        else:G=I
        H=[array(W)for W in G];A=[array(inv(W))for W in G]
        C=[]
        for k,Q0 in enumerate(R):
            v=(k+1)%3;Z=[]
            for x,y in product(range(K[k]),range(K[v])):
                Z.append(tuple((i*K[v]+j,u*w)for i,u in H[k][x]for j,w in A[v][y]if i*K[v]+j not in masks[k]))
            Q1=[]
            for fused,(A0,O0) in enumerate(Q0):
                assert len(O0)==source
                for kind in ('flat','row_then_col','col_then_row','grouped_row_then_col','grouped_col_then_row'):
                    if kind=='flat': S0,S1=substitute(A0,O0,K[k]*K[v],Z)
                    else:S0,S1=separated_substitute(A0,O0,K[k],K[v],H[k],A[v],masks[k],int('col_then' in kind),kind.startswith('grouped'))
                    L0=rows(S0);D=[L0(v)if v else {} for v in S1];Q1.append((S0,S1,D,bool(fused),kind))
            assert all(Q1[0][2]==v[2]for v in Q1),f'Separated form mismatch phase {k}' 
            C.append(Q1)
        keep=[];sequence=[]
        for i,G0 in enumerate(zip(*(Q0[0][2]for Q0 in C),strict=True)):
            if not all(G0):continue
            scalars,Vs=zip(*(normalize(X)for X in G0),strict=True);w=scalars[0]*scalars[1]*scalars[2]
            sequence.append((w,Vs));keep.append(i)
        rank=len(keep)
        if mode=='structured_gauge':assert rank<=expected
        doc=[]
        for k,Q0 in enumerate(C):
            arr=[]
            for T0,O0,L0,fused,kind in Q0:
                V,D=live(T0,[O0[i]for i in keep]);n0=sum(1<=x<=T0.n for x in V);adj=rank-n0 if k==2 else 0
                arr.append(dict(phase=k,fused=fused,substitution=kind,additions=D.get('A',0),scalings=D.get('S',0),inputs_reached=n0,transpose=adj,linear=sum(D.values())+adj))
            doc.append(dict(min(arr,key=lambda v:v['linear']),alternatives=arr))
        stem=HERE/(root+'-'+mode+'.txt.gz');h=hashlib.sha256()
        with gzip.GzipFile(filename=str(stem),mode='wb',mtime=0,compresslevel=3)as z:
            def put(q):h.update(q);z.write(q)
            put(f'FMMQ1 {a} {b} {c} {rank}\n'.encode())
            class Sink:
                def write(self,q):put(q)
            for w,G in sequence:write(Sink(),w,G)
        cmd=['./verify_staircase_FMMQ.run',str(stem),*(f'{k}:{i}'for k,V in enumerate(masks)for i in sorted(V))]
        raw=subprocess.check_output(cmd,text=True);test=json.loads(raw);assert test['rank']==rank and test['violations']==0
        stem.with_name(stem.name.removesuffix('.txt.gz')+'.verify.log').write_text(raw)
        results.append(dict(mode=mode,rank=rank,phases=doc,linear=sum(v['linear']for v in doc),verified_exact=test,archive=stem.name,sha256_uncompressed=h.hexdigest()))
    J0=dict(source_certificate=f.name,shape=K,results=results,scope='matched same projected tensor and per-phase minimum of coefficient-identical structured E35 DAGs and separable coordinate gauges, all exact Brent coefficients; additions/subtractions plus nonunit scales, signs and copies free',seconds=time.monotonic()-t0)
    (HERE/(root+'-matched-arithmetic.json')).write_text(json.dumps(J0,indent=2)+'\n')
    print({k:v if k!='results'else [(u['mode'],u['rank'],u['linear'])for u in v]for k,v in J0.items()},flush=True)
if __name__=='__main__':run(sys.argv[1])
