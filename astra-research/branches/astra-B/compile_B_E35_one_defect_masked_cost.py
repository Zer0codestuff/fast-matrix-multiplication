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
def run(name):
    t0=time.monotonic();f=Path(name);J=json.loads(f.read_text());a,b,c=K=tuple(J['shape']);assert a+1==b==c
    d=a//2;n=b;source=J['source_rank']
    masks=[frozenset(J.get(k+'_holes',[]))for k in 'ABC'];assert any(masks)
    root=f.name.removesuffix('-certificate.json');results=[]
    expected=J['rank'];P,Q=rebase(n);Fill,S=explicit_completion(n,(0,));assert tuple(S)==K
    d0=drops(d,(0,),True)
    R=[build_map(n,k,S,Fill,P,Q,True,True,d0,tuned=True,fused=False)for k in range(3)]
    def inv(X):return [[F(str(z))for z in R]for R in zip(*Matrix(X).inv().tolist())]
    for mode in ('same_masks_no_gauge','structured_gauge'):
        I=[[[F(i==j)for j in range(k)]for i in range(k)]for k in K]
        if mode=='structured_gauge':
            G=[J['short_basis_G0'],J.get('inner_basis',J.get('inner_basis_G1',I[1])),J['long_basis_G2']]
            G=[[[F(v)for v in R]for R in X]for X in G]
        else:G=I
        H=[array(W)for W in G];A=[array(inv(W))for W in G]
        T=[];O=[];L=[]
        for k,(A0,O0)in enumerate(R):
            assert len(O0)==source
            v=(k+1)%3;Z=[]
            for x,y in product(range(K[k]),range(K[v])):
                Z.append(tuple((i*K[v]+j,u*w)for i,u in H[k][x]for j,w in A[v][y]if i*K[v]+j not in masks[k]))
            S0,S1=substitute(A0,O0,K[k]*K[v],Z);T.append(S0);O.append(S1);L.append(rows(S0))
        keep=[];sequence=[]
        for i,G0 in enumerate(zip(*O,strict=True)):
            if not all(G0):continue
            F0=[R(x)for R,x in zip(L,G0,strict=True)]
            if not all(F0):continue
            scalars,Vs=zip(*(normalize(X)for X in F0),strict=True);w=scalars[0]*scalars[1]*scalars[2]
            sequence.append((w,Vs));keep.append(i)
        rank=len(keep)
        if mode=='structured_gauge':assert rank<=expected
        doc=[]
        for k,T0 in enumerate(T):
            V,C=live(T0,[O[k][i]for i in keep]);n0=sum(1<=x<=T0.n for x in V)
            adj=rank-n0 if k==2 else 0
            doc.append(dict(phase=k,additions=C.get('A',0),scalings=C.get('S',0),inputs_reached=n0,transpose=adj,linear=sum(C.values())+adj))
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
    J0=dict(source_certificate=f.name,shape=K,results=results,scope='matched same projected tensor and structured native E35 DAG, all exact Brent coefficients; additions/subtractions plus nonunit scales, signs and copies free',seconds=time.monotonic()-t0)
    (HERE/(root+'-matched-arithmetic.json')).write_text(json.dumps(J0,indent=2)+'\n')
    print({k:v if k!='results'else [(u['mode'],u['rank'],u['linear'])for u in v]for k,v in J0.items()},flush=True)
if __name__=='__main__':run(sys.argv[1])
