"""Certify arithmetic graft overhead for all rank-minus-one triangle-bridge files."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from pathlib import Path
import gzip,hashlib,json,sys
from rectangular_cse import load
from graft_triangle_bridge import canonical
from graft_known_pairs import solve_pair

C=Path('../astra-C')

def read(path,sha):
 h=hashlib.sha256();D=[[],[],[]];w=[]
 with gzip.open(path,'rb') as f:
    header=f.readline();h.update(header);tag,m,n,p,r=header.split();assert tag==b'FMMQ1';r=int(r)
    for line in f:
        h.update(line);x=list(map(int,line.split()));w.append(F(*x[:2]));k=2
        for Y in D:
            h0=x[k];Y.append(tuple(zip(x[k+1:k+1+2*h0:2],x[k+2:k+1+2*h0:2],strict=True)));k+=1+2*h0
        assert k==len(x)
 assert len(w)==r and h.hexdigest()==sha
 return r,D,w

def datum(Z,W):
 out=[]
 for w,A,B,C in zip(W,*Z,strict=True):
    p,a=canonical(A);q,b=canonical(B);r,c=canonical(C);out.append((p,q,r,w*a*b*c))
 return Counter(out),out

def find(A,B,roots):
 have={canonical(x)[0]:i for i,x in enumerate(A)};want={canonical(x)[0] for x in B}
 old_relevant=sorted(set(roots)|{i for k,i in have.items() if k not in want})
 V=[dict(x) for x in A];S=[set(x) for x in V];inv=defaultdict(set)
 for i,keys in enumerate(S):
    for k in keys:inv[k].add(i)
 refs=[(k,V[k]) for k in old_relevant];fallback=[];recipes=[];matched=0
 for j,row in enumerate(B):
    z,a=canonical(row)
    if z in have:
        matched+=1;continue
    T=dict(row);found=None
    for K,A0 in refs:
        missing=set(T)-set(A0);ids=set.intersection(*(inv[k] for k in missing)) if missing else range(len(A))
        for b in sorted(ids):
            if b==K:continue
            v=solve_pair(A0,V[b],T)
            if v is not None:found=([K,b],v);break
        if found is not None:break
    if found is None:
        fallback.append(j);continue
    ids,coef=found;verify=defaultdict(F)
    for i,c in zip(ids,coef,strict=True):
        for k,v in (V[i] if isinstance(i,int) else dict(B[int(i.split(':')[1])])).items():verify[k]+=c*v
    assert T=={k:c for k,c in verify.items() if c}
    recipes.append(dict(new_index=j,parents=ids,coeffs=list(map(str,coef))));refs.append((f'new:{j}',T));have[z]=j
 return dict(novel_recipes=recipes,missing=fallback,proportional_or_duplicate=matched)

if __name__=='__main__':
 src=json.loads((C/'C-FMM-17-final-summary.json').read_text());out={}
 for shape,rec in src['certificates'].items():
    if len(sys.argv)>1 and shape not in sys.argv[1:]:continue
    d,rank,A,W,p0=load(shape);r,B,Q=read(C/rec['file'],rec['sha256_uncompressed']);assert r==rank-1==rec['new']
    orig,O=datum(A,W);mod,N=datum(B,Q);removed=orig-mod;added=mod-orig;lost=[i for i,x in enumerate(O) if x in removed]
    L=[find(X,Y,lost) for X,Y in zip(A,B,strict=True)];c=sum(len(o['novel_recipes']) for o in L);missing=sum(len(o['missing']) for o in L)
    terms=sum(added.values());z=dict(original_rank=rank,new_rank=r,old_source=p0,new_source=rec['file'],new_sha256=rec['sha256_uncompressed'],lost_indices=lost,
        number_removed=sum(removed.values()),number_added=terms,novel_counts=[len(o['novel_recipes']) for o in L],recipes=L,missing=missing)
    if not missing and not L[2]['novel_recipes']:z.update(additions_overhead=c-1,scaling_overhead=c+terms,linear_overhead=2*c+terms-1)
    out[shape]=z;print(shape,z['novel_counts'],missing,z.get('linear_overhead'),flush=True)
 Path('B-C-TRANSFER-CERTIFICATES.json').write_text(json.dumps(out,indent=2)+'\n')
 print('total',len(out),'bounded',sum('linear_overhead' in v for v in out.values()))
