"""Independently verify the frozen 32 native DPS-201 terms and exact 17-term residual."""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from itertools import product
import json
from verify_tensor import read,check
D=Path(__file__).resolve().parent
F=D.parent/'astra-F'/'rank48-public'
N='4x4x4_48_201'
def sms(path):
    Y=[line.split() for line in path.read_text().splitlines() if line.strip() and not line.startswith('#')]
    assert Y[0][2]=='R' and Y[-1]==['0','0','0']
    n,m=map(int,Y.pop(0)[:2]);M=[[Q(0)]*m for _ in range(n)]
    seen=set()
    for a,b,w in Y[:-1]:
        i,j=int(a)-1,int(b)-1
        assert (i,j) not in seen;seen.add((i,j));M[i][j]=Q(w)
    return M

def dense(sparse,n):
    M=[Q(0)]*n
    for i,w in sparse:M[i]=Q(w)
    return M

def counts(T):
    A=[Q(0)]*4096
    for row in T:
        S=[[(i,x) for i,x in enumerate(v) if x] for v in row]
        for (i,u),(j,v),(k,w) in product(*S):
            A[256*i+16*j+k]+=u*v*w
    return A

def main():
    src=[F/(N+'_'+s+'.sms') for s in 'LRP']
    L,R,P=map(sms,src)
    T0=[[L[i],R[i],[P[4*c+a][i] for a in range(4) for c in range(4)]] for i in range(48)]
    target=[Q(0)]*4096
    for a,b,c in product(range(4),repeat=3):
        target[256*(4*a+b)+16*(4*b+c)+4*c+a]=Q(1)
    assert counts(T0)==target
    Q0=json.loads((F/(N+'_verified_anchored_integer_rank49.json')).read_text())
    path=F/(N+'_verified_anchored_integer_rank49_FMMQ1.txt.gz')
    shape,terms,ring,layout,h=read(path)
    assert len(terms)==49 and shape==(4,4,4) and all(t[0]==1 for t in terms)
    T=[[dense(v,16) for v in t[1:]] for t in terms]
    assert T==Q0['factors'] and layout=='trace'
    G=json.loads((F/(N+'_fractionality_graph.json')).read_text())
    ids=Q0['frozen_ids'];assert ids==G['independent_set'] and len(ids)==len(set(ids))==32
    assert all(T[i]==T0[i] for i in ids)
    assert all(T[i]!=T0[i] for i in range(48) if i not in ids)
    A=counts(T[i] for i in ids);B=counts(T[i] for i in range(49) if i not in ids)
    assert all(a.denominator==b.denominator==1 and a+b==c for a,b,c in zip(A,B,target))
    expected=json.loads((F/(N+'_residual_8cube.json')).read_text())
    I,E=expected['ambient_integer_retractions'],expected['ambient_integer_embeddings']
    for i in range(3):
        for j,k in product(range(8),repeat=2):
            assert sum(I[i][j][h]*E[i][h][k] for h in range(16))==int(j==k)
    out=dict(anchored_native_factors_identical=len(ids),anchored_source_ids=ids,original_rank=48,new_rank=49,
        unfrozen_old_products_replaced=16,residual_products=17,exact_original_Brent=4096,
        exact_new_Brent=4096,new_integer=True,brent_violations=0,sha256_uncompressed=h,
        original_source_sha256={f.name:sha256(f.read_bytes()).hexdigest() for f in src})
    compressed=[]
    for j in range(len(T)):
        if j in ids:continue
        row=[]
        for a,v in enumerate(T[j]):
            q=[sum(x*y for x,y in zip(s,v)) for s in I[a]]
            back=[sum(a*b for a,b in zip(s,q)) for s in E[a]]
            assert back==v and all(w.denominator==1 for w in q)
            row.append(q)
        compressed.append(row)
    q=[Q(0)]*512
    for a,b,c in compressed:
        for i,j,k in product(range(8),repeat=3):
            q[64*i+8*j+k]+=a[i]*b[j]*c[k]
    assert q==expected['residual']
    out.update(checked_integer_retraction=True,compact_residual_identity_equations=512,
               max_coeff=max(int(abs(q)) for t in T for g in t for q in g))
    (D/'audit_F_DPS201_native_anchors_result.json').write_text(json.dumps(out,indent=2)+'\n')
    print(out,flush=True)
if __name__=='__main__':main()
