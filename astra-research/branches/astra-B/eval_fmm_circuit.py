"""Run a certified rational circuit, including the transposed output map.

Usage: python3 -B eval_fmm_circuit.py BEST-CERTIFICATE.json [selftest_trials]
Other callers can use Factorization.multiply(A, B) with row-major matrices.
This execution is reference quality, not a performance benchmark.
"""
from collections import defaultdict,Counter
from fractions import Fraction as F
from pathlib import Path
import sys,json,random
from rectangular_cse import load
from scheme_source import by_file

class Linear:
 def __init__(self,n):self.n=n;self.nodes=[None]*n;self.cache={};self.outputs=[]
 def scale(self,ref,c):
    i,sign=ref;c=F(c)*sign
    assert c
    if abs(c)==1:return i,int(c)
    amp=abs(c);k=i,amp
    if k not in self.cache:
        self.cache[k]=len(self.nodes);self.nodes.append(('scale',i,amp))
    return self.cache[k],1 if c>0 else -1
 def sum(self,row):
    terms=[self.scale(ref,c) for ref,c in row];assert terms
    if len(terms)==1:return terms[0]
    j=len(self.nodes);self.nodes.append(('add',terms,None));return j,1
 def basis(self,D):
    R={i:(i,1) for i in range(self.n)}
    for i,(u,v,c,d) in enumerate(D['helpers'],self.n):R[i]=self.sum([(R[u],c),(R[v],d)])
    W=[self.sum([(R[i],c) for i,c in row]) for row in D['final_rows']]
    return [(W[k][0],W[k][1]*s) for k,s in D['aliases']]
 def entry(self,E):
    D=E['data']
    if E['method']=='ratio':return self.basis(D)
    assert E['method']=='forest'
    R=self.basis(D['residual_circuit']);T={}
    for ref,(i,p,s,score) in zip(R,D['forest_tree'],strict=True):
        T[i]=ref if p<0 else self.sum([(ref,1),(T[p],s)])
    return [(T[i][0],T[i][1]*s) for i,s in D['forest_aliases']]
 @classmethod
 def load(cls,X,tag,n):
    L=cls(n);V=dict(zip(X['entry_node_ids'],L.entry(X['physical_entry_circuit']),strict=True))
    op=next(opt for opt in reversed(X['gauge_options']) if opt['tag']==tag);g={i:F(x) for i,x in op['gauges']}
    R={}
    for i,rec in X['trace_nodes']:
        if rec is None:R[i]=L.scale(V[i],g[i]);continue
        rr=rec if isinstance(rec[0],list) else zip(rec[::2],rec[1::2]);R[i]=L.sum([(R[j],F(c)*g[i]/g[j]) for j,c in rr])
    L.outputs=[(R[i][0],R[i][1]*s) for i,s in zip(X['normalized_output_ids'],X['outputs_signs'],strict=True)]
    return L,list(map(F,op['output_gauges']))
 def direct(self,inputs):
    X=list(inputs);assert len(X)==self.n
    for op,a,b in self.nodes[self.n:]:
        X.append(X[a]*b if op=='scale' else sum(X[j]*s for j,s in a))
    return [X[j]*s for j,s in self.outputs]
 def transpose(self,inputs):
    Z=defaultdict(list);assert len(inputs)==len(self.outputs)
    for (j,s),v in zip(self.outputs,inputs,strict=True):Z[j].append(s*v)
    for j in range(len(self.nodes)-1,self.n-1,-1):
        if not Z[j]:continue
        h=sum(Z[j]);op,a,b=self.nodes[j]
        if op=='scale':Z[a].append(b*h)
        else:
            for k,s in a:Z[k].append(s*h)
    return [sum(Z[i]) for i in range(self.n)]
class Factorization:
 def __init__(self,certificate):
    D=json.loads(Path(certificate).read_text());m,n,p=self.shape=tuple(D['format']);r=self.rank=D['rank']
    dims,nr,Fs,W,src=load(by_file(D['source'])[2]);assert r==nr and src==D['source']
    C=[Linear.load(X,t,n0) for X,t,n0 in zip(D['slots'],D['choices'],(m*n,n*p,p*m),strict=True)]
    self.factors=[g for g,v in C];self.W=[w/(a*b*c) for w,a,b,c in zip(W,*(v for g,v in C),strict=True)]
    assert sum(abs(w)!=1 for w in self.W)==D['adjusted_weight_count']
 def multiply(self,A,B):
    m,n,p=self.shape
    assert len(A)==m and all(len(row)==n for row in A)
    assert len(B)==n and all(len(row)==p for row in B)
    X=self.factors[0].direct(v for row in A for v in row)
    Y=self.factors[1].direct(v for row in B for v in row)
    Q=[w*x*y for w,x,y in zip(self.W,X,Y,strict=True)]
    out=self.factors[2].transpose(Q)
    return [[out[j*m+i] for j in range(p)] for i in range(m)]
if __name__=='__main__':
 env=Factorization(sys.argv[1]);m,n,p=env.shape;N=int(sys.argv[2]) if len(sys.argv)>2 else 4;rng=random.Random(9382)
 for it in range(N):
    def rnd():return F(rng.randint(-17,17),rng.randint(1,9)) if it%2 else rng.randint(-17,17)
    A=[[rnd() for _ in range(n)] for _ in range(m)];B=[[rnd() for _ in range(p)] for _ in range(n)]
    expected=[[sum(A[i][k]*B[k][j] for k in range(n)) for j in range(p)] for i in range(m)]
    got=env.multiply(A,B);assert expected==got
 print(f'{env.shape}: {N} deterministic dense integer/rational reference products passed.')
