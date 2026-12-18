"""Independent numeric gauge cross-check: pinned generator and original cuts."""
from collections import defaultdict
from itertools import product
from math import gcd
from fractions import Fraction as F
import json,sys
from pathlib import Path
import numpy as np
import five_cut_symbolic as z
from five_cut_transport import ROOT,construct,labels,symbolic,get_seed,cut_recipe
HERE=z.HERE


def selected_square(d,chosen):
    n=2*d;P,Q=construct.basis(d);S=construct.read_lita(ROOT/'.local/ref/lita.py');U=[[] for i in range(3)];W=[];I=[]
    for i,term in enumerate(construct.square_terms(S,n)):
        if i not in chosen:continue
        w=F(1);I.append(i)
        for b,(f,denom) in enumerate(term):
            g=gcd(*f.values());A=np.zeros(n*n,dtype=np.int64);A[list(f)]=[q//g for q in f.values()]
            W0=P.T@A.reshape(n,n)@Q;U[b].append(W0);w*=F(g,denom)
        W.append(w)
    return construct.Scheme(list(map(np.array,U)),W,np.array(I))


def fix_id(i,d):return -1 if i==d else 5 if i==d-1 else i if i<5 else i+1


def ix(j,d):return divmod(j,d)[0],fix_id(j%d,d)


def ti(tag,d):return tag[0],tuple(fix_id(f,d) for f in tag[1]),tag[2][0]


def audit(d,N):
    z.init(5);S,_=get_seed();C=cut_recipe(d,S);L=labels(d);rng=np.random.default_rng(42)
    B=defaultdict(list)
    for i,T in enumerate(L):B[T[0]].append(i)
    td={int(i) for tag,b in B.items() for i in rng.choice(b,min(N,len(b)),replace=False)}
    td.update(i for i,T in enumerate(L) if T[0]=='edge' and T[1]==(0,1))
    allids=td|{i for s in C for i in s['pivots']}; W=selected_square(d,allids)
    R=[list(range(2*d)) for r in range(3)]; results=[]
    for s in range(6):
        n=cnt=0
        for k,r in enumerate(map(int,W.ids)):
            if r not in td:continue
            g=F(1);T=ti(L[r],d);cnt+=1
            for j in range(3):
                ss=(j+1)%3;A=W.factors[j][k];a,b=map(int,np.argwhere(A!=0)[0]);v0=z.eval_at(z.co(s,j,T,ix(R[j][a],d),ix(R[ss][b],d)),d-6)
                q=F(int(v0.numerator),int(v0.denominator))/int(A[a,b]);assert q
                g*=q
                locs=set(product(range(0,len(R[j]),3),range(0,len(R[ss]),3)))|set(map(tuple,np.argwhere(A!=0)))
                for a,b in locs:
                    r0=z.eval_at(z.co(s,j,T,ix(R[j][a],d),ix(R[ss][b],d)),d-6)
                    u=F(int(r0.numerator),int(r0.denominator)); assert u==q*int(A[a,b]),(s,r,j,a,b,u,q,int(A[a,b]));n+=1
            assert g==W.weights[k],(s,r,g,W.weights[k])
        line=dict(stage=s,sample_terms=cnt,coefficient_matches=n,sample_term_weight_matches=cnt)
        print(json.dumps(line),flush=True);results.append(line)
        if s==5:break
        a,b,c=C[s]['cut'];W,_=W.cut(a,b,c,C[s]['pivots']);R[a].pop(b)
    (HERE/f'five-cut-pinned-crosscheck-d{d}.json').write_text(json.dumps(results,indent=2))

if __name__=='__main__':audit(int(sys.argv[1]) if len(sys.argv)>1 else 13,int(sys.argv[2]) if len(sys.argv)>2 else 6)
