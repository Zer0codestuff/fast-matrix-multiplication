from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json

def words(d,k):return list(product(range(d),repeat=k))

def path_weight(a,h,t,w):
    out=F(1)
    for x,g,i in zip(w,h,t):out*=a[x^g][i]
    return out

def bank(a,k):
    d,r=len(a),len(a[0])
    H,W,T=words(d,k),words(d,k),words(r,k)
    b=[ [path_weight(a,h,t,w) for w in W] for h in H for t in T]
    assert all(sum(x)==len(H) for x in zip(*b))
    for ell in range(k+1):
        for w in words(d,ell):
            assert sum(path_weight(a,h,t,w)
                       for h in H for t in words(r,ell))==len(H)
    return b,len(H),len(T)

def route(a,k,k2):
    b,S,rpaths=bank(a,k);P=len(b[0]);Q=len(a)**k2
    mu=F(S,Q)
    masses=[[F(0)]*P for _ in range(Q)]
    # Before any choices, total by destination is exactly its mean.
    err=[[F(0)]*P for _ in range(Q)]
    tend=[]
    changes=0
    for row in b:
        dots=[sum(v*u for v,u in zip(x,row)) for x in err]
        j=min(range(Q),key=lambda j:(dots[j],j))
        sqnorm=sum(x*x for x in row)
        avgdot=sum(dots)/Q
        # The conditional variance reduction is the same for every candidate, and
        # equals (1 - 1/Q)*sqnorm. It cancels the new quadratic shift term.
        shift=list(map(lambda x:x/Q,row))
        before=sum(x*x for v in err for x in v)
        err=[[e-u+(x if f==j else 0) for e,u,x in zip(z,shift,row)]
             for f,z in enumerate(err)]
        after=sum(x*x for v in err for x in v)
        assert after-before==(1-F(1,Q))*sqnorm+2*(dots[j]-avgdot)
        assert after-before-(1-F(1,Q))*sqnorm<=0
        masses[j]=[x+y for x,y in zip(masses[j],row)]
        tend.append(j);changes+=1
    assert err==[[m-mu for m in r] for r in masses]
    maxin=max(map(max,masses))
    bound=maxin/mu;assert bound>=1
    M=[[[F(0)]*Q for s in range(S)] for w in range(P)]
    for i,(j,row) in enumerate(zip(tend,b)):
        s=i//rpaths
        for w,u in enumerate(row):M[w][s][j]+=u
    for w in range(P):
        for j in range(Q):assert sum(z[j] for z in M[w])==masses[j][w]
    return M,bound,changes,{'depth_from':k,'depth_to':k2,'source':S,'destination':Q,
                            'mu':str(mu),'max_in_rel':float(bound)}

def main():
    anc=Path(__file__).resolve().parents[2]/'astra-D'
    d=json.loads((anc/'verify-D791-transitive-orientation-pressure.json').read_text())
    m=F(d['padded_weight_mean'])
    a=[[F(x)/m for x in row]
       for row in zip(*d['exact_rational_weight_upper_table'])]
    assert sum(map(sum,a))==len(a)
    assert max(map(max,a))<F(453,1000)
    assert F(500,453)**32>16
    state=[[F(1),F(0),F(0),F(0)]]
    previous_bound=F(4)
    out=[];counts=0;prefix_checks=0
    for k,k2 in ((1,2),(2,2)):
        M,bound,c,z=route(a,k,k2);out.append(z);counts+=c
        d=len(a);r=len(a[0])
        for ell in range(1,k+1):
            partial=[[sum(path_weight(a,h,t,w) for t in words(r,ell))
                      for h in words(d,k)] for w in words(d,ell)]
            for s in state:
                for p in partial:
                    assert sum(x*y for x,y in zip(s,p))<=previous_bound
                    prefix_checks+=1
        state=[[sum(x*u[j] for x,u in zip(s,v)) for j in range(d**k2)]
               for s in state for v in M]
        previous_bound*=bound
        assert max(max(x) for x in state)<=previous_bound/d**k2
        assert max(map(sum,state))<=previous_bound
    print(json.dumps(dict(status='PASS',blocks=out,conditional_score_exact_checks=counts,
                          exact_intermediate_prefix_checks=prefix_checks,
                          exact_endpoint_state_vectors=len(state)),indent=2))
if __name__=='__main__':main()
