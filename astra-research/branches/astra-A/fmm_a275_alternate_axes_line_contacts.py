"""Rational contact discovery on the exact new fixed-U/fixed-V projective line bouquet."""
from fmm_a262_affine_critical_contacts import roots,F
from pathlib import Path
from itertools import combinations
from collections import defaultdict, Counter
from math import gcd
import json, argparse, time

def prop(u,v):
 h=next((k for k,x in enumerate(u) if x),None)
 return h is not None and v[h] and all(x*v[h]==y*u[h] for x,y in zip(u,v))
def roots0(u,v,x,y):
 h=next(i for i,w in enumerate(zip(u,v,x,y)) if any(w));cand=None
 for l in range(len(u)):
    if l==h:continue
    z=(u[h]*v[l]-u[l]*v[h],u[h]*y[l]+x[h]*v[l]-u[l]*y[h]-x[l]*v[h],x[h]*y[l]-x[l]*y[h])
    if any(z):return roots(*z)
 return []

def sample_pair(T,D):
 return [(r,s) for r in D for s in range(len(T)) if s not in D or r<s]

def main():
 p=argparse.ArgumentParser();p.add_argument('lines',type=Path);p.add_argument('out',type=Path);p.add_argument('--keep',type=int,default=32);a=p.parse_args();Z=json.loads(a.lines.read_bytes());T=json.loads(Path(Z['source']).read_bytes());R=T['m'];L=R-275;V=[];K=[];h0=time.monotonic();run=Counter();seen=set();original=[{tuple(sorted((i,j))) for i,j in combinations(range(R),2) if prop(T[k][i],T[k][j])} for k in 'uvw']
 for U in Z['cases']:
    ax=U['axis_order'];A=[T[k] for k in ax];dims=U['raw_dims'];D0=dims[0]*L
    for n,X in enumerate(U['lines']):
       Ds=[{},{}];piv={};C=defaultdict(list)
       for i,x in X['delta']:
          j,t=(0,i) if i<D0 else (1,i-D0);r,l=divmod(t,dims[j]);Ds[j].setdefault(r+275,[0]*dims[j])[l]=x
       rows=[]
       for k in range(2):
          B=A[k];D=Ds[k];blank=[0]*dims[k]
          for i,x in D.items():
             q=B[i];u=next(j for j,v in enumerate(x) if v);t0=F(-q[u],x[u]);
             if t0 and all(t0*z+w==0 for z,w in zip(x,q)):C[t0].append((ax[k],i,-1));run['zero_factor']+=1
          for i,j in sample_pair(B,D):
             q=(min(i,j),max(i,j));t1,t2=B[i],B[j];z,w=D.get(i,blank),D.get(j,blank)
             if q in original['uvw'.index(ax[k])]:continue
             for t in roots0(t1,t2,z,w):
                if not t:continue
                g=t.numerator;h=t.denominator;b=[h*u+g*v for u,v in zip(t1,z)];c=[h*u+g*v for u,v in zip(t2,w)]
                if prop(b,c):C[t].append((ax[k],*q));run['contacts']+=1
       for t,Y in C.items():
          H=[];score=0;legs=0
          for k in range(2):
             for i,r in Ds[k].items():
                b=[F(x)+t*d for x,d in zip(A[k][i],r)];m=math_is_ternary=all(x in (-1,0,1) for x in b);score+=not m;legs+=sum(bool(x) for x in b)
                H.append((ax[k],i,tuple(b)))
          S=tuple(H)
          if S in seen:continue
          seen.add(S);row=dict(axis=ax,line=n,parameter=str(t),created_contacts=Y,nonternary_rows=score,changed_slots=X['changed_slots'],changed_coefficients_nnz=legs);V.append(row);K.append((row,S))
       run['scanned_lines']+=1
    print(dict(axis=ax,stats=run,distinct_candidate_schemes=len(V),elapsed=time.monotonic()-h0),flush=True)
 for i,(r,S) in enumerate(sorted(K,key=lambda q:(not any(z[-1]==-1 for z in q[0]['created_contacts']),q[0]['nonternary_rows'],-len(q[0]['created_contacts']),q[0]['changed_slots'],q[0]['changed_coefficients_nnz']))[:a.keep]):
    f=a.out.with_name(a.out.stem+f'-seed-{i:02}.json');Y={k:[list(q) for q in T[k]] for k in 'uvw'}
    for ax,j,v in S:Y[ax][j]=[int(x) if x.denominator==1 else str(x) for x in v]
    Q=[s for s in range(R) if all(any(Y[k][s]) for k in 'uvw')]
    Y={k:[Y[k][s] for s in Q] for k in 'uvw'}
    with f.open('x') as q:json.dump(dict(n=T['n'],m=len(Q),**Y),q,separators=(',',':'));q.write('\n')
    r['scheme']=str(f);r['m']=len(Q)
 with a.out.open('x') as q:json.dump(dict(line_source=str(a.lines),source=Z['source'],stats=run,distinct_contact_seeds=len(V),candidates=V,scope='Every rational point on each supplied exact line creating a new pair contact or zero factor is solved by exact wedge polynomials. As usual no rank-drop conclusion merely from contacts.'),q,indent=2);q.write('\n')
 print(dict(stats=run,distinct=len(V),seeds=sum('scheme' in x for x in V)),flush=True)
if __name__=='__main__':main()
