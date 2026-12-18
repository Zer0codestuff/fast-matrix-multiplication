"""Exact directed two-rebase contacts to the sole remaining even-coefficient product."""
from fmm_a246_ternary_outlier_integer_contact import *
import sympy as sp0

def dic(t):return {j:F(x) for j,x in enumerate(t) if x}
def comb(V,L):return tuple(sum(s*x for s,x in zip(L,col)) for col in zip(*V))

def exposed_setup(U,i,j,L,g):
 d,B,R=smith(list(map(list,zip(*(U[k][0][i] for k in L)))));assert len(B)==len(L)
 J=Elim([dic(w) for w in B]);q,c=J.reduce(dic(g),trace=True);assert not q
 theta=tuple(-int(c.get(i,0)) for i in range(len(B)));assert all(c0.denominator==1 for c0 in c.values()) and comb(B,theta)==tuple(g)
 V=[tuple(int(U[k][1])*x for x in U[k][0][j]) for k in L];Y=left(R,V);Y=[tuple(w*z for z in v) for w,v in zip(d,Y)]
 return B,Y,theta

def quotient_space(V):
 B=[];E=Elim([])
 for w in V:
     q,c=E.reduce(dic(w));
     if q:B.append(dic(w));E=Elim(B)
 return E

def trial(Y,E,q,theta):
 h=len(Y);W=[E.reduce(dic(v))[0] for v in Y];P=[]
 for j in sorted(set(q)|set().union(*(set(w) for w in W))):P.append([w.get(j,F(0)) for w in W]+[-q.get(j,F(0)),F(0)])
 P.append([*map(F,theta),F(0),F(1)]);M=sp0.Matrix(P).rref()[0];n=h+1
 if any(M[i,n]!=0 and not any(M[i,k] for k in range(n)) for i in range(M.rows)):return None
 pi={next(k for k in range(n) if M[i,k]!=0):i for i in range(M.rows) if any(M[i,k] for k in range(n))};x=[F(0)]*n
 for k,i in pi.items():x[k]=F(M[i,n])
 if x[-1]==0:
    if n-1 not in pi:x[-1]=F(1)
    else:
        row=pi[n-1];j=next((k for k in range(n) if k not in pi and M[row,k]!=0),None)
        if j is None:return None
        x[j]=F(1)
    for k,i in pi.items():x[k]=F(M[i,n])-sum(F(M[i,j])*x[j] for j in range(n) if j not in pi)
 assert x[-1]!=0 and all(sum(F(v)*z for v,z in zip(row[:-1],x))==row[-1] for row in P)
 return x

def main():
 p=__import__('argparse').ArgumentParser();p.add_argument('seed',type=Path);p.add_argument('out',type=Path);a=p.parse_args();sh,T=data(a.seed);U=[primitive_triple(t) for t in T];O=[i for i,t in enumerate(T) if cost([t])[0]>1];assert len(O)==1;o=O[0];bad=next(k for k in range(3) if max(abs(x) for x in T[o][k])>1)
 G=[defaultdict(list) for _ in range(3)];
 for i,(w,s) in enumerate(U):
    for k in range(3):G[k][w[k]].append(i)
 pairs=Counter();report=[];stats=Counter();cache={}
 for target in (i for i in range(3) if i!=bad):
    a0=U[o][0][target];A0=dic(a0)
    for k in range(3):
       if k==target:continue
       for m in range(3):
          if m==k:continue
          j=3-k-m
          for z,H in G[m].items():
             if len(H)<2 or o in H:continue
             B=Elim([dic(U[i][0][k]) for i in H]);assert len(B.hist)==len(H)
             for g,L0 in G[k].items():
                 if o in L0:continue
                 L=[i for i in L0 if i not in H]
                 if not L:continue
                 x,c=B.reduce(dic(g));stats['checked_first_contact']+=1
                 if x:continue
                 stats['rational_first_contacts']+=1
                 z0=target,tuple(L)
                 if z0 not in cache:cache[z0]=quotient_space([U[i][0][target] for i in L])
                 Q=cache[z0];v,c=Q.reduce(A0);assert v
                 if target==m:
                     w,c=Q.reduce(dic(z));stats['final_fixed-vector_tests']+=1
                     if not w:continue
                     i=min(v);g0=w.get(i,0)/v[i]
                     if not g0 or any(w.get(j,0)!=g0*v.get(j,0) for j in v.keys()|w.keys()):continue
                     report.append(dict(target=target,bridge_mode=k,first_shared_mode=m,first_group=H,last_old_group=L,kind='fixed-target-path',bridge=tuple(g),ratio=str(g0)))
                 else:
                     assert target==j;S,Y,theta=exposed_setup(U,k,j,H,g);S0=trial(Y,Q,v,theta);stats['final_affine_tests']+=1
                     if not S0:continue
                     report.append(dict(target=target,bridge_mode=k,first_shared_mode=m,first_group=H,last_old_group=L,kind='affine-dual-path',bridge=tuple(g),coefficients=list(map(str,S0[:-1])),ratio=str(S0[-1]),theta=theta,
                         particular_integer=all(x.denominator==1 for x in S0[:-1])))
 with a.out.open('x') as q:json.dump(dict(source=str(a.seed),outlier=o,bad_axis=bad,counts=stats,paths=report,
    scope='Complete rational test for first same-axis packet rebase exposing a pre-existing direction of a second packet (possibly singleton), then its rebase exposing an outlier factor. No three-rebase or cross-packet two freshly created common factors covered.'),q,indent=2);q.write('\n')
 print(stats,len(report),flush=True)
if __name__=='__main__':main()
