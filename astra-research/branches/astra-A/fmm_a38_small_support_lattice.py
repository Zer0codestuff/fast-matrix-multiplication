"""Overapproximate all projective rank-one points of support <=4 in the 3-adic pair lattice."""
from fmm_a10_four_segre import *
from fmm_a26_integral_smith_basis import primitive
from fmm_a15_weighted_crop import matinv
from fmm_a32_force_rank2_contact import v3,rank_parts
from fmm_a06_quotient_flip import Elim,tensor
from fmm_a08_two_flip_certificate import moddict

def val3(x):
    return v3(x.numerator)-v3(x.denominator) if x else 10000

def sat_coord(T,K):
   # K columns. The row lattice generated inside Z_3^K is dual to
   # the set of coefficient vectors which give a 3-adically integral product.
   rows={}
   for t,X in enumerate(T):
     for i,v in X.items():
       if i not in rows:rows[i]=[F(0)]*K
       rows[i][t]=F(v)
   W=list(rows.values());C=set(range(K))
   for j in range(K):
     v,i,k=min((val3(x),r,c) for r,row in enumerate(W[j:],j) for c in C if (x:=row[c]))
     C.remove(k);W[i],W[j]=W[j],W[i]
     q=W[j][k]
     for r in range(j+1,len(W)):
       u=W[r][k]/q
       if u:
          assert val3(u)>=0
          W[r]=list(add(W[r],W[j],b=-u))
   assert all(not any(r) for r in W[K:])
   V=matinv(W[:K])
   return list(zip(*V))

def image_log(V,h):
    q=3**h
    def ff(x):
       x=x*q
       assert x.denominator%3
       return x.numerator*pow(x.denominator,-1,q)%q
    W=[[ff(x) for x in r] for r in V]
    return sum(rank_parts(W,3,h))

def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('out',type=Path)
  p.add_argument('--seconds',type=int,default=80);a=p.parse_args()
  start=time.monotonic();shape,T=data(a.input)
  R=[];D=targets(T);F0=[four_support(T,i) for i in range(3)]
  pure=[list(map(primitive,t)) for t in T]
  for k in range(3):
     i,j=(k+1)%3,(k+2)%3
     B=[tensor(t[i][0],t[j][0]) for t in pure]
     assert len(Elim([moddict(x) for x in B],P).hist)==len(T)
     K={tuple(g) for mode in (i,j) for _,_,g,_ in D[mode] if len(g)>=2}
     F1,_=triples(T,k)
     K.update(F1)
     low=0
     for u in F0[i]|F0[j]:
        r=4-len(model([T[n][i] for n in u]))
        if r==1:continue # already covered by full common-factor group
        l=4-len(model([T[n][j] for n in u]))
        if l==1 or r+l>5:continue
        K.add(u);low+=1
     M=[];keep=[]
     for ids in sorted(K):
        Z=sat_coord([B[n] for n in ids],len(ids))
        U=[w for w in Z if any(val3(x)<0 for x in w)]
        if not U:continue
        keep.append(dict(ids=ids,coordinate_generators=[[str(x) for x in w] for w in U]))
        for w in U:
          c=[F(0)]*len(T)
          for n,x in zip(ids,w):c[n]=x
          M.append(tuple(c))
     H=[tuple(q1*q2*q3*F(v) for v in x) for t in pure for x,q1,q2,q3 in
            [(t[k][0],t[0][1],t[1][1],t[2][1])]]
     C=[tuple(w) for w in zip(*H)]
     h=max(-val3(x) for v in M+C for x in v)
     baseline=image_log(M,h) if M else 0
     residual=[image_log(M+[sc(c,F(3**u)) for c in C],h)-baseline for u in range(h+1)]
     quot=[residual[u]-residual[u+1] for u in range(h)]
     row=dict(mode=k,num_supports=len(K),num_three_both_rank2=len(F1),num_four_sylvester=low,
              lattice_depth=h,added_generators=len(M),enlargement_log3_order=baseline,
              residual_order_logs=residual,residual_pole_profile=quot,
              minimum_additional_rank_one_directions_of_support_at_least_five=quot[0],
              supports_with_nontrivial_saturation=keep)
     R.append(row);print({x:y for x,y in row.items() if not isinstance(y,list) or x!='supports_with_nontrivial_saturation'},flush=True)
     assert time.monotonic()-start<a.seconds
  report=dict(format=shape,rank=len(T),prime=3,rank_certificate_prime=P,result=R,
      scope='Same rational pair span; saturates full linear spaces of every support allowed by rank-one Sylvester test (up to 4), even rank>1 directions. All same-factor groups also saturated.')
  with a.out.open('x') as q:json.dump(report,q,indent=2);q.write('\n')
if __name__=='__main__':main()
