"""Measure which fixed-projection witnesses a candidate packet replacement actually changes."""
from fmm_a26_integral_smith_basis import *
from fmm_a06_quotient_flip import Elim,tensor
from fmm_a08_two_flip_certificate import moddict,col
from fmm_a12_meta_projection import moddict
from fmm_a37_projection_lattice import kernel

def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('packet',type=Path);p.add_argument('witnesses',type=Path);p.add_argument('out',type=Path);a=p.parse_args()
  sh,T=data(a.input);D=json.loads(a.packet.read_bytes())
  assert D['source_sha']==hashlib.sha256(a.input.read_bytes()).hexdigest()
  ds=tuple(sh[i]*sh[(i+1)%3] for i in range(3));cases=D['local_packet'];L=[]
  for x in D['terms']:
    y=[]
    for n,r in zip(ds,x['vectors']):
       v=[F(0)]*n
       for i,z in r:v[i]=F(z)
       y.append(tuple(v))
    y[2]=sc(y[2],F(x['weight']));L.append(tuple(y))
  R=[];W=json.loads(a.witnesses.read_bytes())['results']
  for k in range(3):
     E=Elim([moddict(v) for v in col(T,k)],P);i,j=(k+1)%3,(k+2)%3
     X=[E.reduce(moddict(z))[0] for z in col(L,k)]
     Q=[];r=0;outside=[]
     for t,x in enumerate(X):
       if x:outside.append(t)
       for z,w in Q:
         if z in x:E.axpy(x,w,x[z])
       if x:
         z=min(x);u=pow(x[z],-1,P);Q.append((z,{j:w*u%P for j,w in x.items()}));r+=1
     Y=[]
     for t in L:
        b=primitive(t[i])[0];c=primitive(t[j])[0]
        Y.append([sum(v*b[x]*c[y] for x,y,v in f['sparse_coefficients'])%3 for f in W[k]['ambient_functionals']])
     z=[list(map(lambda x:x%3,primitive(L[t][k])[0])) for t in outside]
     _,_,K=kernel(z)
     row=dict(mode=k,num_outside_certified_mod_p=len(outside),rank_new_space_mod_p=r,
              rank_omitted_primitive_factors_of_outside=K,
              minimum_outside_terms_needed_for_integrality=W[k]['required_outside_projected_terms'],
              pattern_values=Y,external_local_term_ids=outside)
     R.append(row);print(row,flush=True)
  J=dict(format=sh,packet=cases,source_hash=D['source_sha'],score=D['score'],prime=P,results=R,
         scope='All nonzero mod-p residuals certify outside-span columns over Q. Zero residuals are not exact membership unless independently verified.')
  with a.out.open('x') as q:json.dump(J,q,indent=2);q.write('\n')
if __name__=='__main__':main()
