"""Contract all the residue annihilators: minimum number of projected products which must leave E."""
from fmm_a50_ambient_witness import *
from fmm_a37_projection_lattice import kernel
from fmm_a49_residue_obstruction_audit import independent_basis

def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('audit_prefix',type=Path);p.add_argument('out',type=Path);a=p.parse_args()
  sh,T=data(a.input);D=[list(map(primitive,t)) for t in T]; R=[]
  for k in range(3):
     J=json.loads(Path(str(a.audit_prefix)+str(k)+'-residue-obstruction-audit.json').read_bytes())
     i,j=(k+1)%3,(k+2)%3;m,n=len(T[0][i]),len(T[0][j])
     X=[tensor(t[i][0],t[j][0]) for t in D];K=m*n;mask=(1<<K)-1
     S,E,O,_=saturation(X,K);B=[];W=[]
     V0=BitBasis(K)
     for t in X:
        if V0.insert(packd(t))[0]:B.append(t)
     r0=len(B)
     for t in S:
        if V0.insert(packd(t))[0]:W.append(t)
     q=len(W);assert q==J['coset_dimension']
     s0=J['surviving_span_basis']
     _,D0,_=kernel([list(v) for v in zip(*s0)])
     basis=B+W;G=[];rows=[]
     m0,n0,p0=sh[k:]+sh[:k]
     for hh in D0:
        Q=[]
        for t,w in zip(basis,[0]*r0+hh):
           a0,b0=packd(t)
           for p1,x,y,z in Q:
              u=value(a0,b0,p1)
              if u:
                 a0,b0=tradd((a0,b0),(y,x) if u==1 else (x,y),mask)
                 w=(w-u*z)%3
           p1=(a0|b0)&-(a0|b0);assert p1
           if b0&p1:a0,b0=b0,a0;w=(-w)%3
           Q.append((p1,a0,b0,w))
        F0={}
        for p1,u,v,w in reversed(Q):
           a0=(w-sum(value(u,v,j0)*g for j0,g in F0.items()))%3
           if a0:F0[p1]=a0
        H={u.bit_length()-1:g for u,g in F0.items()}
        def f(v):return sum(u*v.get(j,0) for j,u in H.items())%3
        assert all(f(w)==0 for w in X) and [f(w) for w in W]==hh
        K0=[]
        for u in range(m0):
           for v in range(n0):
              K0.append(sum(H.get((v*p0+t)*(m0*p0)+t*m0+u,0) for t in range(p0))%3)
        G.append(K0);rows.append(dict(quotient_functional=hh,sparse_coefficients=[[u//n,u%n,x] for u,x in sorted(H.items())],tensor_contraction=K0))
     F=independent_basis(G);g=len(F)
     assert g>0
     R.append(dict(mode=k,allowed_residue_dim=len(s0),complement_dim=len(D0),required_outside_projected_terms=g,
                   omitted_mode_image_basis=F,ambient_functionals=rows))
     print(k,g,'unavoidable outside terms',flush=True)
  ans=dict(format=sh,rank_source=len(T),results=R,
       scope='Termwise 3-integral schemes of any length. At least indicated projected pair terms outside the corresponding old rational span. Bounds in different projections are not added.')
  with a.out.open('x') as q:json.dump(ans,q,indent=2);q.write('\n')
if __name__=='__main__':main()
