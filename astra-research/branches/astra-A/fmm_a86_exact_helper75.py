"""Last substitution for helper75: exhaustive two-direction Witt/Segre extension census."""
from fmm_a77_rankthree_planes import *
from fmm_a79_rankthree_planes_audit import triple

def qcode(x,pp,cut):
    return int(np.dot(x[:cut],pp[:cut])),int(np.dot(x[cut:],pp[:len(x)-cut]))

def qnorm(v):
    u=next((x for x in v if x),0)
    return 2*v%3 if u==2 else v

def Espace(src,pr,hyp):
    sh,T=data(src);B=json.loads(pr.read_bytes());V=json.loads(hyp.read_bytes())
    ids=V['ids'];U,A=mk_compact(T,ids)
    H=next(x for x in V['results'] if x['helper']==75)
    c,=H['shifts'];Y=[list(map(int,c)),*H['input_K']]
    assert H['outside_axis']==0
    M=(np.asarray(A,dtype=np.int64)+H['input_scalar_mod3']*np.einsum('i,j,k->ijk',*map(np.asarray,Y)))%3
    return sh,ids,M.tolist(),c

def audit(E,shape,via):
    E0=Span(E);R1=[];R2=[];R3=[]
    for r,M in classify(E,shape,cap=3):
       (R1,R2,R3)[r-1].append(M)
    X=Span(sum(M,[]) for M in R1)
    Y=Span([*X.B.values(),*(sum(M,[]) for M in R2)])
    assert len(Y.B)<len(E0.B)
    nm=shape[0]*shape[1]
    RT=np.asarray([E0.rem([int(i==j) for i in range(nm)]) for j in range(nm)],dtype=np.int64)
    RT=RT[:,np.any(RT,axis=0)]
    cut=(RT.shape[1]+1)//2;pp=3**np.arange(cut,dtype=np.int64)
    L=defaultdict(set)
    Xrem=lambda M:canon(X.rem(sum(M,[])),3)
    for M in R2:
       z=Xrem(M)
       if not any(z):continue
       for x in splits(M):
          q=qnorm(np.asarray(x,dtype=np.int64)@RT%3)
          if np.any(q):L[qcode(q,pp,cut)].add(z)
    planes=defaultdict(set)
    if via=='basis':LC,RC=chairs()
    else:VV,ind=triple()
    for M in R3:
       z=Xrem(M)
       if not any(z):continue
       P,Q=fact3(M)
       if via=='basis':
          A=P@LC%3;B=RC@Q%3
          U0=np.swapaxes(A,1,2)[:,:2,:,None]*B[:,:2,None,:]%3
          U0=U0.reshape(len(LC),2,-1)@RT%3
       else:
          W=(P@VV@Q).reshape(-1,nm)@RT%3
          assert np.all(W[ind].sum(axis=1)%3==0)
          U0=W[ind[:,:2]]
       v,w=U0[:,0],U0[:,1]
       K=np.stack([v,w,(v+w)%3,(v-w)%3],axis=1)
       for rows in K:
          if not np.all(np.any(rows,axis=1)):continue
          key=tuple(sorted(qcode(qnorm(q),pp,cut) for q in rows))
          assert len(set(key))==4
          planes[key].add(z)
    hist=Counter();target=len(E0.B)-len(X.B)
    for p,Z in planes.items():
       for q in p:Z.update(L.get(q,()))
       hist[rankp(Z,3)]+=1
    return dict(contraction_dimension=len(E0.B),shape=list(shape),rank1_lines=len(R1),rank2_lines=len(R2),rank3_lines=len(R3),
         rank1_span=len(X.B),rank2_span=len(Y.B),one_extensions=len(L),candidate_two_planes=len(planes),
         repaired_dimension_histogram=dict(hist),required_repaired_dimension=target,
         survivor_planes=hist[target])
def main():
  import sys
  src,pr,hyp,out=map(Path,sys.argv[1:]);sh,ids,A,s=Espace(src,pr,hyp)
  c=[]
  for k in (2,0,1):
      M=rot(A,k);shape=(len(M[0]),len(M[0][0]))
      E=list(Span(sum(v,[]) for v in M).B.values())
      if len(E)+2!=10:continue
      basis=audit(E,shape,'basis');direct=audit(E,shape,'triples')
      assert basis==direct
      c.append(dict(mode=k,basis= basis,direct_audit_matches=True))
      print(c[-1],flush=True)
  with out.open('x') as q:json.dump(dict(format=sh,ids=ids,helper=75,shift=s,checks=c),q,indent=2);q.write('\n')
if __name__=='__main__':main()
