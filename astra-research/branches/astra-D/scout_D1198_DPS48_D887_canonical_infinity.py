#!/usr/bin/env python3
"""Rank-one lattice chart at the unexplored v=infinity degeneration of D887."""
from pathlib import Path
src=Path('scout_D1195_DPS48_D887_canonical_gauge_pole.py').read_text()
exec(src[:src.index('for a in [0,2]:')].replace('u**i*v**j','(u**i if i else one)*(v**j if j else one)'))
u=K.convert(v0)if '--generic'in sys.argv else K.convert(QQ(sys.argv[1])if len(sys.argv)>1 else QQ(0))
v=one/t0
O=[]
for a in [0,2]:
    L,R0=source(a,'L_channels'),source(a,'R_channels')
    C=[]
    for i,j in product(range(32),repeat=2):
       x=sum((z*y for z,y in zip(R0[i],L[j])),zero)
       if x:C.append((i,j,ord0(x)))
    score=[0]*32
    for _ in range(32):
       n=0
       for i,j,z in C:
          if score[j]>score[i]+z:score[j]=score[i]+z;n+=1
       if not n:break
    else:raise ValueError(('negative cycle',a))
    assert all(z+score[i]-score[j]>=0 for i,j,z in C)
    L1=np.array([L[j]*t0**(-score[j])for j in range(32)],object).T
    R1=np.array([R0[j]*t0**score[j]for j in range(32)],object)
    h=list(mat(L1).rref()[1]);assert len(h)==4
    for i0 in range(256):
       B=L1[:,h];H=np.array(mat(B).inv().to_list(),object)
       E=H@L1
       q,i,j=min((ord0(E[i,j]),i,j)for i,j in product(range(4),range(32)))
       if q>=0:break
       h[i]=j;assert len(set(h))==4
    else:raise ValueError('lattice pivot overrun')
    Rg=R1@B
    assert min(ord0(f)for f in Rg.flat)>=0
    Ra0=np.array([[lead(x,0)for x in r]for r in Rg],object)
    r0=mat(Ra0).rank()
    print('vertex',a,'rank1 integral lattice pivot',h,'number updates',i0,'R special rank',r0,flush=True)
    La=(H@L.T).T; Ra=R0@B
    S=[]
    for h,r in enumerate(R):
      X=La[N[h]:N[h+1]].T;Y=Ra[N[h]:N[h+1]]
      l=min(ord0(x)for x in X.flat);r0=min(ord0(y)for y in Y.flat)
      X0=np.array([[lead(x,l)for x in row]for row in X],object)
      Y0=np.array([[lead(y,r0)for y in row]for row in Y],object)
      ld=mat(X0).rank();rd=mat(Y0).rank()
      S.append((h,r,l,r0,l+r0,ld,rd))
    print('vertex',a,'rank1',Counter(x[4]for x in S[:32]),'rank2',Counter(x[4]for x in S[32:]),flush=True)
    print(S[32:],flush=True)
    O.append(dict(a=a,H=[[cast(z)for z in row]for row in H],score=score,atom_scores=S))
fn=Path('scout-D1198-DPS48-D887-canonical-infinity-'+('generic'if '--generic'in sys.argv else str(K.to_sympy(u)).replace('/','-'))+'.json')
s=json.dumps(O,indent=2)+'\n';fn.write_text(s)
print(sha256(s.encode()).hexdigest(),flush=True)
