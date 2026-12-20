"""Incremental, coefficient-exact signed CSE backend for the block-channel compiler."""
from collections import defaultdict
from fractions import Fraction
from pathlib import Path
import subprocess,sys
import F309_factor_map_kronecker_channels_cse as M
from F175_r45_independent_receiver_atlas import p

def compile_native(V,n,unused):
    A=sorted({(j,Fraction(str(abs(w))))for Q in V for j,w in Q});idx={a:i for i,a in enumerate(A)}
    X=[tuple(sorted((idx[j,Fraction(str(abs(w)))],1 if w>0 else -1)for j,w in Q))for Q in V]
    R=[];H={};aliases=[]
    for U in X:
      assert U
      c=U[0][1];Z=tuple((j,w*c)for j,w in U)
      if Z not in H:H[Z]=len(R);R.append(Z)
      aliases.append((H[Z],c))
    Y=[f'{len(A)} {len(R)} 1 -1 2']
    Y.extend(str(len(U))+' '+' '.join(str(v)for P in U for v in P)for U in R)
    out=subprocess.check_output([p.parent/'astra-B'/'cse_ratio.run'],input='\n'.join(Y)+'\n',text=True).splitlines()
    L,k,_=map(int,out[0].split());assert k==len(R)
    T=[];F=[]
    for row in out[1:1+L]:
       u,v,a,b=map(int,row.split());assert a==1 and b in (-1,1);T.append((u,v,b))
    for row in out[1+L:]:
       z=list(map(int,row.split()));F.append(tuple(zip(z[1::2],z[2::2],strict=True)))
    assert len(F)==len(R)
    NN=[{i:1}for i in range(len(A))]
    def expand(U):
      out=defaultdict(int)
      for j,w in U:
         for i,x in NN[j].items():out[i]+=w*x
      return {i:x for i,x in out.items()if x}
    for i,j,w in T:NN.append(expand([(i,1),(j,w)]))
    R0=[expand(U)for U in F]
    for U,(j,w)in zip(X,aliases,strict=True):assert dict(U)=={a:b*w for a,b in R0[j].items()}
    assert len(set(j for j,w in A))==n
    adds=L+sum(len(U)-1 for U in F);doubles=sum(w==2 for j,w in A);scales=sum(w not in (1,2)for j,w in A)
    tape=dict(verified_adds=adds,helpers=T,final=F,aliases=aliases,source_inputs=len(A),source_outputs=len(V))
    return dict(tape=tape,atoms=[(j,str(w))for j,w in A],input=n,outputs=len(V),adds=adds+doubles,scales=scales,doublings=doubles,transposed=False)
if __name__=='__main__':
    M.compile_row=compile_native
    M.run(sys.argv[1],0,int(sys.argv[2]))
