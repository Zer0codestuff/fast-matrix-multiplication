"""Find and independently check full linear tensor stabilizers for the four normalization actions."""
from pathlib import Path
import itertools as it,json,collections as co
import sympy as sp
from fmm_a1334_independent_spectral_pin_replay import readtensor

def main():
 H=json.loads(Path('FMM-A1336-common-line-substitution-result.json').read_text())['51'][0]
 d=H['residual_shape']; X=readtensor(H['residual']);I=list(it.product(*(range(v)for v in d)));D={t:i for i,t in enumerate(I)}
 E=[(h,i,j)for h,n in enumerate(d)for i,j in it.product(range(n),repeat=2)]
 W=sp.zeros(len(D),len(E))
 for t,c in X.items():
    for k,(h,i,j)in enumerate(E):
        if t[h]==j:W[D[(*t[:h],i,*t[h+1:])],k]+=c
 S=[]
 for h in (1,2):
    Q=[]
    if h==1:
        for i in [0,2]:
            P=sp.zeros(7);P[i,i]=1;Q.append(P)
    else:
        P=sp.zeros(7);P[1,1]=1;Q.append(P)
        P=sp.zeros(7);P[3,:]=sp.Matrix([[1,0,-1,-1,-1,1,1]]);Q.append(P)
    for P in Q:
        J=[i for i,t in enumerate(E)if t[0]==h];K=[i for i,t in enumerate(E)if t[0]!=h]
        w,p=W[:,K].gauss_jordan_solve(-W[:,J]*P.reshape(49,1));w=w.subs(dict.fromkeys(p,0))
        v=sp.zeros(len(E),1)
        for i,x in zip(J,P):v[i]=x
        for i,x in zip(K,w):v[i]=x
        assert not any(W*v)
        S.append(dict(h=h,lift=[[i,j,k,str(x)]for (i,j,k),x in zip(E,v)if x],target=P.tolist()))
 F=dict(lifts=S)
 with Path('FMM-A1347-stabilizer-exact-lifts-result.json').open('x')as file:json.dump(F,file,default=str,indent=2);file.write('\n')
 print([(row['h'],len(row['lift']))for row in S],flush=True)
if __name__=='__main__':main()
