"""Non-generic leading-unit valuation obstructions from single-unit-monomial traces."""
from pathlib import Path
import collections as co,json
from fmm_a1247_generic_toric_cycle_obstruction import exactpositive
from fmm_a1253_balanced_six_trace_newton import Eval,decode
def main():
    H=[]
    for G in json.loads(Path('FMM-A1305-native-untouched-singleton-balanced-traces.json').read_text()):
        ctr=G['center'];W=Eval(p=None,ctr=ctr);D=[]
        for e,l,(i,j,k,R)in G['robust']:
            B=[[decode(x),v]for x,v in W.trace(i,j,k).items()]
            if B and all(tuple(z[:6]+z[7:])==tuple(e)for z,c in B):
                D.append((e,[[list(z),str(c)]for z,c in sorted(B)],(i,j,k)))
        for sgn in ((-1,1)if ctr is None else (1,)):
            K=[]; datum=[]
            off=6*(bool(ctr) or sgn==-1)*(2 if not ctr else 1)
            for e,B,z in D:
                a=(max if sgn==-1 else min)(e[6]for e,c in B)
                K.append([*e[:6],a-off,*e[6:]])
                datum.append([z,B])
            if ctr or ctr is None:
                K.append([sgn*(j==6)for j in range(12)]);datum.append([['sign',sgn],None])
            F={};un=[]
            for j in range(12):
                if ctr==0 and j==6:continue
                for s in (-1,1):
                    T=[s*(h==j)for h in range(12)]
                    R=exactpositive(K,T)
                    if R is None:
                        un.append((j,s));continue
                    F[str((j,s))]=[[*datum[i],c]for i,c in R]
            print(ctr,sgn,'coverage',len(F),'unproven',un,flush=True)
            H.append(dict(center=ctr,sign=sgn,unproven=un,proofs=F))
    with Path('FMM-A1306-native-untouched-singleton-balanced-cones.json').open('x')as file:json.dump(H,file,separators=(',',':'));file.write('\n')
if __name__=='__main__':main()
