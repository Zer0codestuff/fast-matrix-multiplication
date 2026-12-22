"""Exact duals in 12 weights obtained from balanced physical conjugation invariants."""
from pathlib import Path
import collections as co,json
from fmm_a1247_generic_toric_cycle_obstruction import exactpositive
from fmm_a1253_balanced_six_trace_newton import Eval,encode
def main():
    H=[]
    for G in json.loads(Path('FMM-A1253-balanced-six-trace-newton-exponents.json').read_text()):
        ctr=G['center']
        for sgn in ((-1,1)if ctr is None else (1,)):
            datum=G['coordinates'];K=[]
            off=6*(bool(ctr) or sgn==-1)*(2 if not ctr else 1)
            for e,z in datum:
                K.append([a-(off if j==6 else 0)for j,a in enumerate(e)])
            if ctr or ctr is None:K.append([sgn*(j==6)for j in range(12)])
            F={};un=[]
            for j in range(12):
                if ctr==0 and j==6:continue
                for s in (-1,1):
                    T=[s*(h==j)for h in range(12)]
                    R=exactpositive(K,T)
                    if R is None:
                        un.append((j,s));continue
                    F[str((j,s))]=[[*datum[i],c]if i<len(datum)else[['sign',sgn],None,c]for i,c in R]
            print(ctr,sgn,'coverage',len(F),'unproven',un,flush=True)
            W=Eval(p=None,ctr=ctr);replay={}
            for V in F.values():
                for x,y,z in V:
                    if y is None:continue
                    i,j,k,v=y
                    if (i,j,k) not in replay:replay[i,j,k]=W.trace(i,j,k)
                    assert replay[i,j,k].get(encode(x),0)
            H.append(dict(center=ctr,sign=sgn,unproven=un,proofs=F,exact_traces_replayed=len(replay)))
    with Path('FMM-A1254-balanced-trace-cone-certificate-result.json').open('x')as file:json.dump(H,file,separators=(',',':'));file.write('\n')
if __name__=='__main__':main()
