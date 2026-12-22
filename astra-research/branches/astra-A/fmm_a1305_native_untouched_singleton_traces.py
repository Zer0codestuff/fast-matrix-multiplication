"""Look for robust balanced traces whose valuation cannot depend on tied unit leading terms."""
from pathlib import Path
import itertools as it,json,collections as co,random
import fmm_a1253_balanced_six_trace_newton as w
import fmm_a1237_portal_native_shears as m
def main():
    H=[]
    L,_=m.labels(m.evaluation(m.A['base']))
    clean=set(range(153))-{i for h,i,j in L}-{j for h,i,j in L}
    print('invariant singleton slots',len(clean),flush=True)
    pairs=list(it.combinations(sorted(clean),2))
    random.Random(1256).shuffle(pairs)
    for ctr in (None,-1,1,0):
        C=w.Eval(ctr=ctr);D={};seen=0
        for i,j in pairs:
            for v in range(4):
                U=C.trace(i,j,v)
                seen+=1
                if U:
                    W=[(w.decode(a),b)for a,b in sorted(U.items())]
                    Q={e[:6]+e[7:]for e,c in W}
                    if len(Q)!=1:continue
                    k=next(iter(Q));x=tuple(e[6]for e,c in W)
                    D.setdefault((k,x),(i,j,v,W))
        H.append(dict(center=ctr,enumerated=seen,robust=[[e,l,v]for (e,l),v in D.items()]))
        print('center',ctr,'unit-single exponents',len(D),flush=True)
    with Path('FMM-A1305-native-untouched-singleton-balanced-traces.json').open('x')as file:json.dump(H,file,separators=(',',':'));file.write('\n')
if __name__=='__main__':main()
