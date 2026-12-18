"""Look for exact rank-6 quotient, prerequisite to an exposed V50 line in the seven-term packet."""
from pathlib import Path
from fractions import Fraction as Q
import contextlib,io,json,sys
D=Path(__file__).resolve().parent
with contextlib.redirect_stdout(io.StringIO()):
 import packet_7_B50_projection as S
 import packet_8_exact_return as R
C=tuple(sorted(R.normalize(S.T[j][0],[tuple(Q(int(v.p),int(v.q)) for v in A[i]) for A in S.A]) for i,j in enumerate(S.I)))
assert len(C)==7
def go(depth):
    rows=[(C,())];N=0;seen={C};win=[]
    for dep in range(depth+1):
        next0=[]
        for G,path in rows:
            cr=R.available(G)
            for k in range(3):
                if len(cr[k])<len(G):
                    K=R.kernel(R.kr(G,k))[1]
                    for q in K:
                        for i,t in R.lifts(G,k,q):
                            if len(t)<7:win.append((path,None,k,None,i,q,t))
            if dep==depth:continue
            for e in R.lines(G):
                for H,p,ts,ax,s in R.one(G,e,cr):
                    N+=1
                    if len(ts)<7:
                        win.append((path,e,ax,s,p,H,ts))
                if dep+1>=depth:continue
                for s in (-3,-2,-1,Q(-1,2),Q(1,2),1,2,3):
                    t=tuple(sorted(R.shift(G,e,s)))
                    if t not in seen:
                        seen.add(t);next0.append((t,(*path,(e,str(s)))))
        rows=next0
        print('depth',dep+1,'next',len(rows),'rank-return',len(win),flush=True)
        if win:break
    ret={'depth':depth,'seen':len(seen),'rank_return_count':len(win)}
    if win:
        ret['first_transcript']=str(win[0]);ret['terms']=[[str(t[0]),*[list(f) for f in t[1:]]] for t in win[0][-1]]
    (D/'packet_7_B50_return_result.json').write_text(json.dumps(ret,indent=2)+'\n')
if __name__=='__main__':go(int(sys.argv[1]) if len(sys.argv)>1 else 2)
