"""Integer square sieve for exact 3l Q-crowns at new widths."""
from fractions import Fraction as F
from math import gcd,isqrt
from pathlib import Path
import json,time,sys
from construct_crown_unweighted_Sl_exact_3l import chart,emit

def run(L,D):
    V=sorted(set((a,b)for b in range(1,D+1)for a in range(-2*D,2*D+1)if gcd(a,b)==1))
    R=[];tm=time.monotonic()
    for l in range(5,L+1):
        m=l-4;A=l**3-10*l*l+29*l-20;B=-8*l*m;C=-l*(l*l+2*l-27)
        for a,b in V:
            u=m*a*a-l*b*b;v=A*a*a+B*a*b+C*b*b
            w=l*m*u*v
            if w<=0:continue
            r=isqrt(w)
            if r*r!=w:continue
            K=F(a,b);z=chart(l,K)
            if z is None:continue
            Z=dict(l=l,K=str(K),square=str(r),aggregate=str(z[0]),slopes=list(map(str,z[1])),palette=[list(map(str,V))for V in z[2]])
            if l<=20:Z['exact_archive']=emit(l,K,*z)
            R.append(Z);print('FOUND',l,a,b,Z['slopes'],time.monotonic()-tm,flush=True)
            Path(f'B-E35-CROWN-UNWEIGHTED-WIDTH-SWEEP-l{L}-d{D}.json').write_text(json.dumps(R,separators=(',',':'))+'\n')
            break
    print('done',len(R),time.monotonic()-tm,flush=True)
    Path(f'B-E35-CROWN-UNWEIGHTED-WIDTH-SWEEP-l{L}-d{D}.json').write_text(json.dumps(R,separators=(',',':'))+'\n')
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]))
