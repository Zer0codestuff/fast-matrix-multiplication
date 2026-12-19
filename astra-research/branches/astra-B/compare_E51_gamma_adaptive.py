"""One-product E51 π-gauge increment with a matched adaptive closure."""
from pathlib import Path
from copy import deepcopy
from math import comb,log,prod
import json,sys,time
from compare_B_selected_bulk_adaptive import D,base,register_e43,closure,calls
HERE=Path(__file__).resolve().parent

def run(N,wide,extension=False,aggregate=False,synthetic=False,exchanges=False,final=False):
    start=time.monotonic();base(N);register_e43(N);seed={};assert sum((extension,aggregate,synthetic,exchanges))<=1 and not (final and not exchanges)
    for d in range(5,(N+3)//2+1):
        n=2*d+1
        for k in range(1,d-1 if extension or aggregate or synthetic or exchanges else d-3):
            h=(2*d-k,n,n);r=D.ro(d)-2*d*d-6*d-k*(8*d+k)-2*comb(k,3)
            if exchanges:
                D.A.put('E51-pi-Gamma-column-aggregate+C-synthetic',h,r-1-k-int(k<=d-4))
            elif synthetic:D.A.put('E51-pi-Gamma-column-aggregate',h,r-1-k)
            elif aggregate:D.A.put('E51-reverse-gap-pi-and-two-exterior',h,r-1)
            elif k<=d-4:D.A.put('E51-reverse-gap-pi' if extension else 'E51-reverse-gap',h,r-1 if extension else r)
            if exchanges and '--bonds' in sys.argv and k<=d-4:D.A.put('E51-coupled-A-final',h,r-2-k-(d+k-2))
            elif exchanges and k<=d-4:seed[h]=r-2-k-(d+k-3+int(final))
            elif synthetic and k<=d-4:seed[h]=r-2-k
            elif aggregate:seed[h]=r-1-k
            elif not (synthetic or exchanges) and (not extension or k>d-4):seed[h]=r-1
    if '--bonds' in sys.argv:
        assert exchanges and final
        seed={}
        for d in range(5,(N-2)//4+1):
            n=2*d+1;m=2*d;R=D.ro(d)
            def e51(k):return R-2*d*d-6*d-k*(8*d+k)-2*comb(k,3)-d-2*k
            def e43(k):return R-4*d*(d+1)-6*d-2-k*(6*d+4)-4*comb(k,2)-2*comb(k,3)-k*(d-k-1)
            for k in range(2,d-4):
                for v in range(1,d-3-k):
                    s=(4*d-2*k-v,4*d+1,4*d+2)
                    r=3*e51(k)+e51(k+v)+e43(k)+2*e43(k+v)-min(v,k-1)*(2*d-k-1)
                    assert max(s)<=N and s[1]*s[2]<=r
                    seed[s]=min(seed.get(s,r),r)
    frozen=deepcopy(D.A.tables);P=list(calls(N,wide));A0=D.run();A,steps0=closure(N,A0,P,'E51 reference',wide)
    D.A.tables=deepcopy(frozen)
    for h,v in seed.items():D.A.put('E51-pi-Gamma',h,v)
    B0=D.run();B,steps1=closure(N,B0,P,'E51 plus column aggregate' if aggregate else 'E51 plus C-synthetic column swap' if synthetic else 'E51 plus coupled A exchanges' if exchanges and '--bonds' not in sys.argv else 'E51 plus bonded punctured leaves' if '--bonds' in sys.argv else 'E51 plus two-exterior endpoints' if extension else 'E51 plus pi',wide)
    assert all(B[h]<=a for h,a in A.items());W=sorted(([A[h]-B[h],h,A[h],B[h]] for h in A if A[h]>B[h]),reverse=True)
    direct=[w for w in W if seed.get(w[1])==w[3]]
    result=dict(cap=N,scope='D expanded, E45 base, E43 and E51 reverse-gap on both sides; '+('column aggregate saves k beyond gamma-pi E51 and two-exterior endpoints' if aggregate else 'one C-synthetic column swap beyond column aggregate, with old max-cut endpoint ranks retained unchanged' if synthetic else 'punctured bonded Winograd/Strassen leaves, previous final E51 and same adaptive methods on both sides' if '--bonds' in sys.argv else f'coupled A exchanges gain d+k-{3-int(final)} beyond C-synthetic column swap, same old endpoints' if exchanges else 'only two new maximum-cut E51 ranks per d over the previous gamma-pi portfolio' if extension else 'exactly one product less per E51 seed in contender')+'; same adaptive methods',stages=[x[0] for x in P],E48_first_stage_only=wide,count=len(A),improved=len(W),direct=len(direct),sum_delta=sum(w[0] for w in W),top=W[:16],top_direct=direct[:16],results=W,n33=([A[18,33,33],B[18,33,33]] if extension else [A[29,33,33],B[29,33,33]]),elapsed=time.monotonic()-start)
    (HERE/f'B-E51-{"BONDED-LEAF" if "--bonds" in sys.argv else "SYNTHETIC-C" if synthetic else "COUPLED-AXCH" if exchanges else "COLUMN-AGGREGATE" if aggregate else "TWO-EXTERIOR" if extension else "PI-GAMMA"}-CLOSURE-cap{N}{"-wide" if wide else ""}{"-final" if final else ""}.json').write_text(json.dumps(result,indent=2)+'\n')
    if '--snapshot' in sys.argv:
        (HERE/f'B-E51-ADAPTIVE-SNAPSHOT-cap{N}{"-wide" if wide else ""}.json').write_text(json.dumps([[list(h),A[h],B[h]]for h in sorted(A)],separators=(',',':'))+'\n')
    print({k:v for k,v in result.items() if k not in ('results','top','top_direct')},'top',W[:6],flush=True)
if __name__=='__main__':run(int(sys.argv[1]),'--wide' in sys.argv,'--extension' in sys.argv,'--aggregate' in sys.argv,'--synthetic' in sys.argv,'--exchanges' in sys.argv or '--exchanges-final' in sys.argv,'--exchanges-final' in sys.argv)
