"""Re-synthesize the actual (rather than a counted generic) transpose circuit of C."""
from collections import defaultdict,Counter
from fractions import Fraction as F
from flint import fmpq
import gzip,json,hashlib,time,sys
from F319_r45_executable_shared_signed_DAG import Atom,tape_parts
from F323_r45_exact_global_pooled_subsums import Subsum
from F325_r45_deferred_gates_scaling import Delay
from F175_r45_independent_receiver_atlas import p

def read(f):return json.loads(gzip.open(p/f,'rb').read())
def run(src,stock):
 tt=time.perf_counter();e=f'{src}-F145-GLOBAL-SIGNED-DAG-stock{stock}';J=tape_parts(e+'.json');T=read(J['dag']);P=J.get('post_scale');assert P is None
 C=T[2];n=C['n'];N=C['gates'];r=len(C['terms']);assert r==44753;O=[]
 for mode,K in [('semantic',Subsum),('deferred',Delay)]:
    M=K(r,2);M.stage=mode;R=[[]for _ in range(n+len(N)+1)]
    def add(i,w):
       if i:R[abs(i)].append(w if i>0 else -1*w)
    root=M.roots()
    for i,w in zip(C['terms'],root,strict=True):add(i,w)
    for i,(k,a,b)in reversed(list(enumerate(N,n+1))):
       u=M.combine(R[i])
       if k=='a':add(a,u);add(b,u)
       else:add(a,u*F(b))
    X=list(M.many(R[1:n+1]))
    if K==Delay:X=[Atom(M,M.mul(a.i,a.w))for a in X]
    V=M.output(X);assert len(V['terms'])==n and not V['zeros']
    file=p/f'F327-{src}-actual-C-adjoint-{mode}-stock{stock}.json.gz';S=json.dumps(V,separators=(',',':')).encode();h=hashlib.sha256(S).hexdigest()
    with gzip.GzipFile(filename=file,mode='wb',mtime=0,compresslevel=2)as H:H.write(S)
    prev=C['adds']+r-n;sc=C['scales'];u=V['adds'];v=V['scales'];base=J['ledger']
    A=dict(mode=mode,source=src,stock=stock,rank=r,raw_sha=h,file=file.name,old_C=[prev,sc],new_C=[u,v],
       exact_program_totals=[base['adds']+u-prev,base['scales']+v-sc],seconds=time.perf_counter()-tt)
    O.append(A);print(A,flush=True)
 (p/f'F327-{src}-EXPLICIT-C-ADJOINT-PORTFOLIO-stock{stock}.json').write_text(json.dumps(O,indent=2)+'\n')

def audit(src,stock,mode):
 tt=time.perf_counter();rec=next(u for u in tape_parts(f'F327-{src}-EXPLICIT-C-ADJOINT-PORTFOLIO-stock{stock}.json')if u['mode']==mode)
 old=tape_parts(f'{src}-F145-GLOBAL-SIGNED-DAG-stock{stock}.json');A=read(old['dag'])[2];B=read(rec['file'])
 def ev(D,do):
    n=D['n'];W=[{}]+[{i:fmpq(1)}for i in range(n)]
    def x(i):return W[i]if i>=0 else {j:-w for j,w in W[-i].items()}
    for k,i,j in D['gates']:
       V=x(i)
       if k=='s':
          s=fmpq(j);W.append({k:w*s for k,w in V.items()if w*s})
       else:
          Z=V.copy()
          for k,w in x(j).items():
             w+=Z.get(k,0)
             if w:Z[k]=w
             else:Z.pop(k,None)
          W.append(Z)
    for a,i in enumerate(D['terms']):do(a,x(i))
 n=A['n'];want=[{}for _ in range(n)]
 def target(t,V):
    for i,w in V.items():want[i][t]=w
 ev(A,target)
 ans=0
 def check(i,V):
    nonlocal ans
    assert V==want[i],i
    ans+=len(V)
 ev(B,check)
 O=dict(result=rec,checked_forms=n,checked_nonzero_coefficients=ans,checked_full_output_map_shape=[44753,n],seconds=time.perf_counter()-tt)
 (p/f'F327-{src}-C-ADJOINT-EXACT-{mode}-stock{stock}.json').write_text(json.dumps(O,indent=2)+'\n')
 print(O,flush=True)
if __name__=='__main__':
 run(sys.argv[1],int(sys.argv[2]))if len(sys.argv)==3 else audit(sys.argv[1],int(sys.argv[2]),sys.argv[3])
