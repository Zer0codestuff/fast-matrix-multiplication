"""Matched ordinary/adaptive comparisons, exclusive change is cube-selected bulk."""
from pathlib import Path
from itertools import product,permutations
from math import comb,log,prod
from copy import deepcopy
import subprocess,sys,time,json
HERE=Path(__file__).resolve().parent
E=HERE.parent/'astra-E';sys.path.insert(0,str(E))
from E45_adaptive_outer_scan import D,base,outer

def register_e43(N):
    for d in range(5,(N+3)//2+1):
        m=2*d
        H=D.ro(d)-4*d*(d+1)-6*d-2
        for k in range(1,d-3):
            A=H-k*(6*d+4)-4*comb(k,2)-2*comb(k,3)
            if A>0:D.A.put('E43-clean-A',(m-k,m,m+1),A-k*(d-k-1))
            for l in range(1,k+1):
                R=A-l*(6*d+1-2*k)-l*(l-1)-2*comb(l,3)-(l+k)*(d-k-1)
                if 0<R<=(m-k)*(m-l)*(m+1):D.A.put('E43-double',(m-k,m-l,m+1),R)

def flat(T,N):return ' '.join(str(T[a,b,c]) for a in range(1,N+1) for b in range(a,N+1) for c in range(b,N+1))+'\n'

def calls(N,wide):
    O,U=outer();P=[f'{N} {len(O)}\n']
    for Q,L,i,pi in O:
        P.append(' '.join(map(str,(*Q,len(L),i)))+'\n');P.extend(' '.join(str(t) for a in q for t in a)+'\n' for q in L)
    yield 'E45-balanced','E45_adaptive_outer.run',P[0],''.join(P[1:]),{j:(Q,len(L)) for j,(Q,L,i,pi) in enumerate(O)}
    if not wide:return
    X=json.loads((E/'E48-exact-outer-rational-gauge-masks.json').read_text());M=[];J={}
    for V in X:
        a=V['source'];Q=a['shape'];S=V['flags'];r=a['rank']
        for P in permutations(range(3)):M.append(([Q[x] for x in P],S,P,r))
        if r==7:
            for (ia,(a,_)),(ib,(b,_)),(ic,(c,_)) in product(*[list(enumerate(x[1]))for x in S]):
                z=[0]*8
                for t in range(7):
                    m=(1<<t);x=sum(1<<l for l,k in enumerate((a,b,c)) if not (k&m));z[x]+=1
                J.setdefault(tuple(z),(V['source_id'],ia,ib,ic))
    W=[]
    for k,(K,S,P,r) in enumerate(M):
        W.append(' '.join(map(str,(*K,r,k)))+'\n')
        for a in P:
            for V in S[a]:W.append(str(len(V))+' '+' '.join(str(s)+' '+str(i) for i,(s,_) in enumerate(V))+'\n')
    yield 'E48-gauged-balanced','E48_gauged_outer.run',f'{N} {len(M)}\n',''.join(W),{j:(K,r) for j,(K,S,P,r) in enumerate(M)}
    assert all(sum(p)==7 for p in J)
    yield 'E49-strassen-delta2','E49_strassen_unbalanced.run',f'{N} 2 {len(J)}\n',''.join(' '.join(map(str,(*q,*p)))+'\n'for p,q in J.items()),set(J)

def closure(N,initial,probes,label,wide_once=False):
    A=initial;steps=[]
    for depth in range(1,12):
        T=flat(A,N);W={};stats={}
        for name,run,begin,end,src in probes:
            if wide_once and depth>1 and name.startswith('E48'):continue
            t0=time.monotonic()
            P=subprocess.run([str(E/run)],input=begin+T+end,text=True,stdout=subprocess.PIPE,stderr=subprocess.DEVNULL,check=True)
            stats[name]=dict(seconds=time.monotonic()-t0,rows=0)
            for a,b,c,b0,n,*extra in json.loads(P.stdout):
                h=(a,b,c);assert A[h]==b0 and b*c<=n<b0,('flattening guard',name,h,b0,n)
                if name.startswith('E49'):
                    assert tuple(extra[-8:]) in src and sum(extra[-8:])==7
                    small=extra[:3];big=[v-u for u,v in zip(small,h,strict=True)]
                else:
                    D0,r=src[extra[0]];assert sum(extra[-8:])==r
                    small=[v//u for v,u in zip(h,D0,strict=True)];big=[v+1 for v in small]
                rep=sum(m*A[tuple(sorted((big[i] if z&(1<<i) else small[i])for i in range(3)))] for z,m in enumerate(extra[-8:]) if m)
                assert n==rep,('adaptive leaf replay',name,h,n,rep,extra)
                stats[name]['rows']+=1
                W[h]=min(W.get(h,A[h]),n)
        print(label,depth,len(W),stats,flush=True);steps.append(stats)
        if not W:return A,steps
        for h,v in W.items():D.A.put(f'adaptive-shared-{depth}',h,v)
        B=D.run();assert all(B[h]<=a for h,a in A.items());A=B
    raise RuntimeError('adaptive frontier did not close in eleven iterations')

def run(N,wide,offpath,wide_once=False):
    start=time.monotonic();base(N);register_e43(N);seed0=deepcopy(D.A.tables);probes=list(calls(N,wide));A0=D.run();A,steps0=closure(N,A0,probes,'reference',wide_once)
    W=json.loads(offpath.read_text());C={};selected={};optimistic={}
    for d in range(5,(N+3)//2+1):
        m=2*d
        for k in range(1,d-3):
            for l in range(3,k+1):
                h=(m-k,m-l,m+1);r=seed0['E43-double'].get(h)
                if r is None:continue
                raw=W.get(str(l),{}).get('offdiag_rank',l**3);near=min(raw,A[l,l,l]);rrect=A.get((l,l,2*l),2*near);core=min(2*near,rrect);save=12*comb(l,3)-core-5*l*(l-1)
                if h in A:optimistic[h]=(r-12*comb(l,3)+7*l*(l-1),A[h],l)
                if save<=0:continue
                C[h]=r-save;selected[h]=dict(shape=h,d=d,k=k,l=l,former_native=r,delta=save,inner=near,inner_is_literal=(raw==near and core==2*near),core_rank=core,core_is_rectangular=core<2*near,new_native=C[h])
    D.A.tables=deepcopy(seed0)
    for h,v in C.items():D.A.put('B-selected-bulk-candidate',h,v)
    B0=D.run();stage_equal=A0==B0
    if stage_equal:B,steps1=A,steps0
    else:B,steps1=closure(N,B0,probes,'cube-bulk',wide_once)
    improvements=sorted(([A[h]-B[h],h,A[h],B[h]] for h in A if B[h]<A[h]),reverse=True);assert all(B[h]<=A[h] for h in A)
    direct=[{**selected[h],'reference':A[h],'new_final':B[h]} for h in A if h in C and C[h]==B[h] and B[h]<A[h]]
    direct.sort(key=lambda t:(t['reference']-t['new_final']),reverse=True)
    exp=lambda C:min((3*log(r)/log(prod(h)),h,r) for h,r in C.items() if h[0]>1)
    out=dict(cap=N,scope='D expanded, E45 base and E43 latest odd rank formulas. Same fixed-point closure on both sides; no other formula differs. The new inner may choose two projected (or closed reference) squares or the closed rectangular (l,l,2l) shared-left core. Not literature-global.',comparators=[q[0] for q in probes],sources=sorted(k for k in seed0 if 'permissive' not in k),ordinary_tables_equal=stage_equal,E48_first_stage_only=wide_once,optimistic_core_frontier=dict(eligible=sum(lo<ref for lo,ref,m in optimistic.values()),total=len(optimistic),at_n37=optimistic.get((22,22,37))),seeds=len(C),total_shapes=len(A),improved=len(improvements),direct=len(direct),sum_delta=sum(x[0] for x in improvements),exp=[exp(A),exp(B)],top=improvements[:15],top_direct=direct[:20],native_improvements=direct,all=improvements,stage0=steps0,stage1=steps1,seconds=time.monotonic()-start)
    out['n37_fixture']=[A[(22,22,37)],C.get((22,22,37)),B[(22,22,37)]]
    path=HERE/f'B-SELECTED-BULK-ADAPTIVE-cap{N}{"-E48-E49" if wide else ""}{"-single-E48" if wide_once else ""}.json';path.write_text(json.dumps(out,indent=2)+'\n')
    print({k:v for k,v in out.items() if k not in ('all','native_improvements','stage0','stage1','top','top_direct')},'top',improvements[:3],'native',direct[:3],flush=True)

if __name__=='__main__':run(int(sys.argv[1]),'--wide' in sys.argv,HERE/'B-OFFDIAG-INNER-to45.json','--single-E48' in sys.argv)
