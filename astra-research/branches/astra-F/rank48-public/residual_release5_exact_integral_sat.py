#!/usr/bin/env python3
"""Binary/partial mod-four necessary search for an integer completion of the hard-five chart."""
from pathlib import Path
from itertools import product,combinations
from random import Random
import json,argparse,time,subprocess
from residual_sat import CNF,Cadical195,system,solve
from residual_structure import rank,xor_words
D=Path(__file__).resolve().parent
N='4x4x4_48_201'

def bitform(p,n):return [j for j in range(n) if p>>j&1]
def main(args):
    F=json.loads((D/(N+('_release6' if args.six else '_release5')+'_hard_integral_chart.json')).read_text());Q=F['exact_integral_tensor'];n=11
    r=(23 if args.plant else 22) if args.six else (22 if args.plant else 21)
    assert F['shape']==[n]*3 and len(Q)==n**3
    P=[tuple(x) for x in product(range(n),repeat=3)]
    def val(T):
        A=[0]*(n**3)
        for a,b,c in T:
            for i,j,k in product([i for i,x in enumerate(a) if x],[j for j,x in enumerate(b) if x],[k for k,x in enumerate(c) if x]):A[(i*n+j)*n+k]+=a[i]*b[j]*c[k]
        return A
    seed=F['seed22_factors'];assert val(seed)==Q
    C=CNF(native=not args.plant)
    X=[[[[C.new() for k in range(n)] for bit in (0,1)] for m in range(3)] for i in range(r)]
    def fold(f,x,v=False):
        for u in x:v=f(v,u)
        return v
    def parity(x):return fold(C.XOR,x)
    def OR(x):return fold(C.OR,x)
    for T in X:
        for i,(l,h) in enumerate(T):
            if not args.six:C.add(*l)
            if args.plant:continue
            if i<2:
                p=True
                for a,b in zip(l,h):C.add(C.NEG(p),C.NEG(a),C.NEG(b));p=C.AND(p,C.NEG(a))
    if args.plant:
        for T,U in zip(X,seed):
            for (l,h),f in zip(T,U):
                for a,b,x in zip(l,h,f):C.add(a if x&1 else -a);C.add(b if x&2 else -b)
    else:
        prefix=0 if args.outer_profile is None else args.outer_profile.bit_count()
        for i in range(prefix,r-1):
            W=[v for f in X[i] for v in f[0]];Y=[v for f in X[i+1] for v in f[0]];e=True
            for a,b in reversed(list(zip(W,Y))):
                C.add(C.NEG(e),C.NEG(a),b);e=C.AND(e,C.NEG(C.XOR(a,b)))
            if not args.six:C.add(C.NEG(e))
        # Equal pairs can be combined in a minimal binary rank-21 tensor decomposition.
        for i in range(r if not args.six else 0):
            for j in range(i):
                Z=[OR(C.XOR(a,b) for a,b in zip(X[i][m][0],X[j][m][0])) for m in range(3)]
                for m in range(3):C.add(Z[m],Z[(m+1)%3])
    # Full binary tensor, mod 4 only on the chosen finite set.
    rng=Random(args.seed)
    L=list(range(n**3));rng.shuffle(L)
    L.sort(key=lambda i:-(int(bool(Q[i]&2))*2+int(bool(Q[i]&1))))
    S=set(L[:args.mod4])
    if args.focus4:
        assert args.f39 and args.outer_profile is not None
        U0=[[solve(system(a),1<<j) for j in range(n)] for a in F['mod2_binary_chart_to_saturated_chart_columns']]
        qs=[sum((((u&q).bit_count()%2)<<j) for j,u in enumerate(U0[m])) for m,q in enumerate((512,256,1024))]
        S|={s for s,p in enumerate(P) if any((args.outer_profile>>m&1) and (qs[m]>>p[m]&1) for m in range(3))}
    AB=[[[C.AND(A[0][i],B[0][j]) for j in range(n)] for i in range(n)] for A,B,H in X]
    for s,(i,j,k) in enumerate(P):
        Z=[C.AND(a[i][j],T[2][0][k]) for a,T in zip(AB,X)]
        C.assert_parity(Z,bool(Q[s]&1))
        if s not in S:continue
        hi=False;lo=False
        for z,a,(A,B,H) in zip(Z,AB,X):
            t=parity([C.AND(C.AND(A[1][i],B[0][j]),H[0][k]),C.AND(C.AND(A[0][i],B[1][j]),H[0][k]),C.AND(a[i][j],H[1][k])])
            hi=C.XOR(hi,C.XOR(t,C.AND(lo,z)));lo=C.XOR(lo,z)
        C.add(hi if Q[s]&2 else C.NEG(hi))
    # Cheap necessary support counts on high-rank slices.
    def rows(m):
        a,b=(m+1)%3,(m+2)%3;C0=[]
        for q in range(n):
            R=[]
            for j in range(n):
                y=0
                for k in range(n):
                    t=[0]*3;t[m]=q;t[a]=j;t[b]=k
                    y|=(Q[(t[0]*n+t[1])*n+t[2]]&1)<<k
                R.append(y)
            C0.append(R)
        return [ (k,rank([xor_words(C0[j][i] for j in bitform(k,n)) for i in range(n)])) for k in range(1,1<<n)]
    ranks=[]
    for m in range(3):
        data=sorted(rows(m),key=lambda t:(-t[1],t[0].bit_count(),t[0]))[:args.ranks]
        for q,v in data:
            active=[parity(T[m][0][j] for j in bitform(q,n)) for T in X]
            C.add(C.tally(active,v));ranks.append((m,q,v))
    # F39: in a candidate hard-five rank-21 tensor each mode is visible at least eight
    # times, and its unique pure-exterior rank-one slice has support 1 or at least 6 (F40/F44).
    # A singleton slice forces both transverse factors and defines a distinct slot.
    if args.outer_profile is not None:
        assert not args.six and not args.plant and 0<=args.outer_profile<8 and args.f39
    if not args.six and not args.plant and args.f39:
        width=F['mod2_binary_chart_to_saturated_chart_columns']
        U=[[solve(system(a),1<<j) for j in range(n)] for a in width]
        def rel(a,q):
            return sum((((u&q).bit_count()%2)<<j) for j,u in enumerate(U[a]))
        out=[];act0=[];acthi=[];vis0=[];plane0=[];fixed={};singleq=[]
        slot=0
        for m,(q0,e) in enumerate(zip((512,256,1024),(1,0,2))):
            q=rel(m,q0)
            assert dict(rows(m))[q]==1
            V0=[rel(m,1<<b) for b in (8,9,10)]
            J=bitform(q,n);singleq.append(J)
            active=[parity(T[m][0][j] for j in J) for T in X]
            def high(T):
                b=a=False
                for j in J:b=C.XOR(b,C.XOR(T[m][1][j],C.AND(a,T[m][0][j])));a=C.XOR(a,T[m][0][j])
                return b
            acthi.append([high(T) for T in X])
            ext=[[parity(T[m][0][j] for j in bitform(w,n)) for w in V0] for T in X]
            visible=[OR(row) for row in ext]
            act0.append(active);vis0.append(visible)
            plane0.append([[parity(row[j] for j in bitform(w,3)) for row in ext] for w in range(1,8)])
            C.add(C.tally(visible,8))
            C.add(C.tally(active,1))
            C.add(C.NEG(C.tally(active,2)),C.tally(active,6))
            if args.outer_profile is None:continue
            if (args.outer_profile>>m)&1:
                assert [l for l,t in enumerate(seed) if sum((t[m][j]&1) for j in bitform(q,n))%2]==[17+e]
                for i,v in enumerate(active):C.add(v if i==slot else C.NEG(v))
                for b in range(3):
                    if b==m:continue
                    for a,v in zip(X[slot][b][0],seed[17+e][b]):C.add(a if v&1 else C.NEG(a))
                out.append((m,q,slot,e));fixed[m]=(slot,e)
                slot+=1
            else:
                C.add(C.tally(active,6))
        assert args.outer_profile is None or slot==args.outer_profile.bit_count()
        for m in range(3):
            a,b=(m+1)%3,(m+2)%3
            common=[C.AND(x,y) for x,y in zip(act0[a],act0[b])]
            p1=C.tally(common,1);p2=C.tally(common,2);p3=C.tally(common,3)
            C.add(C.NEG(p1),p2)
            for x,v in zip(common,vis0[m]):
                C.add(C.NEG(p2),p3,C.NEG(x),C.NEG(v))
            p4=C.tally(common,4);p5=C.tally(common,5)
            visible_common=[C.AND(x,v) for x,v in zip(common,vis0[m])]
            C.add(C.NEG(p3),p4,C.NEG(C.tally(visible_common,3)))
            planes=[C.NEG(OR(C.AND(x,v) for x,v in zip(common,pl))) for pl in plane0[m]]
            C.add(C.NEG(p4),p5,*planes)
        C.assert_parity([C.AND(C.AND(x,y),z) for x,y,z in zip(*act0)],False)
        if args.high_slices:
            assert args.outer_profile is not None
            for a,b in combinations(fixed,2):
                m=3-a-b;ia,ea=fixed[a];ib,eb=fixed[b]
                for k in range(n):
                    z=0
                    for i,j in product(singleq[a],singleq[b]):
                        p=[0]*3;p[a]=i;p[b]=j;p[m]=k
                        z+=Q[(p[0]*n+p[1])*n+p[2]]
                    assert z==0
                V=[sum((x&1)<<j for j,x in enumerate(seed[17+e][m])) for e in (ea,eb)]
                assert rank(V)==2
                C.add(C.NEG(acthi[a][ib]));C.add(C.NEG(acthi[b][ia]))
                ann=[]
                for w in range(1,1<<n):
                    if any((w&v).bit_count()%2 for v in V) or rank(ann+[w])==len(ann):continue
                    ann.append(w)
                    if len(ann)==n-2:break
                assert len(ann)==n-2
                coeff=[(i,C.AND(acthi[a][i],acthi[b][i])) for i in range(r) if i not in (ia,ib)]
                for w in ann:
                    C.assert_parity([C.AND(z,parity(X[i][m][0][j] for j in bitform(w,n))) for i,z in coeff],False)
            if len(fixed)==3:
                J={i for i,e in fixed.values()}
                C.assert_parity([C.AND(C.AND(acthi[0][i],acthi[1][i]),acthi[2][i]) for i in range(r) if i not in J],False)
        print('F39/F40 active pure rank-one prescriptions',out,flush=True)
    # Transfer verified projection cuts from the original binary chart to the saturated integral basis.
    proj=set()
    if not args.plant and args.projections:
        old=F['mod2_binary_chart_to_saturated_chart_columns']
        U=[[solve(system(a),1<<j) for j in range(n)] for a in old]
        for tag in ('single','C_stage','double_generated','double'):
            path=D/f'residual_release5_general_projection_cegis_{tag}.json'
            if not path.exists():continue
            for nt in json.loads(path.read_text())['notes']:
                W=nt[2]
                if not all(len(w)==3 for w in W):continue
                old_terms=F.get('outer_in_original_binary_chart') or json.loads((D/(N+'_release5_hard_embedding.json')).read_text())['outer_factors']
                valid=all(any((x&255)^xor_words(W[m][j] for j in bitform(x>>8,3))==0 for m,x in enumerate(t)) for t in old_terms)
                if not valid:
                    assert args.six
                    continue
                V=[]
                for m in range(3):
                    v0=[]
                    for q in U[m]:
                        v0.append((q&255)^xor_words(W[m][j] for j in bitform(q>>8,3)))
                    V.append(tuple(v0))
                proj.add(tuple(V))
                if len(proj)>=args.projections:break
            if len(proj)>=args.projections:break
        for V in sorted(proj):
            L=[]
            for T in X:
                A=[]
                for m in range(3):
                    row=[parity(T[m][0][j] for j,v in enumerate(V[m]) if v>>k&1) for k in range(8)]
                    A.append(C.NEG(OR(row)))
                L.append(OR(A))
            C.add(C.NEG(C.tally(L,6 if args.six else 5)))
    print('rank',r,'mod4 coordinates',len(S),'projection cuts',len(proj),'rank-slice cuts',len(ranks),'vars',C.n,'clauses',len(C.clauses),'xors',len(C.xors),flush=True)
    pn=D/f'residual_release5_integral_sat_{args.tag}'
    t0=time.monotonic()
    if args.plant:
        s=Cadical195(bootstrap_with=C.clauses);ans=s.solve();assert ans
        V={i for i in s.get_model() if i>0}
    else:
        bins=[p for p in (D.parent/'sat-local/cms/build').rglob('cryptominisat5') if p.is_file()]
        assert len(bins)==1
        L=[' '.join(map(str,row+[0])) for row in C.clauses]+['x'+' '.join(map(str,([R[0] if b else -R[0]]+R[1:]+[0]))) for R,b in C.xors]
        f=pn.with_suffix('.xcnf');f.write_text(f'p cnf {C.n} {len(L)}\n'+'\n'.join(L)+'\n')
        try:
            p=subprocess.run([str(bins[0]),'--verb=0','--threads=1','--maxtime='+str(args.seconds),str(f)],capture_output=True,text=True,timeout=args.seconds+65)
            so,se=p.stdout,p.stderr
        except subprocess.TimeoutExpired as e:
            so=(e.stdout or b'').decode() if not isinstance(e.stdout,str) else e.stdout
            se=(e.stderr or b'').decode() if not isinstance(e.stderr,str) else e.stderr
            se+='\nWall time limit; UNKNOWN.\n'
        pn.with_suffix('.solver.log').write_text(so+se)
        ans=True if 's SATISFIABLE' in so else False if 's UNSATISFIABLE' in so else None
        V={int(x) for l in so.splitlines() if l.startswith('v ') for x in l.split()[1:] if int(x)>0}
    T=None
    if ans:
        T=[[[int(a in V)+2*int(b in V) for a,b in zip(l,h)] for l,h in t] for t in X]
        Z=val(T)
        assert not any((x-y)&1 for x,y in zip(Q,Z))
        assert not any((Q[i]-Z[i])%4 for i in S)
        print('VERIFIED binary target and tested mod4 coordinates',len(S),flush=True)
    pn.with_suffix('.json').write_text(json.dumps({'rank':r,'status':ans,'tag':args.tag,'factors_mod4':T,'mod4_indices':sorted(S),'rank_cuts':ranks,'f39':args.f39,'higher_slice_cuts':args.high_slices,'focused_mod4':args.focus4,'outer_profile':args.outer_profile,'projection_count':len(proj),'elapsed':time.monotonic()-t0},separators=(',',':'))+'\n')
    print('result',ans,'elapsed',round(time.monotonic()-t0,1),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--tag',default='rank21');p.add_argument('--f39',action='store_true');p.add_argument('--outer-profile',type=int);p.add_argument('--focus4',action='store_true');p.add_argument('--high-slices',action='store_true');p.add_argument('--six',action='store_true');p.add_argument('--plant',action='store_true');p.add_argument('--mod4',type=int,default=128);p.add_argument('--ranks',type=int,default=20);p.add_argument('--projections',type=int,default=28);p.add_argument('--seconds',type=int,default=240);p.add_argument('--seed',type=int,default=201);main(p.parse_args())
