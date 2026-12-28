from fractions import Fraction as F
import json

counts = {}
def test(name, pred):
    assert pred, name
    counts[name]=counts.get(name,0)+1
def dot(x,y): return sum((a*b for a,b in zip(x,y)),F(0))
def mv(A,x): return [dot(row,x) for row in A]
def tr(A): return sum((A[i][i] for i in range(len(A))), F(0))
def transpose(A): return list(map(list,zip(*A)))
def mul(A,B): return [[dot(row,col) for col in transpose(B)] for row in A]
def add(A,B): return [[a+b for a,b in zip(r,s)] for r,s in zip(A,B)]
def scl(a,A): return [[a*b for b in r] for r in A]
def eye(n): return [[F(i==j) for j in range(n)] for i in range(n)]
def outer(x,y): return [[a*b for b in y] for a in x]
def sumM(mats,n):
    A=scl(F(0),eye(n))
    for M in mats: A=add(A,M)
    return A
def vecsum(vecs):
    return [sum(col,F(0)) for col in zip(*vecs)]
def va(x,y): return [a+b for a,b in zip(x,y)]
def vs(a,x): return [a*b for b in x]
def tc(A,B): return tr(mul(A,B))
def hh(v): return add(eye(len(v)),scl(-F(2)/dot(v,v),outer(v,v)))

for k in (2,8):
    n=k+4
    for seed in range(1,13):
        # The last coordinate is an actual fixed sign; an independent low
        # covariance eigenline and two distinct movement equations are live.
        p=[F((seed*j*j+5*j+seed)%13-6) for j in range(1,n)] + [F(0)]
        p[0]+=F(10)
        U=mul(hh(p),hh([F(j+seed+1) for j in range(n-1)]+[F(0)]))
        u=transpose(U)
        test('actual_orthogonal',mul(transpose(U),U)==eye(n))
        x=va(vs(F(1,3),u[1]),u[-1])
        g=vs(F(1,2),u[0])
        b=u[2:2+k]
        weights=[F(1)]*(k+2)+[F(1,4),F(1)]
        C=sumM([scl(w,outer(a,a)) for w,a in zip(weights,u)],n)
        Q=scl(F(1,2),sumM([outer(a,a) for a in b],n))
        h=F(1,100000+n+seed)
        sz=1 if k==2 else 2
        cand=[vs(F(sign*sz),a) for a in b for sign in (-1,1)]
        test('two_constraints_and_fixed_sign', all(dot(x,z)==dot(g,z)==z[-1]==0 for z in cand))
        test('common_candidate_length', all(dot(z,z)==tr(Q)==F(k,2) for z in cand))
        test('signed_mean', not any(vecsum(cand)))
        test('actual_covariance',scl(F(1,2*k),sumM([outer(z,z) for z in cand],n))==Q)
        Cp=add(C,scl(-h*h,Q))
        for j,a in enumerate(u):
            test('covariance_actual_spectrum',mv(C,a)==vs(weights[j],a))
            wj=weights[j]-(h*h/2 if 2<=j<2+k else 0)
            test('withdrawal_actual_spectrum',mv(Cp,a)==vs(wj,a) and wj>=(1-h*h)*weights[j])
        test('trace_clock',tr(C)-tr(Cp)==h*h*tr(Q))
        # Actual physical symmetric contractions (not abstract score vector).
        A=[[[g[i],F((i+seed)%5-2,16)],[F((i+seed)%5-2,16),F((i*i+seed)%7-3,16)]] for i in range(n)]
        S0=[[F(1),F(0)],[F(0),F(0)]]
        for i in range(n):
            test('physical_density_pair',tc(S0,A[i])==g[i])
            test('atom_norm_guard', max(sum(abs(t) for t in row) for row in A[i])<=1)
        test('actual_noncommuting', any(mul(A[i],A[j])!=mul(A[j],A[i]) for i in range(n) for j in range(i)))
        H=sumM([scl(t,a) for t,a in zip(x,A)],2)
        c=[F((i*seed+9)%11-5,17) for i in range(n)]
        d=[F((i*i+2*seed)%13-6,19) for i in range(n)]
        J0=add(outer(c,c),scl(F(1,11),eye(n)))
        G=add(outer(d,d),scl(F(1,31),eye(n)))
        # A polynomial model with a genuine fourth-order term and nonzero
        # center/covariance curvatures; not the source analytic theorem.
        def E(y,Cy):
            return dot(g,y)+dot(y,mv(J0,y))+dot(d,y)**4+tc(G,Cy)+F(8)
        J=add(J0,scl(6*dot(d,x)**2,outer(d,d)))
        vals=[]
        for z in cand:
            xp=va(x,vs(h,z))
            Hp=add(H,sumM([scl(h*t,a) for t,a in zip(z,A)],2))
            test('actual_physical_center',Hp==sumM([scl(t,a) for t,a in zip(xp,A)],2))
            test('literal_plane_invariance',tc(S0,Hp)==tc(S0,H))
            test('radial_exact_increment',dot(xp,xp)==dot(x,x)+h*h*tr(Q))
            test('cube_and_old_sign',xp[-1]==1 and all(abs(t)<=1 for t in xp))
            vals.append(E(xp,Cp))
        e=E(x,C)
        exactavg=sum(vals,F(0))/len(vals)
        quart=h**4*sum((dot(d,z)**4 for z in cand),F(0))/len(vals)
        test('signed_fourth_order_identity',exactavg-e==h*h*tc(Q,add(J,scl(-1,G)))+quart)
        M4=24*max(dot(d,z)**4 for z in cand)
        test('finite_derivative_guard',quart<=M4*h**4/24)
        rho=h*h*F(1,2**40)
        reports=[v-rho*F((seed+i*3)%11,10) for i,v in enumerate(vals)]
        selected=min(range(len(reports)),key=lambda i:(reports[i],i))
        test('literal_approximate_min',min(vals)<=vals[selected]<=exactavg+rho)
        # Physical covariance decrement and potential model price.
        alpha=F(1,1000000+seed)
        V=outer(u[0],u[0])
        Cd=add(Cp,scl(-alpha,V))
        test('paid_trace',tr(Cp)-tr(Cd)==alpha)
        pay=tc(G,V)
        test('paid_ledger_noincrease',E(x,Cd)+alpha*pay==E(x,Cp))
        # Explicit rounding changes affine plane by <= physical l1 change.
        x0=va(x,vs(F(1,100),u[0]))
        x1=x0.copy()
        q0=seed%(n-1)
        x1[q0]=1 if x0[q0]>=0 else -1
        H0=sumM([scl(t,a) for t,a in zip(x0,A)],2)
        H1=sumM([scl(t,a) for t,a in zip(x1,A)],2)
        test('affine_rounding_debit',abs(tc(S0,add(H1,scl(-1,H0))))<=sum(abs(t-s) for t,s in zip(x1,x0)))

for l in range(32,1025):
    tau=F(1,3)
    v=F(l)*tau
    a_u=F(l,64)
    trC=l-a_u-v
    test('extra_plane_worst_dimension',(2*trC-l-F(l,64)-2)/2>=F(l,16))
    test('paid_abort_strict_bound',2048*(F(l,64)-F(l,1024))==30*l)
    # Normalize Z by sqrt(l); conservative upper replaces sqrt(l) by 1
    # in the small additive terms.
    test('all_prefix_z_guard',3+F(1,100)+F(2,16384)<4)
    for B in (2,3,7,770):
        tau=F(1,B+1)
        test('phase_time_progress',F(1,2)*l*tau*F(1,16)==F(l)*tau/32)
        K=64*(B+1)+129
        test('phase_bound',K>128+64/tau)
        test('rectangular_K_bound',K<=152*(B+1))

test('square_constant',5+4*(7*49473+64)<2000000)
test('rectangular_constant',36+4*7*152*195+256<2000000)
print(json.dumps({'checks':counts,'total':sum(counts.values()),'schema':'matrix-spencer-deterministic-compiler-exact-v1'},sort_keys=True,indent=2))
