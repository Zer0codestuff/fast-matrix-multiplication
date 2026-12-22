from exact_pencil_utils import *
from itertools import combinations
import random,json
from pathlib import Path

def volume_tests():
    r=random.Random(137);cases=0;bad=0;entries=0
    for D,s in [(3,1),(3,3),(4,2),(5,3)]:
        for _ in range(9):
            V1=[[Q(r.randint(-6,6),7)for _ in range(D)]for __ in range(s)]
            U1=[[Q(r.randint(-9,9),5)for _ in range(s)]for __ in range(D)]
            U=[a+b for a,b in zip(eye(D),U1)]
            V=add(eye(D),mm(U1,V1),-1)+V1
            assert mm(U,V)==eye(D)
            pick=max(combinations(range(D+s),D),key=lambda col:abs(det(sub(U,range(D),col))))
            rest=[i for i in range(D+s)if i not in pick]
            U0=sub(U,range(D),pick);Ui=inv(U0)
            Um=sub(U,range(D),rest)
            assert all(abs(x)<=1 for row in mm(Ui,Um)for x in row)
            V0=[V[i]for i in pick];Vm=[V[i]for i in rest]
            assert add(V0,mm(mm(Ui,Um),Vm))==Ui
            mu=[Q(r.randint(-6,6),5)for __ in range(D+s)]
            K=mm(mm(U,diag(mu)),V)
            C=mm(mm(U0,diag([mu[i]for i in pick])),Ui)
            E=mm(add(mm(Um,diag([mu[i]for i in rest])),mm(C,Um),-1),Vm)
            assert add(K,C,-1)==E and rk(E)<=s
            entries+=D*D;cases+=1
    return cases,entries

def mock_complex_angles():
    rng=random.Random(435)
    good=0
    for R in range(1,12):
        ts=[Q(j,10*(R+1))for j in range(R+1)]
        c=Q(1,100*(R+1))
        for _ in range(16):
            pairs=[]
            for j in range(R):
                a=(Q(rng.randint(-8,8),7),Q(rng.randint(-8,8),7))
                b=(Q(rng.randint(-9,9),5),Q(rng.randint(-9,9),5))
                pairs.append((a,b)if sq(a)+sq(b)else ((Q(0),Q(0)),(Q(1),Q(0))))
            def valid(a,b,t):return sq([x+t*y for x,y in zip(a,b)])>=c*c*(sq(a)+sq(b))
            assert all(sum(not valid(a,b,t)for t in ts)<=1 for a,b in pairs)
            assert any(all(valid(a,b,t)for a,b in pairs)for t in ts)
            good+=1
    return good

def repair_group_tests():
    got=0
    for spec in [[(3,0),(2,1)],[(2,-2),(3,0),(1,4)],[(4,1),(2,2),(2,3)]]:
        K=blockdiag([jordan(n,ev)for n,ev in spec])
        u=zeros(len(K));off=0
        for n,_ in spec:off+=n;u[off-1]=1
        roots,W,Wi,B=cyclic_real_feedback(K,u)
        assert add(mm(mm(W,diag(roots)),Wi),B,-1)==K
        got += 2*len(K)**2
    return got

def moybius_residuals():
    ntest=0
    for ev,j,t,theta in ((ev,n,Q(1,2**p),Q(1,k))for ev,n,p,k in __import__('itertools').product((0,2,3),range(2,8),(3,6),(10,15))):
        A=jordan(j,ev)
        G=add(eye(j),scale(A,theta));H=mm(A,inv(G))
        z=Q(ev)/(1+theta*ev)+t
        w=z/(1-theta*z)-ev
        v0=[w**i for i in range(j)];v=mv(G,v0)
        err=mv(add(scale(eye(j),z),H,-1),v)
        assert err==zeros(j-1)+[(1-theta*z)*w**j]
        ntest+=1
    return ntest
cases,entries=volume_tests()
ans=dict(status='PASS',volume_cases=cases,rank_correction_entries=entries,angles=mock_complex_angles(),
         cyclic_feedback_entries=repair_group_tests(),moybius_residuals=moybius_residuals())
Path(__file__).with_name('result.json').write_text(json.dumps(ans,indent=2)+'\n')
print(json.dumps(ans))
