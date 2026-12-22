from pathlib import Path
from itertools import product
import sys,json,random
sys.dont_write_bytecode=True
branch=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(branch/'f340-replay'))
from exact_pencil_utils import *

def primary(k,c):
    B=[[Q(0),Q(-1)],[Q(1),Q(c)]]
    J=blockdiag([B]*k)
    for i in range(2*k-2):J[i][i+2]=Q(1)
    return J

def make_group(spec):
    Ks=[];axes=[];tier=[];loc=0
    for ci,ks in spec:
        big=sum(ks);Ks.append(primary(big,ci))
        tier.extend(k0 for j,k in enumerate(ks)for k0 in [len(ks)-1-j]*(2*k))
        pos=loc
        for k in ks:axes.append((ci,k,pos));pos+=2*k
        loc+=2*big
    Kstar=blockdiag(Ks)
    # One real cyclic vector from the final two-coordinate box of each chain.
    cyclic=zeros(len(Kstar));p=0
    for A in Ks:p+=len(A);cyclic[p-2]=Q(1)
    roots,W,Wi,B=cyclic_real_feedback(Kstar,cyclic)
    v0=next(j for j in range(len(B))if any(B[i][j]for i in range(len(B))))
    X=[row[v0]for row in B]
    i0=next(i for i,x in enumerate(X)if x)
    Y=[x/X[i0]for x in B[i0]]
    assert [[x*y for y in Y]for x in X]==B
    return dict(Kstar=Kstar,tiers=tier,axes=axes,W=W,Wi=Wi,roots=roots,X=X,Y=Y)

def fixture(label,multiplicities,s,real_lines,test_perm=False):
    groups=[[]for _ in range(s)]
    for ci,lengths in multiplicities:
        parts=[[]for j in range(s)]
        for j,k in enumerate(lengths):parts[j%len(parts)].append(k)
        for j,ks in enumerate(parts):
            if ks:groups[j].append((ci,ks))
    groups=[make_group(x)for x in groups if x]
    h=max((max(x['tiers'])for x in groups),default=0)
    assert h==max((len(lengths)+s-1)//s-1 for _,lengths in multiplicities)
    result=[]
    for ep in (Q(1,8),Q(1,64)):
        spec=[];n=0;tape0=[];bias_target=[]
        for G in groups:
            te=G['tiers'];Ws=G['W'];Wis=G['Wi'];ell=len(te)
            s0=[ep**i for i in te]
            W=mm(diag(s0),Ws);Wi=mm(Wis,diag([1/x for x in s0]))
            for i,z in enumerate(G['roots']):
                tape0.append((Q(1),z,n,[row[i]for row in W],Wi[i]))
            tape0.append((Q(0),Q(-1),n,[x*y for x,y in zip(s0,G['X'])],[x/y for x,y in zip(G['Y'],s0)]))
            spec.extend((ci,k,n+p)for ci,k,p in G['axes'])
            for ci,k,p in G['axes']:bias_target.append(primary(k,ci))
            n+=ell
        for i in range(real_lines):
            tape0.append((Q(1),Q(1),n,[Q(1)],[Q(1)]));n+=1
            bias_target.append([[Q(1)]])
        I=eye(n);A0=blockdiag(bias_target)
        tape=[(a,b,zeros(k)+x+zeros(n-k-len(x)),zeros(k)+y+zeros(n-k-len(y)))for a,b,k,x,y in tape0]
        if test_perm:
            P=Z(n,n)
            assert real_lines==len(spec) and all(ci==-1 and k==1 for ci,k,p in spec)
            for i,(_,_,p) in enumerate(spec):
                # Permutation e_j -> e_(j+1) mod 3, on (v,Jv,1).
                P[3*i][p]=Q(1);P[3*i+1][p]=Q(-1)
                P[3*i+1][p+1]=Q(1);P[3*i+2][p+1]=Q(-1)
                for j in range(3):P[3*i+j][2*real_lines+i]=Q(1)
            Pi=inv(P)
            assert mm(P,Pi)==I
            A0=mm(mm(P,A0),Pi)
            assert A0==blockdiag([[[Q(0),Q(0),Q(1)],[Q(1),Q(0),Q(0)],[Q(0),Q(1),Q(0)]]]*real_lines)
            tape=[(a,b,mv(P,x),mv(tr(Pi),y))for a,b,x,y in tape]
        got=Z(n,n);gotI=Z(n,n);amp=Q(0)
        for a,b,x,y in tape:
            amp=max(amp,(a*a+b*b)*sq(x)*sq(y))
            for i,xx in enumerate(x):
                if not xx:continue
                for j,yy in enumerate(y):
                    if yy:
                        gotI[i][j]+=a*xx*yy
                        got[i][j]+=b*xx*yy
        assert gotI==I
        lhs=norm2(add(got,A0,-1))
        assert lhs/ep**2 < (n+1)**5
        assert len(tape)==n+len(groups) and len(groups)<=s
        if h==0:assert not lhs
        # The analytic theorem gives scale-independent amplitude. Compare exact
        # scaled rational values at two scales in caller.
        result.append(dict(fixture=label,s=s,d=n,cols=len(tape),power=h,scale=str(ep),
                           checked=2*n*n,error2_scaled=str(lhs/ep**2),amp2_scaled=amp*ep**(2*h)))
    assert result[0]['amp2_scaled']>0
    assert Q(1,2**30)<result[1]['amp2_scaled']/result[0]['amp2_scaled']<2**30
    for x in result:x['amp2_scaled']=format(float(x['amp2_scaled']),'.14g')
    return result

def nullspace_power_fixture(m,L,s):
    rng=random.Random(4373+m+3*L+s);d=m*L
    k=(m+s-1)//s-1
    N=blockdiag([jordan(L)for _ in range(m)])
    R=[[Q(rng.randrange(-2,3))for _ in range(d)]for __ in range(d)]
    U=[[Q(rng.randrange(-2,3))for _ in range(s)]for __ in range(d)]
    V=[[Q(rng.randrange(-2,3))for _ in range(d)]for __ in range(s)]
    E=mm(U,V);ep=Q(1,64)
    G=add(N,scale(R,ep));C=add(G,E,-1)
    rows=[];P=eye(d)
    for i in range(L*k):
        rows+=mm(V,P);P=mm(P,G)
    z=solve(rows)[1][0]
    v=z.copy();w=z.copy()
    for _ in range(L*k): v=mv(G,v);w=mv(C,w)
    assert v==w and sq(v)<=ep**(2*k)*sq(z)*(d+1)**(4*L*k)
    return dict(m=m,L=L,s=s,k=k,constraints=len(rows),witness_denominator=max(x.denominator for x in z))

fixtures=[]
for s in (1,2,3,5):fixtures+=fixture('five-physical-3cycles',[(-1,[1]*5)],s,5,True)
for s in (1,2,4):fixtures+=fixture('four-double-chains',[(0,[2]*4)],s,1)
fixtures+=fixture('unequal-chains-upper-only',[(-1,[3,1,2]),(0,[2,1])],2,0)
fixtures+=fixture('different-primary-uniform-lengths',[(-1,[1]*4),(0,[2]*3)],2,0)
lower=[nullspace_power_fixture(*t)for t in [(5,1,2),(4,2,2),(4,3,1),(3,2,2)]]
ans=dict(status='PASS',fixtures=fixtures,checked=sum(z['checked']for z in fixtures),lower_witnesses=lower)
Path(__file__).with_name('result.json').write_text(json.dumps(ans,indent=2)+'\n')
print(json.dumps(dict(status='PASS',fixtures=len(fixtures),checked=ans['checked'],lower_witnesses=len(lower))))
