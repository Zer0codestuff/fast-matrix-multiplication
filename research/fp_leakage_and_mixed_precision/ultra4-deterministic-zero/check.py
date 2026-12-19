"""Exact deterministic rounding tests; standard-library only."""
from pathlib import Path
from fractions import Fraction as Q
import sys,math,json,itertools,random,struct,runpy
from collections import Counter
P=Path(__file__).resolve().parent
load=runpy.run_path(str(P.parent/'ultra4-leakage'/'replay.py'))['load']

def two(k):return Q(2**k)if k>=0 else Q(1,2**(-k))
def logfloor(q):
    z=q.numerator.bit_length()-q.denominator.bit_length()
    if q<two(z):z-=1
    assert two(z)<=q<two(z+1)
    return z
def round_normal(q,precision=11,e_min=-14,e_max=15):
    if not q:return Q(0)
    if q<0:return -round_normal(-q,precision,e_min,e_max)
    E=max(logfloor(q),e_min);u=two(E-precision+1);v=q/u
    a,rem=divmod(v.numerator,v.denominator)
    if 2*rem>v.denominator or (2*rem==v.denominator and a%2):a+=1
    r=a*u
    if r>(2**precision-1)*two(e_max-precision+1):raise OverflowError('inf')
    return r
def powclass(q):
    assert q>0
    return q/two(logfloor(q))
def vec(v,mask):
    e=tuple((i,Q(x))for i,x in enumerate(v)if x and mask>>i&1)
    if not e:return None
    d=e[0][1]
    return (tuple((i,x/d)for i,x in e),d)
def group(T,output,ia,ib):
    U,V,W=T;D=Counter()
    for u,v,w in zip(U,V,W):
        if not w[output]:continue
        L,R=vec(u,ia),vec(v,ib)
        if L is None or R is None:continue
        (a,x),(b,y)=L,R;d=x*y
        D[(a,b,powclass(abs(d)))]+=w[output]*d
    return sum(bool(q)for q in D.values())
def pack_inputs(T):
    U,V,W=T
    return [[[(i,x)for i,x in enumerate(t)if x]for t in V0]for V0 in (U,V,W)]
def test(T,sh,g,ia,ib,seed):
    U,V,W=T;a,b,c=sh
    rng=random.Random(seed)
    for _ in range(50):
        # Binary16-exact operands near the binade [1,2), with random signs.
        AA=[Q((1024+rng.randrange(1024))*(1 if rng.getrandbits(1)else -1),1024)if ia>>i&1 else Q(0) for i in range(a*b)]
        BB=[Q((1024+rng.randrange(1024))*(1 if rng.getrandbits(1)else -1),1024)if ib>>i&1 else Q(0) for i in range(b*c)]
        aa,bb=[[sum(z*R[i] for i,z in s)for s in K]for K,R in ((U,AA),(V,BB))]
        x=[s*t for s,t in zip(aa,bb)]
        if any(z and (abs(z)<two(-14) or abs(z)>65504)for z in x):continue
        xx=[round_normal(z)for z in x]
        true=sum(w0*z for v,z in zip(W,x)for j,w0 in v if j==g)
        est=sum(w0*z for v,z in zip(W,xx)for j,w0 in v if j==g)
        if true:raise AssertionError('target not structurally zero')
        if not est:continue
        # Independently check all dyadic candidates against the native half
        # encoder; for non-dyadic Wells terms this simple check is omitted.
        dyadic=sum(Q(float(z))==z for z in x)
        for z,r in zip(x,xx):
            zz=float(z)
            if Q(zz)==z:assert Q(struct.unpack('e',struct.pack('e',zz))[0])==r
        return {'A_numerators':[int(t*1024)for t in AA],'B_numerators':[int(t*1024)for t in BB],
                'output_trace_index':g,'rounded_output':[est.numerator,est.denominator],
                'exactly_representable_f64_products':dyadic}
    return None

def records(T,n):
    m,s,p=n
    ou=m*p;A=(1<<(m*s))-1;B=(1<<(s*p))-1
    rowdel=[A^sum(1<<(i*s+j)for j in range(s)) for i in range(m)]
    coldel=[B^sum(1<<(j*p+k)for j in range(s)) for k in range(p)]
    packed=pack_inputs(T)
    row=[];col=[];other=[];reals=[0,0]
    sparse=[0,0];sparse_real=[0,0];sparse_data=[]
    for g in range(ou):
        k,i=divmod(g,m)
        f=group(T,g,rowdel[i],B)
        y=group(T,g,A,coldel[k])
        row.append(f);col.append(y)
        if f:
            w=test(packed,n,g,rowdel[i],B,1683+101*g)
            reals[0]+=bool(w)
            if w:other.append(('row',w))
        if y:
            w=test(packed,n,g,A,coldel[k],13877+101*g)
            reals[1]+=bool(w)
            if w:other.append(('column',w))
        for mode,mask in enumerate((rowdel[i],coldel[k])):
            # Check one-sparse input supports on the missing side.
            candidates=[]
            for j in range(mask.bit_length()):
                if not mask>>j&1:continue
                ia,ib=(A,1<<j) if mode else (1<<j,B)
                t=group(T,g,ia,ib)
                if t:candidates.append((t,j,ia,ib))
            if not candidates:continue
            sparse[mode]+=1
            for t,j,ia,ib in sorted(candidates,reverse=True):
                w=test(packed,n,g,ia,ib,64583+131*g+821*j+22911*mode)
                if w:
                    sparse_real[mode]+=1;sparse_data.append((mode,j,w));break
    rank=len(T[0]);bound=ou-rank//s
    assert sum(bool(q)for q in row)>=bound and sum(bool(q)for q in col)>=bound
    assert min(sparse)>=bound
    return {'shape':n,'rank':rank,'any_precision_row_dirty':sum(bool(q)for q in row),
            'any_precision_column_dirty':sum(bool(q)for q in col),
            'binary16_row_witnesses':reals[0],'binary16_column_witnesses':reals[1],'universal_min':bound,
            'noncancelling_restricted_classes':[row,col],'witnesses':other,
            'one_sparse_any_precision_row_column':sparse,'one_sparse_binary16_row_column':sparse_real,
            'one_sparse_witnesses':sparse_data}

def tiny():
    T,n=load()[0][1:];U,V,W=T
    # Use just A22=y, B11=z, B21=w. The vulnerable entry is C11.
    # All actual input-side factors are binary16-exact in this family.
    for a,b,c in itertools.product(range(1024,1064),repeat=3):
        y,z,w=[Q(j,1024)for j in (a,b,c)]
        x=[y*z,y*(w-z),-y*w];r=[round_normal(t)for t in x]
        if not sum(r):continue
        choices=[round_normal(round_normal(sum(r[i]for i in pair))+sum(r[i]for i in range(3)if i not in pair))
                 for pair in ((0,1),(0,2),(1,2))]
        if not all(choices):continue
        AA=[Q(0),Q(0),Q(0),y];BB=[z,Q(0),w,Q(0)]
        aa,bb=[[sum(q*x for q,x in zip(t,X))for t in K]for K,X in ((U,AA),(V,BB))]
        assert all(round_normal(q)==q for q in (aa+bb))
        vv=[round_normal(a*b)for a,b in zip(aa,bb)]
        d=[w[0]*x for w,x in zip(W,vv)if w[0] and x];assert d==r
        assert all(two(-14)<=abs(q)<=65504 for q in x if q)
        assert all(Q(struct.unpack('e',struct.pack('e',float(z)))[0])==q for z,q in zip(x,r))
        f=lambda w:[[v.numerator,v.denominator]for v in w]
        return {'A22_B11_B21_numerators': [a,b,c],'inputs_denominator':1024,
                'exact_scalar_products':f(x),'binary16_products':f(r),
                'exact_decoder_result':f([sum(r)])[0],
                'all_three_parenthesized_decoders':f(choices)}
    raise AssertionError('no tiny witness')
if __name__=='__main__':
    d={'tiny_strassen':tiny(),'cases':{}}
    print('tiny',d['tiny_strassen'],flush=True)
    for nam,T,n in load():
        z=records(T,n);d['cases'][nam]=z
        print(nam,z['any_precision_row_dirty'],z['any_precision_column_dirty'],z['binary16_row_witnesses'],z['binary16_column_witnesses'],z['one_sparse_binary16_row_column'],flush=True)
    f=P/'audit.json'
    if '--verify' in sys.argv:assert json.loads(f.read_text())==json.loads(json.dumps(d))
    else:f.write_text(json.dumps(d,separators=(',',':'))+'\n')
