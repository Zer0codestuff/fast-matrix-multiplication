"""E04 exact projective coordinate-sign stabilizers of read-only FMM schemes."""
from collections import Counter, defaultdict
from fractions import Fraction as F
import gzip
from itertools import product
import json
import sys
from math import gcd,lcm
from pathlib import Path
from reflective_strassen import kernel


def class_key(terms):
    key=[];t=0;z=0
    for a in terms:
        d=0
        for i,k in a:d=gcd(d,abs(k))
        sign=a[0][1]<0
        one=[]
        for j,(i,k) in enumerate(a):
            one.append((i,abs(k)//d))
            if j:
                t|=int((k<0)!=sign)<<z;z+=1
        key.append(tuple(one))
    return tuple(key),t


def coord(i,parts,shape):
    x,y=divmod(i,shape)
    return (1<<(parts[0]+x))^(1<<(parts[1]+y))


def linear_columns(key,m,n,p):
    out=[0]*(m+n+p);tag=0
    axes=((0,m,n),(m,m+n,p),(m+n,0,m))
    for kk,(a,b,shape) in zip(key,axes):
        anchor=coord(kk[0][0],(a,b),shape)
        for i,k in kk[1:]:
            x=coord(i,(a,b),shape)^anchor
            while x:
                v=x&-x;out[v.bit_length()-1]^=1<<tag;x^=v
            tag+=1
    return out


def reduce(v,by):
    # Triangular quotient representative: clear every present pivot, even if
    # a higher unresolved bit is already a quotient coordinate.
    for j in sorted(by,reverse=True):
        if v>>j&1:v^=by[j]
    return v


def trans_basis(patterns):
    anchor=next(iter(patterns));out={}
    for p in patterns:
        t=anchor^p
        if not t or any(patterns[q^t]!=r for q,r in patterns.items()):continue
        s=reduce(t,out)
        if s:out[s.bit_length()-1]=s
    return out


def value(cols,x):
    z=0
    while x:
        y=x&-x;z^=cols[y.bit_length()-1];x^=y
    return z


def subgroup_kernel(basis,cols):
    out=[]; piv={}
    for x in basis:
        v=value(cols,x);q=x
        while v:
            j=v.bit_length()-1
            if j in piv:
                q^=piv[j][0];v^=piv[j][1]
            else:
                piv[j]=(q,v)
                break
        if not v:out.append(q)
    return out


def stab(m,n,p,classes,witness_rows=None):
    K=m+n+p
    gauge=[(1<<m)-1,((1<<n)-1)<<m,((1<<p)-1)<<(m+n)]
    basis=[1<<i for i in range(K)];forcing=[];visited=0
    seq=sorted(classes.items(),key=lambda z:(len(z[1]),-sum(map(len,z[0]))))
    for key,cnt in seq:
        visible=linear_columns(key,m,n,p)
        T=trans_basis(cnt)
        col=[reduce(x,T) for x in visible]
        old=len(basis);basis=subgroup_kernel(basis,col)
        assert all(value(col,x)==0 for x in gauge)
        if len(basis)<old:
            forcing.append(dict(class_sizes=tuple(map(len,key)),prior_dimension=old,
                                next_dimension=len(basis),class_multiplicity=sum(cnt.values()),
                                translations_dimension=len(T),
                                representative_row=None if witness_rows is None else witness_rows[key]))
        visited+=1
        if len(basis)==3:break
    assert len(basis)>=3
    if len(basis)>3:
        for key,cnt in classes.items():
            col=linear_columns(key,m,n,p)
            for x in basis:
                v=value(col,x)
                assert all(cnt[p^v]==r for p,r in cnt.items())
    return dict(raw_sign_dimension=len(basis),effective_dimension=len(basis)-3,
                classes_total=len(classes),classes_with_multiplicity=sum(sum(x.values())>1 for x in classes.values()),
                classes_checked=visited,forcing=forcing,basis_masks=[str(x) for x in basis])


def loaded(path):
    classes=defaultdict(Counter); witnesses={}
    with gzip.open(path,'rt') as f:
        tag,m,n,p,r=f.readline().split();assert tag=='FMMQ1';m,n,p,r=map(int,(m,n,p,r))
        seen=0
        for line in f:
            v=list(map(int,line.split()));terms=[];start=2
            assert v[0] and v[1]>0
            for role in range(3):
                k=v[start];start+=1
                row=[(v[j],v[j+1]) for j in range(start,start+2*k,2)]
                assert row and all(x[1] for x in row)
                terms.append(row);start+=2*k
            assert start==len(v)
            key,t=class_key(terms);classes[key][t]+=1;seen+=1
            witnesses.setdefault(key,seen)
        assert seen==r
    ans=stab(m,n,p,classes,witnesses);ans.update(file=path.name,m=m,n=n,p=p,rank=r)
    return ans


def classes_from_kernel(which):
    classes=defaultdict(Counter)
    if which:
        triples=kernel()
    else:
        q=lambda k:[int(k==j) for j in range(4)]
        triples=[(q(2*i+j),q(2*j+k),q(2*k+i)) for i,j,k in product(range(2),repeat=3)]
    for tr in triples:
        z=[]
        for a in tr:
            den=lcm(*(F(x).denominator for x in a))
            z.append([(i,int(F(x)*den)) for i,x in enumerate(a) if x])
        key,b=class_key(z);classes[key][b]+=1
    return classes


def validate():
    out=[]
    for w in (0,1):
        classes=classes_from_kernel(w)
        brute=[]
        for x in range(64):
            ok=True
            for key,vals in classes.items():
                t=value(linear_columns(key,2,2,2),x)
                if any(vals[q^t]!=r for q,r in vals.items()):ok=False;break
            if ok:brute.append(x)
        a=stab(2,2,2,classes)
        assert 1<<a['raw_sign_dimension']==len(brute)
        assert a['raw_sign_dimension']==(4 if w else 6)
        out.append(dict(construction='reflection kernel' if w else 'coordinate kernel',brute_group_size=len(brute),solver=a))
    return out


if __name__=='__main__':
    root=Path(__file__).resolve().parents[3] / 'schemes'
    picks=['13x14x14_m1537_Q.txt.gz','14x16x16_m2099_Q.txt.gz',
           '21x26x26_m7513_Q.txt.gz','25x30x30_m11271_Q.txt.gz','27x32x32_m13538_Q.txt.gz']
    paths=sorted(root.glob('*.txt.gz')) if '--all' in sys.argv else [root/s for s in picks]
    print(json.dumps({'controls':validate(),'schemes':[loaded(s) for s in paths]},indent=2))
