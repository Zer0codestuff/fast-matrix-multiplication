"""Verify stored sparse binary16 witnesses independently by table bisection."""
from bisect import bisect_left
from fractions import Fraction as Q
from pathlib import Path
import gzip,itertools,json,runpy
P=Path(__file__).resolve().parent
load=runpy.run_path(str(P.parent/'ultra4-leakage'/'replay.py'))['load']
# Positive finite IEEE binary16 numbers in increasing packed-bit order, scaled by 2^24.
CANON=[*range(1024)]
for e in range(1,31):CANON.extend((1024+t)*(1<<(e-1))for t in range(1024))
assert CANON==sorted(set(CANON)) and CANON[-1]==65504*(1<<24)
def rne(z):
    if z<0:return -rne(-z)
    s=z*(1<<24);i=bisect_left(CANON,s)
    if i>=len(CANON):raise OverflowError('inf')
    u=CANON[i]
    if s==u or i==0:return Q(u,1<<24)
    l=CANON[i-1]
    near=l if (s-l<u-s or s-l==u-s and (i-1)%2==0)else u
    return Q(near,1<<24)
def one(n,T,f,mode,support=None):
    a,b,c=n;A=[Q(z,1024)for z in f['A_numerators']];B=[Q(z,1024)for z in f['B_numerators']]
    assert len(A)==a*b and len(B)==b*c and all(rne(z)==z for z in A+B)
    g=f['output_trace_index'];k,i=divmod(g,a)
    assert sum(A[i*b+j]*B[j*c+k]for j in range(b))==0
    S=A if mode==0 else B
    assert (not any(A[i*b:i*b+b])if mode==0 else not any(B[k::c]))
    if support is not None:assert [j for j,z in enumerate(S)if z]==[support]
    exact=[];decoded=Q(0);count=0
    U,V,W=T
    for u,v,w in zip(U,V,W):
        z=sum(x*y for x,y in zip(u,A)if x and y)*sum(x*y for x,y in zip(v,B)if x and y)
        if z:assert Q(1,16384)<=abs(z)<=65504
        count+=Q(float(z))==z
        z1=rne(z)
        exact.append(w[g]*z);decoded+=w[g]*z1
    assert not sum(exact) and decoded==Q(*f['rounded_output'])!=0
    assert count==f['exactly_representable_f64_products']
def tiny(f,T):
    y,z,w=[Q(j, f['inputs_denominator'])for j in f['A22_B11_B21_numerators']]
    A=[Q(0),Q(0),Q(0),y];B=[z,Q(0),w,Q(0)];U,V,W=T
    xs=[sum(d*x for d,x in zip(u,A))for u in U];ys=[sum(d*x for d,x in zip(v,B))for v in V]
    assert all(rne(z)==z for z in xs+ys)
    s=[(w[0]*x*y,w[0]*rne(x*y))for w,x,y in zip(W,xs,ys)if w[0]*x*y]
    a,b=zip(*s);assert list(a)==[Q(*x)for x in f['exact_scalar_products']] and not sum(a)
    assert list(b)==[Q(*x)for x in f['binary16_products']]
    assert sum(b)==Q(*f['exact_decoder_result'])!=0
    refs=[rne(rne(b[i]+b[j])+b[3-i-j])for i,j in [(0,1),(0,2),(1,2)]]
    assert refs==[Q(*q)for q in f['all_three_parenthesized_decoders']] and all(refs)
if __name__=='__main__':
    d=json.loads((P/'audit.json').read_text());data=load();tiny(d['tiny_strassen'],data[0][1])
    num_sparse=num_dense=0
    for nam,T,n in data:
        z=d['cases'][nam];out=[set(),set()]
        for mode,idx,f in z['one_sparse_witnesses']:
            one(n,T,f,mode,idx);g=f['output_trace_index'];assert g not in out[mode];out[mode].add(g);num_sparse+=1
        assert list(map(len,out))==z['one_sparse_binary16_row_column'];out=[set(),set()]
        for mode0,f in z['witnesses']:
            mode={'row':0,'column':1}[mode0];one(n,T,f,mode);g=f['output_trace_index'];assert g not in out[mode];out[mode].add(g);num_dense+=1
        assert list(map(len,out))==[z['binary16_row_witnesses'],z['binary16_column_witnesses']]
    print('independent exact half-table replay:',num_sparse,'one-sparse-side cases,',num_dense,'additional cases, and all three parenthesizations of the Strassen example')
