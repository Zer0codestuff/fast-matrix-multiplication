#!/usr/bin/env python3
"""Many exact integral rank49 seeds from independently isotoped Strassen leaves."""
from pair49_shrink import *
# Factors are A_ij, B_jk and transposed output coefficient C_ki.
F0=[
 ((1,0,0,1),(1,0,0,1),(1,0,0,1)),
 ((0,0,1,1),(1,0,0,0),(0,1,0,-1)),
 ((1,0,0,0),(0,1,0,-1),(0,0,1,1)),
 ((0,0,0,1),(-1,0,1,0),(1,1,0,0)),
 ((1,1,0,0),(0,0,0,1),(-1,0,1,0)),
 ((-1,0,1,0),(1,1,0,0),(0,0,0,1)),
 ((0,1,0,-1),(0,0,1,1),(1,0,0,0)),
]
I=(1,0,0,1)
E=(1,1,0,1)
R=(0,1,1,0)
def mm(X,Y):return tuple(sum(X[2*i+k]*Y[2*k+j] for k in range(2)) for i,j in product(range(2),repeat=2))
def inv(X):
 a,b,c,d=X;det=a*d-b*c;assert abs(det)==1
 return tuple(x//det for x in (d,-b,-c,a))
def bitcode(X):return sum((x&1)<<j for j,x in enumerate(X))
G={bitcode(I):I}
while True:
 l=len(G)
 for X,Y in product(list(G.values()),[E,R]):
  Z=mm(X,Y);G.setdefault(bitcode(Z),Z)
 if len(G)==l:break
G=list(G.values());assert len(G)==6
check=lambda X:bool(X)
def verify(F,N):
 d=Counter()
 for a,b,c in F:
    for i,j,k in product([i for i,x in enumerate(a) if x],[i for i,x in enumerate(b) if x],[i for i,x in enumerate(c) if x]):
        d[(i,j,k)]+=a[i]*b[j]*c[k]
 ex={(i*N+j,j*N+k,k*N+i) for i,j,k in product(range(N),repeat=3)}
 assert {x:v for x,v in d.items() if v}=={x:1 for x in ex}
 return len(d)
verify(F0,2)
def transform(t,UU,m):
 return mm(mm(UU[m],t),inv(UU[(m+1)%3]))
def kron(A,B):
 X=[0]*16
 for i,j,k,l in product(range(2),repeat=4):
    X[(2*i+k)*4+2*j+l]=A[i*2+j]*B[k*2+l]
 return tuple(X)
def scheme(rng,keep):
 Sel=[tuple(rng.choice(G) for m in range(3)) if i>=keep else (I,I,I) for i in range(7)]
 F=[]
 for i,a in enumerate(F0):
    for b in F0:
        F.append(tuple(kron(x,transform(y,Sel[i],m)) for m,(x,y) in enumerate(zip(a,b))))
 assert len(F)==49
 verify(F,4)
 T=tuple(sorted(tuple(bitcode(x) for x in t) for t in F))
 assert all(all(x) for x in T) and xor_words(rank1(*x,shape) for x in T)==goal
 return F,T,Sel
def main(args):
 rng=Random(args.seed);ct=Counter();seen=set();out=[]
 for it in range(args.count):
    # Interleave low- and high-diversity exact integral leaves.
    keep=it%8
    Z,T,P0=scheme(rng,keep)
    if T in seen:continue
    seen.add(T);r=[]
    for m in range(3):
        a,b=(m+1)%3,(m+2)%3
        r.append(len(system_cols(sum(t[b]<<(16*i) for i in bits(t[a])) for t in T)))
    ct[tuple(r)]+=1
    out.append({'id':it,'kept_plain_leaves':keep,'pair_rank':r,'terms_mod2':T,'factors_Z':Z,'isotopies':P0})
    if min(r)<=48:print('PAIR DIM',it,r,flush=True)
 print(len(seen),dict(ct),flush=True)
 (H/f'strassen_nested_seed49_{args.seed}.json').write_text(json.dumps(out,separators=(',',':'))+chr(10))
if __name__=='__main__':
 p=argparse.ArgumentParser()
 p.add_argument('--seed',type=int,default=5081);p.add_argument('--count',type=int,default=200)
 main(p.parse_args())
