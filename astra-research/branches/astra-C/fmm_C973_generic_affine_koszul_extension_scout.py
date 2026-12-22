from random import Random
from itertools import combinations
from fmm_C973_generic_affine_koszul_binary_scout import add as g_add,mul as g_mul

def coeffmul(a,b):
    v=0
    while b:
        if b&1:v^=a
        a<<=1;b>>=1
        if a&8:a^=11
    return v
M=[[coeffmul(a,b) for b in range(8)] for a in range(8)]
IN=[0]+[next(b for b in range(1,8) if M[a][b]==1) for a in range(1,8)]
mask=[tuple(sum(1<<j for j in range(3) if M[a][1<<j]>>i&1) for i in range(3)) for a in range(8)]
def scale(v,a):
    h=mask[a]
    x,y,z=v
    def apply(i):
        j=h[i]; return (x if j&1 else 0)^(y if j&2 else 0)^(z if j&4 else 0)
    return (apply(0),apply(1),apply(2))

def run(q,poly,A,r):
    w=A*(A-1)//2
    ij={s:i for i,s in enumerate(combinations(range(A),2))}
    labels=[[[r.randrange(8) for j in range(A)] for _ in range(q*q)] for leg in range(2)]
    def vrank(vecs):
        h={}
        for v in vecs:
            v=v[:]
            for i in range(A):
                t=v[i]
                if not t: continue
                if i not in h:
                    h[i]=[M[IN[t]][x] for x in v]
                    break
                v=[x^M[t][y] for x,y in zip(v,h[i])]
        return len(h)
    u_ns=[[] for x in range(q*q)]
    v_ns=[[] for x in range(q*q)]
    for a in range(q):
        for b in range(q):
            left=a*q+b
            for x in range(q):
                right=x*q+g_add(b,g_mul(a,x,q,poly),q)
                u_ns[left].append(labels[1][right])
                v_ns[right].append(labels[0][left])
    deficits=sum(q-vrank(nei) for nei in u_ns+v_ns)
    def wedge(bits,i):
        return tuple(sum(1<<ij[tuple(sorted((i,j)))] for j in range(A) if i!=j and (bits[j]>>k&1)) for k in range(3))
    port=[[[wedge(x,i) for i in range(A)] for x in lab] for lab in labels]
    base={}
    for a in range(q):
        for b in range(q):
            left=a*q+b
            for x in range(q):
                right=x*q+g_add(b,g_mul(a,x,q,poly),q)
                for j in range(A):
                    v=tuple((u<<((q*q+right)*w))^(v<<(left*w)) for u,v in zip(port[0][left][j],port[1][right][j]))
                    while v[0] or v[1] or v[2]:
                        k=(v[0]|v[1]|v[2]).bit_length()
                        a0=sum((x>>(k-1)&1)<<i for i,x in enumerate(v))
                        if k not in base:
                            base[k]=scale(v,IN[a0])
                            break
                        z=scale(base[k],a0)
                        v=(v[0]^z[0],v[1]^z[1],v[2]^z[2])
    return q**3*A-len(base),deficits
if __name__=='__main__':
    r=Random(970973)
    for q,poly in [(4,7),(8,11),(9,0)]:
        for A in [q+1,q+2,q+3]:
            for seed in range(2 if q==4 else 1):
                k=run(q,poly,A,r)
                print(q,A,seed,k,flush=True)
