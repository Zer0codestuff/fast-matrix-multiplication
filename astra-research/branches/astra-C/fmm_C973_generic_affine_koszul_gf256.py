from random import Random
from itertools import combinations
from fmm_C973_generic_affine_koszul_binary_scout import add as g_add,mul as g_mul

def coeffmul(a,b):
    v=0
    while b:
        if b&1:v^=a
        a<<=1;b>>=1
        if a&256:a^=283
    return v
M=[[coeffmul(a,b) for b in range(256)] for a in range(256)]
IN=[0]+[next(b for b in range(1,256) if M[a][b]==1) for a in range(1,256)]
MM=[[tuple(j for j in range(8) if M[a][1<<j]>>i&1) for i in range(8)] for a in range(256)]
def scale(v,a):
    h=MM[a];ret=[]
    for J in h:
        x=0
        for j in J:x^=v[j]
        ret.append(x)
    return ret

def run(q,poly,A,r):
    w=A*(A-1)//2
    ij={s:i for i,s in enumerate(combinations(range(A),2))}
    labels=[[[r.randrange(256) for j in range(A)] for _ in range(q*q)] for leg in range(2)]
    def wedge(bits,i):
        return tuple(sum(1<<ij[tuple(sorted((i,j)))] for j in range(A) if i!=j and (bits[j]>>k&1)) for k in range(8))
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
    port=[[[wedge(x,i) for i in range(A)] for x in lab] for lab in labels]
    base={}
    for a in range(q):
        for b in range(q):
            left=a*q+b
            for x in range(q):
                right=x*q+g_add(b,g_mul(a,x,q,poly),q)
                for j in range(A):
                    v=[(u<<((q*q+right)*w))^(v<<(left*w)) for u,v in zip(port[0][left][j],port[1][right][j])]
                    while (k:=max(v).bit_length()):
                        a0=sum((x>>(k-1)&1)<<i for i,x in enumerate(v))
                        if k not in base:
                            base[k]=scale(v,IN[a0])
                            break
                        z=scale(base[k],a0)
                        v=[x^y for x,y in zip(v,z)]
    return q**3*A-len(base),deficits
if __name__=='__main__':
    r=Random(970973256)
    for q,poly in [(4,7),(8,11),(9,0)]:
        for A in [q+1,q+2]:
            print(q,A,'(nullity, local deficits)',run(q,poly,A,r),flush=True)
