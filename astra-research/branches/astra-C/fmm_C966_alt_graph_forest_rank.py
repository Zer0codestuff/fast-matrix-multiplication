from random import Random

def rank(rows,p):
    basis={}
    a=0
    for v in rows:
        v=v[:]
        for k in range(len(v)):
            x=v[k]
            if not x%p: continue
            if k not in basis:
                y=pow(x%p,-1,p)
                basis[k]=[y*z%p for z in v]
                a+=1
                break
            v=[(u-x*z)%p for u,z in zip(v,basis[k])]
    return a

def sample(p,rng):
    for n in range(2,17):
        for _ in range(60):
            forest=[(v,rng.randrange(v)) for v in range(1,n) if rng.random()<0.85]
            v=[]
            for i,j in forest:
                a,b=0,0
                while not a and not b:a,b=rng.randrange(p),rng.randrange(p)
                w=[0]*n
                w[i]=-b%p;w[j]=a
                if not a:d=[0]*n
                elif not b:d=w[:]
                else:d=[rng.randrange(p) for _ in range(n)]
                d2=[(x-y)%p for x,y in zip(w,d)]
                R=[0]*(n*n)
                R[n*i:n*(i+1)]=d
                R[n*j:n*(j+1)]=d2
                v.append(R)
            assert rank(v,p)==len(forest)
            yield len(forest)
if __name__=='__main__':
    r=Random(966)
    c=0
    for p in (2,3,5,7,11):
        a=list(sample(p,r))
        print(f'F{p}: {len(a)} forest samples and {sum(a)} edges')
        c+=len(a)
    print(c,'all passed')
