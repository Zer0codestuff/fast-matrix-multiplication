"""Exact check of the genuinely moving C960 width-two skew kernel."""
from itertools import product
import json

def add(a,b,q):return [(x+y)%q for x,y in zip(a,b)]
def sub(a,b,q):return [(x-y)%q for x,y in zip(a,b)]
def scale(a,c,q):return [(x*c)%q for x in a]

def rank(M,q):
    M=[[x%q for x in row] for row in M]
    r=0
    for j in range(len(M[0])):
        k=next((k for k in range(r,len(M)) if M[k][j]),None)
        if k is None:continue
        M[r],M[k]=M[k],M[r]
        v=pow(M[r][j],-1,q)
        M[r]=scale(M[r],v,q)
        for k in range(r+1,len(M)):
            if M[k][j]:
                M[k]=sub(M[k],scale(M[r],M[k][j],q),q)
        r+=1
    return r

def at(q,t,len_chain,full):
    # Three moving coordinate supports. Nonconstant chains have no common
    # intersection across distinct p. Each right neighborhood sees all three.
    N=3*len_chain
    g=[]
    for j in range(N):
        for i in range(3):
            ks=range(len_chain) if full else [(j+i)%len_chain]
            g += [(i*len_chain+k,j) for k in ks]
    uvec=[[int(i//len_chain==a)*pow(t,i%len_chain,q) for i in range(N)]
          for a in range(3)]
    u0=[pow(t,i%len_chain,q) for i in range(N)]
    du=[0 if i%len_chain==0 else (i%len_chain)*pow(t,i%len_chain-1,q)%q
        for i in range(N)]
    for j in range(N):
        rows=[i for i,b in g if b==j]
        assert rank([[x[i] for i in rows] for x in (u0,uvec[0],uvec[1])],q)==3
    # Canonical split width-two tape, W sums lane products on each edge.
    D0=[a for i,j in g for a in (u0[i],t*u0[i]%q)]
    D1=[a for i,j in g for a in (uvec[0][i],t*uvec[0][i]%q)]
    D2=[a for i,j in g for a in (uvec[1][i],t*uvec[1][i]%q)]
    Dp=[a for i,j in g for a in (du[i],(t*du[i]+u0[i])%q)]
    assert all(D0)
    def diag(D,Z):return [a*b%q for a,b in zip(D,Z)]
    def encoding(j,lanes):
        return [v*int(z==j)%q for i,z in g for v in lanes]
    def parse(V):
        assert all((V[2*i]+V[2*i+1])%q==0 for i in range(len(g)))
        return [V[2*i+1] for i in range(len(g))]
    wrong=(-t%q,1)
    right=(1,0)
    ker=[parse(diag(D0,encoding(j,wrong))) for j in range(N)]
    piv=[next(k for k,(i,j) in enumerate(g) if j==a) for a in range(N)]
    def quotient(M):
        Q=parse(M)
        for j,i in enumerate(piv):
            Q=sub(Q,scale(ker[j],Q[i]*pow(ker[j][i],-1,q),q),q)
        return Q
    F1=[quotient(diag(D1,encoding(j,wrong))) for j in range(N)]
    F2=[quotient(diag(D2,encoding(j,wrong))) for j in range(N)]
    GG=[quotient(sub(diag(Dp,encoding(j,wrong)),diag(D0,encoding(j,right)),q))
        for j in range(N)]
    zeros=[0]*len(g)
    H=[F2[j]+scale(F1[j],-1,q) for j in range(N)]
    Phi=[F1[j]+scale(GG[j],-1,q)+zeros for j in range(N)]
    Phi.extend(F2[j]+zeros+scale(GG[j],-1,q) for j in range(N))
    Phi.extend(zeros+h for h in H)
    rH,rP=rank(H,q),rank(Phi,q)
    assert rP==2*N+rH
    # A naive alternate D from the same moving lane cannot carry the
    # x=u0 row on the annihilating right lane.
    assert any((sub(diag(D0,encoding(0,wrong)),diag(D0,encoding(0,right)),q)[2*i]+
                sub(diag(D0,encoding(0,wrong)),diag(D0,encoding(0,right)),q)[2*i+1])%q
               for i in range(len(g)))
    return {'q':q,'t':t,'N':N,'edges':len(g),'rank_H':rH,'rank_Phi':rP}

def main():
    report=[]
    for q in (2,3,5,7):
        for t in range(1,min(4,q)):
            for chain,full in product((2,3,5),(False,True)):
                report.append(at(q,t,chain,full))
    print(json.dumps({'status':'PASS','fixtures':len(report),'results':report},indent=2))

if __name__=='__main__':main()
