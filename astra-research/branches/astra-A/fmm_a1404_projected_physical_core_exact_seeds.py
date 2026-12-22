"""Recover actual exact decompositions after the scalar-block peels, with pivot choices."""
from pathlib import Path
import itertools as it,json,collections as co
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1245_portal_jet_rank_cleanup import shorten,tensor as expand

def project(S,row,choice):
 B={int(i):{int(j):Q(v)for j,v in W.items()}for i,W in row['factors'].items()}
 h,c=row['rows'][0];g,d=row['rows'][1];c={int(i):Q(v)for i,v in c.items()};d={int(i):Q(v)for i,v in d.items()}
 P=[{j:i for i,j in enumerate(W)}for W in row['indices']]
 def dot(x,y):return sum(v*y.get(i,0)for i,v in x.items())
 J=[i for i,A in enumerate(S)if dot(c,A[h])]
 assert J
 R=[]
 for j in J:
    C=[]
    u=S[j][h];v=B[g];a=dot(c,u);b=dot(d,v)
    for X in S:
        A=[W.copy()for W in X]
        m.add(A[h],u,-dot(c,A[h])/a);m.add(A[g],v,-dot(d,A[g])/b)
        A=[{p[i]:v for i,v in W.items()if i in p}for W,p in zip(A,P)]
        if all(A):C.append(A)
    R.append(((len(C),sum(len(W)for U in C for W in U)),j,C))
 R.sort(key=lambda t:(t[0],t[1]))
 return R[min(choice,len(R)-1)][2]
def main():
 D=json.loads(Path('FMM-A1403-physical-nine-packet-core-result.json').read_text());F=[]
 for H in D:
    old={tuple(t):Q(z)for t,z in H['peeled']};R=[]
    for typ in ['stock','seed']:
        A=[[{i:Q(v)for i,v in Z}for Z in U]for U in H[typ]]
        for k in range(3):
            X=A
            for j,row in enumerate(H['peels']):
                X=project(X,row,min(k,2)if j%2==0 else 0)
            assert expand(X)==old
            s=shorten(X);assert expand(s)==old
            print(H['packet_count'],typ,k,len(X),'shortened',len(s),flush=True)
            R.append(dict(type=typ,mode=k,terms=[[[[i,str(z)]for i,z in W.items()]for W in V]for V in s]))
    F.append(dict(packet_count=H['packet_count'],shape=H['peeled_shape'],target=len(H['origin'])-len(H['peels'])-1,tensor=H['peeled'],seeds=R))
 with Path('FMM-A1404-projected-physical-core-exact-seeds-result.json').open('x')as file:json.dump(F,file,indent=2)
if __name__=='__main__':main()
