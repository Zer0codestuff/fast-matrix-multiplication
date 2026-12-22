"""Find a tiny two-plus start whose permitted marginal envelope really grows globally over Q."""
from pathlib import Path
import itertools as it,json,gzip,collections as co
import fmm_a1237_portal_native_shears as m
from fmm_a1316_one_plus_marginal_closure_census import bit,extend
from fmm_a1238_portal_parallel_exact_rebase import dependencies
def main():
 H=json.load(gzip.open('FMM-A1315-integral-portal-global-flip-isolation-result.json.gz','rt'))
 PRE=json.loads(Path('FMM-A1368-two-plus-interaction-frontier-result.json').read_text())
 FRE=json.loads(Path('FMM-A1359-rank-safe-one-plus-closure-result.json').read_text())
 S=m.evaluation(m.A['base']);P=[tuple(X['I'])for X in H['packet_basis']]
 N=len(P);A=[[[S[i][h]for i in X['bases'][h]]for h in range(3)]for X in H['packet_basis']]
 B=[[[bit(z)for z in U]for U in W]for W in A]
 cache={};C=co.Counter();found=[]
 def grow(I,truth,chain):
    I=set(I);Q=[extend({},[x for j in I for x in B[j][h]])for h in range(3)]
    def true(k,h):
        J=sorted(I);V=[y for j in J for y in A[j][h]]; 
        return len(dependencies(V+A[k][h])[0])<len(dependencies(V)[0])+len(A[k][h])
    while True:
        old=len(I)
        for k in range(N):
            if k in I:continue
            for h in range(3):
                if len(extend(Q[h],B[k][h]))==len(Q[h])+len(B[k][h]):continue
                if truth and not true(k,h):continue
                I.add(k);chain.append([k,h]);Q=[extend(Q[h],B[k][h])for h in range(3)]
                break
        if len(I)==old:return I
 P1={tuple(sorted(J)):I for I,V in FRE['larger']for J in [x[:2]for x in V]}
 for I,L in sorted(PRE['raw'],key=lambda R:(len(R[0]),sum(len(P[i])for i in R[0]),R[0])):
    if len(I)>6 or len(found)>=6:break
    K=grow(I,False,[]);C[len(I),len(K)]+=1
    if len(K)!=N:continue
    V=[];J=grow(I,True,V)
    print('start',I,[P[i]for i in I],L,'true closure',len(J),flush=True)
    if len(J)==N:found.append(dict(initial=I,slots=[P[i]for i in I],labels=L,chain=V))
 with Path('FMM-A1370-smallest-exact-global-two-plus-envelope-result.json').open('x')as file:
    json.dump(dict(global_envelopes=found,counts=[[list(k),v]for k,v in C.items()]),file,indent=2);file.write('\n')
if __name__=='__main__':main()
