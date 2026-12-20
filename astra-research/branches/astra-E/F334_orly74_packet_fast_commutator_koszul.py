"""Rigorous cheap modular lower certificates for all tensor packets through seven terms."""
from collections import Counter,defaultdict
from itertools import product,combinations
from math import comb
from pathlib import Path
import json,time,sys,subprocess
from flint import nmod_mat
from F258_stock_arithmetic_exact_beam import get
from F207_reconstruct_exact_nonlinear_rank63_curves import rational_mod,pv
from F175_r45_independent_receiver_atlas import p

def cert(Y,d,k,pr):
 for a in range(3):
    i,j=[b for b in range(3)if b!=a]
    if d[i]!=k-1 or d[j]!=k-1:continue
    V=[nmod_mat(k-1,k-1,pr)for t in range(d[a])]
    for q,w in Y.items():V[q[a]][q[i],q[j]]=w
    opt=[*V,sum(V,nmod_mat(k-1,k-1,pr))]
    opt.extend(x+y for i,x in enumerate(V)for y in V[:i])
    Iv=None
    for M in opt:
      if M.det():Iv=M.inv();break
    if Iv is None:continue
    Z=[M*Iv for M in V if any(M.entries())]
    for i,X in enumerate(Z):
       if any(X*Y!=Y*X for Y in Z[:i]):return 'commutator rank'
 for i in sorted(range(3),key=lambda j:-d[j]):
    j,k0=[j for j in range(3)if i!=j];a,b,c=d[i],d[j],d[k0]
    # Koszul on p=1 first, then larger exterior dimensions if needed.
    for z in range(1,(a+1)//2):
       e=list(combinations(range(a),z));f=list(combinations(range(a),z+1));r=comb(a-1,z)
       if min(len(f)*c,len(e)*b)<(k-1)*r+1:continue
       F0={q:j for j,q in enumerate(f)};Dyn=nmod_mat(len(f)*c,len(e)*b,pr)
       Q=[[(k,F0[tuple(sorted((*u,k)))],-1 if (sum(k>x for x in u)%2)else 1)for k in range(a)if k not in u]for u in e]
       Q0=[[]for _ in range(a)]
       for j0,R in enumerate(Q):
          for a0,b0,c0 in R:Q0[a0].append((j0,b0,c0))
       for q,w in Y.items():
          for a0,b0,c0 in Q0[q[i]]:
             h=b0*c+q[k0];l=a0*b+q[j]
             Dyn[h,l]=(int(Dyn[h,l])+c0*w)%pr
       if Dyn.rank()>(k-1)*r:return 'Koszul'
 return None

def run(k,files):
 tt=time.perf_counter();R=[];pr=251
 for fn in files:
    q,T=get(fn);d=[q[j]*q[(j+1)%3]for j in range(3)];n=len(T);Z=list(zip(*T,strict=True))
    X=[[[rational_mod(w,pr)for w in U]for U in F]for F in Z]
    txt=f'{k} {n} '+' '.join(map(str,d))+'\n'+'\n'.join(' '.join(str(w)for U in X0 for w in U)for X0 in X)+'\n'
    sr=json.loads(subprocess.check_output([p/'F334_simultaneous_packet_defects.run'],input=txt,text=True))
    print('candidates',fn,sr['all_defective'],time.perf_counter()-tt,flush=True)
    stats=Counter();unclosed=[];memo={};h=0
    for S in sr['simultaneous_defects']:
       W=[nmod_mat([F[i]for i in S],pr)for F in X];I=[pv(U)for U in W];D=list(map(len,I));M=[ [[(i,X0[g][j])for i,j in enumerate(H)if X0[g][j]]for X0,H in zip(X,I,strict=True)]for g in S]
       Y=defaultdict(int)
       for U in M:
          for (a,x),(b,y),(c,z)in product(*U):Y[a,b,c]+=x*y*z
       Z0={i:w%pr for i,w in Y.items()if w%pr};r=tuple(D),tuple(sorted(Z0.items()))
       if r not in memo:memo[r]=cert(Z0,D,k,pr)
       t=memo[r]
       if not t:unclosed.append(dict(slots=S,dims=D,tensor=[(i,w)for i,w in Z0.items()]))
       else:stats[t]+=1
       h+=1
       if h%5000==0:print('packets',h,'unclosed',len(unclosed),stats,time.perf_counter()-tt,flush=True)
    O=dict(source=fn,k=k,tabulated=comb(n,k),pending=unclosed,candidates=sr['all_defective'],mod_proofs=stats,distinct_tensors=len(memo))
    print({a:b if a!='pending'else len(b)for a,b in O.items()},time.perf_counter()-tt,flush=True)
    R.append(O);(p/f'F334-ORLY74-COMMUTATOR-KOSZUL-ALL-{k}-PACKETS.json').write_text(json.dumps(dict(records=R,scope='Every k-subset screened by factor flattening. Residual packets projected to selected coordinate rows; exact modular Koszul/commutator obstructions give characteristic-zero rank lower on projected packet. No move of original terms or general tensor lower.'),indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1]),sys.argv[2:])
