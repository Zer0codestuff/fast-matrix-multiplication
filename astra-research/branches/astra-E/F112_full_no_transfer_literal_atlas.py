"""Fair all-cut no-transfer controls; exact full class contractions, before any rank-decreasing moves."""
from collections import Counter,defaultdict
from itertools import combinations
from pathlib import Path
from flint import fmpq_mat
import json,sys,time
from F68_block_channel_transfer_scout import check_q
from F40_cross_group_rank_substitution import cols,rows
from F33_p7_pencil_atlas import C
from E48_outer_flag_gauges import read as outer_read
from five_cut_transport import ROOT
p=Path(__file__).parent

def atlas(nc):
 J=json.loads((p/'F03-OUTER-COMMON-GROUPING-cap96-mode0.json').read_text());A=[z for z in J['sources']if any(len(g)>=3 for s,g in z['groups'])];DB={z['file']:z for z in json.loads((ROOT/'.local/ref/renew/solven.json').read_text())['schemes']if z.get('file')};L=[];time0=time.perf_counter()
 for S in A[:nc]:
   q=tuple(S['shape']);A=[tuple(C(X.tolist())for X in V)for V in outer_read(q,DB[S['file']])];assert check_q(q,A)
   for h in range(3):
     Q=q[h:]+q[:h];X=[V[h:]+V[:h]for V in A];H=defaultdict(list);W=[]
     for i,(V,_,__) in enumerate(X):
         z=next(u for u in V.entries()if u);W.append(z);H[tuple((V/z).entries())].append(i)
     G=list(H.values())
     for r in range(1,Q[2]+1):
        for K in combinations(range(Q[2]),r):
           M=[]
           for g in G:
              c=fmpq_mat(Q[1]*r,r*Q[0]);
              for i in g:
                 B=cols(X[i][1],list(K)).entries();C0=rows(X[i][2],list(K)).entries();c+=fmpq_mat([[W[i]*x*y for y in C0]for x in B]);
              M.append(c.rank())
           L.append(dict(source=S['file'],shape=Q,ordinary_orientation=h,cut=K,group_sizes=list(map(len,G)),ranks=M))
   print('source',S['file'],'cases',len(L),'sec',time.perf_counter()-time0,flush=True)
 (p/f'F112-ALL-LITERAL-NO-TRANSFER-ATLAS-n{nc}.json').write_text(json.dumps(dict(controls=L,nc=nc,scope='all literal nonempty high subsets, all 3 cyclic orientations and exact common-A group contractions'),indent=2)+'\n');return L

def prune(L,nc):
 B=defaultdict(list)
 for i,v in enumerate(L):
   K=(v['source'],tuple(v['shape']),len(v['cut']),tuple(sorted(v['group_sizes'])));K0=tuple(sorted(zip(v['group_sizes'],v['ranks'],strict=True)));B[K].append((K0,i))
 D=[];S=[];count=Counter();R=[]
 for name,tag in [('F98-PUBLIC-CATALOG-DESIGNATED-RECEIVER-n12.json','F98'),('F105-PUBLIC-SIMULTANEOUS-RECEIVERS-n56.json','F105')]:
   D0=json.loads((p/name).read_text());R.extend((tag,i,x)for i,x in enumerate(D0['wins']))
 for tag,i,w in R:
    g=w.get('group_tags')or w['groups'];K=(w['source'],tuple(w['shape']),len(w['cut']),tuple(sorted(map(len,g))));S0=tuple(sorted(zip(map(len,g),w['move']['after'],strict=True)));L0=B[K];dom=[]
    for (q0,j) in L0:
       if all(x<=y for (a,x),(b,y)in zip(q0,S0,strict=True)):dom.append(j)
    ratio=dict(method=tag,original_fixture=i,source=w['source'],shape=w['shape'],cut=w['cut'],before=w['move']['before'],after=w['move']['after'],dominated=bool(dom),orbits_tested=len(L0),head=None if not dom else L[dom[0]],translated=w);S.append(ratio);count[tag,bool(dom)]+=1
    if not dom:D.append(ratio);print('non-dominated',tag,i,w['source'],w['shape'],w['cut'],w['move']['before'],w['move']['after'],flush=True)
 C={f'{a}-dominated{b}':v for (a,b),v in count.items()};print(C,flush=True);J=dict(exact_controls=len(L),counts=C,survivors=D,all=S,scope='same source, uniform AB, full palette of literal C cuts at equal cutoff size; sorted by size-class and rank')
 (p/f'F112-PUBLIC-TRANSFER-PROFILE-DOMINANCE-n{nc}.json').write_text(json.dumps(J,indent=2)+'\n')
if __name__=='__main__':
 n=int(sys.argv[1]);prune(atlas(n),n)
