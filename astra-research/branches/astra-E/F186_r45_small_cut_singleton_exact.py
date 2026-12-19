"""Exact minimum number of active singletons in the 1- and 2-dimensional paired cuts."""
from collections import Counter
import json,time
from F123_r45_exact_singleton_atlas import spaces
from F120_exact_singleton_kill_cover import pair
from F40_cross_group_rank_substitution import cols,rows,sha,null
from F33_p7_pencil_atlas import C
from F68_block_channel_transfer_scout import check_q
from E48_outer_flag_gauges import read as outer_read
from five_cut_transport import ROOT
from F175_r45_independent_receiver_atlas import p

def run():
 J=json.loads((p/'F119-GAUGE-AWARE-MATCHED-PORTFOLIO-cap96.json').read_text())['results'][0];X=J['source'];Q=tuple(X['shape']);assert Q==(2,4,7)and X['ordinary_orientation']==0;File=X['source']
 S0=next(z for z in json.load(open(ROOT/'.local/ref/renew/solven.json'))['schemes']if z.get('file')==File);T0=outer_read(Q,S0);T=[tuple(C(V.tolist())for V in U)for U in T0];assert check_q(Q,T)
 G=X['group_tags'];I=[i for g in G if len(g)==1 for i in g];assert len(I)==27
 out=[];t=time.perf_counter()
 for r in (2,1):
    L,Lx,Lm=spaces([T[i][1] for i in I],7,7-r);R,Rx,Rm=spaces([T[i][2].transpose() for i in I],7,7-r)
    Q0=sorted(range(len(R)),key=lambda i:-Rm[i].bit_count())
    B=0;z=None;ct=Counter()
    for i in sorted(range(len(L)),key=lambda i:-Lm[i].bit_count()):
       l=Lm[i]
       if l.bit_count()+Rm[Q0[0]].bit_count()<=B:break
       for j in Q0:
          r0=Rm[j]
          if l.bit_count()+r0.bit_count()<=B:break
          q=l|r0;v=q.bit_count()
          if v<=B:continue
          ct['paired tests']+=1
          if (Rx[j].transpose()*Lx[i]).rank()<r:continue
          B=v;z=i,j,q;ct['better']+=1
    assert z is not None
    i,j,q=z;U,V=pair(Lx[i],Rx[j],r);H0=null(V);H=C([a+b for a,b in zip(U.tolist(),H0.tolist(),strict=True)])
    assert cols(H,list(range(r)))==U and rows(H.inv(),list(range(r)))==V
    assert sum(1<<j for j,i in enumerate(I)if not any((T[i][1]*U).entries())or not any((V*T[i][2]).entries()))==q
    a=dict(rank_r=r,left_spans=len(L),right_spans=len(R),max_killed=B,min_active=len(I)-B,dropped_slot_ids=[I[k]for k in range(len(I))if q>>k&1],gauge=sha(H),stats=ct)
    out.append(a);(p/'F186-R45-SMALL-CUT-EXACT-SINGLETON-COUNTS.json').write_text(json.dumps(dict(source=File,outer_Brent=3136,results=out,seconds=time.perf_counter()-t),indent=2)+chr(10));print(a,flush=True)
if __name__=='__main__':run()
