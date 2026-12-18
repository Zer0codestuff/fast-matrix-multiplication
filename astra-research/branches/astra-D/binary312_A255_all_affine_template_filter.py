"""Definite F2 necessary test for every pure-nine exception template in the fixed-W slot."""
from binary312_A255_nine_template_contacts import motif_roles
from binary312_A255_all_affine_five import axes
from binary312_A255_all_affine_nonzero_five import solve
from binary312_trade_census import *
from binary312_small_rank_packets_complete6_replay import exact_small,compress,expand
from binary312_patch_relations import reduce
from functools import lru_cache
from binary312_all_pair_segre import Linear

if __name__=='__main__':
    A255,G,H=axes();M=[A255[q]for q in 'uv'];T=load_all()[0]
    assert exact(T)==target
    Q=json.loads(Path('binary312_A255_all_affine_W_exception_groups.json').read_bytes())
    status=Counter();seen=set();O=[];MOTIFS=motif_roles()
    def fbase(row):
        B={}
        for p,r in row:
            while p:
                k=p.bit_length()-1;q=B.get(k)
                if q is None:B[k]=(p,r);break
                p^=q[0];r^=q[1]
            else:
                if r:return None
        return tuple(B.values())
    @lru_cache(maxsize=50000)
    def ua(ax,slots,v):
        return fbase((p,r^(v>>t&1))for i in slots for t,(p,r)in enumerate(raw(ax,[i])))
    @lru_cache(maxsize=50000)
    def vb(ax,span):
        return fbase(x for u in span for x in raw(ax,list(bits(u))))
    @lru_cache(maxsize=16000)
    def trial(z):
        TT=[list(t)for t in T]
        for h1 in range(2):
            for i in range(275,313):TT[i][h1]^=sum(((v&z).bit_count()%2)<<j for j,v in enumerate(G[h1][i]))
        TT=[tuple(t)for t in TT]
        return exact(TT)==target,TT
    def raw(h,J):
        n=len(M[h][0]);C=[0]*n;B=[0]*n
        for j in J:
            for i,v in enumerate(G[h][j]):C[i]^=v;B[i]^=M[h][j][i]&1
        return zip(C,B)
    for txt in Path('binary312_A255_all_affine_W_exception.out').open():
        id,x,y,*P=map(int,txt.split());i0=Q[id];assert i0['id']==id and len(P)==9
        R=set(i0['slots']);V0=set(P)-R;h=i0['axis'];g=1-h;n=len(M[h][0])
        key=(id,tuple(P),min(x,y),max(x,y))
        if key in seen:continue
        seen.add(key);status['W_exception_profiles']+=1
        if len(seen)%2000==0:print('progress',len(seen),dict(status),flush=True)
        for j in R:
            S=V0|{j}
            Vconst=[q for q in S if q<275]
            if len(Linear(T[i][g]for i in Vconst).p)>2:continue
            bitsV=[];E={x,y};known=set()
            for m,rs,vs,K,exc in MOTIFS:
                z=next(iter(rs&vs))
                if len(E&S)!=len(exc&vs):continue
                for V in permutations(sorted(S-{j})):
                    Wmap={**dict(zip(sorted(vs-{z}),V)),z:j}
                    if {Wmap[k]for k in exc&vs}!=E&S:continue
                    sh=sorted(sum(1<<Wmap[k]for k in bits(u))for u in K[1:])
                    tag=tuple(sh)
                    if tag in known:continue
                    known.add(tag);status['compatible_symmetric_profile']+=1
                    VB=vb(g,tag)
                    if VB is None:continue
                    status['rank2_only_feasible']+=1
                    for a in i0['values']:
                        UA=ua(h,tuple(sorted(R)),a)
                        if UA is None:continue
                        w=solve(UA+VB)
                        if w is None:continue
                        status['linear_feasible']+=1
                        zz=int(w['particular'],16)
                        q,TT=trial(zz)
                        item=dict(group=id,nine_packet=P,Wdup=[x,y],abstract_profile=m,U_or_V_rank1_axis=h,rank2_group=sorted(S),required_B_kernel_masks=[hex(z)for z in sh],candidate_curve=w,exact_mod2_after_change=q)
                        O.append(item)
                        if len(O)<=10:print('linear feasible',len(O),item,flush=True)
                        if len(O) in (1,16,128,512,2048,8192):
                            Path('binary312_A255_all_affine_template_filter_partial.json').write_text(json.dumps(dict(counts=dict(status),linear_contact=O),indent=2))
                        if q:
                            status['exact_tensor']+=1
                            compact,R1,K1=compress([TT[i]for i in P])
                            S1=exact_small(compact,tuple(sorted(exact(R1))),8)
                            if S1:
                                U1=reduce([t for i,t in enumerate(TT)if i not in P]+expand(S1,K1))
                                assert exact(U1)==target and len(U1)<313
                                item.update(binary_win=sorted(U1),rank=len(U1));print('FOUND',len(U1),item,flush=True)
    print(status,flush=True)
    Path('binary312_A255_all_affine_template_filter_result.json').write_text(json.dumps(dict(counts=dict(status),linear_contact=O),indent=2))
