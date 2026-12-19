"""One-sided concise strip additivity gives rank 16 for the whole communicating A255 packet."""
from binary312_small_rank_packets_complete6_replay import *
from binary312_pair_dep import pair
def run():
    A=load_all()[0];assert exact(A)==target
    U=[22,39,125,128,140,142,167,172,178,187,188,235,239,250,252,268]
    P=[A[i]for i in U];Q,n,_=peel(P);dim,V,B=compress(Q);J=[i for i in U if A[i]in Q]
    assert n==4 and len(J)==12 and dim==(8,7,8)
    A1=(1<<1)|(1<<7);C1=(1<<1)|(1<<3)|(1<<6)|(1<<7)
    high=[];low=[]
    for i,(a,b,c) in zip(J,V):
        if a&A1 or c&C1:
            assert a&A1==a and c&C1==c
            high.append((i,a,b,c))
        else:
            assert not((a&A1)or(c&C1))
            low.append((i,a,b,c))
    assert len(high)==4 and len(low)==8
    # T_high is concise in its four-dimensional C corner.
    rows=defaultdict(int)
    for _,a,b,c in high:
        for i in bits(c):
            z=0
            for j,k in product(bits(a),bits(b)):z|=1<<(j*dim[1]+k)
            rows[i]^=z
    r=len(Linear(rows.values()).p);assert r==4
    print('peel',n,'core',len(Q),'C-tight high slots',[q[0]for q in high],'low slots',[q[0]for q in low],flush=True)
    Path('audit_A255_sixteen_component_rank_certificate_result.json').write_text(json.dumps(dict(packet=U,peeled=[i for i in U if i not in J],concise_corner_slots=[x[0]for x in high],unrelated_eight_packet=[x[0]for x in low],exact_corner_C_rank=r,compact_tensor_factors=V,lower_bound=16,proof='4 rank-additive peeled + 4 annihilation in independent C corner + 8 from A255 complete D26 width-eight'),indent=2))
if __name__=='__main__':run()
