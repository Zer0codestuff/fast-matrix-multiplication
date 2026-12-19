"""Recompute exact weighted high-channel relaxation using strengthened projected Koszul masks."""
import json,time,sys
from audit_E_F03_common_factor import E,D
from audit_D65_joint_all_axes_coordinate_descent import transform,group,prices,shape
from audit_D68_nonuniform_slice_cost_floor import solve
import audit_D70_exact_price_lp_dual as D70
import audit_D73_exact_fixed_activation_mask_price as D73
from audit_D79_integral_cross_group_price import J,S

mode='D89' if 'rectangular' in sys.argv else 'D87' if 'multigraded' in sys.argv else 'D86'; P=D/{'D89':'audit_D89_hidden_rectangular_channel_cuts_result.json','D87':'audit_D87_multigraded_koszul_result.json','D86':'audit_D86_koszul_channel_cuts_result.json'}[mode];J0=json.loads(P.read_text())
T=[tuple(z)for z in J0['constraints']];Old=D73.S
def case(name,G,W):
    d0=W[2][0]-W[2][-1];assert d0>0 and W[2].count(W[2][0])==5 and len(set(W[2]))==2
    q=W[2][-1];U=group(transform(G),W);P=[[prices[shape((a,b,2*q+d0*i))]for i in range(3)]for a,b,c in U];H=[(c-2*q)//d0 for a,b,c in U];assert all(k in (0,1,2)for k in H)
    r=sum(z[k]for z,k in zip(P,H,strict=True));B0=solve(P,H,31);B1=solve(P,[2]*23,31)
    return dict(shape=list(map(sum,W)),label=name,per_pair_max_t=H,per_pair_prices=P,observed_activations=sum(H),prescribed_uncompressed_rank=r,fixed_G_floor=B0,unfixed_G_floor=B1,base_price=sum(v[0]for v in P))
def run():
  t=time.time();L=[z for z in json.loads((D/'audit_D68_nonuniform_slice_cost_floor_result.json').read_text())if z['label']=='D62']
  J1=json.loads((D/'audit_D67_p4_seed_joint_p2_p7_result.json').read_text());L+=[case('D67',w['final']['gauges'],w['final']['partitions'])for w in J1 if w['orientation'] in ([46,92,82],[47,92,82])]
  L+=[case('F42',J['axes']+[S['gauge']],J['widths']),case('F46',J['axes']+[S['gauge']],[[23,23],[22,22,21,21],[11]*5+[1]*2])]
  for row in json.loads((D/'audit_D82_nonexpanded_joint_repricing_result.json').read_text())['cases']:
    z=row['best']
    if z['orientation']==[46,92,82]and z['q']==[11,1]:L.append(case('D82',z['gauges'],z['partitions']))
  out=[]
  for x in L:
    H=x['per_pair_max_t'];assert all(sum(H[i]for i in range(23)if m>>i&1)>=q for m,q in T)
    D73.S=Old;A=D73.solve(x);D73.S=T;B=D73.solve(x)
    D70.M=T;f=D70.run(x,fixed=True);u=D70.run(x,fixed=False)
    z=dict(label=x['label'],shape=x['shape'],old_exact_fixed=A['exact_minimum_mask_relaxation_fixed_cap'],new_exact_fixed=B['exact_minimum_mask_relaxation_fixed_cap'],new_uncapped_exact_dual=u['max_composite_dual_integer_knapsack_price_floor'],weighted_fixed_exact_witness=B,full_fixed_dual=f,uncapped_dual=u)
    out.append(z);print({k:v for k,v in z.items()if k not in ('weighted_fixed_exact_witness','full_fixed_dual','uncapped_dual')},flush=True)
    (D/(f'audit_{mode}_priced_koszul_model_result.json')).write_text(json.dumps(dict(scope='group-priced relaxation only under known leaf cost table; fixed activation assumes no recipient can grow; uncapped dual valid for all ranks <=2 at compared fixed A/B price chart',constraints=len(T),results=out,secs=time.time()-t),indent=2)+'\n')
if __name__=='__main__':run()
