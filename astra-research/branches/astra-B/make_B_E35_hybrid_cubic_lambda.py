"""Physical mask and basis witness for the uniform hybrid cubic+λ rule."""
from pathlib import Path
import json,sys
from E35_lambda_cubic_hybrid_price import price

def run(d,raw,u,q,width):
 J=price(d,u,q,width);a=2*d;c=a+1;S=(0,2,3,*[i for i in range(1,d-1)if i not in (2,3)][:u-3]);assert len(S)==u
 T=[i for i in range(1,d)if i not in S];L={0,*[i for i in S if i],*[d+i for i in S]};K=set(S)|{d+i for i in S}
 L.update(T[:J['extra_lower']]);L.update(d+i for i in T[:J['extra_upper']]);K.update(d+i for i in T[:J['extra_lambda']]);assert len(K)==J['guaranteed_width'] and len(L)==J['guaranteed_height']
 def order(R,n):return sorted(set(range(n))-R)+sorted(R)
 f=f'B-E35-C-HYBRID-CUBIC-LAMBDA-d{d}-u{u}-q{q}-w{width}';P=dict(shape=[a,c,c],A_holes=[],B_holes=[],C_holes=[i*a+j for i in range(c-q,c)for j in range(a-width,a)])
 V=dict(J,rank=raw-J['rebate'],order_short=order(K,a),order_long=order(L,c),allowed_incidental_deletions=True)
 Path(f+'-mask-certificate.json').write_text(json.dumps(P,indent=2)+'\n');Path(f+'-recipe.json').write_text(json.dumps(V,indent=2)+'\n');return f
if __name__=='__main__':print(run(*map(int,sys.argv[1:])))
