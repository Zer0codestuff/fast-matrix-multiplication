#!/usr/bin/env python3
from pathlib import Path
import sys, json,random,hashlib
from linear import best_linear,transpose_rows,Tape,eval_tape,validate
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'ordinary-mm8'))
from verify_published_mm8 import coefficients, dense, add4,sub4,mul4
D=Path(__file__).resolve().parents[2]/'astra-D'
DATA={1041:'verify-D1041-DPS48-all-ring-rank336.json',1047:'verify-D1047-DPS48-all-ring-rank336-small-inner-gauges.json',
      1046:'verify-D1046-DPS48-all-ring-336-Eisenstein.json'}
def read(s):
    f=D/DATA[s];raw=f.read_bytes();x=json.loads(raw);assert x.get('denominator',1)==1
    rows=[tuple({i:c for i,c in enumerate(v) if c} for v in t) for t in x['term_factors']]
    assert len(rows)==336 
    return rows,hashlib.sha256(raw).hexdigest()

def extra_signs(t):
    return sum(i<0 for i in t['outputs'])

def actual_output(t,sgn):
    # Represent PA*PB via positive physical wires then compose virtual product signs into output DAG.
    T=Tape(t['inputs'])
    index=[0]+[(j+1)*s for j,s in enumerate(sgn)]
    def x(w):return index[abs(w)]*(1 if w>=0 else -1)
    for a,b in t['gates']:index.append(T.add(x(a),x(b)))
    return T.prune([x(w) for w in t['outputs']])

def check_whole(src,sha,A,B,W,info,output_file):
    n=64
    U,V,O=map(list,zip(*src)); Q=transpose_rows(O,n)
    for stage,rows in zip((A,B,W),(U,V,Q)):validate(stage,rows)
    hold=actual_output(W,[1 if u*v>0 else -1 for u,v in zip(A['outputs'],B['outputs'])])
    rng=random.Random(10471041)
    def x(n):return [tuple(rng.randint(-6,6) for _ in range(4)) for i in range(n)]
    for _ in range(8):
        u,v=x(64),x(64)
        # Input tapes return signed outputs. Their negatives can be folded into
        # the output tape while products execute with unsigned input wire ids.
        p,q=eval_tape(A,u,add4,sub4),eval_tape(B,v,add4,sub4)
        minus=lambda q:tuple(-z for z in q)
        p=[minus(y) if w<0 else y for y,w in zip(p,A['outputs'])]
        q=[minus(y) if w<0 else y for y,w in zip(q,B['outputs'])]
        res=eval_tape(hold,[mul4(y,z) for y,z in zip(p,q)],add4,sub4)
        assert tuple(res)==dense(u,v,8)
    ct,bad=coefficients(src,8);assert bad==0
    inputs=[len(A['gates']),len(B['gates'])];out=len(hold['gates']);ns=extra_signs(hold)
    ops=sum(inputs)+out+ns
    z={"source_sha":sha,"products":336,"exact_coefficients":ct,"exact_noncommutative_fixtures":8,
       "add_sub":[*inputs,out],"final_sign_subtractions":ns,"linear_total":ops,
       "counts_exclude_sign_aliases_into_product_and_include_final_negations":True,"parameters":info,
       "stages":{"A":A,"B":B,"output_logical":W,"output_executable":hold}}
    text=json.dumps(z,separators=(',',':'))+'\n';output_file.write_text(text)
    print(output_file,hashlib.sha256(text.encode()).hexdigest(),[336,ops],inputs,out,ns,flush=True)
    return z
def main():
    for s in map(int,sys.argv[1:] or [1047,1041]):
        src,sha=read(s); U,V,W=map(list,zip(*src))
        p=[];info=[]
        for leg in (U,V,transpose_rows(W,64)):
            Z,I=best_linear(leg,64 if len(leg)>64 else 336)
            print(s,len(Z['gates']),I,flush=True);p.append(Z);info.append(I)
        check_whole(src,sha,*p,dict(method='flat signed/rational-pair CSE',perleg=info),Path(__file__).with_name(f'flat-{s}-certified.json'))
if __name__=='__main__':main()
