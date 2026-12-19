/* Independent native evaluator: actual binary16 or binary32 operations. */
#pragma STDC FENV_ACCESS ON
#include <fenv.h>
#include <float.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <assert.h>

#ifdef BINARY16
typedef _Float16 Real;
#else
typedef float Real;
#endif

typedef struct {
    int inputs, gates, outputs;
    int a[2000], b[2000], out[1000];
} Stage;

static Real take(Real *z, int j)
{
    return j >= 0 ? z[j] : -z[-j];
}

static void stage(Stage *s, const Real *x, Real *y)
{
    Real z[3001]; z[0]=0;
    for (int j=0;j<s->inputs;j++) z[j+1]=x[j];
    for (int j=0;j<s->gates;j++) {
        volatile Real v=take(z,s->a[j])+take(z,s->b[j]);
        z[1+s->inputs+j]=v;
    }
    for (int j=0;j<s->outputs;j++) y[j]=take(z,s->out[j]);
}

static void parse(Stage *s)
{
    assert(scanf("%d%d%d",&s->inputs,&s->gates,&s->outputs)==3);
    assert(s->gates<2000 && s->outputs<1000 && s->inputs+s->gates<3000);
    for (int j=0;j<s->gates;j++) {
        assert(scanf("%d%d",&s->a[j],&s->b[j])==2);
        assert(abs(s->a[j])<=s->inputs+j && abs(s->b[j])<=s->inputs+j);
    }
    for (int j=0;j<s->outputs;j++) {
        assert(scanf("%d",&s->out[j])==1);
        assert(abs(s->out[j])<=s->inputs+s->gates);
    }
}

int main(void)
{
#ifdef BINARY16
    assert(__FLT16_MANT_DIG__==11 && __FLT16_MAX_EXP__==16 && __FLT16_MIN_EXP__==-13);
#else
    assert(FLT_MANT_DIG==24 && FLT_MAX_EXP==128 && FLT_MIN_EXP==-125);
#endif
    assert(fesetround(FE_TONEAREST)==0);
    int programs; assert(scanf("%d",&programs)==1);
    for (int k=0;k<programs;k++) {
        Stage a,b,w; parse(&a);parse(&b);parse(&w);
        int tests;assert(scanf("%d",&tests)==1);
        assert(a.outputs==b.outputs && b.outputs==w.inputs);
        for (int j=0;j<tests;j++) {
            int target, q; assert(scanf("%d%d",&target,&q)==2);
            assert(target>=0 && target<w.outputs && q>=0 && q<=62);
            Real x[1000],y[1000],s[1000],t[1000],z[1000],c[1000];
            float inp;
            for (int i=0;i<a.inputs;i++) {
                assert(scanf("%a",&inp)==1 && isfinite(inp));
                x[i]=(Real)inp; assert((float)x[i]==inp);
            }
            for (int i=0;i<b.inputs;i++) {
                assert(scanf("%a",&inp)==1 && isfinite(inp));
                y[i]=(Real)inp; assert((float)y[i]==inp);
            }
            feclearexcept(FE_ALL_EXCEPT);
            stage(&a,x,s);stage(&b,y,t);
            for (int i=0;i<a.outputs;i++) {
                volatile Real v=s[i]*t[i];z[i]=v;
            }
            stage(&w,z,c);
            assert(!fetestexcept(FE_UNDERFLOW|FE_OVERFLOW|FE_INVALID));
            printf("%a\n",(double)c[target]);
        }
    }
    return 0;
}
