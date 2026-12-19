/* Native normal-range binary16 enumeration of all phase/add-tree combinations. */
#pragma STDC FENV_ACCESS ON
#include <assert.h>
#include <fenv.h>
#include <stdio.h>
typedef _Float16 H;
static H add(H a,H b){volatile H z=a+b;return z;}
static H sub(H a,H b){volatile H z=a-b;return z;}
static H mul(H a,H b){volatile H z=a*b;return z;}

typedef struct {H xs[128]; int n;} Set;
static void insert(Set *a,H z){
    for(int i=0;i<a->n;i++)if(a->xs[i]==z)return;
    assert(a->n<128); a->xs[a->n++]=z;
}
static Set all_orders(const H *terms,int mask){
    Set r={.n=0};
    for(int i=0;i<4;i++)if(mask==(1<<i)){insert(&r,terms[i]);return r;}
    for(int a=(mask-1)&mask;a;a=(a-1)&mask){
        Set x=all_orders(terms,a),y=all_orders(terms,mask^a);
        for(int i=0;i<x.n;i++)for(int j=0;j<y.n;j++)insert(&r,add(x.xs[i],y.xs[j]));
    }
    return r;
}
int main(void){
    assert(__FLT16_MANT_DIG__==11 && __FLT16_MAX_EXP__==16 && __FLT16_MIN_EXP__==-13);
    assert(fesetround(FE_TONEAREST)==0);
    H A[2][2]={{(H)-32,(H)-32},{(H)-0x1p-7f,(H)-0x1p-7f}};
    H B[2][2]={{(H)-32,(H)-0x1p-7f},{(H)-32,(H)-0x1p-7f}};
    H known[2][2]={{(H)2048,(H)0.5f},{(H)0.5f,(H)0x1p-13f}};
    for(int i=0;i<2;i++)for(int k=0;k<2;k++)
        assert(add(mul(A[i][0],B[0][k]),mul(A[i][1],B[1][k]))==known[i][k]);
    for(int i=0;i<2;i++)for(int k=0;k<2;k++){
        feclearexcept(FE_ALL_EXCEPT);
        H a=A[i][0],b=A[i][1],c=A[1-i][0],d=A[1-i][1];
        H e=B[0][k],f=B[0][1-k],g=B[1][k],h=B[1][1-k];
        H m[7]={mul(add(a,d),add(e,h)),mul(add(c,d),e),mul(a,sub(f,h)),
                mul(d,sub(g,e)),mul(add(a,b),h),mul(sub(c,a),add(e,f)),
                mul(sub(b,d),add(g,h))};
        H q[4][4]={{m[0],m[3],-m[4],m[6]},{m[2],m[4],0,0},
                   {m[1],m[3],0,0},{m[0],-m[1],m[2],m[5]}};
        int phys=i==k?3:1;
        int local=phys^(2*i+k);
        Set s=all_orders(q[local],(local==1||local==2)?3:15);
        if(i==k){
            assert(s.n==2 && (s.xs[0]==0||s.xs[1]==0) && (s.xs[0]==(H)-0.5f||s.xs[1]==(H)-0.5f));
        }else assert(s.n==1 && s.xs[0]==0);
        assert(!(fetestexcept(FE_UNDERFLOW|FE_OVERFLOW|FE_INVALID)));
    }
    printf("Native binary16: one input defeats every Strassen phase and output addition tree.\n");
    return 0;
}
