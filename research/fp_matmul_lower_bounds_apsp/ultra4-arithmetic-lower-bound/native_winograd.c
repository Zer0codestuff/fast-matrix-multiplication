/* A normal-range comparison of 48-product Winograd and 64-product classical. */
#pragma STDC FENV_ACCESS ON
#include <assert.h>
#include <fenv.h>
#include <stdio.h>

typedef _Float16 H;
static H add(H a,H b) { volatile H z=a+b; return z; }
static H sub(H a,H b) { volatile H z=a-b; return z; }
static H mul(H a,H b) { volatile H z=a*b; return z; }

int main(void)
{
    assert(__FLT16_MANT_DIG__==11 && __FLT16_MAX_EXP__==16 && __FLT16_MIN_EXP__==-13);
    assert(fesetround(FE_TONEAREST)==0);
    H A[4][4],B[4][4],rp[4][2],cp[4][2];
    for(int i=0;i<4;i++) for(int j=0;j<4;j++) { A[i][j]=(H)32; B[i][j]=(H)0x1p-7f; }
    feclearexcept(FE_ALL_EXCEPT);
    for(int i=0;i<4;i++) for(int l=0;l<2;l++) rp[i][l]=mul(A[i][2*l],A[i][2*l+1]);
    for(int k=0;k<4;k++) for(int l=0;l<2;l++) cp[k][l]=mul(B[2*l][k],B[2*l+1][k]);
    for(int i=0;i<4;i++) for(int k=0;k<4;k++) {
        H z=0,classic=0;
        for(int l=0;l<2;l++) {
            H a=add(A[i][2*l],B[2*l+1][k]);
            H b=add(A[i][2*l+1],B[2*l][k]);
            H u=mul(a,b);
            z=add(z,sub(sub(u,rp[i][l]),cp[k][l]));
        }
        for(int j=0;j<4;j++) classic=add(classic,mul(A[i][j],B[j][k]));
        assert(z==(H)-0x1p-13f && classic==(H)1);
    }
    assert(!(fetestexcept(FE_UNDERFLOW|FE_OVERFLOW|FE_INVALID)));
    printf("Native binary16: Winograd -2^-13 versus classical 1, all 16 entries.\n");
    return 0;
}
