#define ACCELERATE_NEW_LAPACK
#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#import <MetalPerformanceShaders/MetalPerformanceShaders.h>
#include <Accelerate/Accelerate.h>
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <stdexcept>
#include <vector>
const char* shader=R"msl(
#include <metal_stdlib>
using namespace metal;
kernel void encode_digits(device const short*a[[buffer(0)]],device half*l[[buffer(1)]],device half*h[[buffer(2)]],
                    device half*s[[buffer(3)]],constant uint4& v[[buffer(4)]], constant uint& four[[buffer(5)]],
                    uint p[[thread_position_in_grid]]) {
 if(p>=v.x*v.y)return;
 uint i=p/v.y,j=p%v.y,o=i*v.z+j;
 int x=int(a[p]), av=abs(x),T=int(v.w),R=T+2;
 int high=av/(R-1);
 int lo=av-R*high,sg=x<0?-1:1;
 l[o]=half(sg*lo);h[o]=half(sg*high);if(!four)s[o]=half(sg*(lo+high));
}
kernel void decode_digits(device const float*p0[[buffer(0)]],device const float*p1[[buffer(1)]],
                    device const float*p2[[buffer(2)]],device const float*p3[[buffer(3)]],
                    device long*out[[buffer(4)]],constant uint4& v[[buffer(5)]],
                    constant uint& four[[buffer(6)]],uint p[[thread_position_in_grid]]) {
 if(p>=v.x*v.y)return;
 uint i=p/v.y,j=p%v.y,o=i*v.z+j;
 long lo=long(p0[o]),hi=long(p1[o]),R=long(v.w);
 long mid=four?(long(p2[o])+long(p3[o])):(long(p2[o])-lo-hi);
 out[p]=lo+R*(mid+R*hi);
}
)msl";
using CLK=std::chrono::steady_clock;
double elapsed(CLK::time_point t){return std::chrono::duration<double,std::milli>(CLK::now()-t).count();}
struct Mat{
 id<MTLBuffer>b;MPSMatrix*mp;size_t stride;
 Mat(id<MTLDevice>d,int m,int n,MPSDataType t,int s){
  size_t rb=[MPSMatrixDescriptor rowBytesForColumns:n dataType:t];
  stride=rb/s;b=[d newBufferWithLength:rb*m options:MTLResourceStorageModeShared];
  mp=[[MPSMatrix alloc]initWithBuffer:b descriptor:[MPSMatrixDescriptor matrixDescriptorWithRows:m columns:n rowBytes:rb dataType:t]];
 }
};
struct Device {
 id<MTLDevice>d;id<MTLCommandQueue>q;id<MTLComputePipelineState> en,de;
 Device(){d=MTLCreateSystemDefaultDevice();if(!d)throw std::runtime_error("no GPU");q=[d newCommandQueue];
  auto o=[MTLCompileOptions new];o.mathMode=MTLMathModeSafe;NSError*err=nil;
  auto l=[d newLibraryWithSource:[NSString stringWithUTF8String:shader] options:o error:&err];
  if(!l)throw std::runtime_error([err.localizedDescription UTF8String]);
  en=[d newComputePipelineStateWithFunction:[l newFunctionWithName:@"encode_digits"] error:&err];
  de=[d newComputePipelineStateWithFunction:[l newFunctionWithName:@"decode_digits"] error:&err];
  if(!en||!de)throw std::runtime_error([err.localizedDescription UTF8String]);
 }
 id<MTLBuffer>buf(size_t n){auto b=[d newBufferWithLength:n options:MTLResourceStorageModeShared];if(!b)throw std::runtime_error("memory");return b;}
 void encode(id<MTLCommandBuffer> cb,id<MTLBuffer> raw,Mat* a,int m,int n,int T,uint32_t four=0) {
  auto p=[cb computeCommandEncoder];[p setComputePipelineState:en];[p setBuffer:raw offset:0 atIndex:0];
  for(int j=0;j<3;j++)[p setBuffer:a[j].b offset:0 atIndex:j+1];
  uint32_t v[4]={(uint32_t)m,(uint32_t)n,(uint32_t)a[0].stride,(uint32_t)T};
  [p setBytes:v length:sizeof(v) atIndex:4]; [p setBytes:&four length:sizeof(four) atIndex:5];
  [p dispatchThreads:MTLSizeMake(size_t(m)*n,1,1) threadsPerThreadgroup:MTLSizeMake(256,1,1)];[p endEncoding];
 }
 void decode(id<MTLCommandBuffer> cb,id<MTLBuffer> out,Mat* c,int m,int n,int R,uint32_t four){
  auto p=[cb computeCommandEncoder];[p setComputePipelineState:de];
  for(int j=0;j<4;j++)[p setBuffer:c[j].b offset:0 atIndex:j];
  [p setBuffer:out offset:0 atIndex:4];
  uint32_t v[4]={(uint32_t)m,(uint32_t)n,(uint32_t)c[0].stride,(uint32_t)R};
  [p setBytes:v length:sizeof(v) atIndex:5];[p setBytes:&four length:sizeof(four) atIndex:6];
  [p dispatchThreads:MTLSizeMake(size_t(m)*n,1,1) threadsPerThreadgroup:MTLSizeMake(256,1,1)];[p endEncoding];
 }
 double finish(id<MTLCommandBuffer> cb){[cb commit];[cb waitUntilCompleted];if(cb.error||cb.status!=MTLCommandBufferStatusCompleted)
   throw std::runtime_error(cb.error?[cb.error.localizedDescription UTF8String]:"GPU command");
  return 1000*(cb.GPUEndTime-cb.GPUStartTime);}
};
enum{GPU3,GPU3W,GPU4,GPU4W,CPU64,CPU3,METHODS};
const char* names[]={"gpu3_cold","gpu3_cached_right","gpu4_cold","gpu4_cached_right","cpu_dgemm_prepared","cpu3_sgemm_prepared"};
std::array<int,3> digits(int x,int T){
 int av=std::abs(x),h=av/(T+1),l=av-(T+2)*h,sg=x<0?-1:1;
 if(std::max({std::abs(l),std::abs(h),std::abs(l+h)})>T||x!=sg*(l+(T+2)*h))throw std::runtime_error("digit bounds");
 return {sg*l,sg*h,sg*(l+h)};
}
void run(Device&dev,int m,int k,int n,uint64_t seed,int rounds){ @autoreleasepool {
 int T=int(std::sqrt(double(1u<<24)/k)),R=T+2,H=k==512?32768:T*R;
 if(H>32768||1ull*k*H*H>(1ull<<53)||1ull*k*T*T>(1ull<<24))throw std::runtime_error("size outside exact window");
 size_t na=1ull*m*k,nb=1ull*k*n,nc=1ull*m*n;
 auto ra=dev.buf(2*na),rb=dev.buf(2*nb),co=dev.buf(8*nc);
 auto ap=(int16_t*)ra.contents,bp=(int16_t*)rb.contents;
 std::vector<double>da(na),db(nb),dc(nc),oracle(nc);
 std::array<std::vector<float>,3> xa,xb,xc;
 for(int u=0;u<3;u++){xa[u].resize(na);xb[u].resize(nb);xc[u].resize(nc);}
 std::vector<int64_t> out(nc);
 std::mt19937_64 rnd(seed);
 for(size_t p=0;p<na;p++){int x=p<(size_t)k?(k==512?-H:H):int(rnd()%(2*H+(k!=512)))-H;ap[p]=x;da[p]=x;auto z=digits(x,T);for(int j=0;j<3;j++)xa[j][p]=z[j];}
 for(size_t p=0;p<nb;p++){int x=p%n==0?(k==512?-H:H):int(rnd()%(2*H+(k!=512)))-H;bp[p]=x;db[p]=x;auto z=digits(x,T);for(int j=0;j<3;j++)xb[j][p]=z[j];}
 cblas_dgemm(CblasRowMajor,CblasNoTrans,CblasNoTrans,m,n,k,1,da.data(),k,db.data(),n,0,oracle.data(),n);
 if(oracle[0]!=1ll*k*H*H)throw std::runtime_error("precision oracle full range");
 for(int q=0;q<257;q++){int i=rnd()%m,j=rnd()%n;int64_t s=0;for(int u=0;u<k;u++)s+=int64_t(ap[i*k+u])*bp[u*n+j];if(oracle[i*n+j]!=s)throw std::runtime_error("scalar oracle");}
 Mat A[3]={{dev.d,m,k,MPSDataTypeFloat16,2},{dev.d,m,k,MPSDataTypeFloat16,2},{dev.d,m,k,MPSDataTypeFloat16,2}};
 Mat B[3]={{dev.d,k,n,MPSDataTypeFloat16,2},{dev.d,k,n,MPSDataTypeFloat16,2},{dev.d,k,n,MPSDataTypeFloat16,2}};
 Mat C[4]={{dev.d,m,n,MPSDataTypeFloat32,4},{dev.d,m,n,MPSDataTypeFloat32,4},
            {dev.d,m,n,MPSDataTypeFloat32,4},{dev.d,m,n,MPSDataTypeFloat32,4}};
 auto op=[[MPSMatrixMultiplication alloc]initWithDevice:dev.d transposeLeft:NO transposeRight:NO resultRows:m resultColumns:n interiorColumns:k alpha:1 beta:0];
 {auto cb=[dev.q commandBuffer];dev.encode(cb,ra,A,m,k,T);dev.encode(cb,rb,B,k,n,T);dev.finish(cb);}
 for(int t=0;t<3;t++){auto a=(_Float16*)A[t].b.contents,b=(_Float16*)B[t].b.contents;
   for(int i=0;i<m;i++)for(int j=0;j<k;j++)if(a[i*A[t].stride+j]!=xa[t][i*k+j])throw std::runtime_error("A GPU encoder");
   for(int i=0;i<k;i++)for(int j=0;j<n;j++)if(b[i*B[t].stride+j]!=xb[t][i*n+j])throw std::runtime_error("B GPU encoder");}
 for(int trial=-2;trial<rounds;trial++){
  std::array<int,METHODS> ord={GPU3,GPU3W,GPU4,GPU4W,CPU64,CPU3};
  std::shuffle(ord.begin(),ord.end(),rnd);
  for(int method:ord){ @autoreleasepool {
   auto t=CLK::now();double gt=0;
   if(method==CPU64){
    cblas_dgemm(CblasRowMajor,CblasNoTrans,CblasNoTrans,m,n,k,1,da.data(),k,db.data(),n,0,dc.data(),n);
    for(size_t p=0;p<nc;p++)out[p]=(int64_t)dc[p];
   } else if(method==CPU3){
    for(int u=0;u<3;u++)cblas_sgemm(CblasRowMajor,CblasNoTrans,CblasNoTrans,m,n,k,1,xa[u].data(),k,xb[u].data(),n,0,xc[u].data(),n);
    for(size_t p=0;p<nc;p++){int64_t l=(int64_t)xc[0][p],h=(int64_t)xc[1][p],s=(int64_t)xc[2][p]-l-h;out[p]=l+R*(s+R*h);}
   } else {
    bool four=method==GPU4||method==GPU4W,cold=method==GPU3||method==GPU4;
    auto cb=[dev.q commandBuffer];dev.encode(cb,ra,A,m,k,T,four);if(cold)dev.encode(cb,rb,B,k,n,T,four);
    [op encodeToCommandBuffer:cb leftMatrix:A[0].mp rightMatrix:B[0].mp resultMatrix:C[0].mp];
    [op encodeToCommandBuffer:cb leftMatrix:A[1].mp rightMatrix:B[1].mp resultMatrix:C[1].mp];
    if(four){
     [op encodeToCommandBuffer:cb leftMatrix:A[0].mp rightMatrix:B[1].mp resultMatrix:C[2].mp];
     [op encodeToCommandBuffer:cb leftMatrix:A[1].mp rightMatrix:B[0].mp resultMatrix:C[3].mp];
    }else [op encodeToCommandBuffer:cb leftMatrix:A[2].mp rightMatrix:B[2].mp resultMatrix:C[2].mp];
    dev.decode(cb,co,C,m,n,R,four);gt=dev.finish(cb);
   }
   double wall=elapsed(t);size_t bad=0;
   auto buf=(method==CPU64||method==CPU3)?out.data():(int64_t*)co.contents;
   for(size_t p=0;p<nc;p++)bad+=((double)buf[p]!=oracle[p]);
   if(bad)fprintf(stderr,"bad exact %s %d,%d,%d bad=%zu\n",names[method],m,k,n,bad);
   if(trial>=0){
    printf("%d,%d,%d,%d,%d,%llu,%d,%s,%.8f,%.8f,%zu\n",m,k,n,T,H,(unsigned long long)seed,
            trial,names[method],wall,gt,bad);fflush(stdout);
   }
  }}
 }
}}
int main(int argc,char**argv){
 @autoreleasepool {
 try {
  Device d;fprintf(stderr,"GPU %s exact wide signed integer panel\n",[d.d.name UTF8String]);
  int reps=argc>1?atoi(argv[1]):7;uint64_t seed=argc>2?strtoull(argv[2],nullptr,10):231226;
  int p=argc>3?atoi(argv[3]):-1;
  std::array<std::array<int,3>,4> shapes={{{1024,1024,1024},{2048,2048,2048},{3072,2048,3072},{4096,2048,256}}};
  puts("m,k,n,digit_cap,input_cap,seed,round,method,wall_ms,gpu_ms,mismatches");
  if(p==-2){for(int n:{1024,2048,4096})run(d,n,512,n,seed,reps);}else for(int z=0;z<(int)shapes.size();z++)if(p<0||p==z){auto s=shapes[z];run(d,s[0],s[1],s[2],seed,reps);}
 }catch(const std::exception&e){fprintf(stderr,"ERROR: %s\n",e.what());return 2;}
 }
 return 0;
}
