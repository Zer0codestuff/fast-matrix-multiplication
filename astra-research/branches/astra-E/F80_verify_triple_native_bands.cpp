#include <cassert>

// Exact verification independent of the construction. Build with
// c++ -std=c++17 -O3 verify.cpp -lz -o verify
// ./verify path/to/scheme.txt.gz ...
#include <algorithm>
#include <array>
#include <charconv>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <limits>
#include <numeric>
#include <random>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
#include <zlib.h>

using Wide = __int128_t;
using I = Wide;
using Form = std::vector<std::pair<int, I>>;
constexpr Wide limit = (Wide(1) << 126) - 1;

void require(bool ok, const std::string &msg) {
    if (!ok) throw std::runtime_error(msg);
}

std::string show(Wide x) {
    if (x < 0) return "-" + show(-x);
    if (x < 10) return std::to_string(int(x));
    return show(x / 10) + char('0' + x % 10);
}

Wide times(Wide a, Wide b) {
    require(a >= 0 && b > 0 && a <= limit / b, "arithmetic bound exceeded");
    return a * b;
}

Wide abswide(Wide x) { return x < 0 ? -x : x; }
Wide gcdwide(Wide x, Wide y) {
    x=abswide(x); y=abswide(y);
    while (y) { Wide r=x % y; x=y; y=r; }
    return x;
}

struct Input {
    gzFile stream;
    std::vector<char> buf = std::vector<char>(1 << 20);
    const char *cur = nullptr, *end = nullptr;
    explicit Input(const char *file) : stream(gzopen(file, "rb")) {
        require(stream != nullptr, "cannot open file");
    }
    ~Input() { gzclose(stream); }
    void line() {
        require(gzgets(stream, buf.data(), int(buf.size())) != nullptr, "missing line");
        cur = buf.data();
        end = cur + std::strlen(cur);
        require(cur < end && end[-1] == '\n', "malformed or overlong line");
        --end;
    }
    I number() {
        while (cur < end && *cur == ' ') ++cur;
        bool neg = cur < end && *cur=='-'; if (neg) ++cur;
        require(cur < end && *cur >= '0' && *cur <= '9',"empty integer");
        I value=0;
        while(cur<end && *cur>='0' && *cur<='9') {
            int d=*cur++ - '0';
            require(value <= (limit-d)/10, "integer too wide");
            value = value*10+d;
        }
        require(cur==end || *cur==' ',"invalid integer");
        if(neg) value=-value;
        return value;
    }
    int size(int maximum) {
        I value = number();
        require(value > 0 && value <= maximum, "size outside supported range");
        return int(value);
    }
    void done() {
        require(cur == end, "unexpected trailing data");
    }
};

struct Term {
    I num, den;
    Wide scale;
    std::array<Form, 3> f;
};

int overlap=0;
bool okA(int i,int j){return !(i>=14 && j<7);}
bool okB(int i,int j){return !(i>=7&&i<=14&&j==16);}
bool okC(int i,int j){return !(i==16 && (j<8-overlap || (overlap && j==14)));}
struct Scheme {
    int m, n, p, a, b, c, rank;
    std::vector<Term> terms;
    Wide denom = 1, bound = 0;
    I nnz = 0;
    explicit Scheme(const char *file) {
        Input in(file);
        in.line();
        require(in.end-in.cur >= 6 && std::strncmp(in.cur,"FMMQ1 ",6) == 0, "wrong header");
        in.cur += 6;
        m = in.size(128);
        n = in.size(128);
        p = in.size(128);
        a = m*n;
        b = n*p;
        c = p*m;
        rank = in.size(1000000);
        in.done();
        terms.resize(rank);
        const int extents[3] = {a, b, c};
        for (auto &t : terms) {
            in.line();
            t.num = in.number();
            t.den = in.number();
            require(t.num != 0 && t.den > 0 && gcdwide(t.num, t.den) == 1, "invalid weight");
            denom = times(denom, t.den/gcdwide(I(denom%t.den), t.den));
            for (int h = 0; h < 3; ++h) {
                int count = in.size(extents[h]);
                nnz += count;
                int prev = -1;
                for (int j = 0; j < count; ++j) {
                    I index = in.number(), value = in.number();
                    if (index <= prev || index >= extents[h] || !value)
                        throw std::runtime_error("invalid sparse entry");
                    t.f[h].emplace_back(int(index), value);
                    prev = int(index);
                }
            }
            in.done();
        }
        require(gzgetc(in.stream) == -1 && gzeof(in.stream), "trailing bytes or invalid gzip");
        // Every partial sum, including the target, fits this absolute bound.
        bound = denom;
        for (auto &t : terms) {
            Wide peak = times(denom/t.den, abswide(t.num));
            t.scale = t.num < 0 ? -peak : peak;
            for (const Form &f : t.f) {
                I mx = 0;
                for (auto [i, v] : f) mx = std::max(mx, abswide(v));
                peak = times(peak, mx);
            }
            require(peak <= limit-bound, "sum bound exceeded");
            bound += peak;
        }
    }

    template<class Acc> void brent() const {
        // Fix U[i,j]. The required slice is +1 precisely at (V[j,k], W[k,i]).
        std::vector<std::vector<std::pair<int, I>>> by_a(a);
        for (int r = 0; r < rank; ++r)
            for (auto [x, u] : terms[r].f[0]) by_a[x].emplace_back(r, u);
        std::vector<Acc> slice(b*c);
        for (int x = 0; x < a; ++x) {
            std::fill(slice.begin(), slice.end(), Acc(0));
            for (int k = 0; k < p; ++k) if(okA(x/n,x%n) && okB(x%n,k) && okC(k,x/n))
                slice[((x%n)*p+k)*c + k*m+x/n] = -Acc(denom);
            for (auto [r, u] : by_a[x]) {
                const auto &t = terms[r];
                Acc su = Acc(t.scale)*u;
                for (auto [y, v] : t.f[1]) {
                    Acc suv = su*v;
                    auto *row = slice.data()+y*c;
                    for (auto [z, w] : t.f[2]) row[z] += suv*w;
                }
            }
            Acc mask = 0;
            for (Acc value : slice) mask |= value;
            if (mask != 0) {
                for (int j = 0; j < b*c; ++j) if (slice[j]) {
                    throw std::runtime_error("Brent mismatch at ("+std::to_string(x)+","+
                        std::to_string(j/c)+","+std::to_string(j%c)+"), scaled residual "+show(slice[j]));
                }
            }
        }
    }

    void blocks(unsigned seed) const {
        // Integer 2x2 blocks, in the order A*B. Each block entry of A,B
        // is bounded by 3. The factor 18 covers two scalar products.
        times(bound, Wide(18)*a*b);
        using Block = std::array<Wide, 4>;
        std::mt19937 gen(seed);
        std::vector<Block> A(a), B(b), C(c), expected(c);
        for (auto *mat : {&A,&B})
            for (auto &v : *mat) for (auto &x : v) x = int(gen()%7)-3;
        // Matrix units E12 and E21 guarantee one noncommuting pair for
        // every shape, even when two random initial blocks commute.
        A[0] = {0, 1, 0, 0};
        B[0] = {0, 0, 1, 0};
        for(int i=0;i<m;i++)for(int j=0;j<n;j++)if(!okA(i,j))A[i*n+j]={};
        for(int j=0;j<n;j++)for(int k=0;k<p;k++)if(!okB(j,k))B[j*p+k]={};
        auto eval = [](const Form &f, const std::vector<Block> &mat) {
            Block s{};
            for (auto [i, v] : f) for (int j = 0; j < 4; ++j) s[j] += v*mat[i][j];
            return s;
        };
        auto mul = [](const Block &x, const Block &y) {
            return Block{x[0]*y[0]+x[1]*y[2], x[0]*y[1]+x[1]*y[3],
                         x[2]*y[0]+x[3]*y[2], x[2]*y[1]+x[3]*y[3]};
        };
        require(mul(A[0],B[0]) != mul(B[0],A[0]), "commuting control pair");
        for (const auto &t : terms) {
            Block z = mul(eval(t.f[0], A), eval(t.f[1], B));
            for (auto [h, w] : t.f[2]) {
                int i = h % m, k = h / m;
                for (int j = 0; j < 4; ++j) C[i*p+k][j] += t.scale*w*z[j];
            }
        }
        for (int i = 0; i < m; ++i) for (int k = 0; k < p; ++k)
            for (int j = 0; j < n; ++j) if(okC(k,i)) {
                Block z = mul(A[i*n+j], B[j*p+k]);
                for (int h = 0; h < 4; ++h) expected[i*p+k][h] += denom*z[h];
            }
        require(C == expected, "noncommuting block mismatch");
    }
};

int main(int argc, char **argv) {
    if (argc != 3) {
        std::cerr << "usage: verify SCHEME.txt.gz ...\n";
        return 2;
    }
    overlap=std::stoi(argv[2]); assert(overlap==0 || overlap==1);
    for (int i = 1; i < 2; ++i) {
        try {
            Scheme s(argv[i]);
            s.brent<Wide>();
            for (unsigned seed : {651u, 992u, 31415u}) s.blocks(seed);
            std::cout << "{\"shape\":[" << s.m << "," << s.n << "," << s.p
                      << "],\"rank\":" << s.rank << ",\"nonzeros\":" << show(s.nnz)
                      << ",\"denominator\":" << show(s.denom) << ",\"bound\":" << show(s.bound)
                      << ",\"equations\":" << show(I(s.a)*s.b*s.c)
                      << ",\"violations\":0,\"block_trials\":3}" << std::endl;
        } catch (const std::exception &e) {
            std::cerr << argv[i] << ": " << e.what() << "\n";
            return 1;
        }
    }
    return 0;
}
