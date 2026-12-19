#include <algorithm>
#include <cmath>
#include <iomanip>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;
using Row = vector<double>;
using Mat = vector<Row>;
using Sparse = vector<pair<int, double>>;

extern "C" void dpotrf_(const char*, const int*, double*, const int*, int*);
extern "C" void dpotri_(const char*, const int*, double*, const int*, int*);

static bool chol(const Mat& a, Mat& l) {
    int n = (int)a.size();
    char lower = 'L';
    int info = 0;
    Row x(n * n, 0.0);
    for (int j = 0; j < n; ++j)
        for (int i = j; i < n; ++i)
            x[j * n + i] = a[i][j];
    dpotrf_(&lower, &n, x.data(), &n, &info);
    if (info != 0) return false;
    l.assign(n, Row(n, 0.0));
    for (int j = 0; j < n; ++j)
        for (int i = j; i < n; ++i)
            l[i][j] = x[j * n + i];
    return true;
}

static Mat inverse_from_chol(const Mat& l) {
    int n = (int)l.size();
    char lower = 'L';
    int info = 0;
    Row x(n * n, 0.0);
    for (int j = 0; j < n; ++j)
        for (int i = j; i < n; ++i)
            x[j * n + i] = l[i][j];
    dpotri_(&lower, &n, x.data(), &n, &info);
    if (info != 0) throw runtime_error("dpotri failed");
    Mat ans(n, Row(n, 0.0));
    for (int j = 0; j < n; ++j)
        for (int i = j; i < n; ++i)
            ans[i][j] = ans[j][i] = x[j * n + i];
    return ans;
}

static Row solve_chol(const Mat& l, Row b) {
    int n = (int)b.size();
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < i; ++j) b[i] -= l[i][j] * b[j];
        b[i] /= l[i][i];
    }
    for (int i = n - 1; i >= 0; --i) {
        for (int j = i + 1; j < n; ++j) b[i] -= l[j][i] * b[j];
        b[i] /= l[i][i];
    }
    return b;
}

static double barrier_val(const Mat& neg_h, const Row& d, double mu, Mat& l) {
    int n = (int)d.size();
    Mat a = neg_h;
    double s = 0.0;
    for (int i = 0; i < n; ++i) {
        a[i][i] += d[i];
        s += d[i];
    }
    if (!chol(a, l)) return numeric_limits<double>::infinity();
    for (int i = 0; i < n; ++i) s -= 2.0 * mu * log(l[i][i]);
    return s;
}

struct FitRes {
    Row d;
    Row deriv; // d(trace)/d(log w_a) = mu * w_a * u_a^T K u_a
    Mat neg_h;
};

static FitRes fit_side(const vector<Sparse>& Z, const Row& w, int n,
                       const Row& d0, const Mat& neg_h_prev, bool warm, double mu_target) {
    Mat g(n, Row(n, 0.0));
    double maxabs = 0.0;
    for (int a = 0; a < (int)Z.size(); ++a) {
        double wa = w[a];
        for (auto [i, u] : Z[a])
            for (auto [j, v] : Z[a]) {
                g[i][j] -= wa * u * v;
            }
    }
    Row d(n, 0.0);
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            d[i] += fabs(g[i][j]);
            maxabs = max(maxabs, fabs(g[i][j]));
        }
        d[i] += max(1.0, 1e-3 * maxabs);
    }
    Mat l;
    if (warm && (int)d0.size() == n) {
        Row dw = d0;
        if (isfinite(barrier_val(g, dw, mu_target, l))) {
            d = dw;
        } else {
            // Shift diagonally by max row diff from previous matrix
            for (int i = 0; i < n; ++i) {
                double diff = 0.0;
                for (int j = 0; j < n; ++j) diff += fabs(g[i][j] - neg_h_prev[i][j]);
                dw[i] += diff + 1e-3;
            }
            if (isfinite(barrier_val(g, dw, mu_target, l))) d = dw;
        }
    }
    vector<double> mus;
    if (warm) {
        mus = {mu_target};
    } else {
        double m0 = max(1.0, maxabs);
        while (m0 > mu_target * 2.5) {
            mus.push_back(m0);
            m0 *= 0.25;
        }
        mus.push_back(mu_target);
    }
    for (double mu : mus) {
        for (int it = 0; it < 20; ++it) {
            double v = barrier_val(g, d, mu, l);
            if (!isfinite(v)) break;
            Mat K = inverse_from_chol(l);
            Mat h(n, Row(n, 0.0)), ll;
            Row r(n, 0.0);
            for (int i = 0; i < n; ++i) {
                r[i] = 1.0 - mu * K[i][i];
                for (int j = 0; j < n; ++j) h[i][j] = mu * K[i][j] * K[i][j];
            }
            if (!chol(h, ll)) break;
            Row dx = solve_chol(ll, r);
            double s = 0.0;
            for (int i = 0; i < n; ++i) s += r[i] * dx[i];
            if (s < 1e-14) break;
            double step = 1.0;
            Row u(n);
            bool ok = false;
            while (step > 1e-10) {
                for (int i = 0; i < n; ++i) u[i] = d[i] - step * dx[i];
                if (barrier_val(g, u, mu, ll) < v - 0.01 * step * s) {
                    d = u;
                    ok = true;
                    break;
                }
                step *= 0.5;
            }
            if (!ok || s < 1e-11) break;
        }
    }
    barrier_val(g, d, mu_target, l);
    Mat K = inverse_from_chol(l);
    Row deriv(Z.size(), 0.0);
    for (int a = 0; a < (int)Z.size(); ++a) {
        double s = 0.0;
        for (auto [i, u] : Z[a])
            for (auto [j, v] : Z[a])
                s += u * v * K[i][j];
        deriv[a] = mu_target * w[a] * s;
    }
    return {move(d), move(deriv), move(g)};
}

// Input format per problem:
// n m r
// r base weights c_0 ... c_{r-1}  (positive floats: |w_gr|)
// For U (r sparse vectors): len idx val idx val ...
// For V (r sparse vectors): len idx val idx val ...
// Output per problem:
// best_sqrt_prod  a_0 a_1 ... a_{r-1}  (where U uses c_j * a_j and V uses c_j / a_j)
int main(int argc, char** argv) {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    int nit = (argc > 1) ? stoi(argv[1]) : 60;
    double mu = (argc > 2) ? stod(argv[2]) : 0.005;
    int n, m, r;
    while (cin >> n >> m >> r) {
        if (n == 0) break;
        Row c(r);
        for (int j = 0; j < r; ++j) cin >> c[j];
        vector<Sparse> U(r), V(r);
        for (auto* A : {&U, &V}) {
            for (int j = 0; j < r; ++j) {
                int len;
                cin >> len;
                (*A)[j].resize(len);
                for (int k = 0; k < len; ++k) cin >> (*A)[j][k].first >> (*A)[j][k].second;
            }
        }
        // Init x[j] = log(||v_j||_1 / ||u_j||_1)
        Row x(r, 0.0);
        for (int j = 0; j < r; ++j) {
            double lu = 0.0, lv = 0.0;
            for (auto& p : U[j]) lu += fabs(p.second);
            for (auto& p : V[j]) lv += fabs(p.second);
            x[j] = log(max(1e-9, lv) / max(1e-9, lu));
        }
        Row bestx = x;
        double best = numeric_limits<double>::infinity();
        FitRes prevU, prevV;
        for (int it = 0; it < nit; ++it) {
            Row wu(r), wv(r);
            for (int j = 0; j < r; ++j) {
                double e = exp(x[j]);
                wu[j] = c[j] * e;
                wv[j] = c[j] / e;
            }
            bool warm = (it > 0);
            double cur_mu = (it < nit / 2) ? mu * 3.0 : mu;
            auto f = fit_side(U, wu, n, prevU.d, prevU.neg_h, warm && it != nit / 2, cur_mu);
            auto g = fit_side(V, wv, m, prevV.d, prevV.neg_h, warm && it != nit / 2, cur_mu);
            double tu = 0.0, tv = 0.0;
            for (double v : f.d) tu += v;
            for (double v : g.d) tv += v;
            double prod = sqrt(tu * tv);
            if (prod < best) {
                best = prod;
                bestx = x;
            }
            prevU = move(f);
            prevV = move(g);
            // Gradient of log(tu) + log(tv) w.r.t. x_j is derivU[j]/tu - derivV[j]/tv
            double step = 4.0 / (1.0 + it * 0.08);
            double gnorm = 0.0;
            Row grad(r);
            for (int j = 0; j < r; ++j) {
                grad[j] = prevU.deriv[j] / tu - prevV.deriv[j] / tv;
                gnorm += grad[j] * grad[j];
            }
            if (gnorm < 1e-14) break;
            for (int j = 0; j < r; ++j) {
                x[j] = clamp(x[j] - step * grad[j], -4.0, 4.0);
            }
        }
        // Final tight evaluation at bestx
        Row wu(r), wv(r);
        for (int j = 0; j < r; ++j) {
            double e = exp(bestx[j]);
            wu[j] = c[j] * e;
            wv[j] = c[j] / e;
        }
        auto f = fit_side(U, wu, n, {}, {}, false, 1e-6);
        auto g = fit_side(V, wv, m, {}, {}, false, 1e-6);
        double tu = 0.0, tv = 0.0;
        for (double v : f.d) tu += v;
        for (double v : g.d) tv += v;
        // Shift bestx uniformly so tu == tv
        double shift = 0.5 * log(tv / tu);
        cout << setprecision(12) << sqrt(tu * tv);
        for (int j = 0; j < r; ++j) cout << " " << exp(bestx[j] + shift);
        cout << "\n";
    }
    return 0;
}
