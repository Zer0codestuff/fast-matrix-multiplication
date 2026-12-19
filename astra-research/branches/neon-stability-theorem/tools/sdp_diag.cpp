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

int main(int argc, char** argv) {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    bool raw_double = false;
    long long scale = 100000;
    for (int i = 1; i < argc; ++i) {
        string a = argv[i];
        if (a == "--double") raw_double = true;
        else if (a.rfind("--scale=", 0) == 0) scale = stoll(a.substr(8));
    }
    int n;
    while (cin >> n) {
        if (n == 0) break;
        Mat g(n, Row(n, 0.0)), l;
        Row d(n, 0.0);
        double maxabs = 0.0;
        for (int i = 0; i < n; ++i) {
            for (int j = 0; j < n; ++j) {
                double x;
                cin >> x;
                g[i][j] = -x;
                d[i] += fabs(x);
                maxabs = max(maxabs, fabs(x));
            }
            d[i] += max(1.0, 1e-3 * maxabs);
        }
        double mu0 = max(10.0, maxabs);
        for (int st = 0; st < 14; ++st) {
            double mu = mu0 * pow(0.2, st);
            for (int it = 0; it < 30; ++it) {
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
                if (s < 1e-16) break;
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
                if (!ok || s < 1e-13) break;
            }
        }
        if (raw_double) {
            cout << setprecision(12);
            for (int i = 0; i < n; ++i) cout << (i ? " " : "") << d[i];
            cout << "\n";
        } else {
            for (int i = 0; i < n; ++i)
                cout << (i ? " " : "") << (static_cast<long long>(ceil(d[i] * scale)) + 2);
            cout << "\n";
        }
    }
    return 0;
}
