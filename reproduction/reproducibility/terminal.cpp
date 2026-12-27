// Integer enclosures for a third successor under functional centering.
#include <algorithm>
#include <cinttypes>
#include <condition_variable>
#include <deque>
#include <exception>
#include <mutex>
#include <thread>
#include <vector>
#include <iostream>
#include <stdexcept>
#include <string>
using namespace std;

// Compile with signed overflow traps (see terminal.py). All interval
// endpoints are integer multiples of 1/S. Products, before division,
// have an extra factor S. Every calculation is integral.
using Int = int64_t;
constexpr Int S = (1<<20);
constexpr Int H = S/2;
constexpr Int big = 50*S;

// C++ integer division truncates toward zero.
Int up(Int n, Int d = S) {
    if (d <= 0) throw logic_error("nonpositive divisor");
    return n>0 ? (n-1)/d+1 : n/d;
}
Int down(Int n, Int d = S) { return -up(-n, d); }

struct I {
    Int l, h;
    Int size() const { return h-l; }
    bool empty() const { return h<l; }
};
I negative(I a) { return {-a.h, -a.l}; }
I minusI(I a, I b) { return {a.l-b.h, a.h-b.l}; }
I ab(I a) { return {max({Int(0), a.l, -a.h}), max(-a.l, a.h)}; }
I times(I c, I pos) {
    return {down(c.l*(c.l >= 0?pos.l:pos.h)), up(c.h*(c.h >= 0?pos.h:pos.l))};
}

// x and y store nonnegative component magnitudes. The first component
// is nonnegative, the second has sign sg. The row difference is (a,-b).
struct Vec{I x, y;
int sg; };
I crossV(Vec a, Vec b) {
    I x = times(a.x, b.y), y = times(a.y, b.x);
    return minusI(b.sg<0?negative(x):x, a.sg<0?negative(y):y);
}
Int floorProj(I a, I b, Vec v) {
    return v.sg<0 ? down(a.l*v.x.l+b.l*v.y.l) :
        down(max({Int(0), a.l*v.x.l-b.h*v.y.h, b.l*v.y.l-a.h*v.x.h}));
}

// Intersect the range of j with the consequences of
// |c*j +/- e*k| <= rad. Bounds with a zero divisor are omitted.
bool narrow(I& j, I c, I k, I e, bool minus, Int rad) {
    if (minus && c.h>0) j.l = max(j.l, down(e.l*k.l-rad*S, c.h));
    if (c.l>0) j.h = min(j.h, up(rad*S+(minus?e.h*k.h:-e.l*k.l), c.l));
    return !j.empty();
}
bool contract(I& a, I& b, Vec& z, Int rad) {
    bool minus = z.sg>0;
    return narrow(z.x, a, z.y, b, minus, rad) && narrow(z.y, b, z.x, a, minus, rad)
        && narrow(a, z.x, b, z.y, minus, rad) && narrow(b, z.y, a, z.x, minus, rad);
}
bool minNorm(Vec& z, Int m) {
    if (z.x.h<m) z.y.l = max(z.y.l, m);
    if (z.y.h<m) z.x.l = max(z.x.l, m);
    return !z.x.empty() && !z.y.empty();
}

// If |d v| <= r and |d z| <= g, bound the two products of [v,z]
// with the entries of d. All determinants on these domains are
// smaller than 200 even without the projection cuts.
bool tighten(I& cross, Vec v, Vec z, Int r, Int g, I a, I b) {
    Int m = big*4;
    if (a.l>0) m = min(m, up(v.y.h*g+z.y.h*r, a.l));
    if (b.l>0) m = min(m, up(v.x.h*g+z.x.h*r, b.l));
    cross.l = max(cross.l, -m);
    cross.h = min(cross.h, m);
    return !cross.empty();
}

// Bounds on the support of a centered slab and of an arbitrary slab,
// respectively. In measured() the support has both an upper and a
// lower bound. At a possible zero divisor we need a safe lower bound
// even for a negative numerator.
Int support(Vec x, Vec z, Int det, Int m, Int A = S, Int B = S) {
    Int f = up(x.x.h*A+x.y.h*B);
    if (z.x.l>0) f = min(f, up(x.x.h*m+B*det, z.x.l));
    if (z.y.l>0) f = min(f, up(x.y.h*m+A*det, z.y.l));
    return f;
}
I measured(Vec x, Vec z, I det, I c, Int A = S, Int B = S, Int e = S) {
    I f = {down(x.x.l*A+x.y.l*B), up(x.x.h*A+x.y.h*B)};
    for (int k:{0, 1}) {
        I d = k?z.y:z.x;
        I l = k?x.y:x.x;
        Int r = k?A:B;
        I t = k && x.sg != z.sg?negative(c):c;
        Int u = (t.l+e)*(t.l+e >= 0?l.l:l.h)+r*det.l;
        Int v = (t.h+e)*(t.h+e >= 0?l.h:l.l)+r*det.h;
        if (d.l>0) {
            f.l = min(f.l, down(u, u >= 0?d.h:d.l));
            f.h = min(f.h, up(v, v >= 0?d.l:d.h));
        } else if (d.h>0) f.l = min(f.l, u<0?-big:Int(0));
    }
    f.l = max(-big, f.l);
    f.h = max(-big, f.h);
    return f;
}

// Bound sign * f x when f v >= low. N/J is the multiplier of
// f v after eliminating one coordinate or the projection at z.
Int direct(Int f, I N, I J, Int det, Int cap, Int low, int sign) {
    if (J.h<0) {
        N = negative(N);
        J = negative(J);
    }
    if (J.l <= 0) return f;
    if (sign>0) N = negative(N);
    if (N.l<0) return f;
    Int num = det*cap-low*(low >= 0?N.l:N.h);
    return max(-big, min(f, up(num, num >= 0?J.l:J.h)));
}
Int axes(Int f, Vec x, Vec v, Int det, Int A, Int B, Int low, int sign) {
    f = direct(f, x.x, v.x, det, B, low, sign);
    return direct(f, x.sg == v.sg?x.y:negative(x.y), v.y, det, A, low, sign);
}

// Use directed bounds at the older observation. The two terms are
// half-differences with the same extremizing row. Only the first
// term uses the pair center when paired is true.
Int oldSupport(Vec x, Vec z, Int det, Int w, Int g, Int A, Int B, Int f, bool paired) {
    Int u = x.x.h+x.y.h;
    Int p = paired?up(A*x.x.h+B*x.y.h):u;
    Int best = -3*big;
    for (int sig:{1, -1}) {
        Int plus = axes(p, x, z, det, paired?A:S, paired?B:S, w-S+g+(paired?g/2:0), sig);
        Int minus = axes(u, x, z, det, S, S, w-S+g, -sig);
        best = max(best, plus+minus);
        if (best >= f || !paired) break;
    }
    return min(f, best);
}

// Low and Mid are the first two domains at the change of feedback.
// Cont includes later times. Departure uses the large-sum condition
// for D >= 2. True means empty or proved.
// Otherwise k is narrowed to contain every possible strict violation.
struct Box{Vec z, v, x;
I a, b, iq; };
enum Family {Low, Mid, Cont, Departure};
template <Family family>
bool check(Box& k) {
    auto &[z, v, x, a, b, iq] = k;
    Int q = iq.h, q2, g, r, s;
    Int m, n, h, j, R, L, A, B, mr;
    I xz, xv, vz;
    if constexpr (family == Cont) {
        if (z.x.h == 0 && z.y.h == 0) return true;  // Cont requires ||Z||_inf >= 1/q.
        Int zmin = max(z.x.l, z.y.l);
        if (zmin>0) iq.l = max(iq.l, 2*S-up(3*S*S, zmin));
        iq.l = max(iq.l, down(S*S, max(z.x.h, z.y.h)));
        if (iq.l>q) return true;
        Int cap = up(3*S*S, 2*S-q);
        z.x.h = min(z.x.h, cap);
        z.y.h = min(z.y.h, cap);
        if (!minNorm(z, down(S*S, q)) || !minNorm(v, S)) return true;
    } else {
        Int floor = 2*S;
        if constexpr (family == Mid) {
            Int cap = up(S*S, iq.l);
            z.x.h = min(z.x.h, cap);
            z.y.h = min(z.y.h, cap);
            if (!minNorm(z, S)) return true;
            Int m0 = max(z.x.l, z.y.l);
            if (m0>0) q = min(q, up(S*S, m0));
        } else {
            floor+=down(2*S*S, q);
            if (v.x.h+v.y.h<floor) return true;
            iq.l = max(iq.l, down(2*S*S, v.x.h+v.y.h-2*S));
        }
        v.x.l = max(v.x.l, floor-v.y.h);
        v.y.l = max(v.y.l, floor-v.x.h);
        if (!minNorm(v, S+iq.l/2)) return true;
        iq.h = q = min(q, 2*(max(v.x.h, v.y.h)-S));
        if (iq.l>q) return true;
    }

    // Widths at Z, followed by the radii R,L at V. P bounds the
    // half-difference between the pair center and any row at V.
    q2 = up(q*q);
    if (!minNorm(x, iq.l)) return true;
    if (!contract(a, b, z, S) || !contract(a, b, v, q) || !contract(a, b, x, q2)) return true;
    A = S-a.l/2;
    B = S-b.l/2;
    g = floorProj(a, b, z);
    if (g>S) return true;
    Int vmax = S+z.x.h+z.y.h;
    if constexpr (family == Cont)
        v.x.h = min(v.x.h, S+up(A*z.x.h+B*z.y.h)-3*g/2);
    else v.x.h = min(v.x.h, S+up((S-a.l)*z.x.h+(S-b.l)*z.y.h)-g);
    v.y.h = min(v.y.h, vmax);
    if (v.x.empty() || v.y.empty()) return true;
    m = min(S, up(vmax-v.x.l, 2));
    n = min(S, up(vmax-v.y.l, 2));
    if (m<g || n<0) return true;
    r = floorProj(a, b, v);
    if (r>q) return true;
    vz = crossV(v, z);
    if (!tighten(vz, v, z, q, m, a, b)) return true;
    I VZ = ab(vz);
    R = support(v, z, VZ.h, m);
    L = support(v, z, VZ.h, n);
    mr = m-g/2;
    Int P = support(v, z, VZ.h, mr, A, B);
    if constexpr (family != Cont) {
        I high = measured(v, z, VZ, v.x), low = measured(v, z, VZ, negative(v.x));
        R = min(R, up(high.h+low.h, 2));
        L = min(L, up(measured(v, z, VZ, v.y).h+measured(v, z, VZ, negative(v.y)).h, 2));
        Int U = measured(v, z, VZ, v.x, S-a.l, S-b.l, S-g).h;
        Int W = measured(v, z, VZ, negative(v.x), S-a.l, S-b.l, S-g).h;
        if (U+W<0) return true;
        x.x.h = min(x.x.h, q-r+max(U+up(low.h-high.l, 2), W+up(high.h-low.l, 2)));
        P = min(P, up(max(U+low.h, W+high.h), 2));
    } else {
        R = oldSupport(v, z, VZ.h, v.x.l, g, S, S, R, false);
        L = oldSupport(v, z, VZ.h, v.y.l, 0, S, S, L, false);
        P = oldSupport(v, z, VZ.h, v.x.l, g, A, B, P, true);
    }

    // Intersect with the observation on V. h and j bound the two
    // half-widths in that direction after observing X.
    x.x.h = min({x.x.h, P+q-3*r/2, R+q-2*r});
    x.y.h = min(x.y.h, L+q);
    if (x.x.empty() || x.y.empty()) return true;
    h = min(q, up(R+q-x.x.l, 2));
    j = min(q, up(L+q-x.y.l, 2));
    if (h<r || j<0) return true;
    s = floorProj(a, b, x);
    if (s>q2) return true;

    // Bound the evaluations F,G at X. Try cheap enclosures before
    // the bounds that use signed supports.
    xz = crossV(x, z);
    xv = crossV(x, v);
    if (!tighten(xz, x, z, q2, m, a, b) || !tighten(xv, x, v, q2, h, a, b)) return true;
    I XZ = ab(xz), XV = ab(xv);
    Int p = support(x, z, XZ.h, mr, A, B);
    Int u = support(x, z, XZ.h, m), l = support(x, z, XZ.h, n);
    Int hr = h-r/2;
    Int F = min(p, support(x, v, XV.h, hr, A, B));
    Int G = min(l, support(x, v, XV.h, j));
    // F >= s/2, s <= q^2. Before reducing q the expanded coefficient
    // F - 3s/2 + q^2 is nonnegative. The right side below is rounded
    // down at scale S^2, with an extra factor 2 for the half term.
    auto good = [&]() { return 2*F<s || G<0 || 
       a.h*(2*F-3*s)+2*b.h*G <= 2*down(iq.l*(2*S*S+(2*S-a.h-b.h)*iq.l)); };
    if (good()) return true;
    if constexpr (family != Cont) {
        Int high = measured(x, z, XZ, v.x).h, low = measured(x, z, XZ, negative(v.x)).h;
        Int U = measured(x, z, XZ, v.x, S-a.l, S-b.l, S-g).h;
        Int W = measured(x, z, XZ, negative(v.x), S-a.l, S-b.l, S-g).h;
        p = min(p, up(max(U+low, W+high), 2));
        u = min(u, up(high+low, 2));
        l = min(l, up(measured(x, z, XZ, v.y).h+measured(x, z, XZ, negative(v.y)).h, 2));
    } else {
        p = oldSupport(x, z, XZ.h, v.x.l, g, A, B, p, true);
        u = oldSupport(x, z, XZ.h, v.x.l, g, S, S, u, false);
        l = oldSupport(x, z, XZ.h, v.y.l, 0, S, S, l, false);
    }
    F = min(F, p);
    G = min(G, l);
    if (VZ.l>0) {
        F = min(F, up(XZ.h*hr+XV.h*mr, VZ.l));
        G = min(G, up(XZ.h*j+XV.h*n, VZ.l));
    }
    if (good()) return true;

    // Upper bounds relying on location inside the interval at V.
    auto line = [&](Int f, Int cap, Int c, Int d, Int low, int sign) {
        f = axes(f, x, v, XV.h, c, d, low, sign);
        return direct(f, xz, vz, XV.h, cap, low, sign);
    };
    Int lower = x.y.l-q;
    G = min(G, line(l, n, S, S, lower, 1)+line(l, n, S, S, lower, -1));
    if (good()) return true;
    Int fp = -3*big;
    for (int sig:{1, -1}) {
        fp = max(fp, line(p, mr, A, B, x.x.l-q+3*r/2, sig)
                 +line(u, m, S, S, x.x.l-q+r, -sig));
    }
    F = min(F, fp);
    if (good()) return true;

    // A counterexample must satisfy
    // a*(F - 3s/2 + rho) + b*(G + rho) > 2*q_min + 2*rho.
    Int rho = down(iq.l*iq.l), C = 2*iq.l*S+2*rho*S;
    Int f0 = F+rho-3*s/2, g0 = G+rho;
    if (f0>0) a.l = max(a.l, down(C-b.h*g0, f0));
    b.l = max(b.l, down(C-a.h*max(Int(0), f0), g0));
    // Necessary upper bound on the absolute projection at X.
    Int smax = q2;
    if (a.l>0) smax = min(smax, up(2*(a.h*(F+rho)+b.h*g0-C), 3*a.l));
    return smax<0 || !contract(a, b, x, smax) || !contract(a, b, v, h) || !contract(a, b, z, m);
}

constexpr Int weights[9] = {3, 3, 5, 5, 5, 5, 6, 6, 12};
// A job owns the entire tree rooted at this untested box. Its depth is
// absolute, so a handoff cannot refresh either resolution limit.
struct Job {
    Box k;
    Family mode;
    int id, level;
};
struct Result {
    Int leaves = 0, splits = 0, jobs = 0;
    int depth = 0;
};
constexpr Int budget = 524288;
constexpr int depth_cap = 144;
struct Batch {
    Result r;
    vector<Job> pending;

    template <Family mode>
    void visit(Box k, int lev, int id) {
        if (r.leaves + r.splits == budget) {
            pending.push_back({k, mode, id, lev});
            return;
        }
        if (check<mode>(k)) {
            ++r.leaves;
            r.depth = max(r.depth, lev);
            return;
        }
        if (lev >= depth_cap) throw runtime_error("unresolved");
        auto &[z, v, x, a, b, iq] = k;
        I* ar[] = {&z.x, &z.y, &v.x, &v.y, &x.x, &x.y, &a, &b, &iq};
        int i = 0;
        for (int j = 1;j<9;j++)
            if (ar[j]->size()*weights[j]>ar[i]->size()*weights[i]) i = j;
        Int h0 = ar[i]->h, mid = (ar[i]->l+h0)/2;
        if (!(ar[i]->l < mid && mid < h0)) throw runtime_error("resolution");
        ++r.splits;
        ar[i]->h = mid;
        visit<mode>(k, lev+1, id);
        ar[i]->l = mid;
        ar[i]->h = h0;
        visit<mode>(k, lev+1, id);
    }
    void compute(const Job& job) {
        switch (job.mode) {
            case Low: visit<Low>(job.k, job.level, job.id); break;
            case Mid: visit<Mid>(job.k, job.level, job.id); break;
            case Cont: visit<Cont>(job.k, job.level, job.id); break;
            case Departure: visit<Departure>(job.k, job.level, job.id); break;
            default: throw logic_error("bad family");
        }
        if (r.leaves + Int(pending.size()) != 1 + r.splits ||
            (!pending.empty() && r.leaves + r.splits != budget))
            throw logic_error("incomplete binary tree");
    }
};

vector<Job> roots(int only) {
    vector<Job> jobs;
    for (auto mode : {Low, Mid, Cont, Departure}) {
        if (only >= 0 && mode != only) continue;
        I Z = {0, mode == Low ? S : mode == Cont ? up(12*S, 5) : 2*S};
        I V = {0, S+2*Z.h};
        I iq = mode == Departure ? I{S/4, H} : I{H, 3*S/4};
        I X = {0, 2*V.h+iq.h}, unit = {0, S};
        for (int a:{1, -1}) for (int b:{1, -1}) for (int c:{1, -1}) {
            Box k = {{Z, Z, a}, {V, V, b}, {X, X, c}, unit, unit, iq};
            jobs.push_back({k, mode, int(jobs.size()), 0});
        }
    }
    return jobs;
}

// No mutable arithmetic state is shared. Pop and commit under the same
// lock. Outstanding = queued + owned; zero is the only normal stop.
class Forest {
    mutex lock;
    condition_variable changed;
    deque<Job> ready;
    vector<Result> totals;
    Int outstanding;
    exception_ptr error;

    void fail() {
        lock_guard guard(lock);
        if (!error) error = current_exception();
        changed.notify_all();
    }
    void worker() {
        try {
            for (;;) {
                unique_lock guard(lock);
                changed.wait(guard, [&] {return error || !ready.empty() || !outstanding;});
                if (error || !outstanding) return;
                Job job = ready.front();
                ready.pop_front();
                guard.unlock();
                Batch batch;
                batch.compute(job);
                guard.lock();
                if (error) return;
                Result& r = totals.at(job.id);
                r.leaves += batch.r.leaves;
                r.splits += batch.r.splits;
                ++r.jobs;
                r.depth = max(r.depth, batch.r.depth);
                ready.insert(ready.end(), batch.pending.begin(), batch.pending.end());
                outstanding += Int(batch.pending.size()) - 1;
                if (outstanding < Int(ready.size()))
                    throw logic_error("lost job");
                if (!batch.pending.empty() || !outstanding) changed.notify_all();
            }
        } catch (...) {fail();}
    }
public:
    explicit Forest(const vector<Job>& jobs)
        : ready(jobs.begin(), jobs.end()), totals(jobs.size()), outstanding(jobs.size()) {}
    void run(int workers, const vector<Job>& jobs) {
        vector<jthread> pool;
        try {
            for (int i = 0; i < workers; ++i)
                pool.emplace_back([&] {worker();});
        } catch (...) {fail();}
        for (auto& thread : pool) thread.join();
        if (error) rethrow_exception(error);
        if (outstanding || !ready.empty()) throw logic_error("unfinished forest");
        for (const auto& j : jobs) {
            const auto& r = totals.at(j.id);
            if (r.jobs <= 0 || r.leaves != 1 + r.splits)
                throw logic_error("incomplete signed root");
            cout << j.mode << ' ' << j.k.z.sg << ' ' << j.k.v.sg << ' '
                 << j.k.x.sg << ' ' << r.leaves << ' ' << r.splits << ' '
                 << r.depth << ' ' << r.jobs << ' ' << budget << '\n';
        }
        if (!cout.flush()) throw runtime_error("output failed");
    }
};

// Expose individual enclosures for the independent Fraction tests. No
// branch of the subdivision makes use of the test points.
void probes() {
    int count;
    auto readVec = [](Vec& w) {
        cin >> w.x.l >> w.x.h >> w.y.l >> w.y.h >> w.sg;
    };
    if (!(cin >> count)) throw runtime_error("missing number of probes");
    for (int i = 0; i < count; ++i) {
        Vec x, v, z;
        I a, b, c;
        Int A, B, e, m, lower, g, r, s, observation;
        readVec(x);
        readVec(v);
        readVec(z);
        cin >> a.l >> a.h >> b.l >> b.h >> c.l >> c.h
            >> A >> B >> e >> m >> lower >> g >> r >> s >> observation;
        if (!cin) throw runtime_error("incomplete probe");

        I vz = crossV(v, z), xz = crossV(x, z), xv = crossV(x, v);
        if (!tighten(vz,v,z,r,g,a,b) || !tighten(xz,x,z,s,g,a,b)
                || !tighten(xv,x,v,s,r,a,b))
            throw runtime_error("lost determinant");
        Int XZ = ab(xz).h, XV = ab(xv).h;
        Int start = support(x, z, XZ, m, A, B);
        I measured_value = measured(x, z, ab(xz), c, A, B, e);
        cout << vz.l << ' ' << vz.h << ' ' << xz.l << ' ' << xz.h << ' '
             << xv.l << ' ' << xv.h << ' ' << start << ' '
             << measured_value.l << ' ' << measured_value.h << ' ';
        for (int sign : {1, -1}) {
            Int f = axes(start, x, v, XV, A, B, lower, sign);
            cout << direct(f, xz, vz, XV, m, lower, sign) << ' ';
        }
        Int gl = floorProj(a, b, z);
        for (bool paired : {true, false})
            cout << oldSupport(x,z,XZ,observation,gl,S-a.l/2,S-b.l/2,big,paired) << ' ';
        if (!contract(a, b, z, g) || !contract(a, b, v, r) || !contract(a, b, x, s))
            throw runtime_error("lost projection");
        for (I w : {a, b, z.x, z.y, v.x, v.y, x.x, x.y})
            cout << w.l << ' ' << w.h << ' ';
        cout << gl << ' ' << floorProj(a,b,v) << ' ' << floorProj(a,b,x) << '\n';
    }
}

int main(int argc, char** argv) {
    try {
        if (argc == 2 && string(argv[1]) == "probe") {
            probes();
            return 0;
        }
        if (argc != 3) return 2;
        string group = argv[1], workers = argv[2];
        if (workers.size() != 1 || workers[0] < '1' || workers[0] > '6') return 2;
        if (group != "all" && (group.size() != 1 || group[0] < '0' || group[0] > '3'))
            return 2;
        auto jobs = roots(group == "all" ? -1 : group[0]-'0');
        Forest(jobs).run(workers[0]-'0', jobs);
        return 0;
    } catch (const exception& e) {
        cerr << "certificate failure: " << e.what() << '\n';
        return 1;
    } catch (...) {
        cerr << "certificate failure: unknown worker exception\n";
        return 1;
    }
}
