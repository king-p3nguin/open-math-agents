// Exact necessary tests for a swap and a full 32-element product group.
// Compile with GCC or Clang in C++17 mode. See proof.md and data.py.
#include <algorithm>
#include <array>
#include <cstdint>
#include <ctime>
#include <iomanip>
#include <iostream>
#include <vector>
using namespace std;
using U = uint32_t;
int bc(U u) { return __builtin_popcount(u); }
int j0(U u) { return __builtin_ctz(u); }
int bit(int j) { return __builtin_parity(j); }
using Row = array<int, 32>;
int o[15];
int H[5][4] = {};
Row wt, s;
int p[3];
constexpr int target = 19;
int dual5[32];
int signTwist(int h, int m) {
  if (h % 3 == 0)
    return 0;
  int t = 0;
  for (int i = 0; i < 3; i++)
    if (m >> i & 1)
      t ^= dual5[p[i]] >> (h / 3) & 1;
  return t;
}
bool phaseTest(const int *code, const Row &r, U left) {
  int supp[32] = {};
  for (U z = left; z; z &= z - 1)
    supp[j0(z)] = j0(code[j0(z)]);
  for (int a = 0; a < 3; a++) {
    int m = 7 ^ (1 << a);

    U good = 0;
    for (int i = 0; i < 32; i++) {
      if ((supp[i] & m) != m)
        continue;
      good |= 1u << i;
    }
    // Vertices t and t+32 carry the phase and its conjugate.
    int col[64] = {}, list[64];
    int beg = 0, end = 0;
    for (U f = good; f; f &= f - 1) {
      int j = j0(f);
      if (col[j])
        continue;
      col[j] = 1;
      list[end++] = j;
      while (beg < end) {
        int t = list[beg++], k = t & 31;
        auto rel = [&](int i, int s) {
          if (!col[i])
            col[i] = col[t] * s, list[end++] = i;
          return col[i] == col[t] * s;
        };
        for (int h = 0; h < 15; h++) {
          int v = k ^ o[h];
          if (!(good >> v & 1))
            continue;
          if ((supp[v] & supp[k]) != m && r[v] + r[k] == 2)
            continue;
          if (!rel(t ^ o[h], 1 - 2 * (signTwist(h, m) ^ (r[k] + r[v] == 2))))
            return false;
        }
        int l = k ^ p[a];
        if ((good >> l & 1) && !rel(t ^ 32 ^ p[a], 1 - 2 * (r[k] + r[l] == 3)))
          return false;
      }
    }
  }
  return true;
}

// Linear consistency of diagonal entries of the projections.
#include <numeric>
using ll = long long;
struct System {
  ll a[61][61];
  int n;
  U live[2] = {};
  ll v[61];
  int list[32][3];
  void start() { fill(v, v + n + 1, 0); }
  // For a positive coordinate the trial row is its vanishing.
  // A dependency including the right-hand side would force it to vanish.
  // Insert only ordinary equations, never these trials.
  bool add(ll val, bool positive = false) {
    v[n] = val;
    for (int j = 0; j < n; j++)
      if (v[j]) {
        U b = 1u << (j % 32);
        if (!(live[j / 32] & b)) {
          if (positive)
            return true;
          live[j / 32] |= b;
          copy(v + j, v + n + 1, a[j] + j);
          return true;
        }
        ll p = a[j][j], q = v[j], g = 0;
        for (int k = j + 1; k <= n; k++) {
          __int128 z = (__int128)v[k] * p - (__int128)a[j][k] * q;
          if (z <= -(__int128(1) << 60) || z >= (__int128(1) << 60))
            abort();
          v[k] = ll(z);
          g = gcd(v[k], g);
        }
        if (!g)
          return !positive;
        if (g > 1)
          for (int k = j + 1; k <= n; k++)
            v[k] /= g;
      }
    return positive || !v[n];
  }
  bool test(const Row &r, U left, const int *code) {
    n = 0;
    for (int i = 0; i < 32; i++)
      for (int a = 0; a < 3; a++)
        list[i][a] = r[i] && (j0(code[i]) >> a & 1) ? n++ : -1;
    if (n > 60)
      abort();
    for (U z = left; z; z &= z - 1) {
      int i = j0(z);
      start();
      for (int t : list[i])
        if (t >= 0)
          v[t] = 1;
      if (!add(1))
        return false;
    }
    auto term = [&](int i, int a) -> int {
      int k = list[i][a];
      if (k != -1)
        v[k] += r[i] == 2 ? -1 : 1;
      return r[i] == 2;
    };
    for (int h = 0; h < 5; h++)
      for (U z = left; z;) {
        int i = j0(z);
        int d = 0;
        for (int t : H[h]) {
          d += r[i ^ t];
          z &= ~(1u << (i ^ t));
        }
        if (d == 3)
          for (int a = 0; a < 3; a++) {
            start();
            int q = 1;
            for (int t : H[h])
              q -= term(i ^ t, a);
            if (!add(q))
              return false;
          }
      }
    for (int i = 0; i < 32; i++) {
      int d = r[i] + s[i];
      for (int t : p)
        d += r[i ^ t] + s[i ^ t];
      if (d == 4) {
        start();
        int q = 1 - s[i];
        for (int a = 0; a < 3; a++)
          q -= term(i ^ p[a], a);
        if (!add(q))
          return false;
      }
    }
    for (int i = 0; i < n; i++) {
      start();
      v[i] = 1;
      if (!add(0, true))
        return false;
    }
    return true;
  }
};

// Domains are bitsets of nonempty subsets of three axes.
struct Match {
  int eq[4][4][16][256];
  int one[4][8];
  int rules[32] = {};
  Match() {
    for (int i = 0; i < 15; i++)
      rules[o[i]] |= 1;
    for (int i = 0; i < 3; i++)
      rules[p[i]] |= 2 << i;
    for (int x = 1; x <= 2; x++)
      for (int m = 0; m < 8; m++) {
        one[x][m] = 0;
        for (int a = 1; a <= 7; a++) {
          if (!p[0] && a != 1 && a != 6 && a != 7)
            continue;
          int u = x == 1 ? a : bc(a) > 1 ? 7 : 7 ^ a;
          if ((u & m) != u)
            continue;
          if (x == 2 && (a & (rules[0] >> 1)))
            continue;
          one[x][m] |= 1 << a;
        }
      }
    for (int x = 1; x <= 2; x++)
      for (int y = 1; y <= 2; y++)
        for (int r = 0; r < 16; r++) {
          int *T = eq[x][y][r];
          T[0] = 0;
          for (int a = 1; a <= 7; a++) {
            T[1 << a] = 0;
            for (int b = 1; b <= 7; b++) {
              int v = x == 1 ? a : b, w = x == 1 ? b : a;
              if ((r & 1) &&
                  (x + y > 3 || (x + y == 3 ? v != w : bc(v & w) == 1)))
                continue;
              bool ok = true;
              for (int i = 1; i <= 4; i <<= 1)
                if (r & (2 * i)) {
                  int z = v & ~i;
                  if (bc(z) == 1)
                    z ^= 7 ^ i;
                  if (x + y == 2) {
                    if (bc(z & w) == 1)
                      ok = false;
                  }
                  if (x + y == 3) {
                    if (z && z != w)
                      ok = false;
                  }
                  if (x + y == 4) {
                    if (v != w || (v & i))
                      ok = false;
                  }
                }
              if (ok)
                T[1 << a] |= 1 << b;
            }
          }
          for (int i = 2; i < 256; i += 2)
            T[i] = T[i & (i - 1)] | T[i & -i];
        }
  }
  bool all(int code[], const Row &r, U left, int lim) {
    U todo = left;
    while (todo) {
      int i = j0(todo);
      todo ^= 1u << i;
      for (U z = left & ~(1u << i); z; z &= z - 1) {
        int j = j0(z), k = rules[i ^ j];
        if (!k)
          continue;
        int t = eq[r[i]][r[j]][k][code[i]] & code[j];
        if (!t)
          return false;
        if (t != code[j]) {
          code[j] = t;
          todo |= 1u << j;
        }
      }
    }
    if (!lim)
      return true;
    int pos = -1, cost = 9;
    for (U z = left; z; z &= z - 1) {
      int j = j0(z), q = bc(code[j]);
      if (q > 1 && q < cost)
        pos = j, cost = q;
    }
    if (pos < 0) {
      int mix = 0;
      for (U z = left; z; z &= z - 1) {
        int i = j0(z), m = j0(code[i]);
        if (bc(m) > 1)
          mix |= m;
      }
      if (mix != 7 || !phaseTest(code, r, left))
        return false;
      for (int h = 0; h < 5; h++)
        for (U f = left; f;) {
          int j = j0(f);
          int d = 0;
          int y[3] = {}, w[3] = {};
          for (int a : H[h]) {
            int i = j ^ a;
            f &= ~(1u << i);
            if (!r[i])
              continue;
            int m = j0(code[i]);
            d += r[i];
            for (int k = 0; k < 3; k++) {
              int t = 1 << k;
              if ((m & t) && bc(m) > 1)
                w[k]++;
              if ((m & (7 ^ t)) == (7 ^ t))
                y[k]++;
            }
          }
          if (d == 3)
            for (int k = 0; k < 3; k++)
              if (y[k] == 1 || w[k] == 1)
                return false;
        }
      System sy;
      return sy.test(r, left, code);
    }
    for (int x = code[pos]; x; x &= x - 1) {
      int cp[32];
      copy(code, code + 32, cp);
      cp[pos] = x & -x;
      if (all(cp, r, left, lim - 1))
        return true;
    }
    return false;
  }
  bool check(const Row &r, const Row &allow, int lim = 0) {
    int code[32] = {};
    U left = 0;
    for (int i = 0; i < 32; i++) {
      if (r[i] == 3)
        return true;
      if (r[i]) {
        left |= 1u << i;
        if (!(code[i] = one[r[i]][allow[i]]))
          return false;
      }
    }
    return all(code, r, left, lim);
  }
};

struct Search {
  Match test;
  long long s1 = 0, s2 = 0;
  Row wg, cap, allow;
  array<U, 32> lines[6];
  long long n1 = 0, n2 = 0, n3 = 0, n4 = 0;
  long long stats[8] = {};
  Row r;

  Search() {
    for (int i = 0; i < 32; i++) {
      for (int h = 0; h < 5; h++) {
        U v = 0;
        for (int a : H[h])
          v |= 1u << (i ^ a);
        lines[h][i] = v;
      }
      U v = 1u << i;
      int m = 0;
      for (int k = 0; k < 3; k++) {
        int a = p[k];
        v |= 1u << (i ^ a);
        if (!s[i ^ a])
          m |= 1 << k;
      }
      lines[5][i] = v;
      allow[i] = m;
      cap[i] = min(bc(m), bc(v) - s[i]);
      wg[i] = wt[i] + 2 * int(bit(i & p[0]) || bit(i & p[1]));
    }
  }
  void pass() {
    n1++;
    Row a;
    for (int j = 0; j < 32; j++)
      a[j] = r[j] + s[j];
    for (int h = 1; h < 32; h *= 2)
      for (int j = 0; j < 32; j++)
        if (!(j & h)) {
          int x = a[j], y = a[j + h];
          a[j] = x + y;
          a[j + h] = x - y;
        }
    int cost = 0;
    for (int j = 1; j < 32; j++) {
      int t = wg[j];
      if (t == 3 && abs(a[j]) != 1)
        return;
      if (t <= 5)
        cost += (t == 3 ? 2 : 1) * a[j] * a[j];
      if (cost > 125)
        return;
    }
    n2++;
    stats[*max_element(r.begin(), r.end())]++;
    if (!test.check(r, allow))
      return;
    s1++;
    if (!test.check(r, allow, 32))
      return;
    s2++;
    if (s2 <= 3) {
      for (int t : r)
        cout << t;
      cout << " " << cost << "\n";
    }
  }
  // assign heavy sites first, then fill with ones subject to constraints
  void fill0(U rem, unsigned __int128 todo, int z) {
    if (z < 0 || bc(rem) < z)
      return;
    if (z == 0) {
      if (!todo)
        pass();
      return;
    }
    if (!todo) {
      for (U x = rem; bc(x) >= z; x &= x - 1) {
        int i = j0(x);
        r[i] = 0;
        fill0(x & (x - 1), 0, z - 1);
        r[i] = 1;
      }
      return;
    }
    int k = uint64_t(todo) ? __builtin_ctzll(todo)
                           : 64 + __builtin_ctzll(todo >> 64);
    for (U v = rem & cl[k]; v; v &= v - 1) {
      int j = j0(v);
      rem ^= 1u << j;
      r[j] = 0;
      fill0(rem, todo & ~hit[j], z - 1);
      r[j] = 1;
    }
  }
  using Q = unsigned __int128;
  Q hit[32];
  U cl[128];
  void fill1(U avail, int z) {
    if (z < 0 || z > bc(avail))
      return;
    n3++;
    int l = 0;
    for (int h = 0; h < 6; h++)
      for (U t = avail; t;) {
        int j = j0(t);
        U x = lines[h][j];
        t &= ~x;
        int d = h < 5 ? -3 : -bc(x);
        for (U f = x; f; f &= f - 1) {
          int k = j0(f);
          d += r[k] + (h == 5 ? s[k] : 0);
        }
        if (d <= 0)
          continue;
        U a = x & avail;
        if (d > bc(a))
          return;
        if (l + bc(a) > 127)
          abort();
        if (d == 1)
          cl[l++] = a;
        else if (d == 2) {
          for (U v = a; v; v &= v - 1)
            cl[l++] = a ^ (v & -v);
        } else
          abort();
      }
    sort(cl, cl + l, [](U x, U y) { return bc(x) < bc(y); });
    fill(hit, hit + 32, 0);
    for (int i = 0; i < l; i++)
      for (U x = cl[i]; x; x &= x - 1)
        hit[j0(x)] |= Q(1) << i;
    fill0(avail, (Q(1) << l) - 1, z);
  }
  void go(U todo, U heavy, U zeros, int z) {
    if (z > 32 - bc(heavy))
      return;
    n4++;
    for (U x = zeros; x; x &= x - 1)
      r[j0(x)] = 0;
    fill1(~(heavy | zeros), z - bc(zeros));
    for (U x = zeros; x; x &= x - 1)
      r[j0(x)] = 1;
    for (U x = todo; x; x &= x - 1) {
      int j = j0(x);
      U v = 1u << j;
      int maxval = cap[j];
      U nz = zeros;
      for (int h = 0; h < 6; h++) {
        U y = lines[h][j];
        int c = h < 5 ? 3 : bc(y);
        if (h == 5)
          for (U a = y; a; a &= a - 1)
            c -= s[j0(a)];
        for (U a = y & heavy; a; a &= a - 1)
          c -= r[j0(a)];
        maxval = min(maxval, c);
      }
      for (int val = 2; val <= maxval; val++) {
        r[j] = val;
        for (int h = 0; h < 6; h++) {
          U y = lines[h][j];
          int c = h < 5 ? 3 : bc(y);
          if (h == 5)
            for (U a = y; a; a &= a - 1)
              c -= s[j0(a)];
          for (U a = y & heavy; a; a &= a - 1)
            c -= r[j0(a)];
          if (c == val)
            nz |= y & ~(heavy | v);
        }
        go((x & (x - 1)) & ~nz, heavy | v, nz, z + val - 1);
      }
      r[j] = 1;
    }
  }
  void run() {
    U zeros = 0, can = 0;
    r.fill(1);
    for (int i = 0; i < 32; i++) {
      if (!cap[i])
        zeros |= 1u << i;
      if (cap[i] >= 2)
        can |= 1u << i;
    }
    go(can, 0, zeros, 32 - target);
  }
};

int main() {
  for (int i = 0, j; i < 6; i++) {
    if (!(cin >> j) || j < 0 || j >= 32 || s[j])
      return 2;
    s[j] = 1;
  }
  for (int i = 0; i < 15; i++) {
    if (!(cin >> o[i]) || o[i] <= 0 || o[i] >= 32)
      return 2;
    H[i / 3][i % 3 + 1] = o[i];
  }
  for (int &x : wt)
    if (!(cin >> x) || x < 0 || x > 5)
      return 2;
  for (int &x : dual5)
    if (!(cin >> x) || x < 0 || x >= 32)
      return 2;
  int size;
  if (!(cin >> size) || (size != 11 && size != 187))
    return 2;
  long long totals[4] = {};
  for (int i = 0; i < size; i++) {
    if (!(cin >> p[0] >> p[1] >> p[2]) || p[0] < 0 || p[2] >= 32 ||
        p[0] > p[1] || p[1] > p[2] || (p[0] ^ p[1] ^ p[2]))
      return 2;
    Search f;
    f.run();
    cout << "shifts " << p[0] << " " << p[1] << " " << p[2] << "  ranks "
         << f.n1 << "  weight test " << f.n2 << "  supports " << f.s1
         << "  remaining " << f.s2 << endl;
    totals[0] += f.n1;
    totals[1] += f.n2;
    totals[2] += f.s1;
    totals[3] += f.s2;
  }
  string extra;
  if (cin >> extra)
    return 2;
  if (totals[3])
    return 1;
  cout << "Totals";
  for (auto t : totals)
    cout << " " << t;
  cout << ". All " << size << " cases excluded." << endl;
}
