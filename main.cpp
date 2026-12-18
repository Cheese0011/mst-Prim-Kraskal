#include <iostream>
#include <vector>
#include <queue>
#include <random>
#include <iomanip>
#include <algorithm>
#include <chrono>
#include <numeric>
#include <fstream>
#include <string>
#include <unordered_set>
#include <limits>
#include <sstream>

using Clock = std::chrono::high_resolution_clock;

template <typename F>
double time_it(F&& f) {
    auto t0 = Clock::now();
    f();
    auto t1 = Clock::now();
    return std::chrono::duration<double>(t1 - t0).count();
}

// ==================== RNG ====================
std::mt19937 gen(42);
std::uniform_int_distribution<int> weight_rd(1, 30);

// ==================== Graph ====================
struct Edge { int v; int u; int weight; };

struct Graph {
    int n = 0;
    std::vector<Edge> edges;                 // список рёбер
    std::vector<std::vector<int>> matrix;    // матрица смежности (0 = нет ребра)
};

// ==================== Генераторы ====================
Graph generate_graph_bernoulli(int n, double density) {
    Graph g;
    g.n = n;
    g.matrix.assign(n, std::vector<int>(n, 0));
    std::bernoulli_distribution has_edge(density);
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            if (has_edge(gen)) {
                int w = weight_rd(gen);
                g.edges.push_back({ i, j, w });
                g.matrix[i][j] = g.matrix[j][i] = w;
            }
    return g;
}

Graph generate_graph_exact(int n, int m) {
    Graph g;
    g.n = n;
    g.matrix.assign(n, std::vector<int>(n, 0));
    long long total_pairs = (long long)n * (n - 1) / 2;
    if (m > total_pairs) m = (int)total_pairs;

    std::unordered_set<long long> seen;
    seen.reserve(m * 2);
    std::uniform_int_distribution<int> vd(0, n - 1);
    while ((int)seen.size() < m) {
        int a = vd(gen), b = vd(gen);
        if (a == b) continue;
        if (a > b) std::swap(a, b);
        long long key = (long long)a * n + b;
        if (seen.insert(key).second) {
            int w = weight_rd(gen);
            g.edges.push_back({ a, b, w });
            g.matrix[a][b] = g.matrix[b][a] = w;
        }
    }
    return g;
}

// ==================== Прим (куча) ====================
struct HeapEdge {
    int weight, from, to;
    bool operator<(const HeapEdge& o) const { return weight > o.weight; }
};

int prim_mst(const Graph& g, int start = 0) {
    int n = g.n;
    std::vector<std::vector<std::pair<int, int>>> adj(n);
    for (const auto& e : g.edges) {
        adj[e.v].push_back({ e.u, e.weight });
        adj[e.u].push_back({ e.v, e.weight });
    }
    std::vector<bool> in_tree(n, false);
    std::priority_queue<HeapEdge> pq;
    pq.push({ 0, -1, start });

    int total = 0, cnt = 0;
    while (!pq.empty() && cnt < n) {
        auto cur = pq.top(); pq.pop();
        if (in_tree[cur.to]) continue;
        in_tree[cur.to] = true;
        total += cur.weight;
        cnt++;
        for (auto [v, w] : adj[cur.to])
            if (!in_tree[v]) pq.push({ w, cur.to, v });
    }
    return total;
}

// ==================== Прим (матрица, O(n^2)) ====================
int prim_mst_matrix(const Graph& g, int start = 0) {
    const int INF = std::numeric_limits<int>::max();
    int n = g.n;

    std::vector<bool> in_tree(n, false);
    std::vector<int> key(n, INF);
    std::vector<int> parent(n, -1);

    key[start] = 0;

    int total = 0;
    for (int iter = 0; iter < n; iter++) {
        int u = -1;
        for (int v = 0; v < n; v++) {
            if (!in_tree[v] && (u == -1 || key[v] < key[u]))
                u = v;
        }
        if (u == -1 || key[u] == INF) break;

        in_tree[u] = true;
        total += key[u];

        for (int v = 0; v < n; v++) {
            int w = g.matrix[u][v];
            if (w != 0 && !in_tree[v] && w < key[v]) {
                key[v] = w;
                parent[v] = u;
            }
        }
    }
    return total;
}

// ==================== DSU ====================
struct DSU {
    std::vector<int> parent, rank;
    DSU(int n) : parent(n), rank(n, 0) {
        std::iota(parent.begin(), parent.end(), 0);
    }
    int find(int x) {
        if (parent[x] != x) parent[x] = find(parent[x]);
        return parent[x];
    }
    bool unite(int a, int b) {
        a = find(a); b = find(b);
        if (a == b) return false;
        if (rank[a] < rank[b]) std::swap(a, b);
        parent[b] = a;
        if (rank[a] == rank[b]) rank[a]++;
        return true;
    }
};

// ==================== Краскал ====================
struct KruskalResult {
    int total_weight;
    int edges_scanned;
};

KruskalResult kruskal_mst(const Graph& g) {
    int n = g.n;
    std::vector<Edge> sorted = g.edges;
    std::sort(sorted.begin(), sorted.end(),
        [](const Edge& a, const Edge& b) { return a.weight < b.weight; });

    DSU dsu(n);
    int total = 0, scanned = 0, added = 0;
    for (const auto& e : sorted) {
        scanned++;
        if (dsu.unite(e.v, e.u)) {
            total += e.weight;
            added++;
            if (added == n - 1) break;
        }
    }
    return { total, scanned };
}

// ==================== Проверка связности ====================
bool is_connected(const Graph& g) {
    int n = g.n;
    if (n <= 1) return true;
    std::vector<std::vector<int>> adj(n);
    for (const auto& e : g.edges) {
        adj[e.v].push_back(e.u);
        adj[e.u].push_back(e.v);
    }
    std::vector<bool> vis(n, false);
    std::queue<int> q;
    q.push(0); vis[0] = true;
    int cnt = 0;
    while (!q.empty()) {
        int u = q.front(); q.pop(); cnt++;
        for (int v : adj[u]) if (!vis[v]) { vis[v] = true; q.push(v); }
    }
    return cnt == n;
}

// ==================== CSV ====================
std::string fmt(double v, int prec = 2) {
    std::ostringstream ss;
    ss << std::fixed << std::setprecision(prec) << v;
    std::string s = ss.str();
    std::replace(s.begin(), s.end(), '.', ',');
    return s;
}

// ==================== Экспериментальные серии ====================

// Серия 1: разреженные, m = 4n
void experiment_sparse(std::ofstream& csv) {
    std::vector<int> sizes = { 100, 200, 500, 1000, 2000, 5000, 10000 };
    int repeats = 100;

    csv << "sep=;\n";
    csv << "n;Prim_us;Prim_matrix_us;Kruskal_us;Kruskal_scanned_percent\n";

    std::cout << std::setw(8) << "n"
        << std::setw(14) << "Prim(heap)"
        << std::setw(16) << "Prim(matrix)"
        << std::setw(14) << "Kruskal"
        << std::setw(20) << "Kruskal scanned %\n";

    for (int n : sizes) {
        int m = 4 * n;
        double t_prim = 0, t_prim_m = 0, t_krus = 0, scan = 0;
        int used = 0;

        for (int r = 0; r < repeats; r++) {
            Graph g = generate_graph_exact(n, m);
            if (!is_connected(g)) { r--; continue; }

            long long sink = 0;

            t_prim += time_it([&] { sink += prim_mst(g); });
            t_prim_m += time_it([&] { sink += prim_mst_matrix(g); });

            KruskalResult kr;
            t_krus += time_it([&] { kr = kruskal_mst(g); });
            sink += kr.total_weight;
            scan += 100.0 * kr.edges_scanned / (int)g.edges.size();

            if (sink == -1) std::cout << "!";
            used++;
        }

        double up = t_prim / used * 1e6;
        double upm = t_prim_m / used * 1e6;
        double uk = t_krus / used * 1e6;
        double sp = scan / used;

        std::cout << std::setw(8) << n
            << std::setw(14) << fmt(up)
            << std::setw(16) << fmt(upm)
            << std::setw(14) << fmt(uk)
            << std::setw(20) << fmt(sp) << "\n";

        csv << n << ";" << fmt(up) << ";" << fmt(upm) << ";"
            << fmt(uk) << ";" << fmt(sp) << "\n";
        csv.flush();
    }
}

// Серия 2: плотные, density = 0.5
void experiment_dense(std::ofstream& csv) {
    std::vector<int> sizes = { 50, 100, 200, 500, 1000, 2000 };
    double density = 0.5;
    int repeats = 100;

    csv << "sep=;\n";
    csv << "n;Prim_us;Prim_matrix_us;Kruskal_us;Kruskal_scanned_percent\n";

    std::cout << std::setw(8) << "n"
        << std::setw(14) << "Prim(heap)"
        << std::setw(16) << "Prim(matrix)"
        << std::setw(14) << "Kruskal"
        << std::setw(20) << "Kruskal scanned %\n";

    for (int n : sizes) {
        double t_prim = 0, t_prim_m = 0, t_krus = 0, scan = 0;
        int used = 0;

        for (int r = 0; r < repeats; r++) {
            Graph g = generate_graph_bernoulli(n, density);
            if (!is_connected(g)) { r--; continue; }

            long long sink = 0;

            t_prim += time_it([&] { sink += prim_mst(g); });
            t_prim_m += time_it([&] { sink += prim_mst_matrix(g); });

            KruskalResult kr;
            t_krus += time_it([&] { kr = kruskal_mst(g); });
            sink += kr.total_weight;
            scan += 100.0 * kr.edges_scanned / (int)g.edges.size();

            if (sink == -1) std::cout << "!";
            used++;
        }

        double up = t_prim / used * 1e6;
        double upm = t_prim_m / used * 1e6;
        double uk = t_krus / used * 1e6;
        double sp = scan / used;

        std::cout << std::setw(8) << n
            << std::setw(14) << fmt(up)
            << std::setw(16) << fmt(upm)
            << std::setw(14) << fmt(uk)
            << std::setw(20) << fmt(sp) << "\n";

        csv << n << ";" << fmt(up) << ";" << fmt(upm) << ";"
            << fmt(uk) << ";" << fmt(sp) << "\n";
        csv.flush();
    }
}

// Серия 3: n = 1000, разная плотность
void experiment_density(std::ofstream& csv) {
    int n = 1000;
    std::vector<double> densities = { 0.01, 0.02, 0.05, 0.10,
                                      0.20, 0.40, 0.60, 0.80, 1.00 };
    int repeats = 100;

    csv << "sep=;\n";
    csv << "density_percent;Prim_us;Prim_matrix_us;Kruskal_us;Kruskal_scanned_percent\n";

    std::cout << std::setw(10) << "density"
        << std::setw(14) << "Prim(heap)"
        << std::setw(16) << "Prim(matrix)"
        << std::setw(14) << "Kruskal"
        << std::setw(20) << "Kruskal scanned %\n";

    for (double density : densities) {
        double t_prim = 0, t_prim_m = 0, t_krus = 0, scan = 0;
        int used = 0;

        for (int r = 0; r < repeats; r++) {
            Graph g = generate_graph_bernoulli(n, density);
            if (g.edges.empty() || !is_connected(g)) { r--; continue; }

            long long sink = 0;

            t_prim += time_it([&] { sink += prim_mst(g); });
            t_prim_m += time_it([&] { sink += prim_mst_matrix(g); });

            KruskalResult kr;
            t_krus += time_it([&] { kr = kruskal_mst(g); });
            sink += kr.total_weight;
            scan += 100.0 * kr.edges_scanned / (int)g.edges.size();

            if (sink == -1) std::cout << "!";
            used++;
        }

        double up = t_prim / used * 1e6;
        double upm = t_prim_m / used * 1e6;
        double uk = t_krus / used * 1e6;
        double sp = scan / used;

        std::cout << std::setw(10) << fmt(density * 100, 1) << "%"
            << std::setw(14) << fmt(up)
            << std::setw(16) << fmt(upm)
            << std::setw(14) << fmt(uk)
            << std::setw(20) << fmt(sp) << "\n";

        csv << fmt(density * 100, 1) << ";"
            << fmt(up) << ";" << fmt(upm) << ";"
            << fmt(uk) << ";" << fmt(sp) << "\n";
        csv.flush();
    }
}

// ==================== main ====================
int main() {
    setlocale(LC_ALL, "Russian");

    // ---- Контрольный пример A–F ----
    Graph example;
    example.n = 6;
    example.edges = {
        {0,1,4},{0,2,2},{1,2,1},{1,3,5},{2,3,8},
        {2,4,10},{3,4,2},{3,5,6},{4,5,3}
    };
    example.matrix.assign(6, std::vector<int>(6, 0));
    for (const auto& e : example.edges)
        example.matrix[e.v][e.u] = example.matrix[e.u][e.v] = e.weight;

    std::cout << "Контрольный пример A–F:\n";
    std::cout << "  Прим (куча):    " << prim_mst(example) << "\n";
    std::cout << "  Прим (матрица): " << prim_mst_matrix(example) << "\n";
    std::cout << "  Краскал:        " << kruskal_mst(example).total_weight << "\n";
    std::cout << "  Ожидается: 13\n\n";

    {
        std::ofstream csv("table1_sparse.csv");
        std::cout << "=== Таблица 1.1: разреженные, m = 4n ===\n";
        experiment_sparse(csv);
    }
    {
        std::ofstream csv("table2_dense.csv");
        std::cout << "\n=== Таблица 1.2: плотные, density = 0.5 ===\n";
        experiment_dense(csv);
    }
    {
        std::ofstream csv("table3_density.csv");
        std::cout << "\n=== Таблица 1.3: n = 1000, разная плотность ===\n";
        experiment_density(csv);
    }

    std::cout << "\nCSV-файлы: table1_sparse.csv, table2_dense.csv, table3_density.csv\n";
    return 0;
}
