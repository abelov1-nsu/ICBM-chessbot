#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cctype>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <mutex>
#include <sstream>
#include <string>
#include <thread>
#include <unordered_map>
#include <vector>

using namespace std;
using Clock = chrono::steady_clock;

enum { EMPTY = 0, PAWN = 1, KNIGHT = 2, BISHOP = 3, ROOK = 4, QUEEN = 5, KING = 6 };
enum { WK = 1, WQ = 2, BK = 4, BQ = 8 };
enum { ENPASSANT = 1, CASTLE = 2, DOUBLE_PUSH = 4 };
constexpr int INF = 32000, MATE = 30000;
constexpr int KNIGHT_DIR[8] = { 33,31,18,14,-14,-18,-31,-33 };
constexpr int KING_DIR[8] = { 1,-1,16,-16,15,17,-15,-17 };
constexpr int BISHOP_DIR[4] = { 15,17,-15,-17 };
constexpr int ROOK_DIR[4] = { 1,-1,16,-16 };
constexpr int PIECE_VALUE[7] = { 0,100,320,335,500,950,20000 };

struct Move { int from = -1, to = -1, promo = 0, flags = 0; };
static bool sameMove(const Move& a, const Move& b)
{
    return a.from == b.from && a.to == b.to && a.promo == b.promo;
}
static string sqName(int s)
{
    string x = "a1";x[0] = char('a' + (s & 7));x[1] = char('1' + (s >> 4));return x;
}
static int parseSq(const string& s)
{
    if (s.size() != 2 || s[0] < 'a' || s[0]>'h' || s[1] < '1' || s[1]>'8')return -1;
    return (s[1] - '1') * 16 + s[0] - 'a';
}
static char promoChar(int p)
{ return p == QUEEN ? 'q' : p == ROOK ? 'r' : p == BISHOP ? 'b' : 'n';
}
static string moveUci(const Move& m)
{
    if (m.from < 0)return "0000";string s = sqName(m.from) + sqName(m.to);if (m.promo)s += promoChar(m.promo);return s;
}

struct Position {
    array<int, 128> b{};
    int side = 1, castle = WK | WQ | BK | BQ, ep = -1, half = 0, full = 1;
    Position() { setStart(); }

    void setStart() {
        b.fill(0);const int back[8] = { ROOK,KNIGHT,BISHOP,QUEEN,KING,BISHOP,KNIGHT,ROOK };
        for (int f = 0;f < 8;f++) { b[f] = back[f];b[16 + f] = PAWN;b[96 + f] = -PAWN;b[112 + f] = -back[f]; }
        side = 1;castle = 15;ep = -1;half = 0;full = 1;
    }

    bool setFen(const string& fen) {
        istringstream in(fen);string board, stm, cs, eps;int hm = 0, fm = 1;
        if (!(in >> board >> stm >> cs >> eps))return false;
        in >> hm >> fm;
        array<int, 128> next{};int r = 7, f = 0;
        for (char c : board) {
            if (c == '/') { if (f != 8 || r == 0)return false;--r;f = 0; }
            else if (c >= '1' && c <= '8') { f += c - '0';if (f > 8)return false; }
            else {
                int p = 0;switch (char(tolower((unsigned char)c))) { case'p':p = PAWN;break;case'n':p = KNIGHT;break;case'b':p = BISHOP;break;case'r':p = ROOK;break;case'q':p = QUEEN;break;case'k':p = KING;break;default:return false; }
                                                                            if (r < 0 || f >= 8)return false;
                                                                            next[r * 16 + f] = (isupper((unsigned char)c) ? p : -p);++f;
            }
        }
        if (r != 0 || f != 8 || (stm != "w" && stm != "b"))return false;
        b = next;side = stm == "w" ? 1 : -1;castle = 0;
        if (cs != "-") { if (cs.find('K') != string::npos)castle |= WK;if (cs.find('Q') != string::npos)castle |= WQ;if (cs.find('k') != string::npos)castle |= BK;if (cs.find('q') != string::npos)castle |= BQ; }
        ep = eps == "-" ? -1 : parseSq(eps);if (ep >= 0 && (ep & 0x88))return false;
        half = max(0, hm);full = max(1, fm);return true;
    }
    int kingSquare(int color)const { for (int s = 0;s < 128;s++) { if (s & 0x88) { s += 7;continue; }if (b[s] == color * KING)return s; }return -1; }
    bool attacked(int sq, int by)const {
        int p1 = sq - by * 15, p2 = sq - by * 17;
        if (!(p1 & 0x88) && b[p1] == by * PAWN)return true;
        if (!(p2 & 0x88) && b[p2] == by * PAWN)return true;
        for (int d : KNIGHT_DIR) { int t = sq + d;if (!(t & 0x88) && b[t] == by * KNIGHT)return true; }
        for (int d : KING_DIR) { int t = sq + d;if (!(t & 0x88) && b[t] == by * KING)return true; }
        for (int d : BISHOP_DIR) { int t = sq + d;while (!(t & 0x88)) { int x = b[t];if (x) { if ((x > 0 ? 1 : -1) == by && (abs(x) == BISHOP || abs(x) == QUEEN))return true;break; }t += d; } }
        for (int d : ROOK_DIR) { int t = sq + d;while (!(t & 0x88)) { int x = b[t];if (x) { if ((x > 0 ? 1 : -1) == by && (abs(x) == ROOK || abs(x) == QUEEN))return true;break; }t += d; } }
        return false;
    }
    bool inCheck(int color)const { int k = kingSquare(color);return k < 0 || attacked(k, -color); }

    void make(const Move& m) {
        int p = b[m.from], target = b[m.to], color = p > 0 ? 1 : -1;
        b[m.to] = p;b[m.from] = 0;
        if (m.flags & ENPASSANT)b[m.to - color * 16] = 0;
        if (m.promo)b[m.to] = color * m.promo;
        if (m.flags & CASTLE) { int rf = m.to > m.from ? m.from + 3 : m.from - 4;int rt = m.to > m.from ? m.from + 1 : m.from - 1;b[rt] = b[rf];b[rf] = 0; }
        if (abs(p) == KING)castle &= color == 1 ? ~(WK | WQ) : ~(BK | BQ);
        // Rights disappear when a rook leaves its home square or is captured there.
        if (m.from == 0 || m.to == 0)castle &= ~WQ;
        if (m.from == 7 || m.to == 7)castle &= ~WK;
        if (m.from == 112 || m.to == 112)castle &= ~BQ;
        if (m.from == 119 || m.to == 119)castle &= ~BK;
        ep = (m.flags & DOUBLE_PUSH) ? m.from + color * 16 : -1;
        half = (abs(p) == PAWN || target || (m.flags & ENPASSANT)) ? 0 : half + 1;
        if (color == -1)++full;
        side = -side;
    }
    void pseudo(vector<Move>& out)const {
        out.clear();auto add = [&](int f, int t, int promo = 0, int flags = 0) {out.push_back({ f,t,promo,flags });};
        for (int s = 0;s < 128;s++) {
            if (s & 0x88) { s += 7;continue; }int p = b[s];if (!p || (p > 0 ? 1 : -1) != side)continue;int type = abs(p);
            if (type == PAWN) {
                int step = side * 16, one = s + step, last = side == 1 ? 7 : 0;
                if (!(one & 0x88) && !b[one]) {
                    if ((one >> 4) == last) { for (int pr : {QUEEN, ROOK, BISHOP, KNIGHT})add(s, one, pr); }
                    else { add(s, one);int two = s + 2 * step;if ((s >> 4) == (side == 1 ? 1 : 6) && !b[two])add(s, two, 0, DOUBLE_PUSH); }
                }
                for (int df : {-1, 1}) { int t = s + step + df;if (t & 0x88)continue;if (b[t] && (b[t] > 0 ? 1 : -1) == -side) { if ((t >> 4) == last) { for (int pr : {QUEEN, ROOK, BISHOP, KNIGHT})add(s, t, pr); } else add(s, t); } else if (t == ep)add(s, t, 0, ENPASSANT); }
            }
            else if (type == KNIGHT) { for (int d : KNIGHT_DIR) { int t = s + d;if (!(t & 0x88) && (!b[t] || (b[t] > 0 ? 1 : -1) != side))add(s, t); } }
            else if (type == KING) {
                for (int d : KING_DIR) { int t = s + d;if (!(t & 0x88) && (!b[t] || (b[t] > 0 ? 1 : -1) != side))add(s, t); }
                if (side == 1 && s == 4 && !inCheck(1)) {
                    if ((castle & WK) && b[7] == ROOK && !b[5] && !b[6] && !attacked(5, -1) && !attacked(6, -1))add(4, 6, 0, CASTLE);
                    if ((castle & WQ) && b[0] == ROOK && !b[1] && !b[2] && !b[3] && !attacked(3, -1) && !attacked(2, -1))add(4, 2, 0, CASTLE);
                }
                if (side == -1 && s == 116 && !inCheck(-1)) {
                    if ((castle & BK) && b[119] == -ROOK && !b[117] && !b[118] && !attacked(117, 1) && !attacked(118, 1))add(116, 118, 0, CASTLE);
                    if ((castle & BQ) && b[112] == -ROOK && !b[113] && !b[114] && !b[115] && !attacked(115, 1) && !attacked(114, 1))add(116, 114, 0, CASTLE);
                }
            }
            else {
                const int* dirs = type == BISHOP ? BISHOP_DIR : (type == ROOK ? ROOK_DIR : KING_DIR);int n = type == QUEEN ? 8 : 4;
                for (int i = 0;i < n;i++) { int d = type == QUEEN ? KING_DIR[i] : dirs[i], t = s + d;while (!(t & 0x88)) { if (!b[t])add(s, t);else { if ((b[t] > 0 ? 1 : -1) != side)add(s, t);break; }t += d; } }
            }
        }
    }
    vector<Move> legal()const { vector<Move>ps, ls;pseudo(ps);for (const Move& m : ps) { Position q = *this;q.make(m);if (!q.inCheck(side))ls.push_back(m); }return ls; }

    uint64_t hash()const {
        uint64_t h = 1469598103934665603ULL;auto mix = [&](uint64_t x) {h ^= x;h *= 1099511628211ULL;};
        for (int s = 0;s < 128;s++) { if (s & 0x88) { s += 7;continue; }mix((uint64_t)(b[s] + 7) * 1315423911ULL + (uint64_t)s); }
        mix(side + 2);mix(castle);mix(ep + 2);return h;
    }
};


struct ScorePair {
    int mg = 0;
    int eg = 0;
};

constexpr int MAX_PHASE = 24;

// Returns separate middlegame and endgame positional scores.
// Rank is always measured from the piece's own perspective.
static ScorePair pieceSquare(int type, int sq, int color) {
    int f = sq & 7;
    int r = sq >> 4;

    if (color < 0)
        r = 7 - r;

    const int center =
        7 - (abs(2 * f - 7) + abs(2 * r - 7)) / 2;

    switch (type) {
    case PAWN:
        return {
            r * 7 + center * 2,
            r * 12 + center * 3
        };

    case KNIGHT:
        return {
            center * 8 - 20,
            center * 6 - 12
        };

    case BISHOP:
        return {
            center * 4,
            center * 5
        };

    case ROOK:
        return {
            r == 6 ? 18 : 0,
            (r == 6 ? 24 : 0) + r * 2
        };

    case QUEEN:
        return {
            center * 2,
            center * 4
        };

    case KING:
        return {
            r < 2 ? -center * 3 : center * 3,
            center * 10 + r * 2
        };
    }

    return {};
}

static int evaluate(const Position& p) {
    int mgScore = 0;
    int egScore = 0;
    int phase = 0;

    int kingSq[2] = {
        p.kingSquare(1),
        p.kingSquare(-1)
    };

    // Material, positional scores and game phase.
    for (int s = 0; s < 128; ++s) {
        if (s & 0x88) {
            s += 7;
            continue;
        }

        int x = p.b[s];
        if (!x)
            continue;

        int color = x > 0 ? 1 : -1;
        int type = abs(x);

        ScorePair positional = pieceSquare(type, s, color);

        int material = PIECE_VALUE[type];

        mgScore += color * (material + positional.mg);
        egScore += color * (material + positional.eg);

        switch (type) {
        case KNIGHT:
        case BISHOP:
            phase += 1;
            break;

        case ROOK:
            phase += 2;
            break;

        case QUEEN:
            phase += 4;
            break;
        }
    }

    // Promotions can make the theoretical phase exceed 24.
    phase = min(MAX_PHASE, phase);

    // King safety and castling potential.
    for (int ci = 0; ci < 2; ++ci) {
        int color = ci == 0 ? 1 : -1;
        int king = kingSq[ci];

        if (king < 0)
            continue;

        int file = king & 7;

        int shelter = 0;

        for (int df = -1; df <= 1; ++df) {
            int ff = file + df;

            if (ff < 0 || ff > 7)
                continue;

            int ps = king + color * 16 + df;

            if (!(ps & 0x88) &&
                p.b[ps] == color * PAWN) {
                ++shelter;
            }
        }

        int exposedSquares = 0;

        for (int d : KING_DIR) {
            int target = king + d;

            if (!(target & 0x88) &&
                p.attacked(target, -color)) {
                ++exposedSquares;
            }
        }

        // Shelter and king exposure matter primarily in the middlegame.
        mgScore += color * (
            shelter * 13 -
            min(exposedSquares, 6) * 9
            );

        bool canCastle =
            color == 1
            ? (p.castle & (WK | WQ))
            : (p.castle & (BK | BQ));

        if (canCastle)
            mgScore += color * 18;
    }

    // Penalize loose pieces in both phases.
    for (int s = 0; s < 128; ++s) {
        if (s & 0x88) {
            s += 7;
            continue;
        }

        int x = p.b[s];

        if (!x ||
            abs(x) == KING ||
            abs(x) == PAWN) {
            continue;
        }

        int color = x > 0 ? 1 : -1;
        int type = abs(x);

        bool isAttacked = p.attacked(s, -color);
        bool isDefended = p.attacked(s, color);

        if (isAttacked && !isDefended) {
            int penalty =
                type == QUEEN ? 34 :
                type == ROOK ? 27 : 19;

            mgScore -= color * penalty;
            egScore -= color * penalty;
        }
        else if (isAttacked && isDefended) {
            mgScore -= color * 5;
            egScore -= color * 5;
        }
    }

    // Tapered evaluation.
    int score =
        (mgScore * phase +
            egScore * (MAX_PHASE - phase))
        / MAX_PHASE;

    // Return score from the side-to-move perspective.
    return score * p.side;
}


struct TTEntry { uint64_t key = 0;Move best{};int score = 0, depth = -1, flag = 0; };
struct Searcher {
    atomic<bool>& stop;Clock::time_point hardDeadline, softDeadline;bool timed = false;uint64_t nodes = 0;
    unordered_map<uint64_t, TTEntry>tt;vector<uint64_t>path;
    int history[2][128][128]{};Move killers[128][2]{};
    explicit Searcher(atomic<bool>& s) :stop(s) { tt.reserve(1 << 18); }
    
    bool outOfTime()
    {
        if (stop.load())return true;
        if (timed && ((nodes & 1023) == 0) && Clock::now() >= hardDeadline)
        { 
            stop = true;return true;
        }
        return false;
    }
    bool repeated(uint64_t h)const { int count = 0;for (uint64_t x : path)if (x == h && ++count >= 3)return true;return false; }
    
    int moveScore(const Position& p, const Move& m, const Move& ttMove, int ply)const {
        if (sameMove(m, ttMove))return 20000000;
        int victim = (m.flags & ENPASSANT) ? PAWN : abs(p.b[m.to]);
        if (victim)return 1000000 + victim * 16 - abs(p.b[m.from]);
        if (m.promo)return 900000 + PIECE_VALUE[m.promo];
        if (ply < 128) { if (sameMove(m, killers[ply][0]))return 800000;if (sameMove(m, killers[ply][1]))return 790000; }
        return history[p.side == 1 ? 0 : 1][m.from][m.to];
    }

    int qsearch(Position& p, int alpha, int beta, int ply) {
        if (outOfTime())return 0;
        ++nodes;if (p.half >= 100 || repeated(p.hash()))return 0;
        bool check = p.inCheck(p.side);int stand = check ? -INF : evaluate(p);
        if (!check) { if (stand >= beta)return beta;if (stand > alpha)alpha = stand; }
        vector<Move>moves;p.pseudo(moves);stable_sort(moves.begin(), moves.end(), [&](const Move& a, const Move& b) {return moveScore(p, a, Move{}, ply) > moveScore(p, b, Move{}, ply);});
        bool any = false;for (const Move& m : moves) { if (!check && !p.b[m.to] && !(m.flags & ENPASSANT) && !m.promo)continue;Position q = p;q.make(m);if (q.inCheck(p.side))continue;any = true;path.push_back(q.hash());int v = -qsearch(q, -beta, -alpha, ply + 1);path.pop_back();if (stop)return 0;if (v >= beta)return beta;if (v > alpha)alpha = v; }
        if (check && !any)return -MATE + ply;
        return alpha;
    }

    int search(Position& p, int depth, int alpha, int beta, int ply) {
        if (outOfTime()) return 0;
        if (depth <= 0) return qsearch(p, alpha, beta, ply);

        ++nodes;

        if (p.half >= 100 || repeated(p.hash()))
            return 0;

        bool check = p.inCheck(p.side);

        // Avoid allowing checking sequences to extend the search indefinitely.
        if (check && ply < 32)
            ++depth;

        int originalAlpha = alpha;
        uint64_t key = p.hash();

        Move ttMove{};
        auto it = tt.find(key);

        if (it != tt.end() && it->second.key == key) {
            ttMove = it->second.best;

            if (it->second.depth >= depth) {
                int v = it->second.score;

                // Convert mate scores from TT-relative to current ply.
                if (v > MATE - 1000)
                    v -= ply;
                else if (v < -MATE + 1000)
                    v += ply;

                if (it->second.flag == 0)
                    return v;

                if (it->second.flag == 1 && v <= alpha)
                    return alpha;

                if (it->second.flag == 2 && v >= beta)
                    return beta;
            }
        }

        vector<Move> moves = p.legal();

        if (moves.empty())
            return check ? -MATE + ply : 0;

        stable_sort(
            moves.begin(),
            moves.end(),
            [&](const Move& a, const Move& b) {
                return moveScore(p, a, ttMove, ply) >
                    moveScore(p, b, ttMove, ply);
            }
        );

        int best = -INF;
        Move bestMove = moves[0];

        int moveIndex = 0;
        bool firstMove = true;

        for (const Move& m : moves) {
            Position q = p;
            q.make(m);

            bool quiet =
                !p.b[m.to] &&
                !(m.flags & ENPASSANT) &&
                !m.promo;

            // q.side is the opponent after making the move.
            bool givesCheck = q.inCheck(q.side);

            path.push_back(q.hash());

            int childDepth = depth - 1;
            int v;

            if (firstMove) {
                // First move gets the full window.
                v = -search(
                    q,
                    childDepth,
                    -beta,
                    -alpha,
                    ply + 1
                );

                firstMove = false;
            }
            else {
                int reduction = 0;

                // Conservative Late Move Reductions.
                if (
                    depth >= 3 &&
                    moveIndex >= 4 &&
                    quiet &&
                    !check &&
                    !givesCheck &&
                    !sameMove(m, ttMove) &&
                    (ply >= 128 ||
                        (!sameMove(m, killers[ply][0]) &&
                         !sameMove(m, killers[ply][1])))
                    ) {
                    reduction = 1;

                    if (depth >= 6 && moveIndex >= 10)
                        reduction = 2;
                }

                // PVS: initially search with a null window.
                v = -search(
                    q,
                    childDepth - reduction,
                    -alpha - 1,
                    -alpha,
                    ply + 1
                );

                // If a reduced search raises alpha, verify at full depth.
                if (reduction > 0 && v > alpha) {
                    v = -search(
                        q,
                        childDepth,
                        -alpha - 1,
                        -alpha,
                        ply + 1
                    );
                }

                // A null-window improvement may need a full-window search.
                if (v > alpha && v < beta) {
                    v = -search(
                        q,
                        childDepth,
                        -beta,
                        -alpha,
                        ply + 1
                    );
                }
            }

            path.pop_back();

            if (stop)
                return 0;

            if (v > best) {
                best = v;
                bestMove = m;
            }

            if (v > alpha)
                alpha = v;

            if (alpha >= beta) {
                if (quiet && ply < 128) {
                    if (!sameMove(m, killers[ply][0])) {
                        killers[ply][1] = killers[ply][0];
                        killers[ply][0] = m;
                    }

                    int& h = history[p.side == 1 ? 0 : 1]
                        [m.from][m.to];

                    h = min(100000, h + depth * depth * 8);
                }

                break;
            }

            ++moveIndex;
        }

        TTEntry e;

        e.key = key;
        e.best = bestMove;
        e.depth = depth;
        e.score = best;

        if (best > MATE - 1000)
            e.score += ply;
        else if (best < -MATE + 1000)
            e.score -= ply;

        e.flag =
            best <= originalAlpha ? 1 :
            best >= beta ? 2 : 0;

        // Temporary capacity policy; we'll improve this separately.
        if (tt.size() > 600000)
            tt.clear();

        tt[key] = e;

        return best;
    }

    static int clampMs(long long x) { return (int)max(5LL, min(24LL * 60 * 60 * 1000, x)); }
    Move think(Position root, int maxDepth, int movetime, int wtime, int btime, int winc, int binc, int movestogo) {
        stop = false;nodes = 0;path.clear();path.push_back(root.hash());timed = false;auto start = Clock::now();
        if (movetime > 0) { timed = true;int budget = max(5, movetime - 15);hardDeadline = start + chrono::milliseconds(budget);softDeadline = start + chrono::milliseconds(max(5, budget * 78 / 100)); }
        else if (wtime >= 0 || btime >= 0) {
            int remain = root.side == 1 ? wtime : btime, inc = root.side == 1 ? winc : binc;remain = max(0, remain);int mtg = movestogo > 0 ? movestogo : 30;
            long long reserve = max(30, remain / 25);
            long long usable = max(5LL, (long long)remain - reserve);
            long long allocation = usable / max(8, mtg) + max(0, inc) * 3LL / 4;

            allocation = min(allocation, max(5LL, usable / 3));
            if (remain < 1500)allocation = min(allocation, max(5LL, (long long)remain / 5));
            int hard = clampMs(allocation);

            timed = true;
            hardDeadline = start + chrono::milliseconds(hard);
            softDeadline = start + chrono::milliseconds(max(5, hard * 78 / 100));
        }
        vector<Move>legal = root.legal();
        if (legal.empty())return Move{};
        Move best = legal[0];
        int last = 0;

        for (int d = 1;d <= maxDepth;d++) {
            int window = d >= 4 ? 35 : INF, alpha = d >= 4 ? max(-INF, last - window) : -INF, beta = d >= 4 ? min(INF, last + window) : INF;
            int value = search(root, d, alpha, beta, 0);if (stop)break;
            if (value <= alpha || value >= beta) { value = search(root, d, -INF, INF, 0);if (stop)break; }
            last = value;auto it = tt.find(root.hash());if (it != tt.end())best = it->second.best;
            auto elapsed = chrono::duration_cast<chrono::milliseconds>(Clock::now() - start).count();
            cout << "info depth " << d << " score ";if (abs(last) > MATE - 1000)cout << "mate " << ((MATE - abs(last) + 1) / 2) * (last < 0 ? -1 : 1);else cout << "cp " << last;
            cout << " nodes " << nodes << " time " << elapsed << " nps " << (elapsed > 0 ? nodes * 1000 / elapsed : nodes) << " pv " << moveUci(best) << '\n' << flush;
            if (abs(last) > MATE - 1000)break;
            if (timed && Clock::now() >= softDeadline) break;
        }
        return best;
    }
};

static Move parseMove(const Position& p, const string& s) {
    if (s.size() < 4)return {};
    int f = parseSq(s.substr(0, 2)), t = parseSq(s.substr(2, 2)), pr = 0;if (f < 0 || t < 0)return {};
    if (s.size() >= 5) { switch (tolower((unsigned char)s[4])) { case'q':pr = QUEEN;break;case'r':pr = ROOK;break;case'b':pr = BISHOP;break;case'n':pr = KNIGHT;break;default:return {}; } }
                                                                        for (const Move& m : p.legal())if (m.from == f && m.to == t && m.promo == pr)return m;
                                                                        return {};
}

// Small position-verified opening book. Every line is stored in UCI notation
// and starts from the standard initial position. Both colors are supported.
static Move icbmBookMove(const Position& current) {
    static const vector<vector<string>> lines = {
        // 1. Tennison Gambit (retained from the original book).
        { "e2e4","d7d5","g1f3","d5e4","f3g5","g8f6","d2d3",
          "e4d3","f1d3","h7h6","g5f7","e8f7","d3g6","f7g6","d1d8" },

        // 2. Italian Game.
        { "e2e4","e7e5","g1f3","b8c6","f1c4","f8c5","c2c3",
          "g8f6","d2d3","d7d6" },

        // 3. Ruy Lopez.
        { "e2e4","e7e5","g1f3","b8c6","f1b5","a7a6","b5a4",
          "g8f6","e1g1","f8e7" },

        // 4. Sicilian Defense.
        { "e2e4","c7c5","g1f3","d7d6","d2d4","c5d4",
          "f3d4","g8f6","b1c3","a7a6" },

        // 5. French Defense.
        { "e2e4","e7e6","d2d4","d7d5","b1c3","g8f6",
          "e4e5","f6d7","f2f4","c7c5" },

        // 6. Caro-Kann Defense.
        { "e2e4","c7c6","d2d4","d7d5","b1c3","d5e4",
          "c3e4","c8f5","e4g3","f5g6" },

        // 7. Queen's Gambit Declined.
        { "d2d4","d7d5","c2c4","e7e6","b1c3","g8f6",
          "c1g5","f8e7","e2e3","e8g8" },

        // 8. King's Indian Defense.
        { "d2d4","g8f6","c2c4","g7g6","b1c3","f8g7",
          "e2e4","d7d6","g1f3","e8g8" },

        // 9. English Opening.
        { "c2c4","e7e5","b1c3","g8f6","g2g3","d7d5",
          "c4d5","f6d5","f1g2","d5b6" },

        // 10. Scandinavian Defense.
        { "e2e4","d7d5","e4d5","d8d5","b1c3","d5a5",
          "d2d4","g8f6","g1f3","c7c6" }
    };

    vector<Move> candidates;

    // Replay each line from the initial position. A candidate is accepted
    // only if the current position exactly matches a position in that line.
    for (const vector<string>& line : lines) {
        Position p;

        for (const string& text : line) {
            if (p.hash() == current.hash()) {
                Move candidate = parseMove(p, text);

                if (candidate.from >= 0 &&
                    !any_of(candidates.begin(), candidates.end(),
                        [&](const Move& m) { return sameMove(m, candidate); })) {
                    candidates.push_back(candidate);
                }

                // This line has at most one move for this position.
                break;
            }

            Move m = parseMove(p, text);
            if (m.from < 0)
                break; // Invalid book data must never produce an illegal move.

            p.make(m);
        }
    }

    if (candidates.empty())
        return {};

    // Stable, position-dependent choice when several book lines share a node.
    // This avoids always favoring the first line without needing RNG state.
    return candidates[current.hash() % candidates.size()];
}

static uint64_t perft(Position& p, int depth) { if (depth == 0)return 1;auto moves = p.legal();uint64_t n = 0;for (const Move& m : moves) { Position q = p;q.make(m);n += perft(q, depth - 1); }return n; }

int main() {
    ios::sync_with_stdio(false);cin.tie(nullptr);Position pos;atomic<bool>stop(false);thread worker;mutex output;
    auto stopWorker = [&]() {if (worker.joinable()) { stop = true;worker.join(); }};
    string line;
    while (getline(cin, line)) {
        istringstream in(line);string cmd;in >> cmd;
        if (cmd == "uci")cout << "id name ICBM\nid author BelovArtem25940\noption name Clear Hash type button\nuciok\n" << flush;
        else if (cmd == "isready")cout << "readyok\n" << flush;
        else if (cmd == "ucinewgame") { stopWorker();pos.setStart(); }
        else if (cmd == "setoption") { string name, word;in >> word;if (word == "name") { while (in >> word && word != "value") { if (!name.empty())name += ' ';name += word; }if (name == "Clear Hash") {/* per-search TT is naturally cleared on next go */ } } }
        else if (cmd == "position") {
            stopWorker();string tok;in >> tok;
            if (tok == "startpos")pos.setStart();
            else if (tok == "fen") { string fen, part;for (int i = 0;i<6 && in >> part;i++) { if (i)fen += ' ';fen += part; }Position candidate = pos;if (candidate.setFen(fen))pos = candidate; }
            if (in >> tok && tok == "moves") { while (in >> tok) { Move m = parseMove(pos, tok);if (m.from >= 0)pos.make(m);else break; } }
        }
        else if (cmd == "go") {
            stopWorker();int depth = 64, movetime = -1, wtime = -1, btime = -1, winc = 0, binc = 0, mtg = 0;string tok;
            while (in >> tok) { if (tok == "depth")in >> depth;else if (tok == "movetime")in >> movetime;else if (tok == "wtime")in >> wtime;else if (tok == "btime")in >> btime;else if (tok == "winc")in >> winc;else if (tok == "binc")in >> binc;else if (tok == "movestogo")in >> mtg;else if (tok == "infinite" || tok == "ponder")movetime = -1; }
            Position root = pos;stop = false;
            worker = thread([&, root, depth, movetime, wtime, btime, winc, binc, mtg]()mutable {
                Move book = icbmBookMove(root);Move best;
                if (book.from >= 0) { best = book;cout << "info depth 0 score cp 0 nodes 0 time 0 pv " << moveUci(best) << "\n" << flush; }
                else { Searcher s(stop);best = s.think(root, max(1, min(depth, 64)), movetime, wtime, btime, winc, binc, mtg); }
                lock_guard<mutex>lk(output);cout << "bestmove " << moveUci(best) << "\n" << flush;
                });
        }
        else if (cmd == "stop")stopWorker();
        else if (cmd == "perft") { stopWorker();int d = 1;in >> d;Position p = pos;cout << "nodes " << perft(p, max(0, min(8, d))) << '\n' << flush; }
        else if (cmd == "quit") { stopWorker();break; }
    }
    stopWorker();return 0;
}
