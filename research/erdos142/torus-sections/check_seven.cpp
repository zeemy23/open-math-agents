#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

// Independent check for the strict non-mid-point-reducible maximum in F_7^2.
// A marked exposed point is translated to zero. The other 48 points occur in
// antipodal pairs. Exactly five pairs are unused by any marked 20-point set.
using Set = std::uint64_t;
using PairMask = std::uint32_t;
using PairPermutation = std::array<int, 24>;

constexpr int p = 7;
std::array<int, 49> pair_number{};
std::array<int, 24> representative{};
std::uint8_t same_row[128]{};
std::uint8_t cross_row[128][128]{};

int negative(int point) {
    return (p - point % p) % p + p * ((p - point / p) % p);
}

void initialize() {
    int count = 0;
    for (int point = 1; point < 49; ++point) {
        if (point < negative(point)) {
            representative[count] = point;
            pair_number[point] = pair_number[negative(point)] = count++;
        }
    }
    if (count != 24) std::abort();
    for (int left = 0; left < 128; ++left) {
        for (int right = 0; right < 128; ++right) {
            for (int x = 0; x < p; ++x) {
                if (!(left >> x & 1)) continue;
                for (int z = 0; z < p; ++z) {
                    if (!(right >> z & 1)) continue;
                    int mid = 4 * (x + z) % p;
                    cross_row[left][right] |= 1u << mid;
                    if (left == right && x != z) same_row[left] |= 1u << mid;
                }
            }
        }
    }
}

std::vector<PairPermutation> linear_actions() {
    std::vector<PairPermutation> actions;
    for (int a = 0; a < p; ++a) for (int b = 0; b < p; ++b) {
        for (int c = 0; c < p; ++c) for (int d = 0; d < p; ++d) {
            if ((a*d - b*c) % p == 0) continue;
            PairPermutation action{};
            for (int i = 0; i < 24; ++i) {
                int x = representative[i] % p, y = representative[i] / p;
                int image = (a*x + b*y) % p + p * ((c*x + d*y) % p);
                action[i] = pair_number[image];
            }
            actions.push_back(action);
        }
    }
    return actions;
}

bool reduces_to_empty(Set set) {
    while (set) {
        std::uint8_t row[p];
        for (int y = 0; y < p; ++y) row[y] = (set >> (p*y)) & 127;
        Set surviving = 0;
        for (int y = 0; y < p; ++y) {
            int mids = same_row[row[y]];
            for (int offset = 1; offset <= 3; ++offset) {
                mids |= cross_row[row[(y+p-offset)%p]][row[(y+offset)%p]];
            }
            surviving |= Set(row[y] & mids) << (p*y);
        }
        if (surviving == set) return false;
        set = surviving;
    }
    return true;
}

bool test_signs(PairMask omitted, std::uint64_t &tested) {
    Set selected = 0; // zero is already certified removable
    std::vector<Set> flip;
    for (int i = 0; i < 24; ++i) {
        if (omitted >> i & 1) continue;
        int point = representative[i];
        selected |= Set(1) << point;
        flip.push_back((Set(1) << point) | (Set(1) << negative(point)));
    }
    const unsigned limit = 1u << flip.size();
    for (unsigned order = 0; order < limit; ++order) {
        if (order) selected ^= flip[__builtin_ctz(order)]; // reflected Gray code
        ++tested;
        if (reduces_to_empty(selected)) {
            std::cout << "20-point witness including zero, mask " << (selected | 1) << "\n";
            return true;
        }
    }
    return false;
}

int main() {
    initialize();
    // D19 from Pollak (2025), section 7.1.4, equation (7.4).
    const int witness[][2] = {
        {0,1},{0,2},{0,5},{0,6},{1,0},{1,1},{1,2},{1,6},{2,0},{2,1},
        {2,2},{2,4},{3,3},{5,0},{5,3},{5,6},{6,3},{6,5},{6,6}
    };
    Set witness_mask = 0;
    for (const auto &point : witness) {
        witness_mask |= Set(1) << (point[0] + p*point[1]);
    }
    if (__builtin_popcountll(witness_mask) != 19 || !reduces_to_empty(witness_mask)) {
        std::cerr << "Published 19-point witness failed the strict peeling test.\n";
        return 2;
    }
    const auto actions = linear_actions();
    std::vector<bool> seen(1u << 24);
    std::uint64_t masks = 0, orbit_count = 0, tested = 0;
    for (PairMask omitted = 0; omitted < (1u << 24); ++omitted) {
        if (__builtin_popcount(omitted) != 5) continue;
        ++masks;
        if (seen[omitted]) continue;
        ++orbit_count;
        for (const auto &action : actions) {
            PairMask image = 0;
            for (PairMask rest = omitted; rest; rest &= rest - 1) {
                image |= 1u << action[__builtin_ctz(rest)];
            }
            seen[image] = true;
        }
        if (test_signs(omitted, tested)) return 1;
    }
    std::cout << "Pollak's 19-point witness: passed midpoint-only peeling\n"
              << "GL(2,7) matrices: " << actions.size() << "\n"
              << "Five-pair omission masks: " << masks << "\n"
              << "Omission-mask orbits: " << orbit_count << "\n"
              << "Sign assignments tested: " << tested << "\n"
              << "Reducible 20-point sets: 0\n";
}
