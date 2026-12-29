"""Exact checks for two examples in The Weight of Three Flags (Python 3.9+).

Run with `python verify_labels.py`. Only the standard library is needed.
All permutations and matrix positions use one-based indexing. We use the
same reduced words for both bases. The input certificates are partitions
in rank seven and choices of least terms in rank fourteen. The exponent
matrices, weights, consistency tests and Schubert coefficients are computed.

For each basis, distinct consistent labels whose weights sum to the
independently computed Schubert coefficient exhaust the list by the weight
formula. No search over the remaining labels is needed.

Why the rank-fourteen certificate gives unbounded weights for (6.18).
Take the direct sum of k copies of each permutation. In the backwards
scan of the insertion word the opposite permutations start with the same
sequence of block indices. Every crossing of different blocks is a descent
in both scans and is selected. Comparisons inside a block preserve the
indices, so each block repeats the original scan. Thus L_F and L_G are
block diagonal. Every strictly lower block of S is free and maps bijectively
onto its output block, so give each such position its own singleton label
block. On each diagonal block (6.18) inserts zeros into the original vectors
without changing their lexicographic order. The same certificate therefore
works independently on every diagonal block. Up to row and column order,
E is the direct sum of k copies of the first exponent matrix, giving weight
2**k in rank 14*k. The script checks the base case k = 1.
"""

from fractions import Fraction
from functools import lru_cache
from itertools import combinations


def check(condition, message):
    if not condition:
        raise ValueError(message)


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def linear(row, matrix):
    """Return row times matrix."""
    result = [0] * len(matrix[0])
    for c, v in zip(row, matrix):
        if c:
            result = [x + c * y for x, y in zip(result, v)]
    return tuple(result)


def solve(A, B):
    """Gauss-Jordan elimination over Q. Return det(A) and the solution of AX=B."""
    n = len(A)
    check(len(B) == n and all(len(row) == n for row in A), "matrix dimensions")
    rows = [list(map(Fraction, (*a, *b))) for a, b in zip(A, B)]
    det = Fraction(1)
    for j in range(n):
        i = next((i for i in range(j, n) if rows[i][j]), None)
        check(i is not None, "singular matrix")
        if i != j:
            rows[j], rows[i] = rows[i], rows[j]
            det = -det
        pivot = rows[j][j]
        det *= pivot
        rows[j] = [x / pivot for x in rows[j]]
        for i, row in enumerate(rows):
            if i != j and row[j]:
                rows[i] = [x - row[j] * y for x, y in zip(row, rows[j])]
    return det, [tuple(row[n:]) for row in rows]


def identity(n):
    return [tuple(int(i == j) for j in range(n)) for i in range(n)]


def length(p):
    return sum(x > y for x, y in combinations(p, 2))


def factors(tau, gamma):
    """Omitted roots (row, column) in product order, Construction 2.26."""
    word = []
    for t in range(2, len(tau) + 1):
        position = sum(x < t for x in tau[:tau.index(t)])
        word.extend(range(t - 2, position - 1, -1))
    g = list(gamma)
    omitted = []
    for j in reversed(word):
        if g[j] > g[j + 1]:
            g[j], g[j + 1] = g[j + 1], g[j]
        else:
            omitted.append((g[j + 1], g[j]))
    check(g == sorted(g), "failed Bruhat comparison")
    return omitted[::-1]


def chart(triple):
    u, v, w = triple
    n = len(w)
    check(all(sorted(p) == list(range(1, n + 1)) for p in triple), "permutations")
    check(length(u) + length(v) == length(w), "unbalanced triple")
    a, b, z = [tuple(n + 1 - i for i in p) for p in triple]
    pos = [(i, j) for i in range(1, n + 1) for j in range(1, i + 1)]
    free = [(i, j) for i, j in pos if z.index(i) <= z.index(j)]
    left, right = factors(a, z), factors(b, z)
    check((len(left), len(right)) == (length(v), length(u)), "factor counts")
    check(len(free) + length(w) == len(pos), "support size")
    return pos, free, left, right


def basis(pos, quadratic=False):
    """Return the valuation vectors in lexicographic position order."""
    if quadratic:
        # Replace the coordinate column at (3,1) by the first column below.
        # Its (3,1) entry is 1. The other 27 columns are unit vectors.
        rest = [p for p in pos if p != (3, 1)]
        omega = {(i, j): ((i-j)*(i-j-1)//2,) + tuple(int(p == (i, j)) for p in rest)
                 for i, j in pos}
    else:
        # Equation (6.18): columns from left to right, bottom to top,
        # followed by the diagonal. The values themselves are cumulative.
        order = sorted((p for p in pos if p[0] > p[1]), key=lambda p: (p[1], -p[0]))
        order += [p for p in pos if p[0] == p[1]]
        omega = {(i, j): tuple(int(c == j and r <= i) for r, c in order) for i, j in pos}
    det, _ = solve(list(omega.values()), [()] * len(pos))
    check(abs(det) == 1, "not a unimodular basis")
    for i, j in pos:
        for k, l in pos:
            if j < l <= i < k:
                check(add(omega[i, j], omega[k, l]) < add(omega[i, l], omega[k, j]),
                      "strict Monge inequality")
    return omega


def label_values(pos, root, exponent, omega):
    """The partition and exponent rows specify L. Solve (2.37) for Q."""
    anchors = {root[p] for p in pos}
    missing = [p for p in pos if p != root[p]]
    check(all(root[p] <= p and root[root[p]] == root[p] for p in pos), "anchor order")
    E = [exponent[p] for p in missing]
    check(all(abs(x) <= len(anchors) for row in E for x in row), "exponent bound")
    det, Q = solve(E, [sub(omega[p], omega[root[p]]) for p in missing])
    check(det.denominator == 1, "nonintegral determinant")
    return int(det), Q


TRIPLE7 = tuple(tuple(map(int, p)) for p in ("2154376", "1432765", "4571263"))

# Each pair of strings gives the nonanchor positions and their corresponding
# anchors. Unlisted positions are anchors. The four labels are fixed before
# either basis is tested.
PARTITIONS = [
    ("21 31 52 54 55 64 65 66 74 75 77", "11 11 32 53 53 33 51 51 33 41 76"),
    ("21 31 43 52 54 55 65 66 74 75 77", "11 11 33 32 53 53 44 51 33 41 41"),
    ("21 31 42 53 55 63 65 66 74 75 77", "11 11 32 43 54 43 51 51 73 41 76"),
    ("21 31 52 54 55 64 65 66 74 75 77", "11 11 32 53 53 43 51 51 33 41 76"),
]


def potentials(n, edges, units):
    """Find vertex exponents with potential[row] - potential[col] = e_i."""
    graph = {i: [] for i in range(1, n + 1)}
    for (r, c), unit in zip(edges, units):
        graph[c].append((r, unit))
        graph[r].append((c, tuple(-x for x in unit)))
    potential = {}
    for start in graph:
        if start in potential:
            continue
        potential[start] = (0,) * len(units[0])
        stack = [start]
        while stack:
            i = stack.pop()
            for j, step in graph[i]:
                value = add(potential[i], step)
                if j not in potential:
                    potential[j] = value
                    stack.append(j)
                check(potential[j] == value, "incompatible potentials")
    return potential


def rank_seven():
    pos, free, left, right = chart(TRIPLE7)
    units = identity(len(left) + len(right))
    f = potentials(7, left, units[:len(left)])
    g = potentials(7, right, units[len(left):])
    V = {(i, j): sub(f[i], g[j]) for i, j in pos}

    # Compute Inc(1) by applying both products to the free entries of S.
    # Conjugating each product by the diagonal monomials of its potentials
    # restores its parameters. Thus Inc(q)[p,s] = Inc(1)[p,s] q^(V_p-V_s).
    M = {p: tuple(int(p == s) for s in free) for p in pos}
    for r, c in reversed(left):
        for j in range(1, c + 1):
            M[r, j] = add(M[r, j], M[c, j])
    for r, c in reversed(right):
        for i in range(r, 8):
            M[i, c] = sub(M[i, c], M[i, r])

    bases = [basis(pos), basis(pos, quadratic=True)]
    accepted = [{}, {}]
    print("Rank 7                      (6.18)   quadratic")
    seen = set()
    for number, (targets, sources) in enumerate(PARTITIONS, 1):
        root = dict(zip(pos, pos))
        for p, a in zip(targets.split(), sources.split()):
            root[tuple(map(int, p))] = tuple(map(int, a))
        key = tuple(root.values())
        check(key not in seen, "repeated partition")
        seen.add(key)
        anchors = [p for p in pos if p == root[p]]
        check(len(anchors) == len(free), "wrong anchor count")
        _, inverse = solve([M[a] for a in anchors], identity(len(anchors)))
        C = {p: linear(M[p], inverse) for p in pos}
        # The free-position monomials cancel on multiplying by the inverse.
        # Hence the anchor coefficient is exactly C[p,a] q^(V_p-V_a).
        E = {p: sub(V[p], V[root[p]]) for p in pos}
        for j, omega in enumerate(bases):
            det, Q = label_values(pos, root, E, omega)
            # Subtract V_p Q from both sides of (2.43). The new target is
            # residual[p], and a nonzero term at a has value residual[a].
            residual = {p: sub(omega[p], linear(V[p], Q)) for p in pos}
            for p in pos:
                check(C[p][anchors.index(root[p])] != 0, "missing designated term")
                check(residual[p] == residual[root[p]], "wrong assigned value")
            if all(min(residual[a] for a, coeff in zip(anchors, C[p]) if coeff)
                   == residual[p] for p in pos):
                accepted[j][number] = abs(det)
            if number == 4 and j == 0:
                gap = sub(residual[3, 3], residual[6, 4])
                check(C[6, 4][anchors.index((3, 3))] == -1 and
                      next(x for x in gap if x) == Fraction(-1, 2), "competing term")
        print(f"  L{number}  weight {abs(det)}".ljust(28),
              "yes" if number in accepted[0] else " no", "    ",
              "yes" if number in accepted[1] else " no")
    check(accepted == [{1: 1, 2: 1, 3: 1}, {3: 1, 4: 2}], "rank-seven lists")
    print("For L4 under (6.18), the term from (3,3) lies below the target at (6,4).")
    return accepted


TRIPLE14 = (
    (3, 9, 5, 2, 14, 4, 1, 13, 12, 11, 10, 8, 7, 6),
    (4, 2, 1, 8, 5, 3, 11, 10, 6, 7, 9, 12, 13, 14),
    (13, 14, 3, 11, 12, 2, 9, 10, 1, 4, 5, 8, 7, 6),
)

# Han's rank-fourteen example. In each three-term equation the digit
# identifies the omitted term, numbering new, old, source by 0, 1, 2.
FIRST = (
    "220022220002220021221112112211222112122122212222222221100022"
    "222200222220012222221221000100002221000210000000000000000000"
    "221000020000020000020000022222210022222222122210000220000022"
    "000002200000222000002220000022200000222200000222200000222200"
    "000222220000022222000002222200000222222000002222220000022222"
    "2200000"
)
CHANGES = {18: "2", 26: "0", 69: "1", 70: "1", 71: "1"}
SECOND = "".join(CHANGES.get(i, c) for i, c in enumerate(FIRST, 1))


def update_system(pos, free, left, right):
    """Build the equations for G = L_F S L_G^(-1), in certificate order.

    A term is a pair (variable index, exponent row). The signs of the new,
    old and source terms are -1, +1 and +/-1 respectively. Signs do not
    affect the valuations or the leaf pivots in the forest check below.
    """
    output = {p: i for i, p in enumerate(free)}
    equations = []
    d = len(left) + len(right)
    units, zero = identity(d), (0,) * d

    def update(dest, source, k):
        if source not in output:
            return
        new = len(free) + len(equations)
        terms = [(new, zero)]
        if dest in output:
            terms.append((output[dest], zero))
        terms.append((output[source], units[k-1]))
        equations.append(terms)
        output[dest] = new

    # Left and right operations commute. Each list is applied in reverse.
    check((len(left), len(right)) == (16, 44), "rank-fourteen chart")
    for k in [*range(60, 50, -1), *range(16, 0, -1), *range(50, 16, -1)]:
        if k <= len(left):
            r, c = left[k-1]
            for j in range(1, c + 1):
                update((r, j), (c, j), k)
        else:
            r, c = right[k-1-len(left)]
            for i in range(r, 15):
                update((i, c), (i, r), k)
    check(set(output) == set(pos) and len(equations) == 367, "update system")
    return output, equations


def forest_label(pos, free, output, equations, omega, digits):
    """Verify the least terms and reconstruct the full partition and E.

    The retained pairs must form a forest rooted at the anchor outputs.
    Substitute Z_i = t_root q^alpha_i U_i. The two retained terms in an
    equation then have a common monomial. After division by that monomial,
    the omitted term has positive valuation. Modulo the maximal ideal the
    retained pairs, with the root values fixed, form a triangular system
    with pivots +/-1 (remove nonroot leaves). All U_i reduce to signs.
    The original system therefore has a solution with exactly the checked
    valuations. This witnesses consistency by the existential definition.
    """
    size = len(free) + len(equations)
    graph = [[] for _ in range(size)]
    omitted = []
    count = 0
    for terms in equations:
        skip = None
        if len(terms) == 3:
            skip = int(digits[count])
            count += 1
        omitted.append(skip)
        (i, b), (j, c) = [term for k, term in enumerate(terms) if k != skip]
        graph[i].append((j, sub(b, c)))
        graph[j].append((i, sub(c, b)))
    check(count == len(digits) == 307, "unused digits")

    owner, alpha = {}, {}
    for p in pos:  # The first output reached in each component is its anchor.
        start = output[p]
        if start in owner:
            continue
        owner[start], alpha[start] = p, (0,) * 60
        stack = [start]
        while stack:
            i = stack.pop()
            for j, step in graph[i]:
                if j not in owner:
                    owner[j], alpha[j] = p, add(alpha[i], step)
                    stack.append(j)
    check(len(owner) == size and len(set(owner.values())) == len(free), "unrooted component")
    check(len(equations) == size - len(set(owner.values())), "cycle")
    root = {p: owner[output[p]] for p in pos}
    E = {p: alpha[output[p]] for p in pos}
    det, Q = label_values(pos, root, E, omega)
    values = [add(omega[owner[i]], linear(alpha[i], Q)) for i in range(size)]
    check(all(values[output[p]] == omega[p] for p in pos), "output valuations")
    for terms, skip in zip(equations, omitted):
        term_values = [add(values[i], linear(b, Q)) for i, b in terms]
        a, b = [value for k, value in enumerate(term_values) if k != skip]
        check(a == b, "retained terms must tie")
        if skip is not None:
            check(a < term_values[skip], "omitted term must have strictly larger valuation")
    return det, root, E


def rank_fourteen():
    pos, free, left, right = chart(TRIPLE14)
    omega = basis(pos)
    output, equations = update_system(pos, free, left, right)
    labels = [forest_label(pos, free, output, equations, omega, s) for s in (FIRST, SECOND)]
    check([label[0] for label in labels] == [2, -1], "rank-fourteen determinants")
    check(labels[0][1:] != labels[1][1:], "same label twice")
    print("Rank 14, (6.18): determinants 2 and -1. Each certificate checks 367 ties and 307 strict comparisons.")
    return {i: abs(det) for i, (det, _, _) in enumerate(labels, 1)}


def coefficient(triple):
    """Compute c^w_{u,v} independently by Monk's rule.

    D_r(p) = x_r * sigma_p has coefficient [i=r]-[j=r] on a cover
    p < p(i,j). At the last descent r of q, undoing its last inversion
    gives b such that q is the sole positive term in D_r(b). Transfer
    x_r to the first factor and add back the negative terms.
    """
    u, v, w = triple
    n = len(w)

    def swap(p, i, j):
        a = list(p)
        a[i], a[j] = a[j], a[i]
        return tuple(a)

    def cover(p, i, j):
        return p[i] < p[j] and not any(p[i] < x < p[j] for x in p[i+1:j])

    # On any consecutive interval the inversion count of the output is
    # bounded by the sum of those of the inputs (divided-difference rule).
    # Check short intervals first, accumulating the counts as we extend.
    def feasible(p, q):
        for j in range(n-1, 0, -1):
            if w[j-1] > w[j] and p[j-1] < p[j] and q[j-1] < q[j]:
                return False
        for i in range(n-2):
            diff = 0
            for j in range(i+1, n):
                for k in range(i, j):
                    diff += (p[k] > p[j]) + (q[k] > q[j]) - (w[k] > w[j])
                if diff < 0:
                    return False
        return True

    @lru_cache(None)
    def count(p, q):
        r = next((i for i in range(n-2, -1, -1) if q[i] > q[i+1]), None)
        if r is None:
            return int(p == w)
        if not feasible(p, q):
            return 0
        s = max(j for j in range(r+1, n) if q[j] < q[r])
        b = swap(q, r, s)
        return (sum(count(swap(p, r, j), b) for j in range(r+1, n) if cover(p, r, j))
                - sum(count(swap(p, i, r), b) for i in range(r) if cover(p, i, r))
                + sum(count(p, swap(b, i, r)) for i in range(r) if cover(b, i, r)))

    return count(u, v)


def main():
    lists7 = rank_seven()
    c7 = coefficient(TRIPLE7)
    check(c7 == 3 and all(sum(labels.values()) == c7 for labels in lists7), "rank-seven total")
    print("Rank 7 coefficient: 3. The complete weight lists are (1, 1, 1) and (1, 2).")
    labels14 = rank_fourteen()
    c14 = coefficient(TRIPLE14)
    check(c14 == 3 and sum(labels14.values()) == c14, "rank-fourteen total")
    print("Rank 14 coefficient: 3. The complete weight list for (6.18) is (1, 2).")


if __name__ == "__main__":
    main()
