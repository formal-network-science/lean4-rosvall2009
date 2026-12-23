#!/usr/bin/env python3
"""Recompute the numbers that `docs/Rosvall2009/REPORT.md` quotes in its findings.

    python3 docs/Rosvall2009/numerics/findings.py

It needs numpy, for `certificates.py`, whose networks it uses. The visit rates are exact fractions.
The codewords and the bits of Fig. 1 are read from `Rosvall2009/Defs.lean`.
"""
import heapq
import re
from fractions import Fraction as F
from math import log2

import certificates as cert

TAU = F(15, 100)
DEFS = (cert.ROOT / 'Defs.lean').read_text()


def surfer(links, n, tau, weightless='uniform'):
    """The transition matrix of the random surfer, and the link weights as Eq. (6) uses them: those
    of a node without outgoing links are uniform, or 0."""
    out = [[b for a, b in links if a == u] for u in range(n)]
    empty = F(1, n) if weightless == 'uniform' else F(0)
    w = [[F(out[u].count(v), len(out[u])) if out[u] else empty for v in range(n)] for u in range(n)]
    P = [[(1 - tau) * w[u][v] + tau / n if out[u] else F(1, n) for v in range(n)] for u in range(n)]
    return P, w


def steady(P):
    """The steady state, by exact elimination."""
    n = len(P)
    A = [[P[u][v] - (u == v) for u in range(n)] + [F(0)] for v in range(n)]
    A[-1] = [F(1)] * (n + 1)
    for c in range(n):
        r = next(r for r in range(c, n) if A[r][c])
        A[c], A[r] = A[r], A[c]
        A[c] = [x / A[c][c] for x in A[c]]
        for r in range(n):
            if r != c and A[r][c]:
                A[r] = [x - A[r][c] * y for x, y in zip(A[r], A[c])]
    return [row[-1] for row in A]


def xlog(x):
    return float(x) * log2(x) if x else 0.0


def length(p, q, modules):
    """The map equation, Eq. (4), for the exit probabilities `q`."""
    return (xlog(sum(q)) - 2 * sum(map(xlog, q)) - sum(map(xlog, p))
            + sum(xlog(k + sum(p[a] for a in S)) for k, S in zip(q, modules)))


def exits(p, step, modules):
    return [sum(p[a] * step[a][b] for a in S for b in range(len(p)) if b not in S) for S in modules]


def equation6(p, w, modules, tau):
    n = len(p)
    return [tau * F(n - len(S), n) * sum(p[a] for a in S) + (1 - tau) * k
            for S, k in zip(modules, exits(p, w, modules))]


def huffman(weights):
    """The least mean length, times the total weight."""
    heap, total = list(weights), 0
    heapq.heapify(heap)
    while len(heap) > 1:
        merged = heapq.heappop(heap) + heapq.heappop(heap)
        total += merged
        heapq.heappush(heap, merged)
    return total


def words(name):
    body = re.search(rf'def {name} : .*?:=\s*(.*?)\n\n', DEFS, re.S)[1]
    return re.findall(r'"([01]+)"', body)


def decodings():
    index, leave, node = words('indexWords'), words('exitWords'), words('nodeWords')
    colour = re.search(r'def sampleModules .*?!\[(.*?)\]', DEFS, re.S)[1]
    module = [int(x) for x in colour.split(',')]
    message = re.sub(r'[^01]', '', re.search(r'def twoLevelBits : String :=(.*?)\n\n', DEFS, re.S)[1])

    def go(at, i, fresh, last):
        if i is None:
            for j in range(4):
                if j != last and message.startswith(index[j], at):
                    yield from go(at + len(index[j]), j, True, None)
            return
        if at == len(message) and not fresh:
            yield []
        for a in range(25):
            if module[a] == i and message.startswith(node[a], at):
                yield from ([a] + rest for rest in go(at + len(node[a]), i, False, None))
        if not fresh and message.startswith(leave[i], at):
            yield from go(at + len(leave[i]), None, False, i)

    joined = {frozenset(e[:2]) for e in cert.SAMPLE_LINKS}
    print('Fig. 1(c), decodings of the', len(message), 'bits:')
    for walk in go(0, None, False, None):
        steps = [frozenset(e) in joined for e in zip(walk, walk[1:])]
        print('  ', len(walk), 'nodes,', 'all steps along links' if all(steps) else
              f'{steps.count(False)} steps without a link')


def within(visit, f, modules):
    """The least mean length of the module codebooks, by Huffman's algorithm."""
    total = 0
    for S in modules:
        k = sum(f[a][b] for a in S for b in range(len(visit)) if b not in S)
        total += huffman([visit[a] for a in S] + ([k] if k else []))
    return total / sum(visit)


def codeword_lengths(weights, node):
    """The lengths of the codeword of `node` in the prefix-free codes of least mean length."""
    n, best, found = len(weights), huffman(weights), set()

    def go(lengths):
        if len(lengths) == n:
            if (sum(F(1, 2 ** k) for k in lengths) <= 1
                    and sum(w * k for w, k in zip(weights, lengths)) == best):
                found.add(lengths[node])
            return
        for k in range(1, n):
            go(lengths + [k])

    go([])
    return sorted(found)


def separate_links(m, tau=0.15):
    """The map equation of `m` links without common nodes, for one module and for one per link. By
    symmetry the sources are visited at the rate `s = 1 / (3 - tau)` in all, and the sinks at `1 - s`."""
    s = 1 / (3 - tau)
    nodes = -m * (xlog(s / m) + xlog((1 - s) / m))
    q = (1 - 1 / m) * (tau * s + 1 - s)
    return nodes, xlog(q) - 2 * m * xlog(q / m) + m * xlog((1 + q) / m) + nodes


def main():
    decodings()

    visit, f = cert.undirected(cert.SAMPLE_LINKS, 25)
    four = cert.NETWORKS['Sample']['modules']
    part = [12, 17, 19, 20]
    split = [S for S in four if 12 not in S] + [[a for a in four[2] if a not in part], part]
    print('Fig. 2, movements within the four modules: %.3f, with %s taken off the green module: %.3f'
          % (within(visit, f, four), part, within(visit, f, split)))
    print('two linked nodes, movements within modules: %.0f with one module, %.0f with two'
          % (within([1, 1], [[0, 1], [1, 0]], [[0, 1]]), within([1, 1], [[0, 1], [1, 0]], [[0], [1]])))

    for name, links in ('flow', cert.FLOW_LINKS), ('source-sink', cert.SOURCE_SINK_LINKS):
        P, w = surfer(links, 16, TAU)
        p = steady(P)
        q = equation6(p, w, cert.FOUR, TAU)
        assert q == exits(p, P, cert.FOUR)
        print('Fig. 3, %s: four modules %.4f, one module %.4f, switches per step %.4f'
              % (name, length(p, q, cert.FOUR), length(p, [0], [range(16)]), sum(q)))
        zero = equation6(p, surfer(links, 16, TAU, 'zero')[1], cert.FOUR, TAU)
        print('   with the weights 0 at the nodes without outgoing links in Eq. (6): %.4f'
              % length(p, zero, cert.FOUR))

    weights = [[0, 1, 0, 2], [1, 0, 3, 5], [0, 3, 0, 0], [2, 5, 0, 0]]
    print('four nodes: codewords of node 1 in the Huffman codes, %s bits globally, %s bits in {0, 1}'
          % (codeword_lengths([3, 9, 3, 7], 1), codeword_lengths([3, 9, 2 + 3 + 5], 1)))
    assert [sum(row) for row in weights] == [3, 9, 3, 7]

    pair = huffman([a * b for a in visit for b in visit])
    print('Fig. 2, bits per location: %.4f with a Huffman code, %.4f with one for pairs, entropy %.4f'
          % (huffman(visit) / sum(visit), pair / sum(visit) ** 2 / 2,
             -sum(xlog(F(k, sum(visit))) for k in visit)))

    n = 96
    pairs = [[2 * i, 2 * i + 1] for i in range(n // 2)]
    P, _ = surfer([tuple(S) for S in pairs], n, TAU)
    p = steady(P)
    print('%d disjoint links: one module %.4f, a module for each link %.4f'
          % (n // 2, length(p, [0], [range(n)]), length(p, exits(p, P, pairs), pairs)))

    better = [m for m in range(2, 2001) if separate_links(m)[1] < separate_links(m)[0]]
    print('m separate links, up to 2000: a module for each link is better for m from %d to %d, %s'
          % (better[0], better[-1],
             'without gap' if len(better) == better[-1] - better[0] + 1 else 'with gaps'))

    for tau in F(1, 10), F(1, 1000), F(1, 10 ** 6):
        print('one link 0 -> 1, tau = %s: p_0 = %.6f' % (tau, steady(surfer([(0, 1)], 2, tau)[0])[0]))


if __name__ == '__main__':
    main()
