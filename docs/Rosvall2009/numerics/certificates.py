#!/usr/bin/env python3
"""Generate the certificates that the four modules of Fig. 2, the four modules of Fig. 3(a) and the
single module of Fig. 3(d) minimize the map equation.

    python3 docs/Rosvall2009/numerics/certificates.py [--check]

writes the three generated modules of `Rosvall2009/` (`MODULES` below), or, with `--check`, fails if
one of them differs from what it would write. It needs numpy, and takes a few seconds.

The bound. By concavity of `x log x`, the total exit rate `q` satisfies `q log q >= C q - const`,
where `C` is the slope at the total exit rate of the optimal partition. The map equation of a
partition is then at least a sum over its modules `S` of
`g(S) = C k - 2 k log k + (k + P) log (k + P)`, where `k` is the exit rate of `S` and `P` its visit
rate (Eq. (4)). Each node has a share `y`, with `sum of y over S <= g(S)` for every set `S`, and
equality, up to rounding, for the modules of the optimal partition, whose sets are the exceptions of
the search. Summing over the modules bounds every partition from below.

The search decides the nodes one after the other, in the given order. It cuts a branch when the
tangent of `x log x` at some `T` gives the bound for all the sets of the branch
(`Rosvall2009/Certificate/Check.lean`). Lean's kernel runs the check, so nothing here is trusted.

The shares and the orders below are inputs. The shares solve the linear program that maximizes the
least slack of the bounds over the sets, and the orders come from a random local search for a small
tree.
"""
import sys
import textwrap
from math import log
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[3] / 'Rosvall2009'
SCALE = 1024                      # logarithms are in units of 1 / SCALE bit
SLOPE = int(SCALE / log(2))       # SLOPE <= SCALE / log 2 <= SLOPE + 1

SAMPLE_LINKS = [
    (0, 1, 4), (0, 4, 4), (1, 2, 3), (1, 4, 5), (1, 7, 4), (2, 3, 3), (2, 6, 5), (2, 9, 4),
    (3, 6, 4), (3, 10, 3), (4, 5, 2), (4, 7, 4), (4, 8, 5), (6, 9, 5), (6, 10, 3), (6, 11, 2),
    (7, 8, 3), (9, 12, 4), (9, 14, 3), (10, 11, 2), (10, 14, 3), (11, 14, 2), (12, 13, 5),
    (12, 15, 3), (12, 16, 5), (13, 16, 4), (14, 18, 2), (15, 16, 2), (15, 20, 2), (16, 17, 4),
    (16, 19, 2), (16, 20, 4), (16, 22, 2), (18, 21, 4), (18, 23, 4), (19, 20, 2), (19, 22, 4),
    (20, 21, 1), (20, 22, 4), (21, 23, 5), (21, 24, 4), (23, 24, 3)]
BETWEEN = [(3, 5), (6, 8), (9, 15), (12, 2)]
FLOW_LINKS = [
    (0, 1), (1, 2), (2, 3), (3, 0), (4, 5), (5, 6), (6, 7), (7, 4), (8, 9), (9, 10), (10, 11),
    (11, 8), (12, 13), (13, 14), (14, 15), (15, 12)] + BETWEEN
SOURCE_SINK_LINKS = [
    (1, 0), (1, 2), (3, 2), (3, 0), (4, 5), (6, 5), (6, 7), (4, 7), (9, 8), (9, 10), (11, 10),
    (11, 8), (12, 13), (14, 13), (14, 15), (12, 15)] + BETWEEN


def undirected(links, n):
    """The visit rates and the rates of the steps, times the total weight of the link ends."""
    f = [[0] * n for _ in range(n)]
    for a, b, w in links:
        f[a][b] += w
        f[b][a] += w
    return [sum(row) for row in f], f


def surfer(links, visit):
    """The rates of the steps of the random surfer with teleportation probability 0.15 on 16 nodes,
    in the units of the visit rates, which are checked to be a steady state."""
    n = 16
    out = [sum(a == u for a, _ in links) for u in range(n)]
    f = [[0] * n for _ in range(n)]
    for u in range(n):
        for v in range(n):
            # 1920 times the transition probability
            p = 120 if out[u] == 0 else 18 + 1632 * ((u, v) in links) // out[u]
            f[u][v], r = divmod(visit[u] * p, 1920)
            assert r == 0
    assert all(sum(f[u][v] for u in range(n)) == visit[v] for v in range(n))
    return visit, f


FOUR = [list(range(4 * i, 4 * i + 4)) for i in range(4)]
NETWORKS = {
    'Sample': dict(
        rates=undirected(SAMPLE_LINKS, 25), exit=20,
        modules=[[0, 1, 4, 5, 7, 8], [2, 3, 6, 9, 10, 11, 14], [12, 13, 15, 16, 17, 19, 20, 22],
                 [18, 21, 23, 24]],
        order=[21, 12, 16, 6, 4, 23, 1, 2, 9, 7, 20, 18, 8, 13, 24, 0, 22, 19, 10, 3, 14, 15, 17, 11,
               5],
        share=[47951, 112287, 111815, 72190, 146952, 7891, 147139, 71108, 47951, 120958, 81115,
               39947, 130018, 60520, 72548, 45941, 180862, 22720, 61282, 52748, 94656, 92755, 69078,
               76771, 39209]),
    'Flow': dict(
        rates=surfer(FLOW_LINKS, [
            239680, 256000, 457280, 440960, 256000, 457280, 440960, 239680, 457280, 440960, 239680,
            256000, 440960, 239680, 256000, 457280]),
        exit=1376896, modules=FOUR,
        order=[3, 15, 2, 13, 1, 9, 5, 8, 12, 6, 4, 10, 14, 11, 0, 7],
        share=[5436592787, 5593854247, 10745081878, 9853806607, 5834656182, 10252004409, 10346884076,
               5195790852, 10745081878, 9853806607, 5436592787, 5593854247, 10346884076, 5195790852,
               5834656182, 10252004409]),
    'SourceSink': dict(
        rates=surfer(SOURCE_SINK_LINKS, [
            3280, 1920, 3824, 1920, 1920, 3824, 1920, 3280, 3824, 1920, 3280, 1920, 1920, 3280, 1920,
            3824]),
        exit=9631, modules=[list(range(16))],
        order=[15, 8, 13, 2, 5, 7, 0, 10, 12, 9, 3, 6, 14, 4, 11, 1],
        share=[53260892, 30559952, 62550804, 30559952, 30559952, 62550804, 30559952, 53260892,
               62550804, 30559952, 53260892, 30559952, 30559952, 50979986, 30559952, 62550804])}


def floor_log(n):
    """The integer part of `SCALE * log2 n`, and 0 for n = 0."""
    return 0 if n == 0 else (n ** SCALE).bit_length() - 1


class Search:
    """The search for one network, written as the term of type `Cert` that the kernel checks."""

    def __init__(self, rates, exit, modules, order, share):
        self.d, self.f = rates
        self.order, self.share = order, share
        n = len(order)
        self.slope = floor_log(exit) + SLOPE
        points = np.geomspace(1, 2.2 * sum(self.d), 600)
        self.grid = np.array(sorted({int(x) for x in points}), dtype=np.int64)
        self.tangent = np.array([floor_log(int(t)) + SLOPE for t in self.grid], dtype=np.int64)
        self.exceptions = [[]] + [[v for v in reversed(order) if v in m] for m in modules]
        # a bound of the exit rate within the undecided nodes, and what their shares exceed
        self.inside = [0] * (n + 1)
        for i in range(n - 1, -1, -1):
            u = order[i]
            self.inside[i] = self.inside[i + 1] + sum(
                max(self.f[u][v], self.f[v][u]) for v in order[i + 1:])
        d, y = (np.array([x[v] for v in order], dtype=np.int64) for x in (self.d, share))
        self.excess = [
            np.maximum(0, y[i:, None] - self.tangent[None, :] * d[i:, None]).sum(0)
            for i in range(n + 1)]
        zero = np.zeros(n, dtype=np.int64)
        self.tree = self.branch(0, zero, zero, 0, 0, 0, [])

    def leaf(self, i, a, b, k, P, y):
        """The tangent that settles the branch with the greatest slack, if there is one."""
        lo = k + int(np.minimum(a, b).sum())
        hi = k + int(np.maximum(a, b).sum()) + self.inside[i]
        slack = np.min([
            (self.slope + self.tangent) * x + self.tangent * P
            - (2 * x * (floor_log(x) + 1) + y + (SLOPE + 1) * self.grid + self.excess[i])
            for x in (lo, hi)], axis=0)
        j = int(slack.argmax())
        if slack[j] < 0:
            return None
        return f'(l {self.grid[j]} {self.tangent[j]} {floor_log(lo) + 1} {floor_log(hi) + 1})'

    def branch(self, i, a, b, k, P, y, chosen):
        n = len(self.order)
        if chosen or i == n:
            term = self.leaf(i, a, b, k, P, y)
            if term:
                return term
        if i == n:
            assert chosen in self.exceptions, chosen
            return 'e'
        u, later = self.order[i], self.order[i + 1:]
        row = np.array([self.f[u][v] for v in later], dtype=np.int64)
        col = np.array([self.f[v][u] for v in later], dtype=np.int64)
        inside = self.branch(i + 1, a[1:] + row, b[1:], k + int(b[0]), P + self.d[u],
                             y + self.share[u], [u] + chosen)
        outside = self.branch(i + 1, a[1:], b[1:] + col, k + int(a[0]), P, y, chosen)
        return f'(n {inside} {outside})'

    def lean(self, text):
        """The generated module."""
        def wrap(term):
            return textwrap.fill(term, 100, initial_indent='  ', subsequent_indent='  ',
                                 break_long_words=False, break_on_hyphens=False)
        n, order = len(self.order), self.order
        data = ',\n'.join(wrap(
            f'⟨{v}, {self.d[v]}, {self.share[v]}, {[self.f[v][w] for w in order[i + 1:]]}, '
            f'{[self.f[w][v] for w in order[i + 1:]]}, {self.inside[i + 1]}⟩')
            for i, v in enumerate(order))
        zeros = '(order.map fun _ => 0)'
        return f'''module

public import Rosvall2009.Certificate.Check
public import {text['import']}

/-! # The certificate for the {text['title']}

{text['doc']} -/

@[expose] public section

namespace Rosvall2009.Certificate.{text['name']}

open Cert

/-- The order in which the search decides the nodes. -/
def order : List (Fin {n}) :=
{wrap(str(order))}

/-- The share of each node in the bound, in units of `1 / 1024`. -/
def share : Fin {n} → ℕ :=
{wrap('!' + str(self.share))}

/-- The data of the nodes in the order of the search. -/
def data : List Node := [
{data}]

/-- {text['exceptions']} and the empty set. -/
def exceptions : List (List ℕ) :=
{wrap(str(self.exceptions))}

set_option maxRecDepth 100000 in
/-- The search tree. -/
def cert : Cert :=
{wrap(self.tree)}

theorem data_eq : data = nodes Fin.val {text['visit']} share {text['step']} order := by decide +kernel

theorem order_nodup : order.Nodup := by decide +kernel

theorem mem_order : ∀ v, v ∈ order := by decide +kernel

set_option maxRecDepth 100000 in
/-- The search succeeds. -/
theorem check_cert : check {self.slope} exceptions cert data {zeros} {zeros}
    0 0 0 [] = true := by decide +kernel

end Rosvall2009.Certificate.{text['name']}
'''


FIG3 = '''The data of the search that bounds the map equation of all partitions of the network, and its run by
the kernel. The slope of the index term is the one at the total exit rate '''
MODULES = {
    'MappingFlow/SampleCertificate.lean': dict(
        name='Sample', title='network of Figs. 1 and 2',
        doc='''The data of the search that bounds the description length of all partitions of the network, and its
run by the kernel. The slope of the index term is the one at the total exit rate `20` of the four
modules.''',
        exceptions='The modules of the partition, as lists of nodes,',
        visit='sampleDegree', step='sampleWeight',
        **{'import': 'Rosvall2009.MappingFlow.SampleNetwork'}),
    'Comparison/FlowCertificate.lean': dict(
        name='Flow', title='network "flow" of Fig. 3', doc=FIG3 + 'of the four modules.',
        exceptions='The modules of the partition, as lists of nodes,',
        visit='flowVisit', step='flowStep', **{'import': 'Rosvall2009.Comparison.Rates'}),
    'Comparison/SourceSinkCertificate.lean': dict(
        name='SourceSink', title='network "source-sink" of Fig. 3', doc=FIG3 + '`9631`.',
        exceptions='The set of all nodes', visit='sourceSinkVisit', step='sourceSinkStep',
        **{'import': 'Rosvall2009.Comparison.Rates'})}


def main():
    check = sys.argv[1:] == ['--check']
    if sys.argv[1:] and not check:
        sys.exit(__doc__)
    stale = []
    for file, text in MODULES.items():
        new = Search(**NETWORKS[text['name']]).lean(text)
        if check:
            if (ROOT / file).read_text() != new:
                stale.append(file)
        else:
            (ROOT / file).write_text(new)
    if stale:
        sys.exit('differs from the generator: ' + ', '.join(stale))


if __name__ == '__main__':
    main()
