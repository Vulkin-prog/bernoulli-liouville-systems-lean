"""Exact finite Bayes decisions and a closed overlap formula for the worked example."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import prod
import json

MEAN = (1, 1, -1, Q(1, 2))
PAIR = (-1, 0)


def exact(D, N, L):
    """Joint enumeration. Only random input sites need to be branched on."""
    clocks = tuple(range(1-N-L, 1-N)) + (0,)
    sites = sorted({t+i for t in clocks for i in D})
    words = defaultdict(lambda: [Q(0), Q(0)])
    for j in range(4):
        raw = {i: MEAN[(j+i) % 4] for i in sites}
        noisy = [i for i in sites if raw[i] == Q(1, 2)]
        windows = [[t+i for i in D] for t in clocks]
        for vector in product((-1, 1), repeat=len(noisy)):
            mass = Q(3**vector.count(1), 4**(1+len(noisy)))
            raw.update(zip(noisy, vector))
            out = tuple(prod(raw[i] for i in win) for win in windows)
            words[out[:-1]][int(out[-1] == 1)] += mass
    assert sum(map(sum, words.values())) == 1
    return sum(map(max, words.values()))


def infinite(D, N):
    return Q(1, 2) + Q(1, 8)*sum(abs(prod(
        MEAN[(j+i) % 4] for i in D if i > max(D)-N)) for j in range(4))


def overlap(N, L):
    assert L >= 3 and N >= 1
    # j is the phase of the last target sign X_0.
    costs = []
    for j in range(4):
        count = sum((i+j) % 4 == 3 for i in range(-N-L, 1-N))
        v = MEAN[(j-1) % 4]
        if N == 1 and v == Q(1, 2):
            v = -1
        costs.append(Q(v*MEAN[j], 4**(1+count)))
    return sum(min(abs(costs[j]), abs(costs[j+2]))
               for j in (0, 1) if costs[j]*costs[j+2] < 0)


def run():
    out = {}
    for N in range(1, 9):
        best = infinite(PAIR, N)
        hits = []
        for L in range(3, 34):
            loss = overlap(N, L)
            result = exact(PAIR, N, L)
            assert best - result == loss
            assert 4*overlap(N, L+4) == loss
            hits.append(result)
        out[N] = dict(full=str(best), length_16=str(hits[13]),
                      losses_lengths_3_to_6=[str(best-x) for x in hits[:4]])
    assert out[1]['length_16'] == '1919/2048' and out[1]['full'] == '15/16'
    assert out[2]['length_16'] == '3581/4096' and out[2]['full'] == '7/8'
    triple = (0, 1, 3)
    series = [str(infinite(triple, n)) for n in range(1, 9)]
    assert series == ['15/16']*2+['7/8']+['13/16']*5
    print(json.dumps(dict(adjacent=out, exact_comparisons=8*31,
                          adjacent_lengths=[3, 33], triple_full_gaps_1_to_8=series), indent=2))


if __name__ == '__main__':
    run()
