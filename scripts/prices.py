"""Exhaustive search over reciprocal coordinates for divisible configurations."""
from math import lcm
from itertools import combinations
import json


def search(limit=20000, max_sites=12):
    # In b-coordinates each new integer must equal b_1 plus a divisor of b_1.
    divisors = [[] for _ in range(limit+1)]
    for i in range(1, limit+1):
        for j in range(i, limit+1, i):
            divisors[j].append(i)
    best = {}

    def visit(B, possible, price):
        k = len(B)+1
        if k not in best or (price, B) < best[k]:
            best[k] = price, B
        if k == max_sites:
            return
        for index, b in enumerate(possible):
            delta = b + sum(a*b//(b-a) for a in B)
            tail = [t for t in possible[index+1:] if b % (t-b) == 0]
            visit(B+(b,), tail, price+delta)

    for a in range(1, limit+1):
        visit((a,), [a+d for d in divisors[a]], a)
    rows = {}
    for k, (price, B) in best.items():
        M = lcm(*B)
        A = sorted([0] + [M//b for b in B])
        assert all(x % (y-x) == M % (y-x) == 0 for x, y in combinations(A, 2))
        assert price == sum(M//(y-x) for x, y in combinations(A, 2))
        # Every unsearched B has price at least |B|² times its first entry.
        rows[k] = dict(price=price, sites=A, reciprocal=B, modulus=M,
                       minimal_price=price <= (limit+1)*(k-1)**2)
    print(json.dumps(dict(first_entry_limit=limit, max_sites=max_sites, results=rows), indent=2))


if __name__ == '__main__':
    search()
