"""A second, scale-free exhaustive search. No third-party packages."""
from math import lcm, isqrt
from itertools import combinations
import json
from pathlib import Path


def divisors(n):
    for d in range(1, isqrt(n)+1):
        if n % d == 0:
            yield d
            if n != d*d:
                yield n//d


def optimum(k, price):
    if k == 2:
        return 1, (1,)
    # Write b_min=a. Every other entry has the form a*(1+1/u).
    # The largest u is at most sqrt(price), and a is the lcm at an optimum.
    bound = isqrt(price)
    minimum = price+1, ()
    count = 0

    def visit(U, A, candidates):
        nonlocal minimum, count
        count += 1
        need = k-2-len(U)
        if len(candidates) < need:
            return
        if not need:
            B = (A,) + tuple(A+A//u for u in reversed(U))
            assert all(i % (j-i) == 0 for i, j in combinations(B, 2))
            total = sum(B) + sum(i*j//(j-i) for i, j in combinations(B, 2))
            minimum = min(minimum, (total, B))
            return
        for index, u in enumerate(candidates):
            if index+need > len(candidates):
                break
            scale = lcm(A, u)
            lower = (k-1)**2 - (k-2) + sum(U) + u*need + need*(need-1)//2
            if scale*lower > minimum[0]:
                continue
            eligible = [v for v in candidates[index+1:]
                        if (u*(u+1)) % (v-u) == 0 and
                        lcm(scale, v)*lower <= minimum[0]]
            visit(U+(u,), scale, eligible)

    for u in range(1, bound+1):
        if u*((k-1)**2 + (u-1)*(k-2)) > minimum[0]:
            break
        A = sorted(u+v*w for v in divisors(u) for w in divisors(u+1) if u+v*w <= bound)
        visit((u,), u, A)
    total, B = minimum
    assert total <= price
    return total, B


def run():
    path = Path(__file__).resolve().parents[1] / 'docs' / 'prices.json'
    items = json.loads(path.read_text())['results']
    items['9'] = dict(price=63261004529, minimal_price=False)
    output = {}
    for k, candidate in items.items():
        total, B = optimum(int(k), candidate['price'])
        M = lcm(*B)
        A = sorted([0]+[M//b for b in B])
        assert all(x % (y-x) == M % (y-x) == 0 for x, y in combinations(A, 2))
        assert total == sum(M//(y-x) for x, y in combinations(A, 2))
        assert not candidate['minimal_price'] or candidate['price'] == total
        output[k] = dict(minimum=total, sites=A, modulus=M, reciprocal=B)
    print(json.dumps(output, indent=2))


if __name__ == '__main__':
    run()
