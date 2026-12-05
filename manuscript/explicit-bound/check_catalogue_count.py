"""Compare a nine-position catalogue with the Burnside count of graph classes."""

from collections import Counter
from itertools import combinations
from math import factorial, gcd, prod
from pathlib import Path
from struct import Struct


def partitions(n, minimum=1):
    if n == 0:
        yield ()
    for part in range(minimum, n + 1):
        for tail in partitions(n - part, part):
            yield (part, *tail)


def count_graph_classes(n):
    group_order = factorial(n)
    total = 0
    for parts in partitions(n):
        centralizer = prod(length**multiplicity * factorial(multiplicity)
                           for length, multiplicity in Counter(parts).items())
        conjugates, remainder = divmod(group_order, centralizer)
        assert remainder == 0
        edge_orbits = sum(length//2 for length in parts)
        edge_orbits += sum(gcd(a, b) for a, b in combinations(parts, 2))
        total += conjugates * (1 << edge_orbits)
    answer, remainder = divmod(total, group_order)
    assert remainder == 0
    return answer


def check_catalogue(path, size):
    record = Struct('<9HQ')
    previous = None
    data = path.read_bytes()
    assert len(data) == size * record.size
    for row in record.iter_unpack(data):
        key, mask = row[:9], row[9]
        assert max(key) < 12346 and mask < 1 << 36
        assert all(a <= b for a, b in zip(key, key[1:]))
        assert previous is None or previous < key
        previous = key


if __name__ == '__main__':
    from argparse import ArgumentParser

    parser = ArgumentParser(description=__doc__)
    parser.add_argument('catalogue', type=Path, nargs='?')
    args = parser.parse_args()
    assert __debug__
    counts = [count_graph_classes(n) for n in range(10)]
    print('Graph classes by order:', *counts)
    if args.catalogue is not None:
        check_catalogue(args.catalogue, counts[-1])
        print(f'PASS: {counts[-1]} strictly ordered deck keys')

