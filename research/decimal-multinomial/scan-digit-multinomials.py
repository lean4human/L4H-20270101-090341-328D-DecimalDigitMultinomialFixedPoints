import argparse
from collections import Counter
from math import comb
from time import monotonic

parser = argparse.ArgumentParser()
parser.add_argument('limit', type=int)
parser.add_argument('--start', type=int, default=1, help='first nonzero-digit count to check')
args = parser.parse_args()
if args.limit < 1 or not 1 <= args.start <= args.limit:
    parser.error('require 1 <= start <= limit')
started = monotonic()
binomials = [[comb(s + d, d) for d in range(10)] for s in range(9 * args.limit + 1)]
visited = [0] * (args.limit + 1)
fixed = []
key = [0] * 10

# Twice the 3-adic valuation of a multinomial is the sum of the base-three
# digit sums of its entries minus the base-three digit sum of their sum.
# With k nonzero entries, the former is at least k. If 3**t > 9*k, the
# latter is at most 2*t. A difference of at least four forces divisibility by 9.
divisible_by_nine = [False] * (args.limit + 1)
places, power = 0, 1
for size in range(1, args.limit + 1):
    while power <= 9 * size:
        places += 1
        power *= 3
    divisible_by_nine[size] = size >= 2 * places + 4


def visit(first, length, digit_sum, coefficient):
    if length >= args.start:
        visited[length] += 1
        residue = 0 if divisible_by_nine[length] else coefficient % 9
        if residue == digit_sum % 9:
            text = str(coefficient).replace('0', '')
            if len(text) == length and all(text.count(str(d)) == key[d] for d in range(1, 10)):
                assert sum(map(int, str(coefficient))) == digit_sum
                actual = Counter(map(int, str(coefficient)))
                assert all(actual[d] == key[d] for d in range(1, 10))
                fixed.append(coefficient)
                print('Fixed point:', coefficient, 'nonzero digits:', length, flush=True)
    if length == args.limit:
        return
    for digit in range(first, 10):
        key[digit] += 1
        visit(digit, length + 1, digit_sum + digit, coefficient * binomials[digit_sum][digit])
        key[digit] -= 1


try:
    visit(1, 0, 0, 1)
    lengths = range(args.start, args.limit + 1)
    expected = [comb(k + 8, 8) for k in lengths]
    assert visited[args.start:] == expected
    print('Nonzero-digit range:', args.start, args.limit)
    print('Distinct multisets by nonzero-digit count:', expected)
    print('Total checked:', sum(visited))
    print('Fixed points:', sorted(fixed))
    print('Stop reason: exhausted the requested nonzero-digit bound.')
finally:
    print(f'Elapsed seconds: {monotonic() - started:.3f}')
