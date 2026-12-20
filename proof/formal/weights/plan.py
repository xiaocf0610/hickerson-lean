"""Find a short partition. Lean recalculates all products and inequalities."""


def make_plan():
    primes = list(range(40001))
    for i in range(2, 201):
        if primes[i] == i:
            for j in range(i * i, 40001, i):
                primes[j] = 1
    bits = [0]
    acc = 1
    for p in primes[1:]:
        acc *= p
        bits.append(acc.bit_length() - 1)
    costs = [0, 736, 472, 400, 328, 270, 230, 199, 173, 154, 138]
    for a, b in [(2, 8000), (8001, 39999)]:
        cuts = []
        while a <= b:
            sub = sum((costs[i-1] - costs[i]) * bits[a//i] for i in range(2, 11))
            fac = max(0, a * (1000 * ((a**256).bit_length() - 1) - 1443 * 256))

            def check(x):
                upper = 736 * (bits[x] + 1) - sub
                if a <= 8000:
                    return (694 * upper < 4340000000 and
                            256000 * (upper + 9000) < 69 * max(66437 * 256000, fac))
                return 5 * 256000 * upper < 338 * fac

            if not check(a):
                raise ArithmeticError(a)
            while a <= b and check(a):
                a += 1
            cuts.append(a - 1)
        yield cuts


if __name__ == "__main__":
    for endpoints in make_plan():
        print(len(endpoints), endpoints)
