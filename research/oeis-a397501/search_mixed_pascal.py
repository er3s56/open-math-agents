"""Search equalities of at most four mixed Pascal atoms in odd half rows."""

import argparse
import json
import time
from pathlib import Path


def row(n):
    coefficients = [1]
    for i in range(n // 2):
        coefficients.append(coefficients[-1] * (n - i) // (i + 1))
    return coefficients


def search(n, adjacent):
    weights = row(n)
    width = len(weights)
    atoms = {(0, 0)}
    alt_weight = alt_code = last_code = last_weight = 0
    for i, weight in enumerate(weights):
        code = 1 << (4 * i)
        alt_weight, alt_code = weight - alt_weight, code - alt_code
        atoms.update(((weight, code), (alt_weight, alt_code)))
        if adjacent and i:
            atoms.add((weight + last_weight, code + last_code))
        last_weight, last_code = weight, code
    pairs = sorted(atoms)
    values = [w for w, _ in pairs]
    codes = [c for _, c in pairs]
    size = len(values)
    offsets = ((1 << (4 * width)) - 1) // 15
    universe = (1 << width) - 1
    tried, relations = set(), {}
    witness = None

    def indices(mask):
        return [i for i in range(width) if mask >> i & 1]

    def subset_weight(mask):
        return sum(weights[i] for i in indices(mask))

    def consider(raw):
        nonlocal witness
        raw = abs(raw)
        if not raw or raw in tried:
            return
        tried.add(raw)
        encoded = 8 * offsets + raw
        positive = negative = 0
        for i in range(width):
            digit = encoded & 15
            if digit == 9:
                positive |= 1 << i
            elif digit == 7:
                negative |= 1 << i
            elif digit != 8:
                return
            encoded >>= 4
        assert not encoded and positive and negative
        assert subset_weight(positive) == subset_weight(negative)
        if (positive | negative) == universe and witness is None:
            assert subset_weight(positive) == 1 << (n - 2)
            witness = dict(kind="symmetric quarters", row=n, half_subset=indices(positive))
        for other_pos, other_neg in relations.values():
            for left, right in ((other_pos, other_neg), (other_neg, other_pos)):
                if positive & right or negative & left:
                    continue
                source = positive | left
                targets = (source, (source ^ positive) | negative, (source ^ left) | right)
                assert len(set(targets)) == 3
                assert len({subset_weight(mask) for mask in targets}) == 1
                if witness is None:
                    witness = dict(kind="triple", row=n, subsets=[indices(mask) for mask in targets])
        relations[raw] = positive, negative

    first, extras = {}, {}
    for i, value in enumerate(values):
        for j in range(i + 1):
            total = value + values[j]
            packed = i * size + j
            prior = first.get(total)
            if prior is None:
                first[total] = packed
            else:
                alternatives = extras.setdefault(total, [])
                left = codes[i] + codes[j]
                for old in [prior, *alternatives]:
                    k, l = divmod(old, size)
                    consider(left - codes[k] - codes[l])
                alternatives.append(packed)
    for i, value in enumerate(values):
        for j in range(i + 1):
            diff = value - values[j]
            prior = first.get(diff)
            if prior is not None:
                for old in [prior, *extras.get(diff, ())]:
                    k, l = divmod(old, size)
                    consider(codes[i] - codes[j] - codes[k] - codes[l])
    return len(relations), witness


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("first", type=int)
    parser.add_argument("last", type=int)
    parser.add_argument("--adjacent", action="store_true")
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    assert args.first >= 3 and args.first % 2 == 1 and args.last >= args.first
    started = time.monotonic()
    rows = {}
    for n in range(args.first, args.last + 1, 2):
        count, witness = search(n, args.adjacent)
        if count:
            rows[n] = count
        if witness:
            print(json.dumps(witness), flush=True)
        if witness or n == args.last or (n - args.first) % 100 == 0:
            record = dict(first=args.first, through=n, adjacent=args.adjacent,
                          nonzero_rows=rows, witness=witness)
            args.output.write_text(json.dumps(record, indent=2), encoding="utf-8")
            print(n, len(rows), round(time.monotonic() - started, 1), flush=True)
        if witness:
            break


if __name__ == "__main__":
    main()
