"""Exhaust the short graphs on nine vertices with a marked diameter tetrahedron."""
from itertools import combinations, combinations_with_replacement, permutations

BASE = range(4)
OUT = range(4, 9)
V = set(range(9))


def cases():
    for masks in combinations_with_replacement(range(1, 16), 5):
        supports = [{i for i in BASE if mask & (1 << i)} for mask in masks]
        # Relabeling the base does not affect any test.
        if any(tuple(sorted(sum(1 << perm[i] for i in s) for s in supports)) < masks
               for perm in permutations(BASE)):
            continue
        possible = [(i,j) for i,j in combinations(OUT,2)
                    if not (supports[i-4] & supports[j-4])]
        for choice in range(1 << len(possible)):
            graph = [set() for _ in V]
            for j, neighbors in zip(OUT, supports):
                for i in neighbors:
                    graph[i].add(j)
                    graph[j].add(i)
            for k, (i,j) in enumerate(possible):
                if choice & (1 << k):
                    graph[i].add(j)
                    graph[j].add(i)
            yield graph


def independent(graph, vertices):
    return all(not (graph[i] & vertices) for i in vertices)


def two_singletons(graph, base):
    outside = V - base
    for i,j in combinations(outside,2):
        a,b = graph[i] & base, graph[j] & base
        if len(a) == len(b) == 1 and a != b and independent(graph, outside - {i,j}):
            return True
    return False


def final_case(graph, base):
    outside = V - base
    for tip in outside:
        if graph[tip] != base:
            continue
        rim = outside - {tip}
        if all(len(graph[i] & base) == 2 and len(graph[i] & rim) == 1 for i in rim):
            return True
    return False


def main():
    if not __debug__:
        raise SystemExit("Run without -O.")
    total = survived = singles = final = 0
    for graph in cases():
        total += 1
        if any(graph[i] & graph[j] for i in V for j in graph[i]):
            continue
        bases = [s for s in map(set, combinations(V, 4)) if independent(graph,s)]
        if any(not set.union(*(graph[i] for i in s)) >= V-s for s in bases):
            continue
        if any(len(a & b) < 2 for a,b in combinations(bases,2)):
            continue
        survived += 1
        if any(two_singletons(graph,b) for b in bases):
            singles += 1
            continue
        assert any(final_case(graph,b) for b in bases), graph
        final += 1
    assert (total, survived, singles, final) == (10117, 24, 23, 1)
    print(f"{total} choices, {survived} survived, {singles} two singletons, {final} final case.")


if __name__ == '__main__':
    main()
