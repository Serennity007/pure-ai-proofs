#!/usr/bin/env python3
"""Render the lemma dependency DAG (JSON from tools/Dag.lean) as a PNG."""
import json
import sys
from collections import defaultdict

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import networkx as nx

MAIN = {
    "Proofs.infinitely_many_primes",
    "Proofs.infinitely_many_primes_three_mod_four",
    "Proofs.irrational_sqrt_prime",
    "Proofs.irrational_sqrt_two",
    "Proofs.cantor_no_surjective",
    "Proofs.prime_factorization_perm",
    "Proofs.prime_factorization_unique_counts",
    "Proofs.prime_dvd_mul",
}


def main(src: str, dst: str, title: str) -> None:
    with open(src, "r", encoding="utf-8") as f:
        data = json.load(f)
    nodes = data["nodes"]
    edges = data["edges"]
    g = nx.DiGraph()
    kind = {}
    for n in nodes:
        g.add_node(n["id"])
        kind[n["id"]] = n["kind"]
    for e in edges:
        g.add_edge(e["from"], e["to"])

    depth = {}
    for n in reversed(list(nx.topological_sort(g))):
        succ = list(g.successors(n))
        depth[n] = 0 if not succ else 1 + max(depth[s] for s in succ)
    by_depth = defaultdict(list)
    for n in g.nodes:
        by_depth[depth[n]].append(n)
    for d in by_depth:
        by_depth[d].sort()

    pos = {}
    for d, ns in by_depth.items():
        for i, n in enumerate(ns):
            pos[n] = (d * 2.4, (len(ns) - 1) / 2.0 - i)

    fig_w = max(9.0, 2.3 * (max(depth.values()) + 1) + 2.0)
    max_layer = max(len(ns) for ns in by_depth.values())
    fig_h = max(5.0, 0.55 * max_layer + 1.2)
    fig, ax = plt.subplots(figsize=(fig_w, fig_h))

    for a, b in g.edges:
        ax.annotate("", xy=pos[b], xytext=pos[a],
                    arrowprops=dict(arrowstyle="-|>", color="#9ca3af",
                                    lw=0.85, shrinkA=3, shrinkB=3,
                                    connectionstyle="arc3,rad=0.06"), zorder=1)

    fill = {"def": "#dbeafe", "theorem": "#dcfce7", "inductive": "#fef9c3"}
    for n in g.nodes:
        is_main = n in MAIN
        box = dict(boxstyle="round,pad=0.34",
                   facecolor=fill.get(kind.get(n, "theorem"), "#f3f4f6"),
                   edgecolor="#ea580c" if is_main else "#475569",
                   linewidth=1.9 if is_main else 0.9)
        ax.text(pos[n][0], pos[n][1], n.replace("Proofs.", ""),
                fontsize=7.6 if not is_main else 8.2,
                fontweight="bold" if is_main else "normal",
                ha="center", va="center", bbox=box, zorder=3)

    ax.set_title(title, fontsize=12, pad=14)
    ys = [p[1] for p in pos.values()]
    ax.set_xlim(-1.8, max(depth.values()) * 2.4 + 1.8)
    ax.set_ylim(min(ys) - 1.0, max(ys) + 1.0)
    ax.axis("off")
    fig.tight_layout()
    fig.savefig(dst, dpi=200, bbox_inches="tight", facecolor="white")
    print("wrote", dst, "nodes", len(nodes), "edges", len(edges),
          "layers", max(depth.values()) + 1)


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2],
         sys.argv[3] if len(sys.argv) > 3 else "lemma dependency DAG")
