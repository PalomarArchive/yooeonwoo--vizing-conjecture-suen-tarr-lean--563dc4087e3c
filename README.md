# Suen–Tarr (2012) and Clark–Suen (2000) Inequalities for Vizing's Conjecture in Lean 4

A standalone, sorry-free Lean 4 / Mathlib (`v4.35.0-rc2`) formalization of two benchmark partial results toward Vizing's conjecture on the domination number of Cartesian graph products:

1. **Suen–Tarr (2012)** (`VizingConjecture.vizing_conjecture.variants.suen_tarr`):
   $$\gamma(G)\,\gamma(H) + \min\{\gamma(G), \gamma(H)\} \le 2\,\gamma(G \,\square\, H).$$
2. **Clark–Suen (2000)** (`VizingConjecture.vizing_conjecture.variants.clark_suen`):
   $$\gamma(G)\,\gamma(H) \le 2\,\gamma(G \,\square\, H).$$

Both declarations and the inlined `SimpleGraph.dominationNumber` definitions match [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/VizingConjecture.lean) verbatim.

## Proof Outline

For any minimum dominating set $D$ of $G \,\square\, H$ and any minimum dominating set $S$ of $G$, we partition $V(G)$ into closed-neighborhood cells $\pi_u$ ($u \in S$) and define vertical projection sets $P_u \subseteq V(H)$ and horizontal domination levels $L_u \subseteq V(H)$. Double counting yields $\sum_{u \in S} |P_u| \le |D|$, $\sum_{u \in S} |L_u| \le |D|$, and $\gamma(H) + |P_u \cap L_u| \le |P_u| + |L_u|$ for every $u \in S$, giving a one-sided dichotomy: either $\gamma(G)(\gamma(H) + 1) \le 2|D|$ or some vertical fiber $\{u_0\} \times V(H)$ is disjoint from $D$. Applying the same dichotomy symmetrically to $(H, G)$ rules out simultaneous empty fibers in both coordinates.

## Verification

```bash
lake build
lake env leanchecker Solution
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

## License

Apache-2.0. See [LICENSE](LICENSE).
