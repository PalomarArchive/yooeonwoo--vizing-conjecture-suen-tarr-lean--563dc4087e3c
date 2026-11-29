/-
Copyright 2026 Eonwoo Yoo.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import VizingSuenTarr.Defs
public import VizingSuenTarr.Proof

@[expose] public section

open SimpleGraph

namespace VizingConjecture

/--
**The Clark–Suen inequality (2000).**

For all finite simple graphs $G$ and $H$,
$\gamma(G \,\square\, H) \ge \tfrac12\,\gamma(G)\,\gamma(H)$; that is, Vizing's conjecture holds
up to a factor of $2$.
-/
theorem vizing_conjecture.variants.clark_suen
    {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β) :
    G.dominationNumber * H.dominationNumber ≤ 2 * (G □ H).dominationNumber :=
  VizingSuenTarrProof.clark_suen_proof G H

/--
**The Suen–Tarr inequality (2012).**

For all finite simple graphs $G$ and $H$,
$\gamma(G \,\square\, H) \ge \tfrac12\,\gamma(G)\,\gamma(H) +
\tfrac12\min\{\gamma(G), \gamma(H)\}$, improving the Clark–Suen bound.
-/
theorem vizing_conjecture.variants.suen_tarr
    {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β) :
    G.dominationNumber * H.dominationNumber + min G.dominationNumber H.dominationNumber ≤
      2 * (G □ H).dominationNumber :=
  VizingSuenTarrProof.suen_tarr_proof G H

end VizingConjecture
