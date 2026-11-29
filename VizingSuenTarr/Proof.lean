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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

namespace SimpleGraph

private lemma exists_isNDominatingSet_dominationNumber
    {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) :
    ∃ D : Finset α, G.IsNDominatingSet G.dominationNumber D := by
  have hne : {n | ∃ D : Finset α, G.IsNDominatingSet n D}.Nonempty :=
    ⟨_, Finset.univ, ⟨fun v => Or.inl (Finset.mem_univ v), rfl⟩⟩
  exact Nat.sInf_mem hne

private lemma dominationNumber_le_of_isDominating
    {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    (D : Finset α) (hD : G.IsDominating D) :
    G.dominationNumber ≤ D.card :=
  Nat.sInf_le ⟨D, hD, rfl⟩

end SimpleGraph

/-!
# The Suen–Tarr (2012) and Clark–Suen (2000) Inequalities for Vizing's Conjecture

We prove the Suen–Tarr inequality:
$$\gamma(G)\gamma(H) + \min(\gamma(G), \gamma(H)) \le 2\gamma(G \,\square\, H)$$
(`VizingConjecture.vizing_conjecture.variants.suen_tarr`), and deduce the Clark–Suen inequality
$$\gamma(G)\gamma(H) \le 2\gamma(G \,\square\, H)$$
(`VizingConjecture.vizing_conjecture.variants.clark_suen`) as an immediate corollary.

## Proof idea

Let $D$ be a minimum dominating set of $G \,\square\, H$. We first prove a one-sided dichotomy:
for any graphs $G, H$ and any dominating set $D$ of $G \,\square\, H$, either
$$\gamma(G)(\gamma(H) + 1) \le 2|D|$$
or there exists a vertex $u \in V(G)$ whose entire vertical fiber $\{u\} \times V(H)$ is disjoint
from $D$.

To see this, take a minimum dominating set $S$ of $G$ ($|S| = \gamma(G)$) and assign each vertex
$x \in V(G)$ to a vertex $\mathrm{assign}(x) \in S$ in its closed neighborhood, with
$\mathrm{assign}(u) = u$ for $u \in S$. This partitions $V(G)$ into cells
$\pi_u = \{x : \mathrm{assign}(x) = u\}$ with $u \in \pi_u \subseteq N_G[u]$.
For each $u \in S$, define:
- $P_u = \{v \in V(H) : \exists x \in \pi_u,\, (x, v) \in D\}$ (vertical projections from $\pi_u$),
- $L_u = \{v \in V(H) : \pi_u \subseteq N_G[D_v]\}$, where $D_v = \{x \in V(G) : (x, v) \in D\}$
  (levels where $\pi_u$ is horizontally dominated by $D_v$).

Then:
1. $\sum_{u \in S} |P_u| \le |D|$ since the cells $\pi_u$ are pairwise disjoint.
2. $\sum_{u \in S} |L_u| = \sum_{v \in V(H)} |\{u \in S : v \in L_u\}| \le \sum_{v \in V(H)} |D_v| = |D|$,
   because for each $v \in V(H)$ the set $D_v \cup \{u \in S : v \notin L_u\}$ dominates $G$.
3. For each $u \in S$, the set $P_u \cup L_u$ dominates $H$ (any $v \notin N_H[P_u]$ cannot have
   any vertex of $\pi_u \times \{v\}$ vertically dominated, so $\pi_u \subseteq N_G[D_v]$, i.e.,
   $v \in L_u$). Hence $\gamma(H) + |P_u \cap L_u| \le |P_u| + |L_u|$.
4. If $P_u \cap L_u = \varnothing$ for some $u \in S$, then $(u, v) \notin D$ for every $v \in V(H)$:
   otherwise $(u, v) \in D$ would yield both $v \in P_u$ (as $u \in \pi_u$) and $v \in L_u$
   (as $\pi_u \subseteq N_G[u] \subseteq N_G[D_v]$).

If $P_u \cap L_u \neq \varnothing$ for all $u \in S$, summing (3) over $u \in S$ and applying
(1)–(2) gives $\gamma(G)(\gamma(H) + 1) \le 2|D|$. Otherwise some $u_0 \in V(G)$ has
$(u_0, v) \notin D$ for all $v \in V(H)$. Applying the same one-sided dichotomy to $(H, G)$ and
the swapped dominating set $D' = \{(v, u) : (u, v) \in D\}$ either gives
$\gamma(H)(\gamma(G) + 1) \le 2|D|$ or produces $v_0 \in V(H)$ with $(u, v_0) \notin D$ for all
$u \in V(G)$; the latter is impossible because then $(u_0, v_0)$ would not be dominated by $D$.
In either surviving case we obtain
$\gamma(G)\gamma(H) + \min(\gamma(G), \gamma(H)) \le 2|D|$.
-/

namespace VizingSuenTarrProof

open SimpleGraph

/-- One-sided dichotomy for a dominating set `D` of `G □ H`: either
`γ(G) * (γ(H) + 1) ≤ 2 * |D|`, or some vertical fiber `{u} × V(H)` is completely disjoint
from `D`. -/
private lemma suen_tarr_one_sided
    {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β)
    (D : Finset (α × β)) (hD : (G □ H).IsDominating (D : Set (α × β))) :
    G.dominationNumber * (H.dominationNumber + 1) ≤ 2 * D.card ∨
      ∃ u : α, ∀ v : β, (u, v) ∉ D := by
  classical
  obtain ⟨S, hS_dom, hS_card⟩ := SimpleGraph.exists_isNDominatingSet_dominationNumber G
  let assign : α → α := fun x =>
    if hx : x ∈ S then x
    else Classical.choose ((hS_dom x).resolve_left (by simpa using hx))
  have hassign_mem : ∀ x : α, assign x ∈ S := by
    intro x
    by_cases hx : x ∈ S
    · simp [assign, hx]
    · simp only [assign, dif_neg hx]
      exact Finset.mem_coe.mp (Classical.choose_spec ((hS_dom x).resolve_left (by simpa using hx))).1
  have hassign_self : ∀ u ∈ S, assign u = u := fun u hu => by simp [assign, hu]
  have hassign_adj : ∀ x : α, x = assign x ∨ G.Adj x (assign x) := by
    intro x
    by_cases hx : x ∈ S
    · exact Or.inl (by simp [assign, hx])
    · simp only [assign, dif_neg hx]
      exact Or.inr (Classical.choose_spec ((hS_dom x).resolve_left (by simpa using hx))).2
  let Dv (v : β) : Finset α := Finset.univ.filter (fun x => (x, v) ∈ D)
  let P (u : α) : Finset β :=
    Finset.univ.filter (fun v => ∃ x : α, assign x = u ∧ (x, v) ∈ D)
  let L (u : α) : Finset β :=
    Finset.univ.filter (fun v => ∀ x : α, assign x = u → x ∈ Dv v ∨ ∃ y ∈ Dv v, G.Adj x y)
  have hsumP : ∑ u ∈ S, (P u).card ≤ D.card := by
    let T : Finset (α × β) := S.biUnion (fun u => (P u).image (fun v => (u, v)))
    have hT_card : T.card = ∑ u ∈ S, (P u).card := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun u _ => ?_
        exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
      · intro u₁ _ u₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        simp only [Finset.mem_image] at hp₁ hp₂
        obtain ⟨_, _, rfl⟩ := hp₁
        obtain ⟨_, _, h2⟩ := hp₂
        exact hne (Prod.mk.inj h2).1.symm
    have hT_sub : T ⊆ D.image (fun p => (assign p.1, p.2)) := by
      intro p hp
      simp only [T, Finset.mem_biUnion, Finset.mem_image] at hp
      obtain ⟨u, _, v, hvP, rfl⟩ := hp
      obtain ⟨x, hx, hxv⟩ := (Finset.mem_filter.mp hvP).2
      exact Finset.mem_image.mpr ⟨(x, v), hxv, by simp [hx]⟩
    calc
      ∑ u ∈ S, (P u).card = T.card := hT_card.symm
      _ ≤ (D.image (fun p => (assign p.1, p.2))).card := Finset.card_le_card hT_sub
      _ ≤ D.card := Finset.card_image_le
  have hsumL : ∑ u ∈ S, (L u).card ≤ D.card := by
    let C (v : β) : Finset α := S.filter (fun u => v ∈ L u)
    have hdouble : ∑ u ∈ S, (L u).card = ∑ v : β, (C v).card := by
      calc
        ∑ u ∈ S, (L u).card
            = ∑ u ∈ S, ∑ v : β, if v ∈ L u then 1 else 0 := by
                refine Finset.sum_congr rfl fun u _ => ?_
                rw [← Finset.card_filter]
                congr 1
                ext v
                simp
        _ = ∑ v : β, ∑ u ∈ S, if v ∈ L u then 1 else 0 := Finset.sum_comm
        _ = ∑ v : β, (C v).card := by
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [← Finset.card_filter]
    have hC_le : ∀ v : β, (C v).card ≤ (Dv v).card := by
      intro v
      let A : Finset α := Dv v ∪ (S \ C v)
      have hA_dom : G.IsDominating (A : Set α) := by
        intro x
        set u := assign x with hu_def
        have huS : u ∈ S := hassign_mem x
        by_cases huC : u ∈ C v
        · have hvL : v ∈ L u := (Finset.mem_filter.mp huC).2
          rcases (Finset.mem_filter.mp hvL).2 x hu_def.symm with hxDv | ⟨y, hyDv, hadj⟩
          · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_union_left _ hxDv))
          · exact Or.inr ⟨y, Finset.mem_coe.mpr (Finset.mem_union_left _ hyDv), hadj⟩
        · have huA : u ∈ A := Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨huS, huC⟩)
          rcases hassign_adj x with hxu | hadj
          · rw [← hu_def] at hxu
            exact Or.inl (Finset.mem_coe.mpr (hxu ▸ huA))
          · rw [← hu_def] at hadj
            exact Or.inr ⟨u, Finset.mem_coe.mpr huA, hadj⟩
      have hdom_le : G.dominationNumber ≤ A.card :=
        SimpleGraph.dominationNumber_le_of_isDominating G A hA_dom
      have hA_card : A.card ≤ (Dv v).card + (S \ C v).card := Finset.card_union_le _ _
      have hsdiff : (S \ C v).card + (C v).card = S.card :=
        Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ S)
      omega
    have hsumDv : ∑ v : β, (Dv v).card = D.card := by
      let U : Finset (α × β) := Finset.univ.biUnion (fun v : β => (Dv v).image (fun x => (x, v)))
      have hU_eq : U = D := by
        ext ⟨x, v⟩
        simp [U, Dv]
      rw [← hU_eq, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun v _ => ?_
        exact (Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)).symm
      · intro v₁ _ v₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        simp only [Finset.mem_image] at hp₁ hp₂
        obtain ⟨_, _, rfl⟩ := hp₁
        obtain ⟨_, _, h2⟩ := hp₂
        exact hne (Prod.mk.inj h2).2.symm
    calc
      ∑ u ∈ S, (L u).card = ∑ v : β, (C v).card := hdouble
      _ ≤ ∑ v : β, (Dv v).card := Finset.sum_le_sum fun v _ => hC_le v
      _ = D.card := hsumDv
  have hPL_dom : ∀ u ∈ S, H.dominationNumber + (P u ∩ L u).card ≤ (P u).card + (L u).card := by
    intro u _
    have hdomH : H.IsDominating ((P u ∪ L u : Finset β) : Set β) := by
      intro v
      by_cases hcov : v ∈ P u ∨ ∃ v' ∈ P u, H.Adj v v'
      · rcases hcov with hvP | ⟨v', hv'P, hadj⟩
        · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_union_left _ hvP))
        · exact Or.inr ⟨v', Finset.mem_coe.mpr (Finset.mem_union_left _ hv'P), hadj⟩
      · refine Or.inl (Finset.mem_coe.mpr (Finset.mem_union_right _ ?_))
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, fun x hx => ?_⟩
        rcases hD (x, v) with hmem | ⟨⟨x', v'⟩, hpD, hadj⟩
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ x, Finset.mem_coe.mp hmem⟩)
        · rw [SimpleGraph.boxProd_adj] at hadj
          rcases hadj with ⟨hGadj, rfl⟩ | ⟨hHadj, rfl⟩
          · exact Or.inr ⟨x', Finset.mem_filter.mpr ⟨Finset.mem_univ x', Finset.mem_coe.mp hpD⟩,
              hGadj⟩
          · exfalso
            have hv'P : v' ∈ P u :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ v', ⟨x, hx, Finset.mem_coe.mp hpD⟩⟩
            exact hcov (Or.inr ⟨v', hv'P, hHadj⟩)
    have h1 : H.dominationNumber ≤ (P u ∪ L u).card :=
      SimpleGraph.dominationNumber_le_of_isDominating H (P u ∪ L u) hdomH
    have h2 : (P u ∪ L u).card + (P u ∩ L u).card = (P u).card + (L u).card :=
      Finset.card_union_add_card_inter (P u) (L u)
    omega
  have hcenter : ∀ u ∈ S, ¬ (P u ∩ L u).Nonempty → ∀ v : β, (u, v) ∉ D := by
    intro u huS hne v huvD
    have hvP : v ∈ P u :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨u, hassign_self u huS, huvD⟩⟩
    have hvL : v ∈ L u := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, fun x hx => ?_⟩
      have huDv : u ∈ Dv v := Finset.mem_filter.mpr ⟨Finset.mem_univ u, huvD⟩
      rcases hassign_adj x with hxu | hadj
      · rw [hx] at hxu
        exact Or.inl (hxu ▸ huDv)
      · rw [hx] at hadj
        exact Or.inr ⟨u, huDv, hadj⟩
    exact hne ⟨v, Finset.mem_inter.mpr ⟨hvP, hvL⟩⟩
  by_cases hall : ∀ u ∈ S, (P u ∩ L u).Nonempty
  · left
    have hsum : ∑ u ∈ S, (H.dominationNumber + 1) ≤ ∑ u ∈ S, ((P u).card + (L u).card) := by
      refine Finset.sum_le_sum fun u hu => ?_
      have h1 := hPL_dom u hu
      have h2 : 1 ≤ (P u ∩ L u).card := Finset.card_pos.mpr (hall u hu)
      omega
    simp only [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, hS_card] at hsum
    omega
  · right
    have hex : ∃ u ∈ S, ¬ (P u ∩ L u).Nonempty := by
      by_contra h
      exact hall fun u hu => not_not.mp fun hne => h ⟨u, hu, hne⟩
    obtain ⟨u, huS, hne⟩ := hex
    exact ⟨u, hcenter u huS hne⟩

end VizingSuenTarrProof

open SimpleGraph in
public theorem VizingSuenTarrProof.suen_tarr_proof
    {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β) :
    G.dominationNumber * H.dominationNumber + min G.dominationNumber H.dominationNumber ≤
      2 * (G □ H).dominationNumber := by
  obtain ⟨D, hD, hD_card⟩ := SimpleGraph.exists_isNDominatingSet_dominationNumber (G □ H)
  rw [← hD_card]
  rcases VizingSuenTarrProof.suen_tarr_one_sided G H D hD with hG | ⟨u₀, hu₀⟩
  · have hmin : min G.dominationNumber H.dominationNumber ≤ G.dominationNumber := min_le_left _ _
    have hmul : G.dominationNumber * (H.dominationNumber + 1) =
        G.dominationNumber * H.dominationNumber + G.dominationNumber := by ring
    omega
  · let D' : Finset (β × α) := D.image Prod.swap
    have hD'_card : D'.card = D.card := Finset.card_image_of_injective D Prod.swap_injective
    have hD'_dom : (H □ G).IsDominating (D' : Set (β × α)) := by
      intro ⟨v, u⟩
      rcases hD (u, v) with hmem | ⟨⟨u', v'⟩, hpD, hadj⟩
      · exact Or.inl (Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨(u, v), Finset.mem_coe.mp hmem, rfl⟩))
      · refine Or.inr ⟨(v', u'), Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨(u', v'), Finset.mem_coe.mp hpD, rfl⟩), ?_⟩
        rw [SimpleGraph.boxProd_adj] at hadj ⊢
        rcases hadj with ⟨hGadj, rfl⟩ | ⟨hHadj, rfl⟩
        · exact Or.inr ⟨hGadj, rfl⟩
        · exact Or.inl ⟨hHadj, rfl⟩
    rcases VizingSuenTarrProof.suen_tarr_one_sided H G D' hD'_dom with hH | ⟨v₀, hv₀⟩
    · rw [hD'_card] at hH
      have hmin : min G.dominationNumber H.dominationNumber ≤ H.dominationNumber := min_le_right _ _
      have hmul : H.dominationNumber * (G.dominationNumber + 1) =
          G.dominationNumber * H.dominationNumber + H.dominationNumber := by ring
      omega
    · exfalso
      have hv₀' : ∀ u : α, (u, v₀) ∉ D := fun u huD =>
        hv₀ u (Finset.mem_image.mpr ⟨(u, v₀), huD, rfl⟩)
      rcases hD (u₀, v₀) with hmem | ⟨⟨u', v'⟩, hpD, hadj⟩
      · exact hu₀ v₀ (Finset.mem_coe.mp hmem)
      · rw [SimpleGraph.boxProd_adj] at hadj
        rcases hadj with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact hv₀' u' (Finset.mem_coe.mp hpD)
        · exact hu₀ v' (Finset.mem_coe.mp hpD)

open SimpleGraph in
public theorem VizingSuenTarrProof.clark_suen_proof
    {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β) :
    G.dominationNumber * H.dominationNumber ≤ 2 * (G □ H).dominationNumber := by
  have h := VizingSuenTarrProof.suen_tarr_proof G H
  omega
