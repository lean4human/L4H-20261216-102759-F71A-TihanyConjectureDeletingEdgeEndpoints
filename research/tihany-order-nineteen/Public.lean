import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (V : Type*) [Fintype V] (G : SimpleGraph V) (k : ℕ),
    3 ≤ k →
    G.chromaticNumber = (k : ℕ∞) →
    G.CliqueFree k →
    ∃ u v : V, G.Adj u v ∧
      ((k - 1 : ℕ) : ℕ∞) ≤ (G.induce ({u, v} : Set V)ᶜ).chromaticNumber

section

namespace Tihany

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {u v : V}

/-- Split one independent color class between the two endpoint colors. -/
theorem colorable_of_missing_common_color {m : ℕ}
    (edge : G.Adj u v)
    (c : (G.induce ({u, v} : Set V)ᶜ).Coloring (Fin m))
    (i : Fin m)
    (missing : ∀ z : ↥(({u, v} : Set V)ᶜ), c z = i → G.Adj u z → ¬ G.Adj v z) :
    G.Colorable (m + 1) := by
  classical
  let D : Set V := ({u, v} : Set V)ᶜ
  let moved (z : D) : Prop := c z = i ∧ G.Adj u z
  let paint (x : V) : Option (Fin m) :=
    if hx : x ∈ D then
      if moved ⟨x, hx⟩ then none else some (c ⟨x, hx⟩)
    else if x = u then some i else none
  have not_u : u ∉ D := by simp [D]
  have not_v : v ∉ D := by simp [D]
  have paint_u : paint u = some i := by simp [paint, not_u]
  have paint_v : paint v = none := by simp [paint, not_v, edge.ne.symm]
  have on_rest (z : D) : paint z = if moved z then none else some (c z) := by
    simp [paint, z.property]
  have unpaint (z : D) : (paint z).getD i = c z := by
    rw [on_rest]
    by_cases h : moved z
    · simp [h, h.1]
    · simp [h]
  have u_rest (z : D) (h : G.Adj u z) : paint u ≠ paint z := by
    rw [paint_u, on_rest]
    by_cases color : c z = i
    · simp [moved, color, h]
    · simp [moved, color, Ne.symm color]
  have v_rest (z : D) (h : G.Adj v z) : paint v ≠ paint z := by
    have stationary : ¬ moved z := fun hm => missing z hm.1 hm.2 h
    simp [paint_v, on_rest, stationary]
  have cases_vertex (x : V) : x = u ∨ x = v ∨ x ∈ D := by
    by_cases hx : x ∈ D
    · exact Or.inr (Or.inr hx)
    · have mem : x ∈ ({u, v} : Set V) := not_not.mp hx
      rcases Set.mem_insert_iff.mp mem with rfl | hv
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Set.mem_singleton_iff.mp hv))
  let C : G.Coloring (Option (Fin m)) := Coloring.mk paint (by
    intro x y adj eq
    rcases cases_vertex x with rfl | rfl | hx
    · rcases cases_vertex y with rfl | rfl | hy
      · exact adj.ne rfl
      · simp [paint_u, paint_v] at eq
      · exact u_rest ⟨y, hy⟩ adj eq
    · rcases cases_vertex y with rfl | rfl | hy
      · simp [paint_u, paint_v] at eq
      · exact adj.ne rfl
      · exact v_rest ⟨y, hy⟩ adj eq
    · rcases cases_vertex y with rfl | rfl | hy
      · exact u_rest ⟨x, hx⟩ adj.symm eq.symm
      · exact v_rest ⟨x, hx⟩ adj.symm eq.symm
      · apply c.valid (v := ⟨x, hx⟩) (w := ⟨y, hy⟩) adj
        have same := congrArg (fun t : Option (Fin m) => t.getD i) eq
        rw [unpaint ⟨x, hx⟩, unpaint ⟨y, hy⟩] at same
        exact same)
  simpa using C.colorable

/-- With fewer than m common neighbors on an edge, deleting it cannot lower
the chromatic number from m+2 to m. -/
theorem chromaticNumber_delete_edge_of_common_neighbors_lt {m : ℕ} [Finite V]
    (edge : G.Adj u v) (chromatic : G.chromaticNumber = ((m + 2 : ℕ) : ℕ∞))
    (few : Nat.card {z : V // G.Adj u z ∧ G.Adj v z} < m) :
    ((m + 1 : ℕ) : ℕ∞) ≤ (G.induce ({u, v} : Set V)ᶜ).chromaticNumber := by
  classical
  by_contra! smaller
  have small : (G.induce ({u, v} : Set V)ᶜ).chromaticNumber ≤ (m : ℕ∞) := by
    rw [Nat.cast_add, Nat.cast_one] at smaller
    exact Order.le_of_lt_add_one smaller
  obtain ⟨c⟩ := chromaticNumber_le_iff_colorable.mp small
  have hits (i : Fin m) : ∃ z : ↥(({u, v} : Set V)ᶜ),
      c z = i ∧ G.Adj u z ∧ G.Adj v z := by
    by_contra! miss
    have colored := colorable_of_missing_common_color edge c i miss
    have impossible := colored.chromaticNumber_le
    rw [chromatic, ENat.natCast_le_natCast] at impossible
    omega
  choose z hz using hits
  let pick : Fin m → {x : V // G.Adj u x ∧ G.Adj v x} :=
    fun i => ⟨z i, (hz i).2⟩
  have injective : Function.Injective pick := by
    intro i j e
    have same : z i = z j := Subtype.ext (congrArg (fun w : {x : V // G.Adj u x ∧ G.Adj v x} => (w : V)) e)
    exact (hz i).1.symm.trans ((congrArg c same).trans (hz j).1)
  have enough := Nat.card_le_card_of_injective pick injective
  rw [Nat.card_fin] at enough
  omega

/-- The frozen Tihany edge-endpoint statement at chromatic number three. -/
theorem chromatic_three [Fintype V]
    (chromatic : G.chromaticNumber = (3 : ℕ∞)) (triangleFree : G.CliqueFree 3) :
    ∃ u v : V, G.Adj u v ∧
      (2 : ℕ∞) ≤ (G.induce ({u, v} : Set V)ᶜ).chromaticNumber := by
  classical
  have hasEdge : ∃ u v : V, G.Adj u v := by
    by_contra! noEdge
    have empty := eq_bot_iff_forall_not_adj.mpr noEdge
    have colored := colorable_one_iff.mpr empty
    have impossible := colored.chromaticNumber_le
    rw [chromatic] at impossible
    norm_num at impossible
  obtain ⟨u, v, h⟩ := hasEdge
  have noCommon : IsEmpty {z : V // G.Adj u z ∧ G.Adj v z} := by
    refine ⟨fun ⟨z, hu, hv⟩ => ?_⟩
    have triangle : G.IsNClique 3 ({z, u, v} : Finset V) := by
      have edgeClique : G.IsNClique 2 ({u, v} : Finset V) := by
        refine ⟨?_, by simp [h.ne]⟩
        simpa only [Finset.coe_insert, Finset.coe_singleton] using
          (isClique_pair.mpr fun _ => h)
      exact edgeClique.insert (by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact hu.symm
        · simpa only [Finset.mem_singleton.mp hw] using hv.symm)
    exact triangle.not_cliqueFree triangleFree
  let _ := noCommon
  have small : Nat.card {z : V // G.Adj u z ∧ G.Adj v z} < 1 := by
    simp
  exact ⟨u, v, h, chromaticNumber_delete_edge_of_common_neighbors_lt h chromatic small⟩

end Tihany


end

section

namespace Tihany

open SimpleGraph Set

variable {V : Type*} {G : SimpleGraph V} {u v : V} {m : ℕ}

/-- Reachability by one edge per specified color, beginning at the first endpoint. -/
def orderedLayer {D : Set V} (G : SimpleGraph V)
    (c : (G.induce D).Coloring (Fin m)) (color : ℕ → Fin m) (u : V) : ℕ → Set V
  | 0 => {u}
  | i + 1 => {w | ∃ hw : w ∈ D, c ⟨w, hw⟩ = color i ∧
      ∃ z ∈ orderedLayer G c color u i, G.Adj z w}

/-- If a sequence of distinct colors cannot connect the endpoints in the
specified order, an extra color suffices to extend the deletion coloring. -/
theorem colorable_of_missing_ordered_path {s : ℕ}
    (edge : G.Adj u v)
    (c : (G.induce ({u, v} : Set V)ᶜ).Coloring (Fin m))
    (color : ℕ → Fin m) (positive : 0 < s) (distinct : InjOn color (Iio s))
    (missing : ∀ w ∈ orderedLayer G c color u s, ¬ G.Adj v w) :
    G.Colorable (m + 1) := by
  classical
  let D : Set V := ({u, v} : Set V)ᶜ
  let layers := orderedLayer G c color u
  let next (i : ℕ) : Option (Fin m) :=
    if i + 1 < s then some (color (i + 1)) else none
  let moved (w : V) : Prop := ∃ i < s, w ∈ layers (i + 1)
  let paint (w : V) : Option (Fin m) :=
    if hw : w ∈ D then
      if hm : moved w then next (Classical.choose hm) else some (c ⟨w, hw⟩)
    else if w = u then some (color 0) else none
  have original {w : V} (hw : w ∈ D) {i : ℕ} (layer : w ∈ layers (i + 1)) :
      c ⟨w, hw⟩ = color i := by
    obtain ⟨_, eq, _, _, _⟩ := layer
    exact eq
  have ordered {i j : ℕ} (hi : i < s) (hj : j < s) (eq : next i = next j) : i = j := by
    by_cases ni : i + 1 < s <;> by_cases nj : j + 1 < s
    · have same : color (i + 1) = color (j + 1) := by simpa [next, ni, nj] using eq
      have indices := distinct ni nj same
      omega
    · simp [next, ni, nj] at eq
    · simp [next, ni, nj] at eq
    · omega
  have already {w : V} (hw : w ∈ D) {i : ℕ} (hi : i < s) (layer : w ∈ layers (i + 1)) :
      paint w = next i := by
    have hm : moved w := ⟨i, hi, layer⟩
    have chosen := Classical.choose_spec hm
    have same := (original hw chosen.2).symm.trans (original hw layer)
    have exactChoice := distinct chosen.1 hi same
    simp [paint, hw, hm, exactChoice]
  have stationary {w : V} (hw : w ∈ D) (hn : ¬ moved w) :
      paint w = some (c ⟨w, hw⟩) := by simp [paint, hw, hn]
  have paint_u : paint u = some (color 0) := by simp [paint, D]
  have paint_v : paint v = none := by simp [paint, D, edge.ne.symm]
  have next_ne_first {i : ℕ} : next i ≠ some (color 0) := by
    intro eq
    by_cases ni : i + 1 < s
    · have same : color (i + 1) = color 0 := by simpa [next, ni] using eq
      have impossible := distinct ni positive same
      omega
    · simp [next, ni] at eq
  have rest_u {w : V} (hw : w ∈ D) (adj : G.Adj u w) : paint u ≠ paint w := by
    intro eq
    rw [paint_u] at eq
    by_cases hm : moved w
    · obtain ⟨i, hi, layer⟩ := hm
      exact next_ne_first ((already hw hi layer).symm.trans eq.symm)
    · rw [stationary hw hm] at eq
      have underlying : c ⟨w, hw⟩ = color 0 := (Option.some.inj eq).symm
      exact hm ⟨0, positive, hw, underlying, u, by simp [orderedLayer], adj⟩
  have rest_v {w : V} (hw : w ∈ D) (adj : G.Adj v w) : paint v ≠ paint w := by
    intro eq
    rw [paint_v] at eq
    by_cases hm : moved w
    · obtain ⟨i, hi, layer⟩ := hm
      rw [already hw hi layer] at eq
      by_cases ni : i + 1 < s
      · simp [next, ni] at eq
      · have last : i + 1 = s := by omega
        exact missing w (last ▸ layer) adj
    · rw [stationary hw hm] at eq
      simp at eq
  have moved_stable {x y : V} (hx : x ∈ D) (hy : y ∈ D) (adj : G.Adj x y)
      (hm : moved x) (hn : ¬ moved y) : paint x ≠ paint y := by
    obtain ⟨i, hi, layer⟩ := hm
    rw [already hx hi layer, stationary hy hn]
    intro eq
    by_cases ni : i + 1 < s
    · have underlying : c ⟨y, hy⟩ = color (i + 1) := by
        simpa [next, ni, eq_comm] using eq
      exact hn ⟨i + 1, ni, hy, underlying, x, layer, adj⟩
    · simp [next, ni] at eq
  have rest_rest {x y : V} (hx : x ∈ D) (hy : y ∈ D) (adj : G.Adj x y) :
      paint x ≠ paint y := by
    have colored := c.valid (v := ⟨x, hx⟩) (w := ⟨y, hy⟩) adj
    by_cases hxm : moved x <;> by_cases hym : moved y
    · obtain ⟨i, hi, xlayer⟩ := hxm
      obtain ⟨j, hj, ylayer⟩ := hym
      rw [already hx hi xlayer, already hy hj ylayer]
      intro eq
      obtain rfl := ordered hi hj eq
      exact colored ((original hx xlayer).trans (original hy ylayer).symm)
    · exact moved_stable hx hy adj hxm hym
    · exact (moved_stable hy hx adj.symm hym hxm).symm
    · rw [stationary hx hxm, stationary hy hym]
      exact fun eq => colored (Option.some.inj eq)
  have cases_vertex (w : V) : w = u ∨ w = v ∨ w ∈ D := by
    by_cases hw : w ∈ D
    · exact Or.inr (Or.inr hw)
    · have mem : w ∈ ({u, v} : Set V) := not_not.mp hw
      rcases mem_insert_iff.mp mem with rfl | hv
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (mem_singleton_iff.mp hv))
  let C : G.Coloring (Option (Fin m)) := Coloring.mk paint (by
    intro x y adj eq
    rcases cases_vertex x with rfl | rfl | hx
    · rcases cases_vertex y with rfl | rfl | hy
      · exact adj.ne rfl
      · simp [paint_u, paint_v] at eq
      · exact rest_u hy adj eq
    · rcases cases_vertex y with rfl | rfl | hy
      · simp [paint_u, paint_v] at eq
      · exact adj.ne rfl
      · exact rest_v hy adj eq
    · rcases cases_vertex y with rfl | rfl | hy
      · exact rest_u hx adj.symm eq.symm
      · exact rest_v hx adj.symm eq.symm
      · exact rest_rest hx hy adj eq)
  simpa using C.colorable

/-- Every ordered choice of distinct colors connects the endpoints of an
edge whenever deleting it lowers the chromatic number by two. -/
theorem ordered_color_path_of_exact_drop {s : ℕ}
    (edge : G.Adj u v) (chromatic : G.chromaticNumber = ((m + 2 : ℕ) : ℕ∞))
    (c : (G.induce ({u, v} : Set V)ᶜ).Coloring (Fin m))
    (color : ℕ → Fin m) (positive : 0 < s) (distinct : InjOn color (Iio s)) :
    ∃ w ∈ orderedLayer G c color u s, G.Adj v w := by
  by_contra! missing
  have bound := (colorable_of_missing_ordered_path edge c color positive distinct missing).chromaticNumber_le
  rw [chromatic, ENat.natCast_le_natCast] at bound
  omega

end Tihany

end

section

namespace Tihany

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- If deleting the endpoints of every edge leaves an m-colorable graph, then the complement of any
(m+1)-clique is independent. A missing neighbor in that clique supplies a color. -/
theorem colorable_of_large_clique {m : ℕ} {s : Finset V}
    (clique : G.IsNClique (m + 1) s) (free : G.CliqueFree (m + 2))
    (deletion : ∀ {u v : V}, G.Adj u v → (G.induce ({u, v} : Set V)ᶜ).Colorable m) :
    G.Colorable (m + 1) := by
  classical
  have outside {u v : V} (hu : u ∉ s) (hv : v ∉ s) : ¬ G.Adj u v := by
    intro edge
    let intoDeletion (x : ↥s) : ↥(({u, v} : Set V)ᶜ) :=
      ⟨x, by
        have xu : (x : V) ≠ u := fun eq => hu (eq ▸ x.property)
        have xv : (x : V) ≠ v := fun eq => hv (eq ▸ x.property)
        simp [xu, xv]⟩
    have pairwise : Pairwise fun x y : ↥s => (G.induce ({u, v} : Set V)ᶜ).Adj
        (intoDeletion x) (intoDeletion y) := by
      intro x y ne
      exact clique.1 x.property y.property (fun eq => ne (Subtype.ext eq))
    have bound := (deletion edge).card_le_of_pairwise_adj intoDeletion pairwise
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, clique.2] at bound
    omega
  have missing (x : V) (hx : x ∉ s) : ∃ y : ↥s, ¬ G.Adj x y := by
    by_contra! adjacent
    exact (clique.insert (fun y hy => adjacent ⟨y, hy⟩)).not_cliqueFree free
  let paint (x : V) : ↥s :=
    if hx : x ∈ s then ⟨x, hx⟩ else (missing x hx).choose
  have paint_mem {x : V} (hx : x ∈ s) : (paint x : V) = x := by
    simp [paint, hx]
  have paint_misses {x : V} (hx : x ∉ s) : ¬ G.Adj x (paint x : V) := by
    simpa [paint, hx] using (missing x hx).choose_spec
  let coloring : G.Coloring (↥s) := Coloring.mk paint (by
    intro u v edge same
    have eq := congrArg Subtype.val same
    by_cases hu : u ∈ s
    · by_cases hv : v ∈ s
      · exact edge.ne ((paint_mem hu).symm.trans (eq.trans (paint_mem hv)))
      · exact paint_misses hv (by simpa only [← eq, paint_mem hu] using edge.symm)
    · by_cases hv : v ∈ s
      · exact paint_misses hu (by rwa [eq, paint_mem hv])
      · exact outside hu hv edge)
  simpa only [Fintype.card_coe, clique.2] using coloring.colorable

/-- The registered edge-endpoint assertion at chromatic number four. -/
theorem chromatic_four [Fintype V]
    (chromatic : G.chromaticNumber = (4 : ℕ∞)) (free : G.CliqueFree 4) :
    ∃ u v : V, G.Adj u v ∧
      (3 : ℕ∞) ≤ (G.induce ({u, v} : Set V)ᶜ).chromaticNumber := by
  classical
  by_contra! noEdgeWorks
  have deletion {u v : V} (edge : G.Adj u v) :
      (G.induce ({u, v} : Set V)ᶜ).Colorable 2 :=
    chromaticNumber_le_iff_colorable.mp (Order.le_of_lt_add_one (noEdgeWorks u v edge))
  have hasEdge : ∃ u v : V, G.Adj u v := by
    by_contra! edgeless
    have bound := (colorable_one_iff.mpr (eq_bot_iff_forall_not_adj.mpr edgeless)).chromaticNumber_le
    rw [chromatic] at bound
    norm_num at bound
  obtain ⟨u, v, edge⟩ := hasEdge
  obtain ⟨c⟩ := deletion edge
  obtain ⟨z, huz, hvz⟩ : ∃ z : ↥(({u, v} : Set V)ᶜ), G.Adj u z ∧ G.Adj v z := by
    by_contra! missing
    have colored := colorable_of_missing_common_color edge c 0 (fun z _ => missing z)
    have bound := colored.chromaticNumber_le
    rw [chromatic] at bound
    norm_num at bound
  have edgeClique : G.IsNClique 2 ({u, v} : Finset V) := by
    refine ⟨?_, by simp [edge.ne]⟩
    simpa only [Finset.coe_insert, Finset.coe_singleton] using (isClique_pair.mpr fun _ => edge)
  have triangle : G.IsNClique 3 (insert (z : V) ({u, v} : Finset V)) :=
    edgeClique.insert (by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact huz.symm
      · simpa only [Finset.mem_singleton.mp hw] using hvz.symm)
  have bound := (colorable_of_large_clique triangle free deletion).chromaticNumber_le
  rw [chromatic] at bound
  norm_num at bound

end Tihany

end

section

open SimpleGraph

namespace Tihany

variable {V : Type*} {G : SimpleGraph V} {m : ℕ}

/-- Each available color occurs on a common neighbor of the deleted endpoints. -/
theorem common_neighbor_of_color {x y : V}
    (edge : G.Adj x y) (large : ¬ G.Colorable (m + 1))
    (c : (G.induce ({x, y} : Set V)ᶜ).Coloring (Fin m)) (i : Fin m) :
    ∃ z : ↥(({x, y} : Set V)ᶜ), c z = i ∧ G.Adj x z ∧ G.Adj y z := by
  by_contra! missing
  exact large (colorable_of_missing_common_color edge c i missing)

/-- The neighbors of x that miss y and differ from y have no isolated vertices. -/
theorem adjacent_outside_neighbor {x y a : V}
    (edge : G.Adj x y) (hx : G.Adj x a) (ha : a ≠ y) (hy : ¬ G.Adj y a)
    (large : ¬ G.Colorable (m + 1))
    (deletion : ∀ {u v : V}, G.Adj u v → (G.induce ({u, v} : Set V)ᶜ).Colorable m) :
    ∃ b : V, G.Adj a b ∧ G.Adj x b ∧ b ≠ y ∧ ¬ G.Adj y b := by
  classical
  obtain ⟨c⟩ := deletion hx
  let y' : ↥(({x, a} : Set V)ᶜ) := ⟨y, by simp [edge.ne.symm, ha.symm]⟩
  obtain ⟨b, color, hxb, hab⟩ := common_neighbor_of_color hx large c (c y')
  refine ⟨b, hab, hxb, ?_, ?_⟩
  · intro eq
    apply hy
    exact eq ▸ hab.symm
  · exact fun h => c.valid (v := y') (w := b) h color.symm

/-- In a connected graph, any vertex with a nonneighbor has a nonneighbor at distance two. -/
theorem exists_distant_neighbor {x z : V}
    (reachable : G.Reachable x z) (hne : z ≠ x) (outside : ¬ G.Adj x z) :
    ∃ y a : V, G.Adj x y ∧ G.Adj y a ∧ a ≠ x ∧ ¬ G.Adj x a := by
  by_contra! missing
  have closed {u v : V} (h : u = x ∨ G.Adj x u) (edge : G.Adj u v) :
      v = x ∨ G.Adj x v := by
    rcases h with rfl | hu
    · exact Or.inr edge
    · by_cases eq : v = x
      · exact Or.inl eq
      · exact Or.inr (missing u v hu edge eq)
  have along_path {w : V} (path : Relation.ReflTransGen G.Adj x w) :
      w = x ∨ G.Adj x w := by
    induction path with
    | refl => exact Or.inl rfl
    | tail _ edge ih => exact closed ih edge
  exact (along_path ((reachable_iff_reflTransGen x z).mp reachable)).elim hne outside

/-- Color the open neighborhood using all colors except the color of its center. -/
theorem colorable_neighbor_of_deletion {x a b : V}
    (anx : a ≠ x) (bnx : b ≠ x) (hna : ¬ G.Adj x a) (hnb : ¬ G.Adj x b)
    (small : (G.induce ({a, b} : Set V)ᶜ).Colorable m) :
    (G.induce (G.neighborSet x)).Colorable (m - 1) := by
  classical
  obtain ⟨c⟩ := small
  let center : ↥(({a, b} : Set V)ᶜ) := ⟨x, by simp [anx.symm, bnx.symm]⟩
  let intoDeletion (v : G.neighborSet x) : ↥(({a, b} : Set V)ᶜ) :=
    ⟨v, by
      have h : G.Adj x v := v.property
      have va : (v : V) ≠ a := fun eq => hna (eq ▸ h)
      have vb : (v : V) ≠ b := fun eq => hnb (eq ▸ h)
      simp [va, vb]⟩
  let paint (v : G.neighborSet x) : {i : Fin m // i ≠ c center} :=
    ⟨c (intoDeletion v), fun color =>
      c.valid (v := center) (w := intoDeletion v) v.property color.symm⟩
  let coloring := Coloring.mk (G := G.induce (G.neighborSet x)) paint (by
    intro v w h eq
    exact c.valid (v := intoDeletion v) (w := intoDeletion w) h (congrArg Subtype.val eq))
  have uniqueColor : Unique {i : Fin m // i = c center} :=
    ⟨⟨c center, rfl⟩, fun ⟨i, h⟩ => Subtype.ext h⟩
  let _ := uniqueColor
  have card : Fintype.card {i : Fin m // i ≠ c center} = m - 1 := by
    have singleCard : Fintype.card {i : Fin m // i = c center} = 1 :=
      Fintype.card_unique
    rw [Fintype.card_subtype_compl (fun i : Fin m => i = c center), singleCard,
      Fintype.card_fin]
  simpa only [card] using coloring.colorable

/-- A nonuniversal vertex of a connected double-critical graph has a neighborhood
coloring using one fewer color than the edge-deleted graphs. -/
theorem neighbor_colorable {x z : V}
    (reachable : G.Reachable x z) (hne : z ≠ x) (outside : ¬ G.Adj x z)
    (large : ¬ G.Colorable (m + 1))
    (deletion : ∀ {u v : V}, G.Adj u v → (G.induce ({u, v} : Set V)ᶜ).Colorable m) :
    (G.induce (G.neighborSet x)).Colorable (m - 1) := by
  obtain ⟨y, a, hxy, hya, hax, hxa⟩ := exists_distant_neighbor reachable hne outside
  obtain ⟨b, hab, _, hbx, hxb⟩ := adjacent_outside_neighbor hxy.symm hya hax hxa large deletion
  exact colorable_neighbor_of_deletion hax hbx hxa hxb (deletion hab)

/-- In the chromatic-number-five case, a nonuniversal vertex in a connected
counterexample must have a two-colorable neighborhood. -/
theorem neighbor_colorable_at_five {x z : V}
    (connected : G.Preconnected) (hne : z ≠ x) (outside : ¬ G.Adj x z)
    (chromatic : G.chromaticNumber = (5 : ℕ∞))
    (failed : ∀ {u v : V}, G.Adj u v →
      (G.induce ({u, v} : Set V)ᶜ).chromaticNumber < (4 : ℕ∞)) :
    (G.induce (G.neighborSet x)).Colorable 2 := by
  have large : ¬ G.Colorable 4 := by
    intro colored
    have bound := colored.chromaticNumber_le
    rw [chromatic] at bound
    norm_num at bound
  have deletion {u v : V} (edge : G.Adj u v) :
      (G.induce ({u, v} : Set V)ᶜ).Colorable 3 :=
    chromaticNumber_le_iff_colorable.mp (Order.le_of_lt_add_one (failed edge))
  exact neighbor_colorable (connected x z) hne outside large deletion

end Tihany

end

section

open SimpleGraph Set

namespace Tihany

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- An embedding restricts to a homomorphism after deleting corresponding endpoints. -/
def deleteEdgeHom (intoG : H ↪g G) (u v : W) :
    H.induce ({u, v} : Set W)ᶜ →g G.induce ({intoG u, intoG v} : Set V)ᶜ where
  toFun z := ⟨intoG z, by
    have u_ne : (z : W) ≠ u := fun eq => z.property (by simp [eq])
    have v_ne : (z : W) ≠ v := fun eq => z.property (by simp [eq])
    have image_ne_u : intoG z ≠ intoG u := fun h => u_ne (intoG.injective h)
    have image_ne_v : intoG z ≠ intoG v := fun h => v_ne (intoG.injective h)
    simp [image_ne_u, image_ne_v]⟩
  map_rel' h := intoG.map_rel_iff.mpr h

/-- A counterexample restricts to a connected component of the same chromatic number. -/
theorem connected_counterexample_component {k : ℕ}
    (chromatic : G.chromaticNumber = ((k + 1 : ℕ) : ℕ∞))
    (free : G.CliqueFree (k + 1))
    (deletion : ∀ {u v : V}, G.Adj u v →
      (G.induce ({u, v} : Set V)ᶜ).Colorable (k - 1)) :
    ∃ C : G.ConnectedComponent,
      C.toSimpleGraph.Connected ∧
      C.toSimpleGraph.chromaticNumber = ((k + 1 : ℕ) : ℕ∞) ∧
      C.toSimpleGraph.CliqueFree (k + 1) ∧
      ∀ {u v : C}, C.toSimpleGraph.Adj u v →
        (C.toSimpleGraph.induce ({u, v} : Set C)ᶜ).Colorable (k - 1) := by
  have large : ¬ G.Colorable k := by
    intro colored
    have bound := colored.chromaticNumber_le
    rw [chromatic, ENat.natCast_le_natCast] at bound
    omega
  obtain ⟨C, largeC⟩ : ∃ C : G.ConnectedComponent, ¬ C.toSimpleGraph.Colorable k := by
    by_contra! small
    exact large (colorable_iff_forall_connectedComponent.mpr small)
  let intoG : C.toSimpleGraph ↪g G :=
    ⟨⟨Subtype.val, Subtype.val_injective⟩, Iff.rfl⟩
  have upper := chromaticNumber_mono_of_hom intoG.toHom
  rw [chromatic] at upper
  have lower : ¬ C.toSimpleGraph.chromaticNumber < ((k + 1 : ℕ) : ℕ∞) := by
    intro lower
    apply largeC
    rw [Nat.cast_add, Nat.cast_one] at lower
    exact chromaticNumber_le_iff_colorable.mp (Order.le_of_lt_add_one lower)
  refine ⟨C, C.connected_toSimpleGraph, le_antisymm upper (le_of_not_gt lower),
    free.comap intoG.isContained, ?_⟩
  intro u v edge
  exact (deletion (intoG.map_rel_iff.mpr edge)).of_hom (deleteEdgeHom intoG u v)

/-- Add one fresh color to color a vertex left out of an induced subgraph. -/
theorem colorable_of_delete_vertex {a : V} {n : ℕ}
    (small : (G.induce ({a} : Set V)ᶜ).Colorable n) :
    G.Colorable (n + 1) := by
  classical
  obtain ⟨c⟩ := small
  let paint (v : V) : Option (Fin n) :=
    if h : v ≠ a then some (c ⟨v, h⟩) else none
  have valid : ∀ {u v}, G.Adj u v → paint u ≠ paint v := by
    intro u v edge eq
    by_cases hu : u = a
    · subst u
      simp [paint, edge.ne.symm] at eq
    · by_cases hv : v = a
      · subst v
        simp [paint, hu] at eq
      · exact c.valid (v := ⟨u, hu⟩) (w := ⟨v, hv⟩) edge
          (by simpa [paint, hu, hv] using eq)
  simpa using (Coloring.mk paint valid).colorable

/-- The neighbors of a universal vertex cannot use its color. -/
theorem colorable_delete_universal {a : V} {n : ℕ} (universal : G.IsUniversal a)
    (colorable : G.Colorable n) :
    (G.induce ({a} : Set V)ᶜ).Colorable (n - 1) := by
  classical
  obtain ⟨c⟩ := colorable
  let paint (v : ↥(({a} : Set V)ᶜ)) : {i : Fin n // i ≠ c a} :=
    ⟨c v, fun color => c.valid (universal (fun eq => v.property eq.symm)) color.symm⟩
  let coloring := Coloring.mk (G := G.induce ({a} : Set V)ᶜ) paint (by
    intro u v edge eq
    exact c.valid edge (congrArg Subtype.val eq))
  let _ : Unique {i : Fin n // i = c a} := ⟨⟨c a, rfl⟩, fun ⟨i, h⟩ => Subtype.ext h⟩
  have singleCard : Fintype.card {i : Fin n // i = c a} = 1 := Fintype.card_unique
  have card : Fintype.card {i : Fin n // i ≠ c a} = n - 1 := by
    rw [Fintype.card_subtype_compl (fun i : Fin n => i = c a), singleCard, Fintype.card_fin]
  simpa only [card] using coloring.colorable


/-- The five-chromatic assertion for a graph with a universal vertex. -/
theorem chromatic_five_of_universal [Finite V] {a : V} (universal : G.IsUniversal a)
    (chromatic : G.chromaticNumber = (5 : ℕ∞)) (free : G.CliqueFree 5) :
    ∃ u v : V, G.Adj u v ∧
      (4 : ℕ∞) ≤ (G.induce ({u, v} : Set V)ᶜ).chromaticNumber := by
  classical
  let remaining : Set V := ({a} : Set V)ᶜ
  let J := G.induce remaining
  let _ := Fintype.ofFinite remaining
  have colored : G.Colorable 5 := chromaticNumber_le_iff_colorable.mp chromatic.le
  have bound := (colorable_delete_universal universal colored).chromaticNumber_le
  have lower : ¬ J.chromaticNumber < (4 : ℕ∞) := by
    intro small
    have c : J.Colorable 3 :=
      chromaticNumber_le_iff_colorable.mp (Order.le_of_lt_add_one small)
    have contradiction := (colorable_of_delete_vertex c).chromaticNumber_le
    rw [chromatic] at contradiction
    norm_num at contradiction
  have chromaticJ : J.chromaticNumber = (4 : ℕ∞) :=
    le_antisymm bound (le_of_not_gt lower)
  have freeJ : J.CliqueFree 4 := by
    intro s clique
    let incl : remaining ↪ V := Function.Embedding.subtype _
    have largeClique : G.IsNClique 4 (s.map incl) := by
      refine ⟨?_, by simpa only [Finset.card_map] using clique.2⟩
      intro x hx y hy different
      obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy
      exact clique.1 hx' hy' (fun eq => different (congrArg incl eq))
    have contains : G.IsNClique 5 (insert a (s.map incl)) :=
      largeClique.insert (by
        intro v hv
        obtain ⟨v', _, rfl⟩ := Finset.mem_map.mp hv
        exact universal (fun eq => v'.property eq.symm))
    exact contains.not_cliqueFree free
  obtain ⟨u, v, edge, survives⟩ := chromatic_four chromaticJ freeJ
  refine ⟨u, v, edge, ?_⟩
  by_contra! small
  let D := ({(u : V), (v : V)} : Set V)ᶜ
  have coloredD : (G.induce D).Colorable 3 :=
    chromaticNumber_le_iff_colorable.mp (Order.le_of_lt_add_one small)
  let aD : D := ⟨a, by
    have hu : a ≠ u := fun eq => u.property eq.symm
    have hv : a ≠ v := fun eq => v.property eq.symm
    simp [D, hu, hv]⟩
  have universalD : (G.induce D).IsUniversal aD := by
    intro w h
    exact universal (fun eq => h (Subtype.ext eq))
  let intoD : J.induce ({u, v} : Set remaining)ᶜ →g
      (G.induce D).induce ({aD} : Set D)ᶜ := by
    refine ⟨fun w => ⟨⟨w.val, ?_⟩, ?_⟩, fun h => h⟩
    · have hu : (w.val : V) ≠ u := fun eq => w.property (by simp [Subtype.ext eq])
      have hv : (w.val : V) ≠ v := fun eq => w.property (by simp [Subtype.ext eq])
      simp [D, hu, hv]
    · intro eq
      have ha : (w.val : V) ≠ a := w.val.property
      exact ha (congrArg Subtype.val (Set.mem_singleton_iff.mp eq))
  have impossible := ((colorable_delete_universal universalD coloredD).of_hom intoD).chromaticNumber_le
  exact (by norm_num : ¬ (3 : ℕ∞) ≤ ((3 - 1 : ℕ) : ℕ∞)) (survives.trans impossible)


/-- Any five-chromatic counterexample has a connected component of the same
chromatic number, with no universal vertex and with all neighborhoods bipartite. -/
theorem chromatic_five_counterexample_reduction [Finite V]
    (chromatic : G.chromaticNumber = (5 : ℕ∞)) (free : G.CliqueFree 5)
    (failed : ∀ {u v : V}, G.Adj u v →
      (G.induce ({u, v} : Set V)ᶜ).chromaticNumber < (4 : ℕ∞)) :
    ∃ C : G.ConnectedComponent, C.toSimpleGraph.Connected ∧
      C.toSimpleGraph.chromaticNumber = (5 : ℕ∞) ∧ C.toSimpleGraph.CliqueFree 5 ∧
      (∀ {u v : C}, C.toSimpleGraph.Adj u v →
        (C.toSimpleGraph.induce ({u, v} : Set C)ᶜ).Colorable 3) ∧
      ∀ x : C, ¬ C.toSimpleGraph.IsUniversal x ∧
        (C.toSimpleGraph.induce (C.toSimpleGraph.neighborSet x)).Colorable 2 := by
  have deletion {u v : V} (edge : G.Adj u v) :
      (G.induce ({u, v} : Set V)ᶜ).Colorable 3 :=
    chromaticNumber_le_iff_colorable.mp (Order.le_of_lt_add_one (failed edge))
  obtain ⟨C, connected, cChromatic, cFree, cDeletion⟩ :=
    connected_counterexample_component (k := 4) chromatic free deletion
  have cFailed {u v : C} (edge : C.toSimpleGraph.Adj u v) :
      (C.toSimpleGraph.induce ({u, v} : Set C)ᶜ).chromaticNumber < (4 : ℕ∞) :=
    lt_of_le_of_lt (cDeletion edge).chromaticNumber_le (by norm_num)
  refine ⟨C, connected, cChromatic, cFree, cDeletion, fun x => ?_⟩
  have notUniversal : ¬ C.toSimpleGraph.IsUniversal x := by
    intro universal
    obtain ⟨u, v, edge, remains⟩ := chromatic_five_of_universal universal cChromatic cFree
    exact (not_le_of_gt (cFailed edge)) remains
  obtain ⟨z, hxz, miss⟩ : ∃ z : C, x ≠ z ∧ ¬ C.toSimpleGraph.Adj x z := by
    by_contra! noMiss
    apply notUniversal
    intro z h
    exact noMiss z h
  exact ⟨notUniversal, neighbor_colorable_at_five connected.preconnected hxz.symm miss
    cChromatic cFailed⟩

end Tihany

end

section

open SimpleGraph

namespace Tihany

variable {V : Type*} {G : SimpleGraph V} {m : ℕ}

private theorem two_colors_same : ∀ a b q : Fin 2, a ≠ q → q ≠ b → a = b := by decide

private theorem two_colors_opposite : ∀ a b q : Fin 2, q ≠ b → (a ≠ q ↔ a = b) := by decide

private theorem opposite_class_large [Finite V] {x : V}
    (positive : 2 ≤ m)
    (large : ¬ G.Colorable (m + 1))
    (deletion : ∀ {u v : V}, G.Adj u v → (G.induce ({u, v} : Set V)ᶜ).Colorable m)
    (bip : (G.induce (G.neighborSet x)).Coloring (Fin 2)) (y : G.neighborSet x) :
    m + 1 ≤ Nat.card {z : G.neighborSet x // bip z ≠ bip y} := by
  classical
  obtain ⟨color⟩ := deletion y.property
  have hits (i : Fin m) := common_neighbor_of_color y.property large color i
  choose points properties using hits
  let pick (i : Fin m) : G.neighborSet x := ⟨points i, (properties i).2.1⟩
  have adjacent (i : Fin m) : G.Adj (y : V) (pick i) := (properties i).2.2
  have different (i : Fin m) : bip (pick i) ≠ bip y :=
    bip.valid (v := pick i) (w := y) (adjacent i).symm
  have injective : Function.Injective pick := by
    intro i j eq
    have same : points i = points j := Subtype.ext (congrArg (fun q : G.neighborSet x => (q : V)) eq)
    exact (properties i).1.symm.trans ((congrArg color same).trans (properties j).1)
  let z := pick ⟨0, by omega⟩
  obtain ⟨secondColor⟩ := deletion z.property
  have chooseSame (i : Fin m) : ∃ a : G.neighborSet x,
      (∃ a' : ↥(({x, (z : V)} : Set V)ᶜ), (a : V) = a' ∧ secondColor a' = i) ∧
      G.Adj (z : V) a := by
    obtain ⟨a, colored, hx, hz⟩ := common_neighbor_of_color z.property large secondColor i
    exact ⟨⟨a, hx⟩, ⟨a, rfl, colored⟩, hz⟩
  let firstIndex : Fin m := ⟨0, by omega⟩
  let secondIndex : Fin m := ⟨1, by omega⟩
  obtain ⟨a₀, ⟨a₀', eq₀, firstHue⟩, za₀⟩ := chooseSame firstIndex
  obtain ⟨a₁, ⟨a₁', eq₁, secondHue⟩, za₁⟩ := chooseSame secondIndex
  have differentVertices : a₀ ≠ a₁ := by
    intro eq
    have ev : (a₀ : V) = (a₁ : V) := congrArg Subtype.val eq
    have ef : a₀' = a₁' := Subtype.ext (eq₀.symm.trans (ev.trans eq₁))
    have colors := firstHue.symm.trans ((congrArg secondColor ef).trans secondHue)
    exact (show firstIndex ≠ secondIndex by simp [firstIndex, secondIndex]) colors
  obtain ⟨a, za, ay⟩ : ∃ a : G.neighborSet x, G.Adj (z : V) a ∧ a ≠ y := by
    by_cases equal : a₀ = y
    · exact ⟨a₁, za₁, fun eq => differentVertices (equal.trans eq.symm)⟩
    · exact ⟨a₀, za₀, equal⟩
  have azHue := bip.valid (v := a) (w := z) za.symm
  have yzHue := different firstIndex
  change bip z ≠ bip y at yzHue
  have sameHue := two_colors_same (bip a) (bip y) (bip z) azHue yzHue
  have notAdjacent : ¬ G.Adj (y : V) a := fun edge => bip.valid (v := y) (w := a) edge sameHue.symm
  have ay' : (a : V) ≠ (y : V) := fun eq => ay (Subtype.ext eq)
  obtain ⟨b, ab, xb, _, notNeighbor⟩ :=
    adjacent_outside_neighbor y.property a.property ay' notAdjacent large deletion
  let special : G.neighborSet x := ⟨b, xb⟩
  have sh : bip special ≠ bip y := by
    rw [← sameHue]
    exact bip.valid (v := special) (w := a) ab.symm
  let higher (i : Option (Fin m)) : {z : G.neighborSet x // bip z ≠ bip y} :=
    match i with
    | none => ⟨special, sh⟩
    | some j => ⟨pick j, different j⟩
  have higherInjective : Function.Injective higher := by
    intro i j eq
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j =>
        have eb : special = pick j := congrArg Subtype.val eq
        apply (notNeighbor ?_).elim
        change G.Adj (y : V) (special : V)
        exact eb.symm ▸ adjacent j
    | some i =>
      cases j with
      | none =>
        have eb : special = pick i := congrArg Subtype.val eq.symm
        apply (notNeighbor ?_).elim
        change G.Adj (y : V) (special : V)
        exact eb.symm ▸ adjacent i
      | some j =>
        exact congrArg some (injective (congrArg Subtype.val eq))
  have count := Nat.card_le_card_of_injective higher higherInjective
  rw [Nat.card_eq_fintype_card (α := Option (Fin m)), Fintype.card_option, Fintype.card_fin] at count
  exact count

theorem degree_of_bipartite_neighborhood [Finite V] {x : V} {y : V}
    (neighbor : G.Adj x y) (positive : 2 ≤ m)
    (large : ¬ G.Colorable (m + 1))
    (deletion : ∀ {u v : V}, G.Adj u v → (G.induce ({u, v} : Set V)ᶜ).Colorable m)
    (bipartite : (G.induce (G.neighborSet x)).Colorable 2) :
    2 * (m + 1) ≤ Nat.card (G.neighborSet x) := by
  classical
  obtain ⟨bip⟩ := bipartite
  let first : G.neighborSet x := ⟨y, neighbor⟩
  have otherClass := opposite_class_large positive large deletion bip first
  have existsOther : Nonempty {z : G.neighborSet x // bip z ≠ bip first} := by
    exact (Nat.card_pos_iff.mp (by omega)).1
  let other : {z : G.neighborSet x // bip z ≠ bip first} := Classical.choice existsOther
  have firstClass := opposite_class_large positive large deletion bip other.val
  have opposite_eq (v : G.neighborSet x) : bip v ≠ bip other.val ↔ bip v = bip first :=
    two_colors_opposite (bip v) (bip first) (bip other.val) other.property
  let e : {z : G.neighborSet x // bip z ≠ bip other.val} ≃
      {z : G.neighborSet x // bip z = bip first} :=
    Equiv.subtypeEquivRight opposite_eq
  have same := Nat.card_congr e
  let _ := Fintype.ofFinite (G.neighborSet x)
  have partition := Fintype.card_subtype_compl (fun v : G.neighborSet x => bip v = bip first)
  simp only [← Nat.card_eq_fintype_card] at partition
  change Nat.card {z : G.neighborSet x // bip z ≠ bip first} = Nat.card (G.neighborSet x) -
    Nat.card {z : G.neighborSet x // bip z = bip first} at partition
  rw [same] at firstClass
  omega

theorem chromatic_five_of_small_nonuniversal_degree [Finite V] {x z : V}
    (connected : G.Preconnected) (hne : z ≠ x) (nonadjacent : ¬ G.Adj x z)
    (chromatic : G.chromaticNumber = (5 : ℕ∞))
    (small : Nat.card (G.neighborSet x) ≤ 7) :
    ∃ u v : V, G.Adj u v ∧
      (4 : ℕ∞) ≤ (G.induce ({u, v} : Set V)ᶜ).chromaticNumber := by
  by_contra! fails
  have failed {u v : V} (edge : G.Adj u v) :
      (G.induce ({u, v} : Set V)ᶜ).chromaticNumber < (4 : ℕ∞) := fails u v edge
  have bip := neighbor_colorable_at_five connected hne nonadjacent chromatic failed
  have large : ¬ G.Colorable 4 := by
    intro colored
    have bound := colored.chromaticNumber_le
    rw [chromatic] at bound
    norm_num at bound
  have deletion {u v : V} (edge : G.Adj u v) :
      (G.induce ({u, v} : Set V)ᶜ).Colorable 3 :=
    chromaticNumber_le_iff_colorable.mp (Order.le_of_lt_add_one (failed edge))
  obtain ⟨y, _, neighbor, _⟩ := exists_distant_neighbor (connected x z) hne nonadjacent
  have degree := degree_of_bipartite_neighborhood neighbor (by decide : 2 ≤ 3)
    large deletion bip
  omega

end Tihany

end

section

open SimpleGraph Finset

namespace Tihany

variable {V : Type*} {G : SimpleGraph V}

private theorem no_four_clique
    (bipartite : ∀ x, (G.induce (G.neighborSet x)).Colorable 2)
    {a b c z : V} (ab : G.Adj a b) (bc : G.Adj b c) (ca : G.Adj c a)
    (az : G.Adj a z) (bz : G.Adj b z) (cz : G.Adj c z) : False := by
  obtain ⟨col⟩ := bipartite a
  let x : G.neighborSet a := ⟨b, ab⟩
  let y : G.neighborSet a := ⟨c, ca.symm⟩
  let w : G.neighborSet a := ⟨z, az⟩
  have distinct : ∀ i j k : Fin 2, i ≠ j → j ≠ k → i = k := by decide
  exact col.valid (v := x) (w := w) bz
    (distinct (col x) (col y) (col w)
      (col.valid (v := x) (w := y) bc)
      (col.valid (v := y) (w := w) cz))

theorem bound_from_color_classes [Fintype V] {m d : ℕ} {u v : V}
    (edge : G.Adj u v) (large : ¬ G.Colorable (m + 1))
    (bip : ∀ x, (G.induce (G.neighborSet x)).Colorable 2)
    (degree : ∀ x, d ≤ Nat.card (G.neighborSet x))
    (color : (G.induce ({u, v} : Set V)ᶜ).Coloring (Fin m)) :
    Fintype.card V - 2 + m * (d + (m - 1)) ≤ m * Fintype.card V := by
  classical
  let D := ↥(({u, v} : Set V)ᶜ)
  let _ : Fintype D := Fintype.ofFinite D
  let intoV : D ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have nonemptyColor (i : Fin m) := common_neighbor_of_color edge large color i
  choose points pointColor using nonemptyColor
  let toV (i : Fin m) : V := (points i : D).val
  have inject : Function.Injective toV := by
    intro i j eq
    have hv : points i = points j := Subtype.ext eq
    exact (pointColor i).1.symm.trans ((congrArg color hv).trans (pointColor j).1)
  let witness : Fin m ↪ V := ⟨toV, inject⟩
  let group (i : Fin m) : Finset V :=
    ((Finset.univ : Finset D).filter (fun z => color z = i)).map intoV
  let other (i : Fin m) : Finset V :=
    ((Finset.univ : Finset (Fin m)).erase i).map witness
  have size_other (i : Fin m) : (other i).card = m - 1 := by
    simp [other, card_erase_of_mem]
  have group_nonadjacent (i : Fin m) (z : V) (hz : z ∈ group i) : ¬ G.Adj (toV i) z := by
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hz
    have hue : color x = i := (mem_filter.mp hx).2
    exact fun h => color.valid (v := points i) (w := x) h ((pointColor i).1.trans hue.symm)
  have others_nonadjacent (i : Fin m) (z : V) (hz : z ∈ other i) : ¬ G.Adj (toV i) z := by
    obtain ⟨j, _, rfl⟩ := mem_map.mp hz
    have hi := pointColor i
    have hj := pointColor j
    exact fun h => no_four_clique bip edge hi.2.2 hi.2.1.symm hj.2.1 hj.2.2 h
  have disjoint_groups (i : Fin m) : Disjoint (group i) (other i) := by
    rw [Finset.disjoint_left]
    intro z hz ho
    obtain ⟨x, hx, eqx⟩ := mem_map.mp hz
    obtain ⟨j, hj, eqj⟩ := mem_map.mp ho
    have same : x = points j := Subtype.ext (eqx.trans eqj.symm)
    have hue := (mem_filter.mp hx).2
    exact (mem_erase.mp hj).1 ((pointColor j).1.symm.trans ((congrArg color same).symm.trans hue))
  have capacity (i : Fin m) : (group i).card + (d + (m - 1)) ≤ Fintype.card V := by
    let S := (Finset.univ : Finset V).filter (fun z => G.Adj (toV i) z)
    have Sfull :  d ≤ S.card := by
      have h := degree (toV i)
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
      exact h
    have disj : Disjoint (group i ∪ other i) S := by
      rw [Finset.disjoint_left]
      intro z hz hS
      have near := (mem_filter.mp hS).2
      rcases mem_union.mp hz with zG | zO
      · exact group_nonadjacent i z zG near
      · exact others_nonadjacent i z zO near
    have whole := card_le_univ ((group i ∪ other i) ∪ S)
    rw [card_union_of_disjoint disj, card_union_of_disjoint (disjoint_groups i), size_other] at whole
    omega
  have sumCard : (∑ i : Fin m, (group i).card) = Fintype.card D := by
    simp only [group, card_map]
    simpa using (Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset D)
      (Finset.univ : Finset (Fin m)) (fun z => color z))
  have pairCard : Fintype.card ↥({u, v} : Set V) = 2 := by
    rw [Fintype.card_subtype]
    have pair : (Finset.univ.filter (fun x => x ∈ ({u, v} : Set V))) = ({u, v} : Finset V) := by
      ext x
      simp
    rw [pair, Finset.card_pair edge.ne]
  have Dcard : Fintype.card D = Fintype.card V - 2 := by
    rw [← Nat.card_eq_fintype_card (α := D)]
    have count := Fintype.card_subtype_compl (fun x : V => x ∈ ({u, v} : Set V))
    rw [pairCard] at count
    rw [← Nat.card_eq_fintype_card (α := {x : V // x ∉ ({u, v} : Set V)})] at count
    exact count
  have sum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) (fun i _ => capacity i)
  simpa only [Finset.sum_add_distrib, sumCard, Dcard, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, Nat.mul_add] using sum

theorem chromatic_five_on_at_most_thirteen [Fintype V]
    (order : Fintype.card V ≤ 13)
    (chromatic : G.chromaticNumber = (5 : ℕ∞)) (free : G.CliqueFree 5) :
    ∃ u v : V, G.Adj u v ∧
      (4 : ℕ∞) ≤ (G.induce ({u, v} : Set V)ᶜ).chromaticNumber := by
  classical
  by_contra! misses
  have failed {u v : V} (edge : G.Adj u v) :
      (G.induce ({u, v} : Set V)ᶜ).chromaticNumber < (4 : ℕ∞) := misses u v edge
  obtain ⟨C, connected, exactChi, _, deletion, localData⟩ :=
    chromatic_five_counterexample_reduction chromatic free failed
  let H := C.toSimpleGraph
  let _ := Fintype.ofFinite C
  have Corder : Fintype.card C ≤ 13 :=
    (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans order
  have large : ¬ H.Colorable 4 := by
    intro c
    have bad := c.chromaticNumber_le
    change H.chromaticNumber = (5 : ℕ∞) at exactChi
    rw [exactChi] at bad
    norm_num at bad
  have Hdegree (x : C) : 8 ≤ Nat.card (H.neighborSet x) := by
    obtain ⟨z, ne, miss⟩ : ∃ z : C, z ≠ x ∧ ¬ H.Adj x z := by
      by_contra! universal
      exact (localData x).1 (fun z ne => universal z ne.symm)
    obtain ⟨y, _, neighbor, _⟩ := exists_distant_neighbor (connected.preconnected x z) ne miss
    exact degree_of_bipartite_neighborhood neighbor (by decide : 2 ≤ 3)
      large deletion (localData x).2
  obtain ⟨a⟩ := connected.nonempty
  have nonempty : Nonempty (H.neighborSet a) := (Nat.card_pos_iff.mp (by have := Hdegree a; omega)).1
  obtain ⟨b⟩ := nonempty
  obtain ⟨color⟩ := deletion b.property
  have inequality := bound_from_color_classes (G := H) b.property large
    (fun v => (localData v).2) Hdegree color
  omega

end Tihany

end
