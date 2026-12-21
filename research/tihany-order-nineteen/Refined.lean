import Public

open SimpleGraph Finset

namespace Tihany

variable {V : Type*} {G : SimpleGraph V} {x : V} {A B : Finset V}

private theorem separates
    (large : ¬ G.Colorable 4)
    (del : ∀ {u v : V}, G.Adj u v → (G.induce ({u, v} : Set V)ᶜ).Colorable 3)
    (ax : ∀ a ∈ A, G.Adj x a)
    (side : ∀ a ∈ A, ∀ b, G.Adj x b → G.Adj a b → b ∈ B)
    (ind : ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b)
    {u v : V} (hu : u ∈ A) (hv : v ∈ A) (hne : u ≠ v) :
    ∃ b ∈ B, ¬ G.Adj u b ∧ G.Adj v b := by
  obtain ⟨b, vb, xb, _, ub⟩ := adjacent_outside_neighbor
    (ax _ hu) (ax _ hv) hne.symm (ind _ hu _ hv) large del
  exact ⟨b, side _ hv _ xb vb, ub, vb⟩

theorem two_misses
    (large : ¬ G.Colorable 4)
    (del : ∀ {u v : V}, G.Adj u v → (G.induce ({u, v} : Set V)ᶜ).Colorable 3)
    (ax : ∀ a ∈ A, G.Adj x a)
    (bx : ∀ b ∈ B, G.Adj x b)
    (dis : Disjoint A B)
    (side : ∀ a ∈ A, ∀ b, G.Adj x b → G.Adj a b → b ∈ B)
    (ind : ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b)
    (many : 4 ≤ A.card) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ d ∈ B, b ≠ d ∧ ¬ G.Adj a b ∧ ¬ G.Adj a d := by
  classical
  by_contra! no
  have uniq {a b d : V} (ha : a ∈ A) (hb : b ∈ B) (hd : d ∈ B)
      (ab : ¬ G.Adj a b) (ad : ¬ G.Adj a d) : b = d := by
    by_contra ne
    exact ad (no a ha b hb d hd ne ab)
  obtain ⟨y, hy, z, hz, yz⟩ := Finset.one_lt_card.mp (show 1 < A.card by omega)
  obtain ⟨s, hs, ys, _⟩ := separates large del ax side ind hy hz yz
  obtain ⟨c⟩ := del (ax y hy)
  let D := ↥(({x,y} : Set V)ᶜ)
  let liftB (b : V) (hb : b ∈ B) : D :=
    ⟨b, by simp [(bx b hb).ne.symm, show b ≠ y from
      fun h => Finset.disjoint_left.mp dis hy (h ▸ hb)]⟩
  let f (a : A) : Fin 3 :=
    if h : (a : V) = y then c (liftB s hs)
    else c ⟨a, by simp [(ax _ a.property).ne.symm, h]⟩
  have rep (a : A) : ∃ b ∈ B, ¬ G.Adj (a : V) b ∧
      (∀ d (hd : d ∈ B), c (liftB d hd) = f a → (a : V) ≠ y → ¬ G.Adj (a : V) d) ∧
      (∀ hb : b ∈ B, c (liftB b hb) = f a) := by
    have miss (d : V) (hd : d ∈ B) (eq : c (liftB d hd) = f a)
        (ne : (a : V) ≠ y) : ¬ G.Adj (a : V) d := by
      simp only [f, dite_eq_right ne] at eq
      exact fun e => c.valid (v := liftB d hd)
        (w := ⟨a, by simp [(ax _ a.property).ne.symm, ne]⟩) e.symm eq
    by_cases h : (a : V) = y
    · exact ⟨s, hs, h.symm ▸ ys, miss, fun _ => by simp [f, h]⟩
    obtain ⟨b, col, xb, yb⟩ := common_neighbor_of_color (ax _ hy) large c (f a)
    have hb := side _ hy _ xb yb
    exact ⟨b, hb, miss _ hb col h, miss, fun _ => col⟩
  choose b hb avoid miss hue using rep
  have collision (a t : A) (eq : f a = f t) (ne : (a : V) ≠ y) : b a = b t :=
    uniq a.property (hb a) (hb t) (avoid a)
      (miss a _ (hb t) ((hue t (hb t)).trans eq.symm) ne)
  have inj : Function.Injective f := by
    intro a t eq
    by_contra ne
    have diff : (a : V) ≠ (t : V) := fun h => ne (Subtype.ext h)
    have same : b a = b t := by
      by_cases h : (a : V) = y
      · exact (collision t a eq.symm (fun e => diff (h.trans e.symm))).symm
      exact collision a t eq h
    obtain ⟨d, hd, ad, td⟩ := separates large del ax side ind a.property t.property diff
    have db := (uniq a.property hd (hb a) ad (avoid a)).trans same
    exact avoid t (db ▸ td)
  have bound := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe, Fintype.card_fin] at bound
  omega

private theorem side_counts
    (large : ¬ G.Colorable 4)
    (del : ∀ {u v : V}, G.Adj u v → (G.induce ({u, v} : Set V)ᶜ).Colorable 3)
    (ax : ∀ a ∈ A, G.Adj x a)
    (bx : ∀ b ∈ B, G.Adj x b)
    (dis : Disjoint A B)
    (side : ∀ a ∈ A, ∀ b, G.Adj x b → G.Adj a b → b ∈ B)
    (ind : ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b)
    (ne : A.Nonempty) :
    3 ≤ B.card ∧ (2 ≤ A.card → 4 ≤ B.card) ∧ (4 ≤ A.card → 5 ≤ B.card) := by
  classical
  have base {a : V} (ha : a ∈ A) (S : Finset V) (sub : S ⊆ B)
      (avoid : ∀ b ∈ S, ¬ G.Adj a b) : 3 + S.card ≤ B.card := by
    obtain ⟨c⟩ := del (ax a ha)
    choose p hp using common_neighbor_of_color (ax a ha) large c
    let f (i : Fin 3) : V := p i
    have inj : Function.Injective f := by
      intro i j eq
      have h : p i = p j := Subtype.ext eq
      exact (hp i).1.symm.trans ((congrArg c h).trans (hp j).1)
    have subset : (univ.image f) ∪ S ⊆ B := by
      apply union_subset _ sub
      intro b hb
      obtain ⟨i, _, rfl⟩ := mem_image.mp hb
      exact side _ ha _ (hp i).2.1 (hp i).2.2
    have ds : Disjoint (univ.image f) S := by
      apply Finset.disjoint_left.mpr
      intro b hb hS
      obtain ⟨i, _, rfl⟩ := mem_image.mp hb
      exact avoid _ hS (hp i).2.2
    simpa only [card_union_of_disjoint ds, card_image_of_injective _ inj, card_univ,
      Fintype.card_fin] using card_le_card subset
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := ne
    simpa using base ha ∅ (empty_subset B) (by simp)
  · intro h
    obtain ⟨a, ha, z, hz, az⟩ := Finset.one_lt_card.mp h
    obtain ⟨b, hb, ab, _⟩ := separates large del ax side ind ha hz az
    simpa using base ha {b} (by simpa using hb) (by simpa using ab)
  · intro h
    obtain ⟨a, ha, b, hb, d, hd, bd, ab, ad⟩ := two_misses large del ax bx dis side ind h
    have t := base ha {b,d} (by simp [insert_subset_iff, hb, hd]) (by simp [ab, ad])
    simpa [bd] using t

open Classical in
private noncomputable def gap [Fintype V] (G : SimpleGraph V) (x y : V) : Finset V :=
  univ.filter (fun z => G.Adj x z ∧ ¬ G.Adj y z)

private theorem mem_gap [Fintype V] {y z : V} :
    z ∈ gap G x y ↔ G.Adj x z ∧ ¬ G.Adj y z := by
  classical
  simp [gap]

theorem gap_bounds [Fintype V] {y : V} (xy : G.Adj x y)
    (large : ¬ G.Colorable 4)
    (del : ∀ {u v : V}, G.Adj u v → (G.induce ({u, v} : Set V)ᶜ).Colorable 3)
    (bip : (G.induce (G.neighborSet x)).Colorable 2) :
    6 ≤ (gap G x y).card ∧ ∃ a, G.Adj x a ∧ 7 ≤ (gap G x a).card := by
  classical
  obtain ⟨c⟩ := bip
  let col (a : V) : Fin 2 := if h : G.Adj x a then c ⟨a, h⟩ else 0
  let A := univ.filter (fun a => G.Adj x a ∧ col a = col y)
  let B := univ.filter (fun a => G.Adj x a ∧ col a ≠ col y)
  have ma (a : V) : a ∈ A ↔ G.Adj x a ∧ col a = col y := by simp [A]
  have mb (a : V) : a ∈ B ↔ G.Adj x a ∧ col a ≠ col y := by simp [B]
  have ax (a : V) (h : a ∈ A) := ((ma a).mp h).1
  have bx (a : V) (h : a ∈ B) := ((mb a).mp h).1
  have diff {a b : V} (ha : G.Adj x a) (hb : G.Adj x b) (e : G.Adj a b) :
      col a ≠ col b := by
    simp only [col, dite_eq_left ha, dite_eq_left hb]
    exact c.valid (v := ⟨a, ha⟩) (w := ⟨b, hb⟩) e
  have dis : Disjoint A B := disjoint_left.mpr fun a ha hb =>
    ((mb a).mp hb).2 ((ma a).mp ha).2
  have ab (a : V) (ha : a ∈ A) (b : V) (hb : G.Adj x b) (e : G.Adj a b) : b ∈ B :=
    (mb b).mpr ⟨hb, fun h => diff (ax _ ha) hb e (((ma a).mp ha).2.trans h.symm)⟩
  have ba (b : V) (hb : b ∈ B) (a : V) (ha : G.Adj x a) (e : G.Adj b a) : a ∈ A :=
    (ma a).mpr ⟨ha, (show ∀ i j k : Fin 2, i ≠ j → i ≠ k → j = k by decide)
      _ _ _ (diff (bx _ hb) ha e) ((mb b).mp hb).2⟩
  have ai (a : V) (ha : a ∈ A) (z : V) (hz : z ∈ A) (e : G.Adj a z) : False :=
    disjoint_left.mp dis hz (ab _ ha _ (ax _ hz) e)
  have bi (b : V) (hb : b ∈ B) (z : V) (hz : z ∈ B) (e : G.Adj b z) : False :=
    disjoint_left.mp dis (ba _ hb _ (bx _ hz) e) hz
  have hy := (ma y).mpr ⟨xy, rfl⟩
  obtain ⟨b3, b4, _⟩ := side_counts large del ax bx dis ab ai ⟨y, hy⟩
  obtain ⟨a3, _, a5⟩ := side_counts large del bx ax dis.symm ba bi
    (card_pos.mp (by omega))
  have many := a5 (b4 (by omega))
  have sub {a : V} (ha : a ∈ A) : A ⊆ gap G x a :=
    fun z hz => mem_gap.mpr ⟨ax _ hz, ai _ ha _ hz⟩
  constructor
  · have ex : ∃ z ∈ A, z ≠ y := by
      obtain ⟨u, hu, v, hv, uv⟩ := one_lt_card.mp (show 1 < A.card by omega)
      by_cases h : u = y
      · exact ⟨v, hv, fun eq => uv (h.trans eq.symm)⟩
      exact ⟨u, hu, h⟩
    obtain ⟨z, hz, zy⟩ := ex
    obtain ⟨b, hb, yb, _⟩ := separates large del ax ab ai hy hz zy.symm
    have h := card_lt_card (show A ⊂ gap G x y from ⟨sub hy,
      fun t => disjoint_left.mp dis (t (mem_gap.mpr ⟨bx _ hb, yb⟩)) hb⟩)
    omega
  · obtain ⟨a, ha, b, hb, d, hd, bd, nab, nad⟩ :=
      two_misses large del ax bx dis ab ai (by omega)
    refine ⟨a, ax _ ha, ?_⟩
    have s : A ∪ {b,d} ⊆ gap G x a := union_subset (sub ha)
      (by simp [insert_subset_iff, mem_gap, bx _ hb, bx _ hd, nab, nad])
    have ds : Disjoint A {b,d} := dis.mono_right (by simp [insert_subset_iff, hb, hd])
    have count := card_le_card s
    rw [card_union_of_disjoint ds] at count
    simp [bd] at count
    omega

theorem chromatic_five_on_at_most_eighteen [Fintype V]
    (order : Fintype.card V ≤ 18)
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
  have Corder : Fintype.card C ≤ 18 :=
    (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans order
  have large : ¬ H.Colorable 4 := by
    intro c
    have bad := c.chromaticNumber_le
    change H.chromaticNumber = (5 : ℕ∞) at exactChi
    rw [exactChi] at bad
    norm_num at bad
  obtain ⟨x⟩ := connected.nonempty
  obtain ⟨z, ne, miss⟩ : ∃ z : C, z ≠ x ∧ ¬ H.Adj x z := by
    by_contra! universal
    exact (localData x).1 (fun z ne => universal z ne.symm)
  obtain ⟨y, _, xy, _⟩ := exists_distant_neighbor (connected.preconnected x z) ne miss
  obtain ⟨a, xa, seven⟩ := (gap_bounds xy large deletion (localData x).2).2
  obtain ⟨color⟩ := deletion xa
  obtain ⟨b, _, xb, ab⟩ := common_neighbor_of_color xa large color 0
  have six := (gap_bounds ab large deletion (localData a).2).1
  have more := (gap_bounds xb.symm large deletion (localData b).2).1
  have dj (p q r : C) : Disjoint (gap H p q) (gap H q r) :=
    disjoint_left.mpr fun _ h k => (mem_gap.mp h).2 (mem_gap.mp k).1
  have ds : Disjoint (gap H x a ∪ gap H a b) (gap H b x) :=
    disjoint_union_left.mpr ⟨(dj b x a).symm, dj a b x⟩
  have card := card_le_univ (gap H x a ∪ gap H a b ∪ gap H b x)
  rw [card_union_of_disjoint ds, card_union_of_disjoint (dj x a b)] at card
  unfold H at card
  omega

end Tihany

open Finset

private theorem three_double_misses {V : Type*} [DecidableEq V]
    {A B : Finset V} (ac : A.card = 5) (bc : B.card = 5)
    (M : V → Finset V)
    (sub : ∀ a ∈ A, M a ⊆ B)
    (pos : ∀ a ∈ A, 0 < (M a).card)
    (cap : ∀ a ∈ A, (M a).card ≤ 2)
    (sep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ¬ M a ⊆ M b)
    (oneDouble : ∃ a ∈ A, (M a).card = 2) :
    3 ≤ (A.filter fun a => (M a).card = 2).card := by
  let low := A.filter fun a => (M a).card = 1
  let high := A.filter fun a => (M a).card = 2
  have low_mem {a : V} : a ∈ low ↔ a ∈ A ∧ (M a).card = 1 := mem_filter
  have high_mem {a : V} : a ∈ high ↔ a ∈ A ∧ (M a).card = 2 := mem_filter
  have singletonDisjoint {a b : V} (ha : a ∈ low) (hb : b ∈ A) (ab : a ≠ b) :
      Disjoint (M a) (M b) := by
    obtain ⟨u, hu⟩ := card_eq_one.mp (low_mem.mp ha).2
    rw [hu, disjoint_singleton_left]
    intro h
    apply sep a (low_mem.mp ha).1 b hb ab
    simpa only [hu, singleton_subset_iff] using h
  have partition : low ∪ high = A := by
    ext a
    simp only [mem_union, low_mem, high_mem]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro ha
      have hp := pos a ha
      have hc := cap a ha
      by_cases h : (M a).card = 1
      · exact Or.inl ⟨ha, h⟩
      · exact Or.inr ⟨ha, by omega⟩
  have lowHigh : Disjoint low high := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    have h1 := (low_mem.mp ha).2
    have h2 := (high_mem.mp hb).2
    omega
  have together : low.card + high.card = 5 := by
    rw [← card_union_of_disjoint lowHigh, partition, ac]
  let used := low.biUnion M
  have usedCount : used.card = low.card := by
    rw [show used = low.biUnion M from rfl, card_biUnion]
    · simpa only [Nat.mul_one] using sum_const_nat fun a ha => (low_mem.mp ha).2
    · exact fun a ha b hb ab => singletonDisjoint ha (low_mem.mp hb).1 ab
  have usedSub : used ⊆ B :=
    fun z hz => by
      obtain ⟨a, ha, hz⟩ := mem_biUnion.mp hz
      exact sub a (low_mem.mp ha).1 hz
  let free := B \ used
  have freeCount : free.card = high.card := by
    rw [show free = B \ used from rfl, card_sdiff_of_subset usedSub, bc, usedCount]
    omega
  have highSub {a : V} (ha : a ∈ high) : M a ⊆ free := by
    intro z hz
    apply mem_sdiff.mpr
    refine ⟨sub a (high_mem.mp ha).1 hz, ?_⟩
    intro hUsed
    obtain ⟨b, hb, hzb⟩ := mem_biUnion.mp hUsed
    have hba : b ≠ a := fun eq => disjoint_left.mp lowHigh (eq ▸ hb) ha
    exact disjoint_left.mp (singletonDisjoint hb (high_mem.mp ha).1 hba) hzb hz
  obtain ⟨a, ha, h2⟩ := oneDouble
  have hA : a ∈ high := high_mem.mpr ⟨ha, h2⟩
  by_contra! small
  have enough := card_le_card (highSub hA)
  have eqCount : free.card = 2 := by
    change high.card < 3 at small
    omega
  have unique : ∀ b ∈ high, M b = free := by
    intro b hb
    exact eq_of_subset_of_card_le (highSub hb) (by rw [eqCount, (high_mem.mp hb).2])
  obtain ⟨b, hb, c, hc, ne⟩ := one_lt_card.mp (show 1 < high.card by omega)
  exact sep b (high_mem.mp hb).1 c (high_mem.mp hc).1 ne
    (by rw [unique b hb, unique c hc])


namespace Tihany

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {x : V} {A B : Finset V}

private theorem at_least_three_double_misses
    (large : ¬ G.Colorable 4)
    (del : ∀ {u v : V}, G.Adj u v → (G.induce ({u, v} : Set V)ᶜ).Colorable 3)
    (ax : ∀ a ∈ A, G.Adj x a) (bx : ∀ b ∈ B, G.Adj x b)
    (dis : Disjoint A B)
    (side : ∀ a ∈ A, ∀ b, G.Adj x b → G.Adj a b → b ∈ B)
    (ind : ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b)
    (ac : A.card = 5) (bc : B.card = 5) :
    ∃ M : V → Finset V, (∀ a b, b ∈ M a ↔ b ∈ B ∧ ¬ G.Adj a b) ∧
      3 ≤ (A.filter fun a => (M a).card = 2).card := by
  classical
  let M (a : V) := B.filter fun b => ¬ G.Adj a b
  have memM (a b : V) : b ∈ M a ↔ b ∈ B ∧ ¬ G.Adj a b := mem_filter
  have sep {a b : V} (ha : a ∈ A) (hb : b ∈ A) (ne : a ≠ b) :
      ∃ z, z ∈ M a ∧ z ∉ M b := by
    obtain ⟨z, hz, haz, hbz⟩ := separates large del ax side ind ha hb ne
    exact ⟨z, (memM _ _).mpr ⟨hz, haz⟩, fun h => ((memM _ _).mp h).2 hbz⟩
  have pos (a : V) (ha : a ∈ A) : 0 < (M a).card := by
    obtain ⟨b, hb, ab⟩ := exists_mem_ne (show 1 < A.card by omega) a
    obtain ⟨z, hz, _⟩ := sep ha hb ab.symm
    exact card_pos.mpr ⟨z, hz⟩
  have cap (a : V) (ha : a ∈ A) : (M a).card ≤ 2 := by
    obtain ⟨c⟩ := del (ax a ha)
    choose p hp using common_neighbor_of_color (ax a ha) large c
    let f (i : Fin 3) : V := p i
    have inj : Function.Injective f := by
      intro i j eq
      have h : p i = p j := Subtype.ext eq
      exact (hp i).1.symm.trans ((congrArg c h).trans (hp j).1)
    have hitSub : univ.image f ⊆ B := by
      intro b hb
      obtain ⟨i, _, rfl⟩ := mem_image.mp hb
      exact side a ha _ (hp i).2.1 (hp i).2.2
    have hitDis : Disjoint (M a) (univ.image f) := by
      apply Finset.disjoint_left.mpr
      intro b hm hh
      obtain ⟨i, _, rfl⟩ := mem_image.mp hh
      exact ((memM _ _).mp hm).2 (hp i).2.2
    have unionSub : M a ∪ univ.image f ⊆ B :=
      union_subset (fun _ hb => ((memM _ _).mp hb).1) hitSub
    have h := card_le_card unionSub
    rw [card_union_of_disjoint hitDis, card_image_of_injective _ inj, card_fin] at h
    omega
  obtain ⟨a, ha, b, hb, d, hd, bd, nab, nad⟩ :=
    two_misses large del ax bx dis side ind (by omega)
  have found : {b,d} ⊆ M a := by
    simp [insert_subset_iff, memM, hb, hd, nab, nad]
  have hcount := card_le_card found
  rw [card_pair bd] at hcount
  exact ⟨M, memM, three_double_misses ac bc M (fun _ _ _ hz => ((memM _ _).mp hz).1)
    pos cap (fun a ha b hb ne h => by
      obtain ⟨z, hz, hz'⟩ := sep ha hb ne
      exact hz' (h hz)) ⟨a, ha, le_antisymm (cap a ha) hcount⟩⟩

end Tihany

namespace Tihany

open SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x : V} {A B : Finset V}

private theorem gap_at_least_of_misses
    (ax : ∀ a ∈ A, G.Adj x a) (bx : ∀ b ∈ B, G.Adj x b)
    (dis : Disjoint A B) (ind : ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b)
    {a : V} (ha : a ∈ A) {M : Finset V}
    (ms : M ⊆ B) (mn : ∀ b ∈ M, ¬ G.Adj a b) :
    A.card + M.card ≤ (gap G x a).card := by
  classical
  have h := card_le_card (s := A ∪ M) (t := gap G x a)
    (union_subset (fun z hz => mem_gap.mpr ⟨ax z hz, ind a ha z hz⟩)
      (fun z hz => mem_gap.mpr ⟨bx z (ms hz), mn z hz⟩))
  rwa [card_union_of_disjoint (dis.mono_right ms)] at h

private theorem two_large_gaps_of_large_side
    (large : ¬ G.Colorable 4)
    (del : ∀ {u v : V}, G.Adj u v → (G.induce ({u, v} : Set V)ᶜ).Colorable 3)
    (ax : ∀ a ∈ A, G.Adj x a) (bx : ∀ b ∈ B, G.Adj x b)
    (dis : Disjoint A B)
    (ab : ∀ a ∈ A, ∀ b, G.Adj x b → G.Adj a b → b ∈ B)
    (ba : ∀ b ∈ B, ∀ a, G.Adj x a → G.Adj b a → a ∈ A)
    (ai : ∀ a ∈ A, ∀ z ∈ A, ¬ G.Adj a z)
    (bi : ∀ b ∈ B, ∀ z ∈ B, ¬ G.Adj b z)
    (ac : 6 ≤ A.card) (bc : 5 ≤ B.card) :
    ∃ a ∈ A, ∃ b ∈ B, G.Adj a b ∧
      7 ≤ (gap G x a).card ∧ 7 ≤ (gap G x b).card := by
  classical
  obtain ⟨b, hb, u, hu, v, hv, ne, hbu, hbv⟩ :=
    two_misses large del bx ax dis.symm ba bi (by omega)
  obtain ⟨c⟩ := del (bx b hb)
  obtain ⟨a, _, xa, ab'⟩ := common_neighbor_of_color (bx b hb) large c 0
  have ha : (a : V) ∈ A := ba b hb _ xa ab'
  obtain ⟨z, hz, za⟩ := Finset.exists_mem_ne (show 1 < A.card by omega) (a : V)
  obtain ⟨w, hw, haw, _⟩ := separates large del ax ab ai ha hz za.symm
  have ga := gap_at_least_of_misses ax bx dis ai ha
    (M := {w}) (singleton_subset_iff.mpr hw) (by simpa using haw)
  have gb := gap_at_least_of_misses bx ax dis.symm bi hb
    (M := {u,v}) (by simp [insert_subset_iff, hu, hv]) (by simp [hbu, hbv])
  rw [card_singleton] at ga
  rw [card_pair ne] at gb
  exact ⟨a, ha, b, hb, ab'.symm, by omega, by omega⟩

private theorem two_large_gaps
    (large : ¬ G.Colorable 4)
    (del : ∀ {u v : V}, G.Adj u v → (G.induce ({u, v} : Set V)ᶜ).Colorable 3)
    {y : V} (xy : G.Adj x y) (bip : (G.induce (G.neighborSet x)).Colorable 2) :
    ∃ a b, G.Adj x a ∧ G.Adj x b ∧ G.Adj a b ∧
      7 ≤ (gap G x a).card ∧ 7 ≤ (gap G x b).card := by
  classical
  obtain ⟨c⟩ := bip
  let col (a : V) : Fin 2 := if h : G.Adj x a then c ⟨a, h⟩ else 0
  let A := univ.filter (fun a => G.Adj x a ∧ col a = col y)
  let B := univ.filter (fun a => G.Adj x a ∧ col a ≠ col y)
  have ma (a : V) : a ∈ A ↔ G.Adj x a ∧ col a = col y := by simp [A]
  have mb (a : V) : a ∈ B ↔ G.Adj x a ∧ col a ≠ col y := by simp [B]
  have ax (a : V) (h : a ∈ A) := ((ma a).mp h).1
  have bx (a : V) (h : a ∈ B) := ((mb a).mp h).1
  have diff {a b : V} (ha : G.Adj x a) (hb : G.Adj x b) (e : G.Adj a b) :
      col a ≠ col b := by
    simp only [col, dite_eq_left ha, dite_eq_left hb]
    exact c.valid (v := ⟨a, ha⟩) (w := ⟨b, hb⟩) e
  have dis : Disjoint A B := Finset.disjoint_left.mpr fun a ha hb =>
    ((mb a).mp hb).2 ((ma a).mp ha).2
  have ab (a : V) (ha : a ∈ A) (b : V) (hb : G.Adj x b) (e : G.Adj a b) : b ∈ B :=
    (mb b).mpr ⟨hb, fun h => diff (ax _ ha) hb e (((ma a).mp ha).2.trans h.symm)⟩
  have ba (b : V) (hb : b ∈ B) (a : V) (ha : G.Adj x a) (e : G.Adj b a) : a ∈ A :=
    (ma a).mpr ⟨ha, (show ∀ i j k : Fin 2, i ≠ j → i ≠ k → j = k by decide)
      _ _ _ (diff (bx _ hb) ha e) ((mb b).mp hb).2⟩
  have ai (a : V) (ha : a ∈ A) (z : V) (hz : z ∈ A) (e : G.Adj a z) : False :=
    Finset.disjoint_left.mp dis hz (ab _ ha _ (ax _ hz) e)
  have bi (b : V) (hb : b ∈ B) (z : V) (hz : z ∈ B) (e : G.Adj b z) : False :=
    Finset.disjoint_left.mp dis (ba _ hb _ (bx _ hz) e) hz
  have hy := (ma y).mpr ⟨xy, rfl⟩
  obtain ⟨b3, b4, b5⟩ := side_counts large del ax bx dis ab ai ⟨y, hy⟩
  obtain ⟨a3, _, a5⟩ := side_counts large del bx ax dis.symm ba bi
    (card_pos.mp (by omega))
  have a5' := a5 (b4 (by omega))
  have b5' := b5 (by omega)
  by_cases al : 6 ≤ A.card
  · obtain ⟨a, ha, b, hb, e, ga, gb⟩ :=
      two_large_gaps_of_large_side large del ax bx dis ab ba ai bi al b5'
    exact ⟨a, b, ax _ ha, bx _ hb, e, ga, gb⟩
  by_cases bl : 6 ≤ B.card
  · obtain ⟨b, hb, a, ha, e, gb, ga⟩ :=
      two_large_gaps_of_large_side large del bx ax dis.symm ba ab bi ai bl a5'
    exact ⟨a, b, ax _ ha, bx _ hb, e.symm, ga, gb⟩
  have ac : A.card = 5 := by omega
  have bc : B.card = 5 := by omega
  obtain ⟨M, memM, hm⟩ := at_least_three_double_misses large del ax bx dis ab ai ac bc
  obtain ⟨N, memN, hn⟩ := at_least_three_double_misses large del bx ax dis.symm ba bi bc ac
  obtain ⟨a, ham⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) hm)
  obtain ⟨ha, ham⟩ := mem_filter.mp ham
  have outside : ∃ b ∈ B.filter (fun b => (N b).card = 2), b ∉ M a := by
    by_contra! h
    have count := card_le_card h
    omega
  obtain ⟨b, hbn, hab⟩ := outside
  obtain ⟨hb, hbn⟩ := mem_filter.mp hbn
  have e : G.Adj a b := by
    by_contra h
    exact hab ((memM _ _).mpr ⟨hb, h⟩)
  have ga := gap_at_least_of_misses ax bx dis ai ha
    (M := M a) (fun _ hz => ((memM _ _).mp hz).1) (fun _ hz => ((memM _ _).mp hz).2)
  have gb := gap_at_least_of_misses bx ax dis.symm bi hb
    (M := N b) (fun _ hz => ((memN _ _).mp hz).1) (fun _ hz => ((memN _ _).mp hz).2)
  exact ⟨a, b, ax _ ha, bx _ hb, e, by omega, by omega⟩

end Tihany

namespace Tihany

open SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

private noncomputable def neighbors (G : SimpleGraph V) (v : V) : Finset V := by
  classical
  exact univ.filter fun z => G.Adj v z

private theorem gap_reverse_le_of_degree_le {x b : V}
    (h : (neighbors G x).card ≤ (neighbors G b).card) :
    (gap G x b).card ≤ (gap G b x).card := by
  classical
  let K := neighbors G x ∩ neighbors G b
  have ax : gap G x b = neighbors G x \ K := by
    ext z
    simp [K, mem_gap, neighbors]
  have ab : gap G b x = neighbors G b \ K := by
    ext z
    simp [K, mem_gap, neighbors]
  rw [ax, ab, card_sdiff_of_subset inter_subset_left, card_sdiff_of_subset inter_subset_right]
  exact Nat.sub_le_sub_right h _

theorem chromatic_five_on_at_most_nineteen
    (order : Fintype.card V ≤ 19)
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
  have Corder : Fintype.card C ≤ 19 :=
    (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans order
  have large : ¬ H.Colorable 4 := by
    intro c
    have bad := c.chromaticNumber_le
    change H.chromaticNumber = (5 : ℕ∞) at exactChi
    rw [exactChi] at bad
    norm_num at bad
  let _ : Nonempty C := connected.nonempty
  obtain ⟨x, _, minDeg⟩ := exists_min_image (univ : Finset C) (fun v => (neighbors H v).card) univ_nonempty
  obtain ⟨z, ne, miss⟩ : ∃ z : C, z ≠ x ∧ ¬ H.Adj x z := by
    by_contra! universal
    exact (localData x).1 (fun z ne => universal z ne.symm)
  obtain ⟨y, _, xy, _⟩ := exists_distant_neighbor (connected.preconnected x z) ne miss
  obtain ⟨a, b, xa, xb, ab, ga, gb⟩ := two_large_gaps large deletion xy (localData x).2
  have mid := (gap_bounds ab large deletion (localData a).2).1
  have last := gb.trans (gap_reverse_le_of_degree_le (minDeg b (mem_univ b)))
  have dj (p q r : C) : Disjoint (gap H p q) (gap H q r) :=
    Finset.disjoint_left.mpr fun _ h k => (mem_gap.mp h).2 (mem_gap.mp k).1
  have ds : Disjoint (gap H x a ∪ gap H a b) (gap H b x) :=
    disjoint_union_left.mpr ⟨(dj b x a).symm, dj a b x⟩
  have card := card_le_univ (gap H x a ∪ gap H a b ∪ gap H b x)
  rw [card_union_of_disjoint ds, card_union_of_disjoint (dj x a b)] at card
  omega

end Tihany
#print axioms Tihany.chromatic_five_on_at_most_nineteen
