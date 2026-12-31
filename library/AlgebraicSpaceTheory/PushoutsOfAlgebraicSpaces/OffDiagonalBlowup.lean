/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/NagataCompactification/OffDiagonalBlowup.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.Chow.PreimagePointSet
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.AdmissibleBlowupSeparationLocal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.InfinitesimalNeighbourhoodNullstellensatz
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Spaces.CoincidenceLocusAlongPairs

/-!
# Separating the off-diagonal from the boundary by one blowup

Let `X` be an algebraic space over `Y`, `Ō ⊆ X ×_Y X` a Noetherian closed subspace, and `D` and `∂`
closed subspaces of `X` such that a point of `Ō` with both coordinates in `D` has both coordinates
in `∂`.

## Main results

* `AlgebraicGeometry.Space.exists_mem_coincidenceLocus_or_of_isBlowupAlong`: after the blowup of `X`
  along `D` and an infinitesimal neighbourhood of `∂`, one of the coordinates of a point in the
  closure of the points of `Ō` off `D` lies in the coincidence locus of `D` and the exceptional
  divisor

## References

* [Stacks Project, Tag 0F4B](https://stacks.math.columbia.edu/tag/0F4B)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section PointTopology

attribute [local instance] pointTopology

/-- A point lies in the preimage of a closed subspace if and only if its image lies in the subspace.
-/
private theorem mem_subspacePointSet_preimageClosedSubspace_iff {W X : AlgebraicSpaces B S hS}
    (q : W ⟶ X) (D : ClosedSubspaces B S hS X.1) (z : points B S hS W.1) :
    z ∈ subspacePointSet B S hS W.1 (preimageClosedSubspace q D).1 ↔
      pointsMap B S hS _ q.hom z ∈ subspacePointSet B S hS X.1 D.1 := by
  change z ∈ subspacePointSet B S hS W.1 (D.1.preimage q.hom) ↔ _
  rw [subspacePointSet_preimage, Set.mem_preimage]

/-- Let `q₁, q₂ : W ⟶ X` be morphisms from a Noetherian algebraic space such that every point of `W`
which both map into `D` is mapped into `Y` by both.  Then `q₁⁻¹ D ∩ q₂⁻¹ D` is contained in the
preimage of an infinitesimal neighbourhood of `Y` under `q₁` and under `q₂`. -/
private theorem exists_inf_preimage_le_preimage_infinitesimalNeighbourhood
    {W X : AlgebraicSpaces B S hS}
    (hW : IsNoetherian B S hS W.1)
    (q₁ q₂ : W ⟶ X) (D Y : ClosedSubspaces B S hS X.1)
    (H : ∀ z, pointsMap B S hS _ q₁.hom z ∈ subspacePointSet B S hS X.1 D.1 →
      pointsMap B S hS _ q₂.hom z ∈ subspacePointSet B S hS X.1 D.1 →
      pointsMap B S hS _ q₁.hom z ∈ subspacePointSet B S hS X.1 Y.1 ∧
        pointsMap B S hS _ q₂.hom z ∈ subspacePointSet B S hS X.1 Y.1) :
    ∃ M : ℕ, D.1.preimage q₁.hom ⊓ D.1.preimage q₂.hom ≤
        (infinitesimalNeighbourhood B S hS X Y M).1.preimage q₁.hom ∧
      D.1.preimage q₁.hom ⊓ D.1.preimage q₂.hom ≤
        (infinitesimalNeighbourhood B S hS X Y M).1.preimage q₂.hom := by
  have hH : ∀ z ∈ subspacePointSet B S hS W.1 (schemeTheoreticIntersection B S hS W.1 W.2
      (preimageClosedSubspace q₁ D) (preimageClosedSubspace q₂ D)).1,
      pointsMap B S hS _ q₁.hom z ∈ subspacePointSet B S hS X.1 Y.1 ∧
        pointsMap B S hS _ q₂.hom z ∈ subspacePointSet B S hS X.1 Y.1 := fun z hz ↦ by
    change z ∈ subspacePointSet B S hS W.1
      ((preimageClosedSubspace q₁ D).1 ⊓ (preimageClosedSubspace q₂ D).1) at hz
    rw [subspacePointSet_inf] at hz
    exact H z ((mem_subspacePointSet_preimageClosedSubspace_iff q₁ D z).1 hz.1)
      ((mem_subspacePointSet_preimageClosedSubspace_iff q₂ D z).1 hz.2)
  obtain ⟨M₁, hM₁⟩ := exists_le_preimage_infinitesimalNeighbourhood B S hS hW q₁ _ Y
    fun z hz ↦ (mem_subspacePointSet_preimageClosedSubspace_iff q₁ Y z).2 (hH z hz).1
  obtain ⟨M₂, hM₂⟩ := exists_le_preimage_infinitesimalNeighbourhood B S hS hW q₂ _ Y
    fun z hz ↦ (mem_subspacePointSet_preimageClosedSubspace_iff q₂ Y z).2 (hH z hz).2
  exact ⟨max M₁ M₂, fun U x hx ↦ infinitesimalNeighbourhood_antitone B S hS X Y
    (le_max_left M₁ M₂) U
    (hM₁ U hx), fun U x hx ↦ infinitesimalNeighbourhood_antitone B S hS X Y (le_max_right M₁ M₂) U
    (hM₂ U hx)⟩

/-- Let `κ : W ⟶ W₀` be a morphism with `κ ≫ qᵢ = cᵢ ≫ β` and `κ ≫ q = c ≫ β`.  If
`q₁⁻¹ D ∩ q₂⁻¹ D ⊆ q⁻¹ E`, then `c₁⁻¹ β⁻¹ D ∩ c₂⁻¹ β⁻¹ D ⊆ c⁻¹ β⁻¹ E`. -/
private theorem inf_preimage_preimage_le {W W₀ X X' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {κ : W ⟶ W₀}
    {q₁ q₂ q : W₀ ⟶ X} {c₁ c₂ c : W ⟶ X'} {β : X' ⟶ X} (h₁ : κ ≫ q₁ = c₁ ≫ β)
    (h₂ : κ ≫ q₂ = c₂ ≫ β) (h : κ ≫ q = c ≫ β) {D E : Subfunctor X}
    (hle : D.preimage q₁ ⊓ D.preimage q₂ ≤ E.preimage q) :
    (D.preimage β).preimage c₁ ⊓ (D.preimage β).preimage c₂ ≤ (E.preimage β).preimage c := by
  simp only [← Subfunctor.preimage_comp, ← h₁, ← h₂, ← h]
  exact fun U x hx ↦ hle U hx

/-- Let `e` be an embedding whose image is `s`, and `t = s ∩ a` for an open set `a`.  Then `e⁻¹ t`
is open, and a point of the source whose image lies in the closure of `t` lies in the closure of
`e⁻¹ t`. -/
private theorem isOpen_preimage_and_preimage_closure_subset {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {e : α → β} (he : Topology.IsEmbedding e) {a : Set β} (ha : IsOpen a) :
    IsOpen (e ⁻¹' (Set.range e ∩ a)) ∧
      e ⁻¹' closure (Set.range e ∩ a) ⊆ closure (e ⁻¹' (Set.range e ∩ a)) := by
  refine ⟨?_, ?_⟩
  · rw [Set.preimage_inter, Set.preimage_range, Set.univ_inter]
    exact ha.preimage he.continuous
  · rw [he.closure_eq_preimage_closure_image, Set.image_preimage_eq_of_subset Set.inter_subset_left]

/-- Let `ρ : P' ⟶ P`, `c : P' ⟶ X'` and `pr : P ⟶ X` satisfy `ρ ≫ pr = c ≫ β`.  A point of `W ⟶ P'`
whose image in `X` does not lie in `D` has an image in `X'` which does not lie in `β⁻¹ D ∩ β⁻¹ E`.
-/
private theorem notMem_subspacePointSet_schemeTheoreticIntersection {X X' : AlgebraicSpaces B S hS}
    (β : X' ⟶ X) (D E : ClosedSubspaces B S hS X.1) {W P P' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {i : W ⟶ P'} {ρ : P' ⟶ P} {c : P' ⟶ X'.1} {pr : P ⟶ X.1} (h : ρ ≫ pr = c ≫ β.hom)
    {o : points B S hS W}
    (ho : pointsMap B S hS _ pr (pointsMap B S hS _ ρ (pointsMap B S hS _ i o)) ∉
      subspacePointSet B S hS X.1 D.1) :
    pointsMap B S hS W (i ≫ c) o ∉ subspacePointSet B S hS X'.1
      (schemeTheoreticIntersection B S hS X'.1 X'.2 (preimageClosedSubspace β D)
        (preimageClosedSubspace β E)).1 := fun hE ↦ ho (by
  have := (mem_subspacePointSet_preimageClosedSubspace_iff β D _).1
    (range_pointsMap_ι_subset_of_le B S hS inf_le_left hE)
  rwa [pointsMap_comp_apply, ← pointsMap_comp_apply, ← h, pointsMap_comp_apply] at this)

/-- Let `β : X' ⟶ X` be the blowup along `D ∩ E`, let `Ō ⊆ X ×_Y X` be a closed subspace in which
the points with both coordinates in `D` have both coordinates in `E`, and let `O ⊆ |Ō|` be
relatively open with both coordinates off `D`.  Let `P'` be Noetherian over `X ×_Y X` with `P' ⟶ X'
×_Y X'`.  Then one of the coordinates of a point of `P'` over `Ō` in the closure of the points over
`O` lies in the coincidence locus of `β⁻¹ D` and `β⁻¹(D ∩ E)`. -/
private theorem mem_coincidenceLocus_or_of_inf_preimage_le
    {Y X : AlgebraicSpaces B S hS} (π : X ⟶ Y)
    (Ob : ClosedSubspaces B S hS (pullback π.hom π.hom)) (D E : ClosedSubspaces B S hS X.1)
    (hle₁ : D.1.preimage (Ob.1.ι ≫ pullback.fst π.hom π.hom) ⊓
      D.1.preimage (Ob.1.ι ≫ pullback.snd π.hom π.hom) ≤
        E.1.preimage (Ob.1.ι ≫ pullback.fst π.hom π.hom))
    (hle₂ : D.1.preimage (Ob.1.ι ≫ pullback.fst π.hom π.hom) ⊓
      D.1.preimage (Ob.1.ι ≫ pullback.snd π.hom π.hom) ≤
        E.1.preimage (Ob.1.ι ≫ pullback.snd π.hom π.hom))
    {O A : Set (points B S hS (pullback π.hom π.hom))} (hA : IsOpen A)
    (hOA : O = subspacePointSet B S hS _ Ob.1 ∩ A)
    (hO₁ : ∀ w ∈ O, pointsMap B S hS _ (pullback.fst π.hom π.hom) w ∉
      subspacePointSet B S hS X.1 D.1)
    (hO₂ : ∀ w ∈ O, pointsMap B S hS _ (pullback.snd π.hom π.hom) w ∉
      subspacePointSet B S hS X.1 D.1)
    {X' : AlgebraicSpaces B S hS} (β : X' ⟶ X)
    (hβ : IsBlowupAlong B S hS (schemeTheoreticIntersection B S hS X.1 X.2 D E) β)
    {P' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hP' : IsAlgebraicSpace B S hS P')
    (hP'N : IsNoetherian B S hS P') (c₁ c₂ : P' ⟶ X'.1) (ρ : P' ⟶ pullback π.hom π.hom)
    (hρ₁ : ρ ≫ pullback.fst π.hom π.hom = c₁ ≫ β.hom)
    (hρ₂ : ρ ≫ pullback.snd π.hom π.hom = c₂ ≫ β.hom) (w' : points B S hS P')
    (hw'Ob : pointsMap B S hS P' ρ w' ∈ subspacePointSet B S hS _ Ob.1)
    (hw' : w' ∈ closure (pointsMap B S hS P' ρ ⁻¹' O)) :
    pointsMap B S hS P' c₁ w' ∈ coincidenceLocus B S hS X' (preimageClosedSubspace β D)
        (preimageClosedSubspace β (schemeTheoreticIntersection B S hS X.1 X.2 D E)) ∨
      pointsMap B S hS P' c₂ w' ∈ coincidenceLocus B S hS X' (preimageClosedSubspace β D)
        (preimageClosedSubspace β (schemeTheoreticIntersection B S hS X.1 X.2 D E)) := by
  let Wc := preimageClosedSubspace (ObjectProperty.homMk ρ :
    (⟨P', hP'⟩ : AlgebraicSpaces B S hS) ⟶ AlgebraicSpaces.fiberProduct B S hS π π) Ob
  let WS : AlgebraicSpaces B S hS := ⟨Wc.1.toFunctor, Wc.2.1⟩
  have hκ {c : P' ⟶ X'.1} {pr : pullback π.hom π.hom ⟶ X.1} (h : ρ ≫ pr = c ≫ β.hom) :
      Ob.1.fromPreimage ρ ≫ Ob.1.ι ≫ pr = ((Ob.1.preimage ρ).ι ≫ c) ≫ β.hom := by
    rw [← Category.assoc, Subfunctor.fromPreimage_ι, Category.assoc, h, Category.assoc]
  have hemb : Topology.IsEmbedding (pointsMap B S hS WS.1 Wc.1.ι) :=
    isEmbedding_pointsMap_of_isImmersion B S hS hP' Wc.1.ι
      (isImmersion_of_isClosedImmersion B S hS Wc.2.2)
  have hrange : Set.range (pointsMap B S hS WS.1 Wc.1.ι) =
      pointsMap B S hS P' ρ ⁻¹' subspacePointSet B S hS _ Ob.1 :=
    subspacePointSet_preimage B S hS ρ Ob.1
  have hO := isOpen_preimage_and_preimage_closure_subset hemb
    (hA.preimage (continuous_pointsMap B S hS ρ))
  rw [hrange, ← Set.preimage_inter, ← hOA] at hO
  obtain ⟨w, rfl⟩ : w' ∈ Set.range (pointsMap B S hS WS.1 Wc.1.ι) := by rwa [hrange]
  have hres := mem_coincidenceLocus_or_of_mem_closure B S hS X'
    (isNoetherian_closedSubfunctor B S hS ⟨P', hP'⟩ hP'N Wc.2)
    (ObjectProperty.homMk (Wc.1.ι ≫ c₁) : WS ⟶ X') (ObjectProperty.homMk (Wc.1.ι ≫ c₂))
    (preimageClosedSubspace β D) (preimageClosedSubspace β E)
    (isEffectiveCartierDivisor_of_subfunctor_eq rfl hβ.isPullbackDefined)
    (inf_preimage_preimage_le (hκ hρ₁) (hκ hρ₂) (hκ hρ₁) hle₁)
    (inf_preimage_preimage_le (hκ hρ₁) (hκ hρ₂) (hκ hρ₂) hle₂) hO.1
    (fun o ho ↦ notMem_subspacePointSet_schemeTheoreticIntersection β D E hρ₁ (hO₁ _ ho))
    (fun o ho ↦ notMem_subspacePointSet_schemeTheoreticIntersection β D E hρ₂ (hO₂ _ ho))
    (hO.2 hw')
  have hE : schemeTheoreticIntersection B S hS X'.1 X'.2 (preimageClosedSubspace β D)
      (preimageClosedSubspace β E) =
        preimageClosedSubspace β (schemeTheoreticIntersection B S hS X.1 X.2 D E) := Subtype.ext rfl
  simpa only [ObjectProperty.homMk_hom, pointsMap_comp_apply, hE] using hres

/-- Let `Ō ⊆ X ×_Y X` be a Noetherian closed subspace, let `D` and `∂` be closed subspaces of `X`
such that a point of `Ō` with both coordinates in `D` has both coordinates in `∂`, and let `O ⊆ |Ō|`
be relatively open with both coordinates off `D`.  Then there is `M` such that for every blowup `β :
X' ⟶ X` along `D ∩ ∂⁽ᴹ⁾`, for the `M`-th infinitesimal neighbourhood `∂⁽ᴹ⁾` of `∂`, and every
Noetherian `P'` over `X ×_Y X` with a morphism to `X' ×_Y X'`, one of the coordinates of a point of
`P'` over `Ō` in the closure of the points over `O` lies in the coincidence locus of `β⁻¹ D` and
`β⁻¹(D ∩ ∂⁽ᴹ⁾)`. -/
theorem exists_mem_coincidenceLocus_or_of_isBlowupAlong
    {Y X : AlgebraicSpaces B S hS} (π : X ⟶ Y)
    (Ob : ClosedSubspaces B S hS (pullback π.hom π.hom))
    (hObN : IsNoetherian B S hS Ob.1.toFunctor) (D Yb : ClosedSubspaces B S hS X.1)
    (H1 : ∀ w ∈ subspacePointSet B S hS _ Ob.1,
      pointsMap B S hS _ (pullback.fst π.hom π.hom) w ∈ subspacePointSet B S hS X.1 D.1 →
      pointsMap B S hS _ (pullback.snd π.hom π.hom) w ∈ subspacePointSet B S hS X.1 D.1 →
      pointsMap B S hS _ (pullback.fst π.hom π.hom) w ∈ subspacePointSet B S hS X.1 Yb.1 ∧
        pointsMap B S hS _ (pullback.snd π.hom π.hom) w ∈ subspacePointSet B S hS X.1 Yb.1)
    {O A : Set (points B S hS (pullback π.hom π.hom))} (hA : IsOpen A)
    (hOA : O = subspacePointSet B S hS _ Ob.1 ∩ A)
    (hO₁ : ∀ w ∈ O, pointsMap B S hS _ (pullback.fst π.hom π.hom) w ∉
      subspacePointSet B S hS X.1 D.1)
    (hO₂ : ∀ w ∈ O, pointsMap B S hS _ (pullback.snd π.hom π.hom) w ∉
      subspacePointSet B S hS X.1 D.1) :
    ∃ M : ℕ, ∀ {X' : AlgebraicSpaces B S hS} (β : X' ⟶ X),
      IsBlowupAlong B S hS (schemeTheoreticIntersection B S hS X.1 X.2 D
        (infinitesimalNeighbourhood B S hS X Yb M)) β →
      ∀ {P' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (_ : IsAlgebraicSpace B S hS P')
        (_ : IsNoetherian B S hS P') (c₁ c₂ : P' ⟶ X'.1) (ρ : P' ⟶ pullback π.hom π.hom),
        ρ ≫ pullback.fst π.hom π.hom = c₁ ≫ β.hom → ρ ≫ pullback.snd π.hom π.hom = c₂ ≫ β.hom →
      ∀ w' : points B S hS P', pointsMap B S hS P' ρ w' ∈ subspacePointSet B S hS _ Ob.1 →
        w' ∈ closure (pointsMap B S hS P' ρ ⁻¹' O) →
        pointsMap B S hS P' c₁ w' ∈
            coincidenceLocus B S hS X' (preimageClosedSubspace β D)
              (preimageClosedSubspace β (schemeTheoreticIntersection B S hS X.1 X.2 D
                (infinitesimalNeighbourhood B S hS X Yb M))) ∨
          pointsMap B S hS P' c₂ w' ∈
            coincidenceLocus B S hS X' (preimageClosedSubspace β D)
              (preimageClosedSubspace β (schemeTheoreticIntersection B S hS X.1 X.2 D
                (infinitesimalNeighbourhood B S hS X Yb M))) := by
  obtain ⟨M, hM₁, hM₂⟩ := exists_inf_preimage_le_preimage_infinitesimalNeighbourhood
    (W := ⟨Ob.1.toFunctor, Ob.2.1⟩) hObN
    (ObjectProperty.homMk (Ob.1.ι ≫ pullback.fst π.hom π.hom))
    (ObjectProperty.homMk (Ob.1.ι ≫ pullback.snd π.hom π.hom)) D Yb (fun z hz₁ hz₂ ↦ by
      rw [ObjectProperty.homMk_hom, pointsMap_comp_apply] at hz₁ hz₂ ⊢
      rw [ObjectProperty.homMk_hom, pointsMap_comp_apply]
      exact H1 _ ⟨z, rfl⟩ hz₁ hz₂)
  exact ⟨M, fun β hβ _ hP' hP'N ↦ mem_coincidenceLocus_or_of_inf_preimage_le π Ob D _ hM₁ hM₂ hA
    hOA hO₁ hO₂ β hβ hP' hP'N⟩

end PointTopology

end AlgebraicGeometry.Space
