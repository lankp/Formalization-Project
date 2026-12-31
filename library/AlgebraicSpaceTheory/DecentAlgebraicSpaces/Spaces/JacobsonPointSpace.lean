/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/JacobsonPointSpace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresCardinality
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.JacobsonFiniteTypePoints
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Specializations
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.PointsOfFiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.LocalProperties.EtaleLocalList
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.EtaleLocalProperty
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Topology.Jacobson.CounterexampleQuasiCompact

/-!
# The point space of a Jacobson algebraic space

A decent algebraic space `X` is Jacobson if and only if the topological space `|X|` is Jacobson.

## Main results

* `AlgebraicGeometry.Space.jacobsonSpace_points_of_exists_jacobson_atlas`: if `X` is Jacobson, then
  so is `|X|`.
* `AlgebraicGeometry.Space.jacobsonSpace_etaleChart_of_jacobsonSpace_points`: if `|X|` is Jacobson,
  then so is every scheme étale over `X`.
* `AlgebraicGeometry.Space.exists_jacobson_atlas_iff_jacobsonSpace_points`: the equivalence
  (Stacks 0BA6).

## References

* [Stacks Project, Tag 02I7](https://stacks.math.columbia.edu/tag/02I7)
* [Stacks Project, Tag 03E8](https://stacks.math.columbia.edu/tag/03E8)
* [Stacks Project, Tag 03K5](https://stacks.math.columbia.edu/tag/03K5)
* [Stacks Project, Tag 06EK](https://stacks.math.columbia.edu/tag/06EK)
* [Stacks Project, Tag 0BA5](https://stacks.math.columbia.edu/tag/0BA5)
* [Stacks Project, Tag 0BA6](https://stacks.math.columbia.edu/tag/0BA6)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- If a decent algebraic space `X` is Jacobson, then the topological space `|X|` is Jacobson. -/
theorem jacobsonSpace_points_of_exists_jacobson_atlas
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hdec : IsDecentSpace B S hS X)
    (hJac : ∃ (U : BigFppfOver B S hS) (a : yoneda.obj U ⟶ X),
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) a ∧
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) a ∧
      JacobsonSpace ((BigFppfOver.toScheme B S hS).obj U)) :
    JacobsonSpace (points B S hS X) := by
  refine ⟨fun {Z} hZ ↦ ?_⟩
  have hZeq : Z ∩ closedPoints (points B S hS X) = Z ∩ finiteTypePoints B S hS X := by
    rw [finiteTypePoints_eq_setOf_isClosed_singleton B S hS hX hdec hJac]
    ext x
    simp
  rw [hZeq]
  exact closure_inter_finiteTypePoints B S hS X hX hZ

/-- Let `f` be an open map, `{u}` locally closed and `W` an open neighborhood of `u` that has
finitely many points over `f u`, none of them a proper generization of `u`.  Then `{f u}` is locally
closed. -/
private theorem isLocallyClosed_singleton_of_isOpenMap {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {f : α → β} (hf : IsOpenMap f) {u : α}
    (hu : IsLocallyClosed ({u} : Set α)) {W : Set α} (hW : IsOpen W) (huW : u ∈ W)
    (hfin : (W ∩ f ⁻¹' {f u}).Finite) (hspec : ∀ w, f w = f u → w ⤳ u → w = u) :
    IsLocallyClosed ({f u} : Set β) := by
  obtain ⟨O, Z, hO, hZ, hOZ⟩ := hu
  have huOZ : u ∈ O ∩ Z := hOZ ▸ rfl
  let V := O ∩ W ∩ (⋃ w ∈ (W ∩ f ⁻¹' {f u}) \ {u}, closure {w})ᶜ
  have hV : IsOpen V :=
    (hO.inter hW).inter (hfin.sdiff.isClosed_biUnion fun _ _ ↦ isClosed_closure).isOpen_compl
  have huV : u ∈ V := by
    refine ⟨⟨huOZ.1, huW⟩, fun h ↦ ?_⟩
    obtain ⟨w, hw, h⟩ := Set.mem_iUnion₂.1 h
    exact hw.2 (hspec w hw.1.2 (specializes_iff_mem_closure.2 h))
  have hVu : ∀ w ∈ V, f w = f u → w = u := fun w hw h ↦ by_contra fun hne ↦
    hw.2 (Set.mem_iUnion₂.2 ⟨w, ⟨⟨hw.1.2, h⟩, hne⟩, subset_closure rfl⟩)
  refine ⟨f '' V, (f '' (V ∩ Zᶜ))ᶜ, hf _ hV, (hf _ (hV.inter hZ.isOpen_compl)).isClosed_compl,
    Set.Subset.antisymm ?_ ?_⟩
  · rintro _ rfl
    exact ⟨⟨u, huV, rfl⟩, fun ⟨w, hw, h⟩ ↦ hw.2 (hVu w hw.1 h ▸ huOZ.2)⟩
  · rintro _ ⟨⟨w, hw, rfl⟩, h⟩
    have hwZ : w ∈ Z := by_contra fun hwZ ↦ h ⟨w, ⟨hw, hwZ⟩, rfl⟩
    exact congrArg f (hOZ.symm.subset ⟨hw.1.1, hwZ⟩ : w ∈ ({u} : Set α))

/-- Let `φ : U ⟶ X` be an étale morphism from a scheme to a decent algebraic space.  Every point `u`
of `U` has an open neighborhood with finitely many points over `φ u`. -/
private theorem exists_isOpen_finite_inter_preimage {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hdec : IsDecentSpace B S hS X) {U : BigFppfOver B S hS} {φ : yoneda.obj U ⟶ X}
    (hφ : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf φ) (u : points B S hS (yoneda.obj U)) :
    ∃ W : Set (points B S hS (yoneda.obj U)), IsOpen W ∧ u ∈ W ∧
      (W ∩ pointsMap B S hS _ φ ⁻¹' {pointsMap B S hS _ φ u}).Finite := by
  obtain ⟨_, ⟨A, hA, rfl⟩, hu, -⟩ :=
    ((BigFppfOver.toScheme B S hS).obj U).isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (pointsToScheme B S hS U u)) isOpen_univ
  obtain ⟨V, i, hi, hr, hV⟩ := BigFppfOver.exists_affineOpen_restrict B S hS U ⟨A, hA⟩
  have hi' := (presheaf_yoneda_map_etale_iff B S hS i).2 inferInstance
  have := inverseImage_isStableUnderComposition B S hS etale_isStableUnderComposition.{u}
  refine ⟨Set.range (pointsMap B S hS _ (yoneda.map i)),
    (isOpenMap_pointsMap_of_presheafEtale B S hS _ hi').isOpen_range,
    exists_pointsMap_yonedaMap_eq_of_mem_range B S hS i u (hr.symm ▸ hu), ?_⟩
  refine ((hasFiniteChartFibersAtEveryPoint_of_isDecentSpace B S hS hdec
    (pointsMap B S hS _ φ u) V hV (yoneda.map i ≫ φ) (MorphismProperty.comp_mem _ _ _ hi' hφ)).image
      (pointsMap B S hS _ (yoneda.map i))).subset ?_
  rintro _ ⟨⟨v, rfl⟩, hv⟩
  exact ⟨v, (pointsMap_comp_apply B S hS _ _ v).trans hv, rfl⟩

/-- Let `X` be a decent algebraic space whose topological space `|X|` is Jacobson.  Then every
scheme étale over `X` is Jacobson. -/
theorem jacobsonSpace_etaleChart_of_jacobsonSpace_points
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hdec : IsDecentSpace B S hS X) (hJ : JacobsonSpace (points B S hS X))
    (U : BigFppfOver B S hS) (φ : yoneda.obj U ⟶ X)
    (hφ : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf φ) :
    JacobsonSpace ((BigFppfOver.toScheme B S hS).obj U) := by
  suffices JacobsonSpace (points B S hS (yoneda.obj U)) from
    JacobsonSpace.of_isOpenEmbedding (schemePointsHomeomorph B S hS U).symm.isOpenEmbedding
  have : T0Space (points B S hS (yoneda.obj U)) :=
    (schemePointsHomeomorph B S hS U).isEmbedding.t0Space
  by_contra hcon
  obtain ⟨u, hu, hlc⟩ := exists_isLocallyClosed_singleton_not_isClosed _
    (schemePointsHomeomorph B S hS U).isOpenEmbedding.prespectralSpace hcon
  obtain ⟨W, hW, huW, hfin⟩ := exists_isOpen_finite_inter_preimage B S hS hdec hφ u
  refine hu (isClosed_singleton_of_isClosed_singleton_pointsMap B S hS hX hdec hφ
    (isClosed_singleton_of_isLocallyClosed_singleton ?_))
  exact isLocallyClosed_singleton_of_isOpenMap (isOpenMap_pointsMap_of_presheafEtale B S hS φ hφ)
    hlc hW huW hfin fun w hw h ↦
      (eq_of_specializes_of_pointsMap_eq_of_hasFiniteChartFibers B S hS hX
        (hasFiniteChartFibersAtEveryPoint_of_isDecentSpace B S hS hdec) U φ hφ u w hw.symm h).symm

/-- **Stacks 0BA6**.  A decent algebraic space `X` is Jacobson if and only if the topological space
`|X|` is Jacobson. -/
@[stacks 0BA6]
theorem exists_jacobson_atlas_iff_jacobsonSpace_points
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hdec : IsDecentSpace B S hS X) :
    (∃ (U : BigFppfOver B S hS) (a : yoneda.obj U ⟶ X),
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) a ∧
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) a ∧
      JacobsonSpace ((BigFppfOver.toScheme B S hS).obj U)) ↔
    JacobsonSpace (points B S hS X) :=
  ⟨jacobsonSpace_points_of_exists_jacobson_atlas B S hS hX hdec, fun hJ ↦
    (exists_atlas_iff_forall_etale B S hS X (fun Y : Scheme.{u} ↦ JacobsonSpace Y) hX).2
      fun V g hg ↦ jacobsonSpace_etaleChart_of_jacobsonSpace_points B S hS hX hdec hJ V g hg⟩

end AlgebraicGeometry.Space

end
