/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/BirationalOfIsoOverOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.IntegralSpace
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.DecentOpenSubspace
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.OpenSubobject
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.BirationalMorphism.IsBirational
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.BirationalNormalization
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.GenericPointsFiniteComponents
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ImageRepresentableInduction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.MonomorphismPoints
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.ZeroSchemeExactSequence
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.Varieties.Morphisms.Birational.RestrictOpen

/-!
# A morphism of algebraic spaces which is an isomorphism over an open is birational

Let `f : X ⟶ Y` be a morphism of decent algebraic spaces over a scheme `S` with finitely many
irreducible components, and let `V ⊆ Y` be an open subspace such that `f⁻¹(V) ⟶ V` is an
isomorphism, `f⁻¹(V)` contains every generic point of `|X|` and `V` contains every generic point of
`|Y|`. Then `f` is birational.

## Main results

* `AlgebraicGeometry.Space.isBirational_of_isIso_fromPreimage`: the criterion above.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The image of a point of `f⁻¹(V)` in `|Y|` factors through `|f⁻¹(V)| ⟶ |V| ⟶ |Y|`. -/
theorem pointsMap_preimage_ι_apply {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y)
    (V : Subfunctor Y) (p : points B S hS (V.preimage f).toFunctor) :
    pointsMap B S hS X f (pointsMap B S hS (V.preimage f).toFunctor (V.preimage f).ι p) =
      pointsMap B S hS V.toFunctor V.ι
        (pointsMap B S hS (V.preimage f).toFunctor (V.fromPreimage f) p) := by
  rw [← pointsMap_comp_apply, ← pointsMap_comp_apply, Subfunctor.fromPreimage_ι]

/-- If `f⁻¹(V) ⟶ V` is an isomorphism, then `|f⁻¹(V)| ⟶ |Y|` is the homeomorphism `|f⁻¹(V)| ≅ |V|`
followed by `|V| ⟶ |Y|`. -/
private theorem pointsMap_comp_ι_apply_homeomorph {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (f : X ⟶ Y) (V : Subfunctor Y) [IsIso (V.fromPreimage f)]
    (p : points B S hS (V.preimage f).toFunctor) :
    pointsMap B S hS X f (pointsMap B S hS (V.preimage f).toFunctor (V.preimage f).ι p) =
      pointsMap B S hS V.toFunctor V.ι
        (pointsHomeomorphOfIso B S hS (asIso (V.fromPreimage f)) p) :=
  pointsMap_preimage_ι_apply f V p

/-- An open subspace of a decent algebraic space with finitely many irreducible components has
finitely many irreducible components. -/
theorem finite_irreducibleComponents_points_of_isOpenSubspace
    {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hY : IsAlgebraicSpace B S hS Y)
    (hdecY : IsDecentSpace B S hS Y) (hfiniteY : (irreducibleComponents (points B S hS Y)).Finite)
    {V : Subfunctor Y} (hV : IsOpenSubspace B S hS V) :
    (irreducibleComponents (points B S hS V.toFunctor)).Finite := by
  have hiV := isOpenEmbedding_pointsMap_ι B S hS hV
  have hsoberV := isSoberSpace_points_of_isDecentSpace B S hS hV.1
    (isDecentSpace_of_isOpenSubspace B S hS hY hdecY hV)
  have : QuasiSober (points B S hS V.toFunctor) :=
    (isSoberSpace_iff_t0Space_and_quasiSober.mp hsoberV).2
  have : T0Space (points B S hS V.toFunctor) :=
    (isSoberSpace_iff_t0Space_and_quasiSober.mp hsoberV).1
  have : T0Space (points B S hS Y) :=
    (isSoberSpace_iff_t0Space_and_quasiSober.mp
      (isSoberSpace_points_of_isDecentSpace B S hS hY hdecY)).1
  have : Finite (genericPoints (points B S hS V.toFunctor)) :=
    (((genericPoints.finite hfiniteY).preimage hiV.injective.injOn).subset
      fun w hw ↦ hiV.mem_genericPoints hw).to_subtype
  exact Set.finite_coe_iff.mp
    (Finite.of_equiv _ (genericPoints.equiv (α := points B S hS V.toFunctor)))

/-- If `f⁻¹(V) ⟶ V` is an isomorphism and `f⁻¹(V)`, `V` contain the generic points of `|X|`, `|Y|`,
then `f` maps the generic points of `|X|` bijectively onto those of `|Y|`. -/
theorem bijOn_genericPoints_of_isIso_fromPreimage {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y)
    (V : Subfunctor Y) (hV : IsOpenSubspace B S hS V) [IsIso (V.fromPreimage f)]
    (hgenX : genericPoints (points B S hS X) ⊆
      Set.range (pointsMap B S hS (V.preimage f).toFunctor (V.preimage f).ι))
    (hgenY : genericPoints (points B S hS Y) ⊆
      Set.range (pointsMap B S hS V.toFunctor V.ι)) :
    Set.BijOn (pointsMap B S hS X f) (genericPoints (points B S hS X))
      (genericPoints (points B S hS Y)) := by
  set P := V.preimage f
  set φ := V.fromPreimage f
  have hiP := isOpenEmbedding_pointsMap_ι B S hS (isOpenSubspace_preimage B S hS f V hY hX hV)
  let e := pointsHomeomorphOfIso B S hS (asIso φ)
  have hj : Topology.IsOpenEmbedding (pointsMap B S hS V.toFunctor V.ι ∘ e) :=
    (isOpenEmbedding_pointsMap_ι B S hS hV).comp e.isOpenEmbedding
  have hsq := pointsMap_comp_ι_apply_homeomorph f V
  have hgen : ∀ p, pointsMap B S hS P.toFunctor P.ι p ∈ genericPoints (points B S hS X) ↔
      pointsMap B S hS X f (pointsMap B S hS P.toFunctor P.ι p) ∈
        genericPoints (points B S hS Y) := by
    intro p
    rw [hsq, hiP.mem_genericPoints_iff]
    exact (hj.mem_genericPoints_iff (x := p)).symm
  refine ⟨fun x hx ↦ ?_, fun x hx x' hx' hxx' ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨p, rfl⟩ := hgenX hx
    exact (hgen p).1 hx
  · obtain ⟨p, rfl⟩ := hgenX hx
    obtain ⟨p', rfl⟩ := hgenX hx'
    rw [hsq, hsq] at hxx'
    rw [hj.injective hxx']
  · obtain ⟨v, rfl⟩ := hgenY hy
    refine ⟨pointsMap B S hS P.toFunctor P.ι (e.symm v), (hgen _).2 ?_, ?_⟩ <;>
      rw [hsq, e.apply_symm_apply]
    exact hy

/-- If `f⁻¹(V) ⟶ V` is an isomorphism, then a generic point `p` of `|f⁻¹(V)|` and its image in `|Y|`
have generic charts `c` and `d` with an isomorphism `c.U ≅ d.U` over `f`. -/
private theorem exists_genericCharts_iso {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hY : IsAlgebraicSpace B S hS Y) (hdecY : IsDecentSpace B S hS Y)
    (hfiniteY : (irreducibleComponents (points B S hS Y)).Finite) (f : X ⟶ Y)
    (V : Subfunctor Y) (hV : IsOpenSubspace B S hS V)
    (hP : IsOpenSubspace B S hS (V.preimage f)) [IsIso (V.fromPreimage f)]
    {p : points B S hS (V.preimage f).toFunctor}
    (hp : p ∈ genericPoints (points B S hS (V.preimage f).toFunctor)) :
    ∃ (c : GenericChart B S hS (pointsMap B S hS (V.preimage f).toFunctor (V.preimage f).ι p))
      (d : GenericChart B S hS (pointsMap B S hS X f
        (pointsMap B S hS (V.preimage f).toFunctor (V.preimage f).ι p)))
      (k : c.U ⟶ d.U), IsIso k ∧ c.immersion ≫ f = yoneda.map k ≫ d.immersion ∧
        (BigFppfOver.toScheme B S hS).map k (schemePoint B S hS c.U c.point) =
          schemePoint B S hS d.U d.point := by
  set φ := V.fromPreimage f
  let e := pointsHomeomorphOfIso B S hS (asIso φ)
  let cV := schematicGenericChart B S hS hV.1
    (hasDenseRepresentableOpenSubspace_of_isDecentSpace B S hS hV.1
      (isDecentSpace_of_isOpenSubspace B S hS hY hdecY hV))
    (finite_irreducibleComponents_points_of_isOpenSubspace hY hdecY hfiniteY hV) (e p)
    ((Homeomorph.mem_genericPoints_iff e p).2 hp)
  refine ⟨⟨cV.U, cV.immersion ≫ inv φ ≫ (V.preimage f).ι, MorphismProperty.comp_mem _ _ _ cV.isOpen
      (MorphismProperty.comp_mem _ _ _ (isOpenImmersion_of_isIso B S hS (inv φ)) hP.2),
      cV.point, ?_⟩,
    ⟨cV.U, cV.immersion ≫ V.ι, MorphismProperty.comp_mem _ _ _ cV.isOpen hV.2, cV.point, ?_⟩,
    𝟙 cV.U, inferInstance, ?_, ?_⟩
  · rw [pointsMap_comp_apply, pointsMap_comp_apply, cV.mapsTo]
    exact congrArg _ (e.symm_apply_apply p)
  · rw [pointsMap_comp_apply, cV.mapsTo, pointsMap_comp_ι_apply_homeomorph f V]
  · rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc, Category.assoc,
      ← Subfunctor.fromPreimage_ι]
    exact congrArg (cV.immersion ≫ ·) (IsIso.inv_hom_id_assoc φ V.ι)
  · exact congrArg
      (fun k : (BigFppfOver.toScheme B S hS).obj cV.U ⟶ (BigFppfOver.toScheme B S hS).obj cV.U ↦
        k (schemePoint B S hS cV.U cV.point))
      (CategoryTheory.Functor.map_id (BigFppfOver.toScheme B S hS) cV.U)

/-- **A morphism which is an isomorphism over an open subspace containing the generic points is
birational.** -/
theorem isBirational_of_isIso_fromPreimage {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hdecX : IsDecentSpace B S hS X) (hdecY : IsDecentSpace B S hS Y)
    (hfiniteX : (irreducibleComponents (points B S hS X)).Finite)
    (hfiniteY : (irreducibleComponents (points B S hS Y)).Finite) (f : X ⟶ Y)
    (V : Subfunctor Y) (hV : IsOpenSubspace B S hS V) [IsIso (V.fromPreimage f)]
    (hgenX : genericPoints (points B S hS X) ⊆
      Set.range (pointsMap B S hS (V.preimage f).toFunctor (V.preimage f).ι))
    (hgenY : genericPoints (points B S hS Y) ⊆
      Set.range (pointsMap B S hS V.toFunctor V.ι)) :
    IsBirational B S hS hX hY hdecX hdecY hfiniteX hfiniteY f := by
  have hbij := bijOn_genericPoints_of_isIso_fromPreimage hX hY f V hV hgenX hgenY
  have hP : IsOpenSubspace B S hS (V.preimage f) := isOpenSubspace_preimage B S hS f V hY hX hV
  refine ⟨hbij, fun x hx ↦ ?_⟩
  obtain ⟨p, rfl⟩ := hgenX hx
  obtain ⟨c, d, k, hkiso, hk, hkp⟩ := exists_genericCharts_iso hY hdecY hfiniteY f V hV hP
    ((isOpenEmbedding_pointsMap_ι B S hS hP).mem_genericPoints_of_image hx)
  have he := (exists_genericLocalRingMap B S hS hX hY
    (hasDenseRepresentableOpenSubspace_of_isDecentSpace B S hS hX hdecX)
    (hasDenseRepresentableOpenSubspace_of_isDecentSpace B S hS hY hdecY)
    hfiniteX hfiniteY f _ hx (hbij.mapsTo hx)).choose_spec c d k hk hkp
  rw [show genericLocalRingMap B S hS hX hY _ _ hfiniteX hfiniteY f _ hx (hbij.mapsTo hx) = _
    from he]
  infer_instance

end AlgebraicGeometry.Space
