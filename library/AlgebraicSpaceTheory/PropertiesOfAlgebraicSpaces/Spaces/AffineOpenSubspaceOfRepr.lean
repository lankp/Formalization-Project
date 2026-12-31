/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineOpenSubspaceOfRepr.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RepresentableOpenSubspace
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RestrictSmallerBase
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.OpenSubobject
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PropertyGammaPermanence
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReasonableEtaleCover
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.RelativeDecency
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.GenericPointsFiniteComponents
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.VeryReasonableConditions
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.VeryReasonablePermanence
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendCoverings
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingMorphisms
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Open
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Affine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.OpenSubspaceImage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactAffineMorphism
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactSurjection
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DenseSchematicLocusEquivalence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSiteObject
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceGeneralizations
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.CommutativeAlgebra.Noetherian.Spec
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale
public import SchemeTheory.PropertiesOfSchemes.Ample.StructureSheaf

/-!
# Affine open subspaces of a representable algebraic space

A representable algebraic space over `S` is covered by the open subspaces cut out by the affine
opens of the scheme that represents it.

## Main definitions

* `AlgebraicGeometry.Space.openSubspaceOfRepr`: the open subspace of a representable presheaf cut
  out by an open of the representing scheme.

## Main results

* `AlgebraicGeometry.Space.isOpenSubspace_openSubspaceOfRepr`: it is an open subspace.
* `AlgebraicGeometry.Space.isAffineSpace_openSubspaceOfRepr`: for an affine open it is an affine
  algebraic space.
* `AlgebraicGeometry.Space.exists_affineOpen_mem_openSubspaceOfRepr`: every point of the space lies
  in the open subspace cut out by some affine open.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The open subspace cut out by an open of the representing scheme -/

variable {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} [F.IsRepresentable]

variable (F) in
/-- The morphism presenting the open subspace of a representable presheaf cut out by an open of the
representing scheme. -/
noncomputable def openSubspaceOfReprHom
    (U : ((BigFppfOver.toScheme B S hS).obj F.reprX).Opens) :
    yoneda.obj (openSiteObject B S hS F.reprX U) ⟶ F :=
  yoneda.map (openSiteObjectHom B S hS F.reprX U) ≫ F.reprW.hom

variable (F) in
/-- The open subspace of a representable presheaf cut out by an open of the representing scheme. -/
noncomputable def openSubspaceOfRepr
    (U : ((BigFppfOver.toScheme B S hS).obj F.reprX).Opens) : Subfunctor F :=
  Subfunctor.range (openSubspaceOfReprHom B S hS F U)

/-- The morphism `openSubspaceOfReprHom` is an open immersion. -/
theorem isOpenImmersion_openSubspaceOfReprHom
    (U : ((BigFppfOver.toScheme B S hS).obj F.reprX).Opens) :
    IsOpenImmersion B S hS (openSubspaceOfReprHom B S hS F U) := by
  have hUι : _root_.AlgebraicGeometry.IsOpenImmersion (Scheme.Opens.ι U) := inferInstance
  have hj : IsOpenImmersion B S hS (yoneda.map (openSiteObjectHom B S hS F.reprX U)) :=
    isOpenImmersion_yoneda_map B S hS (openSiteObjectHom B S hS F.reprX U)
      (by rw [map_openSiteObjectHom]; exact hUι)
  exact MorphismProperty.RespectsIso.postcomp
    (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsOpenImmersion.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)))
    F.reprW.hom _ hj

/-- The subspace cut out by an open of the representing scheme is an open subspace. -/
theorem isOpenSubspace_openSubspaceOfRepr
    (U : ((BigFppfOver.toScheme B S hS).obj F.reprX).Opens) :
    IsOpenSubspace B S hS (openSubspaceOfRepr B S hS F U) :=
  isOpenSubspace_range_of_isOpenImmersion _ _
    (isOpenImmersion_openSubspaceOfReprHom B S hS U)

/-- The scheme of the site object cut out by an affine open is affine. -/
private theorem isAffine_toScheme_openSiteObject
    (U : ((BigFppfOver.toScheme B S hS).obj F.reprX).affineOpens) :
    IsAffine ((BigFppfOver.toScheme B S hS).obj (openSiteObject B S hS F.reprX U.1)) := U.2

/-- The subspace cut out by an *affine* open of the representing scheme is an affine algebraic
space. -/
theorem isAffineSpace_openSubspaceOfRepr
    (U : ((BigFppfOver.toScheme B S hS).obj F.reprX).affineOpens) :
    IsAffineSpace B S hS (openSubspaceOfRepr B S hS F U.1).toFunctor :=
  ⟨openSiteObject B S hS F.reprX U.1, isAffine_toScheme_openSiteObject B S hS U,
    ⟨(rangeIsoOfIsOpenImmersion _ (openSubspaceOfReprHom B S hS F U.1)
      (isOpenImmersion_openSubspaceOfReprHom B S hS U.1)).symm⟩⟩

/-! ### Every point lies in an affine open subspace -/

/-- A point of `h_A` whose image in the scheme `A` lies in an open `U` comes from a point of
`h_U`. -/
theorem mem_range_pointsMap_openSiteObjectHom (A : BigFppfOver B S hS)
    (U : ((BigFppfOver.toScheme B S hS).obj A).Opens) {x : points B S hS (yoneda.obj A)}
    (hx : schemePointsHomeomorph B S hS A x ∈ U) :
    x ∈ Set.range (pointsMap B S hS (yoneda.obj (openSiteObject B S hS A U))
      (yoneda.map (openSiteObjectHom B S hS A U))) := by
  obtain ⟨y, hy⟩ : schemePointsHomeomorph B S hS A x ∈
      Set.range ((BigFppfOver.toScheme B S hS).map (openSiteObjectHom B S hS A U)) := by
    rw [map_openSiteObjectHom]
    exact (Scheme.Opens.range_ι U).ge hx
  refine ⟨(schemePointsHomeomorph B S hS (openSiteObject B S hS A U)).symm y, ?_⟩
  rw [← schemePointsHomeomorph_symm_toScheme_map, hy, Homeomorph.symm_apply_apply]

/-- Every point of a representable algebraic space `F` lies in the open subspace cut out by some
affine open of the scheme that represents `F`. -/
theorem exists_affineOpen_mem_openSubspaceOfRepr (x : points B S hS F) :
    ∃ U : ((BigFppfOver.toScheme B S hS).obj F.reprX).affineOpens,
      x ∈ Set.range (pointsMap B S hS (openSubspaceOfRepr B S hS F U.1).toFunctor
        (openSubspaceOfRepr B S hS F U.1).ι) := by
  have hx : pointsMap B S hS (yoneda.obj F.reprX) F.reprW.hom
      (pointsMap B S hS F F.reprW.inv x) = x := by
    rw [← pointsMap_comp_apply, F.reprW.inv_hom_id]
    exact pointsMap_id_apply B S hS F x
  obtain ⟨U, hU⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((iSup_affineOpens_eq_top _).ge (Set.mem_univ
      (schemePointsHomeomorph B S hS F.reprX (pointsMap B S hS F F.reprW.inv x))))
  obtain ⟨y, hy⟩ := mem_range_pointsMap_openSiteObjectHom B S hS F.reprX U.1 hU
  have : Mono (openSubspaceOfReprHom B S hS F U.1) :=
    mono_of_presheaf_isOpenImmersion (isOpenImmersion_openSubspaceOfReprHom B S hS U.1)
  refine ⟨U, (range_pointsMap_ι_range B S hS (openSubspaceOfReprHom B S hS F U.1)).ge ⟨y, ?_⟩⟩
  exact (pointsMap_comp_apply B S hS _ _ y).trans ((congrArg _ hy).trans hx)

end AlgebraicGeometry.Space
