/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectionFormula/LocalityRingedSpace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.CechAndResolutions.KInjectiveRestriction
public import Preliminaries.CohomologyOfSheaves.DerivedLocality.InvertibilityOnAnOpenCover
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.LocalizationComparison
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.FiniteFreeRepresentation
public import Preliminaries.CohomologyOfSheaves.ProjectionFormula.Locality
public import Preliminaries.SheavesOnSpaces.Functors.Module.PullbackComp
public import Preliminaries.Tags.StacksAttribute
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The projection formula for a morphism of ringed spaces, locally on the target

For a morphism of ringed spaces `f : Z ⟶ X`,
`library/SchemeTheory/CohomologyOfSchemes/ProjectionFormula/Basic.lean` builds the canonical map

`DCAG.AffineProjectionFormula.projectionFormulaMap f 𝒢 ℋ : f_*𝒢 ⊗_{𝒪_X} ℋ ⟶ f_*(𝒢 ⊗_{𝒪_Z} f^*ℋ)`

and `ProjectionFormula/FiniteLocallyFree.lean` proves it invertible, for an arbitrary morphism of
ringed spaces and with no hypothesis on `𝒢`, when `ℋ` is free of finite rank.  This file removes
the globality of that hypothesis **for a morphism of ringed spaces**: the map is invertible as
soon as `ℋ` is free of finite rank on each member of an open covering of the target.

`ProjectionFormula/Locality.lean` proves the same statement for a morphism of *schemes*.  It is
not subsumed by this file and is kept: it is cheaper, and it has consumers which already hold the
scheme spelling of every functor involved.  What this file adds is the generality
[Stacks, Tag 01E8] actually asks for — an arbitrary morphism of ringed spaces.

## The argument, and what was already in the library

The argument is the one of `ProjectionFormula/Locality.lean`, which is in turn the second half of
the tag's own sentence *"This is clear when `ℰ = 𝒪_Y^{⊕ n}`, and follows in general by working
locally on `Y`"*.  Nothing in it is new mathematics, and — this was the surprise — nothing in it
needed new ringed-space geometry either.  Each of the five inputs the scheme proof draws from the
scheme API has a ringed-space counterpart already in the library:

* **invertibility of a morphism of sheaves of modules is local on the space**:
  `DCAG.Cohomology.isIso_of_isIso_jStar_map_of_iSup_eq_top`, for an arbitrary sheaf of rings on
  an arbitrary topological space, in place of
  `DCAG.AlgebraicGeometry.AffineBaseChange.isIso_of_isIso_restrict`;
* **the open subspace and its inclusion**: `DCAG.Cohomology.HigherDirectImage.restrictToOpen`
  and `openSubspaceInclusion`, in place of `V.ι` of a scheme;
* **the restriction functor and its adjunction with invertible counit**:
  `ExtensionByZeroModules.jStar` with `jStarAdjunction` and
  `ExtensionByZeroModules.isIso_jStarAdjunction_counit`, in place of
  `AlgebraicGeometry.Scheme.Modules.restrictAdjunction`;
* **base change along the restriction square**:
  `DCAG.Cohomology.HigherDirectImage.modulePushforwardRestrictIso`, in place of
  `DCAG.AlgebraicGeometry.AffineBaseChange.isIso_baseChangeNatTrans_restrictSquare`;
* **functoriality of the inverse image**: `RingedSpaceModuleAdjunction.modulePullbackComp` and
  `modulePullbackCongr`, in place of `AlgebraicGeometry.Scheme.Modules.pullbackComp` and
  `pullbackCongr`.

The remaining input, the finite-free case
`DCAG.AffineProjectionFormula.isIso_projectionFormulaMap_free`, was already stated for an
arbitrary morphism of ringed spaces, as was the tensor transport
`DCAG.AffineProjectionFormula.isIso_pullback_tensorSheaf_map` and the three abstract
category-theoretic facts of `ProjectionFormula/Locality.lean`, all of which are reused verbatim.

## Main definitions

* `DCAG.AffineProjectionFormula.moduleRestrictionIsoPullback`: restriction of modules to an
  open subspace is the inverse image along the open-subspace inclusion.
* `DCAG.AffineProjectionFormula.pullbackRestrictSquareIsoRingedSpace`: the two ways of pulling
  back around the square obtained by restricting a morphism of ringed spaces over an open of its
  target agree.

## Implementation notes

*The four spellings of restriction to an open are the same functor on the nose.*  The library
carries `ExtensionByZeroModules.jStar V 𝒪` (restriction along the image functor on opens),
`DCAG.Cohomology.HigherDirectImage.moduleRestriction X V` (the same, packaged for a ringed
space), `DCAG.Cohomology.openInclusionSiteRestriction X V` (the same, packaged for the open
immersion `X.ofRestrict`), and `RingedSpaceModuleAdjunction.modulePullback` of the inclusion.  The
first three are equal by `rfl` — all three are `SheafOfModules.pushforward` of an identity along
the image functor of the open embedding, and the three spellings of the restricted sheaf of rings
agree too — so they are used interchangeably below, with the type ascribed where the elaborator
needs it.  The fourth is only *isomorphic* to them, by uniqueness of left adjoints, and that is
`moduleRestrictionIsoPullback`; it is needed because the tensor transport is stated for the
inverse image while the base change along the restriction square is stated for the restriction,
and `isIso_moduleRestriction_map_iff` is the crossing.

*Only naturality of the restriction-square base change is used.*  As in the scheme proof, no
compatibility of the projection-formula map itself with restriction is needed; the transport is
along a morphism in the module on the target, through the naturality square of
`DCAG.AffineProjectionFormula.projectionFormulaNatTrans`.  In particular
`DCAG.Cohomology.HigherDirectImage.modulePushforwardRestrictIso` is consumed only through
`DCAG.AffineProjectionFormula.isIso_functor_map_of_natIso`, so its description on sections is
not needed either.

*The hypothesis is finite local freeness written out pointwise*, as in
`DCAG.AffineProjectionFormula.isIso_projectionFormulaMap_of_isFiniteLocallyFree`: for every
point an open neighbourhood on which the module is isomorphic to `SheafOfModules.free I` for a
finite `I : Type u`.  That is the condition of [Stacks, Tag 01C6]; the passage to the class
`AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree`, which at schemes is
`DCAG.Modules.isFiniteLocallyFree_iff_localGenerators`, compares local generators data on the
*slice* sites with restriction to *open subspaces* and is not carried out here.

## References

* [Stacks Project, Tag 01E8](https://stacks.math.columbia.edu/tag/01E8)
* [Stacks Project, Tag 01C6](https://stacks.math.columbia.edu/tag/01C6)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 00A1](https://stacks.math.columbia.edu/tag/00A1)
* [Stacks Project, Tag 00A7](https://stacks.math.columbia.edu/tag/00A7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.RingedSpace
open DCAG.Cohomology
open DCAG.Cohomology.HigherDirectImage
open scoped CategoryTheory.Prod

namespace DCAG.AffineProjectionFormula

universe u

/-! ### Restriction to an open subspace of a ringed space -/

section Restriction

variable (X : AlgebraicGeometry.RingedSpace.{u, u}) (V : Opens (X : TopCat))

/-- **Restriction of sheaves of modules to an open subspace is the inverse image along the
open-subspace inclusion.**  Both are left adjoint to the direct image along that inclusion —
restriction by `ExtensionByZeroModules.jStarAdjunction`, the inverse image by the
pullback–pushforward adjunction — so this is uniqueness of left adjoints. -/
def moduleRestrictionIsoPullback :
    moduleRestriction X V ≅ pullbackFunctor (openSubspaceInclusion X V) :=
  DCAG.Cohomology.openInclusionModulePullbackIso X V

/-- **Restriction to an open subspace and inverse image along its inclusion carry the same
morphisms to isomorphisms**, being naturally isomorphic by `moduleRestrictionIsoPullback`. -/
theorem isIso_moduleRestriction_map_iff
    {M N : SheafOfModules.{u} (structureRingSheaf X)} (φ : M ⟶ N) :
    IsIso ((moduleRestriction X V).map φ) ↔
      IsIso ((pullbackFunctor (openSubspaceInclusion X V)).map φ) :=
  ⟨fun h => isIso_functor_map_of_natIso (moduleRestrictionIsoPullback X V).symm _ h,
    fun h => isIso_functor_map_of_natIso (moduleRestrictionIsoPullback X V) _ h⟩

/-- The unit of the adjunction `j^* ⊣ j_*` at the inclusion of an open subspace: the canonical
morphism from a module to the direct image of its restriction. -/
abbrev moduleRestrictUnit (M : SheafOfModules.{u} (structureRingSheaf X)) :
    M ⟶ (pushforwardFunctor (openSubspaceInclusion X V)).obj ((moduleRestriction X V).obj M) :=
  (ExtensionByZeroModules.jStarAdjunction V (structureRingSheaf X)).unit.app M

/-- **The unit of the restriction adjunction becomes invertible on the open it restricts to.**
The counit of that adjunction is invertible
(`ExtensionByZeroModules.isIso_jStarAdjunction_counit`), so this is the left triangle
identity. -/
theorem isIso_moduleRestriction_moduleRestrictUnit
    (M : SheafOfModules.{u} (structureRingSheaf X)) :
    IsIso ((moduleRestriction X V).map (moduleRestrictUnit X V M)) :=
  isIso_map_unit_of_isIso_counit
    (ExtensionByZeroModules.jStarAdjunction V (structureRingSheaf X)) M inferInstance

end Restriction

/-! ### Invertibility of a morphism of modules is local on a ringed space -/

section Locality

variable (X : AlgebraicGeometry.RingedSpace.{u, u})

/-- **Invertibility of a morphism of sheaves of modules on a ringed space is local**: a morphism
whose restriction to each member of an open covering is invertible is invertible.  This is
`DCAG.Cohomology.isIso_of_isIso_jStar_map_of_iSup_eq_top`, whose restriction functor
`ExtensionByZeroModules.jStar` is `DCAG.Cohomology.HigherDirectImage.moduleRestriction` on the
nose. -/
theorem isIso_of_isIso_moduleRestriction {ι : Type*} (U : ι → Opens (X : TopCat))
    (hU : iSup U = ⊤) {M N : SheafOfModules.{u} (structureRingSheaf X)} (φ : M ⟶ N)
    (h : ∀ i, IsIso ((moduleRestriction X (U i)).map φ)) :
    IsIso φ :=
  DCAG.Cohomology.isIso_of_isIso_jStar_map_of_iSup_eq_top (structureRingSheaf X) U hU φ h

end Locality

/-! ### The three geometric transports, for a morphism of ringed spaces -/

section Transports

variable {Z X : AlgebraicGeometry.RingedSpace.{u, u}} (f : Z ⟶ X) (V : Opens (X : TopCat))

/-- **The two ways of pulling back around the restriction square agree**: restricting to
`f ⁻¹ V` an inverse image along `f` is the inverse image along `f ∣_ V` of a restriction to `V`.
Both are inverse images along the two equal composites of the square, which are equal by
`DCAG.Cohomology.HigherDirectImage.restrictedMorphism_comp_openSubspaceInclusion`. -/
def pullbackRestrictSquareIsoRingedSpace :
    pullbackFunctor f ⋙ pullbackFunctor (openSubspaceInclusion Z (preimageOpen f V)) ≅
      pullbackFunctor (openSubspaceInclusion X V) ⋙
        pullbackFunctor (restrictedMorphism f V) :=
  (modulePullbackComp (openSubspaceInclusion Z (preimageOpen f V)) f).symm ≪≫
    modulePullbackCongr (restrictedMorphism_comp_openSubspaceInclusion f V) ≪≫
    modulePullbackComp (restrictedMorphism f V) (openSubspaceInclusion X V)

/-- A functor naturally isomorphic to a composite `G ⋙ K` carries `k` to an isomorphism as soon
as `G` does. -/
private theorem isIso_map_of_natIso_comp {C D E : Type*} [Category C] [Category D] [Category E]
    {P : C ⥤ E} {G : C ⥤ D} {K : D ⥤ E} (θ : P ≅ G ⋙ K) {A B : C} (k : A ⟶ B)
    (hk : IsIso (G.map k)) : IsIso (P.map k) :=
  isIso_functor_map_of_natIso θ k (Functor.map_isIso K _)

/-- **The inverse image commutes with restriction to an open of the target well enough to
transport invertibility**, by `pullbackRestrictSquareIsoRingedSpace`. -/
theorem isIso_moduleRestriction_pullback_map
    {H H' : SheafOfModules.{u} (structureRingSheaf X)} (k : H ⟶ H')
    (hk : IsIso ((moduleRestriction X V).map k)) :
    IsIso ((moduleRestriction Z (preimageOpen f V)).map ((pullbackFunctor f).map k)) :=
  (isIso_moduleRestriction_map_iff Z (preimageOpen f V) _).mpr
    (isIso_map_of_natIso_comp (pullbackRestrictSquareIsoRingedSpace f V) k
      ((isIso_moduleRestriction_map_iff X V k).mp hk))

/-- **The direct image commutes with restriction to an open of the target well enough to
transport invertibility**: if the restriction of `m` to `f ⁻¹ V` is invertible, so is the
restriction to `V` of `f_* m`.  This is the naturality of
`DCAG.Cohomology.HigherDirectImage.modulePushforwardRestrictIso`, the identification of
`(f_*ℳ)|_V` with `(f ∣_ V)_*(ℳ|_{f⁻¹V})`. -/
theorem isIso_moduleRestriction_pushforward_map
    {M N : SheafOfModules.{u} (structureRingSheaf Z)} (m : M ⟶ N)
    (hm : IsIso ((moduleRestriction Z (preimageOpen f V)).map m)) :
    IsIso ((moduleRestriction X V).map ((pushforwardFunctor f).map m)) :=
  isIso_map_of_natIso_comp (modulePushforwardRestrictIso f V).symm m hm

end Transports

end DCAG.AffineProjectionFormula

end
