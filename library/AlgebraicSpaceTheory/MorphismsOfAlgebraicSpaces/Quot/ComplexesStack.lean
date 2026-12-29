/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Quot/ComplexesStack.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.FlatLocalAtSource
public import Preliminaries.Categories.FiberedInGroupoids
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.CoherentStack
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import Preliminaries.Categories.FiberedInGroupoidsEquiv
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationBaseChange
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardIdIso
public import Preliminaries.CohomologyOfSheaves.Quot.DerivedPullbackSectionFunctor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.DerivedPullbackPseudofunctor
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparison
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.Perfect.RelativeSubcategory
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosed
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.FiberedCategory.HomLift
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import Preliminaries.Categories.FibredOneMorphism
public import Preliminaries.Categories.TwoFibreProductOver
public import Mathlib.CategoryTheory.FiberedCategory.Fiber

/-!
# The category of relatively perfect complexes (Stacks 0DLE)

Let `f : X ⟶ Y` be a proper, flat, finitely presented morphism of algebraic spaces over a
scheme `S` of a big fppf site.  Stacks 0DLE introduces the category `Complexes_{X/Y}` whose
objects are the triples `(T, g, E)` with `T` a scheme of the site over `S`, `g : T ⟶ Y` a
morphism to the base and `E` an object of `D(𝒪_{X_T})` satisfying conditions (1) and (2) of
Lemma 0DLD, where `X_T = X ×_Y T`.  A morphism `(T, g, E) ⟶ (T', g', E')` is a pair `(h, φ)` of
a morphism `h : T ⟶ T'` over `Y` and an isomorphism `φ : L(X_h)^*E' ⟶ E` of `D(𝒪_{X_T})`, `X_h`
being the induced morphism of base changes.

Conditions (1) and (2) of Lemma 0DLD are *hypotheses* of that lemma, not its conclusions, and
they are spelled out here rather than imported: (1) is relative perfectness of Stacks 0DKN for
the projection `X_T ⟶ T`, which is `AlgebraicGeometry.Space.IsPerfectRelativeToCanonical`, and
(2) is the vanishing of `Ext^i_{𝒪_{X_y}}(E_y, E_y)` for `i < 0` at every point `y : Spec(k) ⟶ T`
with values in a field.

## Implementation notes

The standing data extends `AlgebraicGeometry.Space.CoherentSituation` of Stacks 08KB, which is
the same morphism with only finite presentation assumed, by the two further hypotheses of
Stacks 0DLE.  The base change `X_T`, its projection `X_T ⟶ T` and the induced morphism `X_h` of
base changes are therefore `AlgebraicGeometry.Space.CoherentSituation.space`,
`AlgebraicGeometry.Space.CoherentSituation.projection` and
`AlgebraicGeometry.Space.CoherentSituation.relativeMap`, and nothing about base change is
repeated here.

The derived pullback `L(X_h)^*` is the inverse image of
`AlgebraicGeometry.Space.smallEtaleDerivedPullbackData`, which is
`AlgebraicGeometry.Space.derivedPull` — Stacks 06YY for the morphism of small étale ringed topoi
of Stacks 03G8 — at `AlgebraicGeometry.Space.hasDerivedModulePullbacks`, the theorem that it
exists along every morphism of algebraic spaces.  The unit law `L(𝟙)^* ≅ 𝟭` and the composition
comparison `L(h ≫ h')^* ≅ L(h')^* ⋙ L(h)^*` of Stacks 0D6D used by the identity and the
composition are the canonical comparisons of that datum, and their coherence is
`AlgebraicGeometry.Space.smallEtaleDerivedPullbackData_isCoherent`; both are constructed in
`AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.DerivedPullbackPseudofunctor`.

Condition (2) quantifies over the test schemes of the site whose underlying scheme is the
spectrum of a field, which is `AlgebraicGeometry.Stack.IsFieldObject`, together with a morphism
of test schemes to `T`.  The fibre `X_y` is then the base change `X_{T₀}` of the situation at
that test scheme, by the cartesian square
`AlgebraicGeometry.Space.isPullback_baseChangeMap`, and `E_y` is the derived pullback of `E`
along `X_y ⟶ X_T`.  The vanishing of `Ext^i` in a derived category is the hom-group of the
`i`-fold shift being zero, written as a `Subsingleton` as elsewhere in this development.

The comparison of complexes is recorded as a morphism together with
`CategoryTheory.IsIso` rather than as a `CategoryTheory.Iso`, for the reason recorded in the
implementation notes of `AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.CoherentStack`: the
type of
the morphism depends on the base map, and transporting a single morphism is
`CategoryTheory.eqToHom` while transporting an isomorphism is not.

The abelian structure of the ambient-universe sheaves of modules is removed from instance
selection, as it is in
`StacksFrontier.AlgebraicGeometry.Quot.QuotientFunctorPullback`: the sheaves of modules here
have their sections in the universe `u` of the schemes, which that instance cannot describe,
and left in place it is reached first and leaves the module universe unsolved.

## References

* [Stacks Project, Tag 0DLE](https://stacks.math.columbia.edu/tag/0DLE)
* [Stacks Project, Tag 0DLD](https://stacks.math.columbia.edu/tag/0DLD)
* [Stacks Project, Tag 0DKN](https://stacks.math.columbia.edu/tag/0DKN)
* [Stacks Project, Tag 06YY](https://stacks.math.columbia.edu/tag/06YY)
* [Stacks Project, Tag 08KB](https://stacks.math.columbia.edu/tag/08KB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian

universe u v₁ u₁ v₂ u₂

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The instance context of relative perfectness

These are the instances that make the two clauses of `AlgebraicGeometry.Space.IsPerfectRelativeTo`
of Stacks 0DKN expressible, in the shape
`AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.Perfect.Relative` asks for them.  Every one of
them is
constructed here: the derived categories are the model
`CategoryTheory.HasDerivedCategory.standard`, the tensor bifunctors of the slices are additive in
each variable by `DCAG.SheafOfModules.Tensor.sheafTensor_additive` and
`DCAG.SheafOfModules.Tensor.sheafTensor_obj_additive`, and their total complexes exist by
`DCAG.SheafOfModules.KFlatResolution.hasTotal_ofSize`. -/

/-- Sheafification on the slices of the inverse-image ringed site of a morphism of algebraic
spaces, at the spelling of the localized ringed site. -/
local instance (priority := 2000) inverseImageRingedSite_hasWeakSheafify_over
    {Z W : AlgebraicSpaces B S hS} (f : Z ⟶ W) (U : (inverseImageRingedSite B S hS f).C) :
    HasWeakSheafify ((inverseImageRingedSite B S hS f).over U).J AddCommGrpCat.{u} :=
  smallEtaleRingedSite_hasWeakSheafify_over B S hS Z.1 Z.2 U

/-- Local bijectivity of the weak equivalences on the slices of the inverse-image ringed site, at
the spelling of the localized ringed site. -/
local instance (priority := 2000) inverseImageRingedSite_wEqualsLocallyBijective_over
    {Z W : AlgebraicSpaces B S hS} (f : Z ⟶ W) (U : (inverseImageRingedSite B S hS f).C) :
    ((inverseImageRingedSite B S hS f).over U).J.WEqualsLocallyBijective AddCommGrpCat.{u} :=
  smallEtaleRingedSite_wEqualsLocallyBijective_over B S hS Z.1 Z.2 U

/-- The derived category of the modules over the inverse image of the structure sheaf. -/
local instance inverseImageRingedSite_hasDerivedCategory {Z W : AlgebraicSpaces B S hS}
    (f : Z ⟶ W) :
    HasDerivedCategory.{u + 1} (RingedSite.Modules.{u + 1, u, u}
      (inverseImageRingedSite B S hS f)) :=
  HasDerivedCategory.standard _

attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat
  RingedSite.sliceHasSheafify RingedSite.sliceWEqualsLocallyBijective
  RingedSite.sliceRestrictionPreservesFiniteLimits
  RingedSite.sliceRestrictionPreservesFiniteColimits

/-- The derived categories of the modules on the slices of the inverse-image ringed site. -/
local instance inverseImageRingedSite_slice_hasDerivedCategory {Z W : AlgebraicSpaces B S hS}
    (f : Z ⟶ W) (U : (inverseImageRingedSite B S hS f).C) :
    HasDerivedCategory.{u + 1} (RingedSite.Modules.{u + 1, u, u}
      ((inverseImageRingedSite B S hS f).over U)) :=
  HasDerivedCategory.standard _

attribute [local instance] RingedSite.sliceHasDerivedCategory
  DCAG.SheafOfModules.DerivedTensorProduct.sliceDerived

/-- The tensor bifunctor of a slice of the inverse-image ringed site is additive. -/
local instance inverseImageRingedSite_slice_sheafTensor_additive {Z W : AlgebraicSpaces B S hS}
    (f : Z ⟶ W) (U : (inverseImageRingedSite B S hS f).C) :
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
      ((inverseImageRingedSite B S hS f).over U).O).Additive :=
  inferInstance

/-- The tensor bifunctor of a slice of the inverse-image ringed site is additive in its second
variable. -/
local instance inverseImageRingedSite_slice_sheafTensor_obj_additive
    {Z W : AlgebraicSpaces B S hS} (f : Z ⟶ W) (U : (inverseImageRingedSite B S hS f).C) M :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
      ((inverseImageRingedSite B S hS f).over U).O).obj M).Additive :=
  inferInstance

/-- The total complexes of the tensor bifunctor of a slice of the inverse-image ringed site
exist. -/
local instance inverseImageRingedSite_slice_hasMapBifunctor {Z W : AlgebraicSpaces B S hS}
    (f : Z ⟶ W) (U : (inverseImageRingedSite B S hS f).C)
    (K L : CochainComplex
      (RingedSite.Modules.{u + 1, u, u} ((inverseImageRingedSite B S hS f).over U)) ℤ) :
    HomologicalComplex.HasMapBifunctor K L
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
        ((inverseImageRingedSite B S hS f).over U).O) (ComplexShape.up ℤ) :=
  DCAG.SheafOfModules.KFlatResolution.hasTotal_ofSize _ _

attribute [local instance] DCAG.SheafOfModules.DerivedTensorProduct.sliceTensorAdditive
  DCAG.SheafOfModules.DerivedTensorProduct.sliceTensorObjAdditive
  DCAG.SheafOfModules.DerivedTensorProduct.sliceHasMapBifunctor

/-- The derived category of `𝒪`-modules on an algebraic space, at the model
`CategoryTheory.HasDerivedCategory.standard` which
`AlgebraicGeometry.Space.derivedModules` is formed at.  Naming it keeps that model out of
instance search for the sheaves of modules of the inverse-image ringed sites, whose section
universe it cannot describe. -/
local instance instModulesHasDerivedCategory (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hF : IsAlgebraicSpace B S hS F) :
    HasDerivedCategory.{u + 1} (Modules.{u, u} B S hS F hF) :=
  HasDerivedCategory.standard _

end AlgebraicGeometry.Space

end
