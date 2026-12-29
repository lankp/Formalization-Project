/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/RelativeBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedPullbackGeometricStalk
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.Perfect.RelativeOverField
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.Perfect.RelativeSubcategory
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ProperFlatSingleDegreeRankLocus
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedPullback
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AlgebraicGeometry.RelativeTorAmplitudeAffine
public import Preliminaries.SitesAndSheaves.Point.ModuleStalkOver
public import Preliminaries.CohomologyOnSites.Sites.Point.ModuleStalkOverTorAmplitude
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Quot.RelativelyPerfectBaseChangeStableProof
import Preliminaries.Tags.StacksAttribute

/-!
# Base change of relatively perfect objects of algebraic spaces

Let `f : X ⟶ Y` be a flat morphism of algebraic spaces over a scheme `S`, locally of finite
presentation, let `g : Y' ⟶ Y` be a morphism, `X' = Y' ×_Y X` and `g' : X' ⟶ X` the projection.
Stacks 0DKT says that `L(g')^*` carries `Y`-perfect objects of `D(𝒪_X)` to `Y'`-perfect objects
of `D(𝒪_{X'})`.

## Main results

* `AlgebraicGeometry.RingedSite.hasTorAmplitudeCanonical_derivedModuleFiber_derivedRestriction_iff`
  states that on a ringed site, the derived stalk of a restriction to a slice at a lifted point
  `Φ.over x` has Tor amplitude in `[a, b]` exactly when the derived stalk at `Φ` does.

## Implementation notes

The source reduces to schemes. Here the two clauses are treated directly. Pseudo-coherence is
Stacks 08H4 for algebraic spaces. Locally finite Tor dimension over `f'⁻¹𝒪_{Y'}` is read at the
geometric points: on a slice `V'` of the small étale site of `X'` lying over a slice `V` of the
small étale site of `X` on which `E` has Tor amplitude in `[a, b]` over `f⁻¹𝒪_Y`, every lift of
a geometric point to `V'` maps to a lift of its image to `V`; the derived stalk of `E` there has
Tor amplitude in `[a, b]` (Stacks 0DJJ (1) on the slice, with Stacks 04H2 to pass to the stalk
on `X`), so the derived stalk of `L(g')^*E` at the point of `X'` does (Stacks 0DKD (1) at the
stalk, through the computation of the geometric stalk of a derived pullback by a K-flat
resolution, Stacks 0DKE), and Stacks 0DJJ (2) on the slice `V'` concludes. Such slices `V'`
cover every object of the small étale site of `X'`, by the base change of charts used for
Stacks 08H4. Tor independence of `X` and `Y'` over `Y` is flatness of `f`.

## References

* [Stacks Project, Tag 0DKT](https://stacks.math.columbia.edu/tag/0DKT)
* [Stacks Project, Tag 0DKD](https://stacks.math.columbia.edu/tag/0DKD)
* [Stacks Project, Tag 0DKE](https://stacks.math.columbia.edu/tag/0DKE)
* [Stacks Project, Tag 0DJJ](https://stacks.math.columbia.edu/tag/0DJJ)
* [Stacks Project, Tag 04H2](https://stacks.math.columbia.edu/tag/04H2)
* [Stacks Project, Tag 08H4](https://stacks.math.columbia.edu/tag/08H4)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.TorAmplitude

universe u v w d

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian

/-! ### Tor amplitude of a stalk at a lifted point -/

namespace AlgebraicGeometry.RingedSite

attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat

variable (X : RingedSite.{u, v, w}) [LocallySmall.{w} X.C]
  [HasSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [∀ U : X.C, HasSheafify (X.J.over U) AddCommGrpCat.{w}]
  [∀ U : X.C, (X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]

attribute [local instance] sliceHasSheafify sliceWEqualsLocallyBijective
  sliceRestrictionPreservesFiniteLimits sliceRestrictionPreservesFiniteColimits

attribute [local instance 10000] HasDerivedCategory.standard

/-- **Tor amplitude of a stalk at a lifted point.** For a point `Φ` of a ringed site, an object
`V` and `x ∈ Φ.fiber V`, the derived stalk of `E|_V` at the lifted point `Φ.over x` has Tor
amplitude in `[a, b]` over `(𝒪|_V)_{Φ.over x}` exactly when the derived stalk `E_Φ` has Tor
amplitude in `[a, b]` over `𝒪_Φ`: by Stacks 04H2 the first is the second with its scalars
restricted along a ring isomorphism. -/
theorem hasTorAmplitudeCanonical_derivedModuleFiber_derivedRestriction_iff
    (Φ : X.J.Point.{w}) {V : X.C} (x : Φ.fiber.obj V)
    (E : RingedSite.DerivedModules X) (a b : ℤ) :
    HasTorAmplitudeCanonical (((Φ.over x).presheafFiber (A := CommRingCat.{w})).obj
        (X.over V).O.obj)
      ((DCAG.derivedModuleFiber (Φ.over x) (X.over V).O).obj
        ((derivedRestriction X V).obj E)) a b ↔
      HasTorAmplitudeCanonical ((Φ.presheafFiber (A := CommRingCat.{w})).obj X.O.obj)
        ((DCAG.derivedModuleFiber Φ X.O).obj E) a b := by
  let K := DerivedCategory.Q.objPreimage E
  let eK : DerivedCategory.Q.obj K ≅ E := DerivedCategory.Q.objObjPreimageIso E
  let Fib := DCAG.sheafModuleFiberOfCommRing Φ X.O
  let Fib' := DCAG.sheafModuleFiberOfCommRing (Φ.over x) (X.over V).O
  let Res := SheafOfModules.overFunctor.{w}
    (DCAG.SheafOfModules.Tensor.ringSheaf.{u, v, w} X.O) V
  let e₁ : (DCAG.derivedModuleFiber (Φ.over x) (X.over V).O).obj
        ((derivedRestriction X V).obj E) ≅
      DerivedCategory.Q.obj ((Fib'.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((Res.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) :=
    (DCAG.derivedModuleFiber (Φ.over x) (X.over V).O).mapIso
        ((derivedRestriction X V).mapIso eK.symm ≪≫
          Res.mapDerivedCategoryFactors.app K) ≪≫
      Fib'.mapDerivedCategoryFactors.app _
  let e₂ : (DCAG.derivedModuleFiber Φ X.O).obj E ≅
      DerivedCategory.Q.obj ((Fib.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) :=
    (DCAG.derivedModuleFiber Φ X.O).mapIso eK.symm ≪≫ Fib.mapDerivedCategoryFactors.app K
  have key := DCAG.hasTorAmplitudeCanonical_sheafModuleFiber_over_iff Φ x X.O K a b
  exact ((hasTorAmplitudeCanonical_iff_of_iso e₁ a b).trans
    (key.trans (hasTorAmplitudeCanonical_iff_of_iso e₂ a b).symm))

end AlgebraicGeometry.RingedSite

/-! ### Stacks 0DKD (1) at one geometric point -/

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Stacks 0DKT -/

attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat
  RingedSite.sliceHasSheafify RingedSite.sliceWEqualsLocallyBijective

section BaseChange

variable {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hfl : IsFlat B S hS f.hom)
  (hlfp : IsLocallyOfFinitePresentation B S hS f.hom)

/-- The Tor clause of relative perfectness, read at the geometric points: every object of the
small étale site of `X` is covered by objects `V` over which the derived stalks of `E` at all
geometric points lifting to `V` have Tor amplitude in one interval `[a, b]` over `f⁻¹𝒪_Y`. -/
theorem exists_cover_hasTorAmplitudeCanonical_relativeStalk
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (hE : IsPerfectRelativeToCanonical.{u, u + 1, u + 1} B S hS f hfl hlfp E)
    (U : (inverseImageRingedSite B S hS f).C) :
    ∃ R : Presieve U, Sieve.generate R ∈ (inverseImageRingedSite B S hS f).J U ∧
      ∀ ⦃V : (inverseImageRingedSite B S hS f).C⦄ (k : V ⟶ U), R k → ∃ a b : ℤ,
        ∀ (x : GeometricPoint B S hS X.1) (_ : (etaleSitePoint B S hS X.1 x X.2).fiber.obj V),
          HasTorAmplitudeCanonical (relativeStalkRing f x)
            ((DCAG.derivedModuleFiber (etaleSitePoint B S hS X.1 x X.2)
              (inverseImageRingedSite B S hS f).O).obj ((derivedScalarRestriction B S hS f).obj E))
            a b := by
  obtain ⟨R, hR, h⟩ := hE.2 U
  refine ⟨R, hR, fun V k hk => ?_⟩
  obtain ⟨a, b, hab⟩ := h k hk
  exact ⟨a, b, fun x p =>
    (RingedSite.hasTorAmplitudeCanonical_derivedModuleFiber_derivedRestriction_iff
      (inverseImageRingedSite B S hS f) (etaleSitePoint B S hS X.1 x X.2) p _ a b).1
      (DCAG.SheafOfModules.DerivedTensorProduct.hasTorAmplitudeCanonical_derivedModuleFiber
        _ _ a b hab ((etaleSitePoint B S hS X.1 x X.2).over p))⟩

end BaseChange

end AlgebraicGeometry.Space

end
