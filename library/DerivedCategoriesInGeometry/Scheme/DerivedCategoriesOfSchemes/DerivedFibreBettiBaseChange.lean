/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/DerivedFibreBettiBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Modules.SpecFieldDerivedPullback
public import Mathlib.AlgebraicGeometry.ResidueField
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.CompositionUnconditional
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.PullbackOfApproximations
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.PullbackOfQuasiIsomorphisms
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.RestrictionIsPullback
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.StrictlyPerfectIsKFlat
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.DerivedPullback
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Representatives
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLiftingOverASlice
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalNullHomotopy
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.CorrespondingOpens
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.PullbackOnRingedSpaces
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.RestrictModules
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.RestrictionToComplement
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree
public import Preliminaries.DerivedCategories.DerivedCategory.TriangleApproximation
public import Preliminaries.DerivedCategories.HomotopyCategory.DegreewiseSplit
public import Preliminaries.ModulesOnSites.OverFunctorFree
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModuleFunctors

/-!
# Base change for the Betti numbers of the derived fibres

Let `X` be a scheme and `E` a pseudo-coherent object of `D(𝒪_X)`.  For `i : ℤ` the `i`-th
derived-fibre Betti function of `E` sends a point `x` to the dimension over the residue field
`κ(x)` of the `i`-th cohomology of the derived fibre `Li_x^* E`, where `i_x : Spec κ(x) ⟶ X` is
the canonical morphism.

For a morphism of schemes `f : Y ⟶ X` and `y : Y` with image `x`, the residue square

```
Spec κ(y) --g--> Spec κ(x)
   |                |
  j_y              i_x
   v                v
   Y -----f------>  X
```

gives `Lg^* ∘ Li_x^* = Lj_y^* ∘ Lf^*`, and `Lg^*` does not change dimensions because `g` is the
spectrum of a homomorphism of fields.  Hence the derived-fibre Betti function of `Lf^* E` is the
pullback along `f` of that of `E`.  This is part (1) of [Stacks, Tag 0BDI].

## Main definitions

* `AlgebraicGeometry.DerivedFibreBetti.derivedFiberBetti` is the derived-fibre Betti function.

## Main results

* `AlgebraicGeometry.DerivedFibreBetti.residueSquare_toShHom` is the commutative square above, in
  ringed spaces.
* `AlgebraicGeometry.DerivedFibreBetti.residueSquareIso` is the composition isomorphism
  `Lg^* Li_x^* E ≅ Lj_y^* Lf^* E` of that square.
* `AlgebraicGeometry.DerivedFibreBetti.finrank_residueFibre_eq`: across the square the dimension of
  the `i`-th cohomology of the derived fibre at `y` equals the one at `x`.
* `AlgebraicGeometry.DerivedFibreBetti.isPseudoCoherent_derivedPullback`: the derived pullback of a
  pseudo-coherent object of `D(𝒪_X)` is pseudo-coherent.
* `AlgebraicGeometry.DerivedFibreBetti.derivedFiberBetti_derivedPullback`: the base-change formula
  for the derived-fibre Betti function.

## References

* [Stacks, Tag 0BDI](https://stacks.math.columbia.edu/tag/0BDI)
* [Stacks, Tag 079W](https://stacks.math.columbia.edu/tag/079W)
* [Stacks, Tag 0D5S](https://stacks.math.columbia.edu/tag/0D5S)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction

namespace AlgebraicGeometry.DerivedFibreBetti

universe u

attribute [local instance] HasDerivedCategory.standard

/-- The `i`-th derived-fibre Betti function of a pseudo-coherent object of `D(𝒪_X)`. Its value at
`x` is the dimension over `κ(x)` of the `i`-th cohomology of the derived fibre `Li_x^* E`. -/
public def derivedFiberBetti (X : Scheme.{u})
    (E : DerivedCategory X.Modules)
    (_hE : RingedSpace.IsPseudoCoherent (X := X.toRingedSpace) E) (i : ℤ) : X → ℕ :=
  fun x ↦
    Module.finrank (X.residueField x)
      ((moduleSpecΓFunctor (R := X.residueField x)).obj
        ((DerivedCategory.homologyFunctor (Spec (X.residueField x)).Modules i).obj
          ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
            (X.fromSpecResidueField x).toLRSHom.toShHom).obj E)))

/-- The value of `derivedFiberBetti X E hE i` at `x`: the dimension over `κ(x)` of the
global sections of the `i`-th cohomology of `Li_x^* E`. -/
@[simp]
public theorem derivedFiberBetti_apply (X : Scheme.{u})
    (E : DerivedCategory X.Modules)
    (hE : RingedSpace.IsPseudoCoherent (X := X.toRingedSpace) E) (i : ℤ) (x : X) :
    derivedFiberBetti X E hE i x =
      Module.finrank (X.residueField x)
        ((moduleSpecΓFunctor (R := X.residueField x)).obj
          ((DerivedCategory.homologyFunctor (Spec (X.residueField x)).Modules i).obj
            ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
              (X.fromSpecResidueField x).toLRSHom.toShHom).obj E))) :=
  rfl

section BaseChange

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

/-- For `f : Y ⟶ X` and `y ∈ Y` the two morphisms from `Spec κ(y)` to `X` agree as morphisms of
ringed spaces. -/
public theorem residueSquare_toShHom (y : Y) :
    (Spec.map (f.residueFieldMap y)).toLRSHom.toShHom ≫
        (X.fromSpecResidueField (f.base y)).toLRSHom.toShHom =
      (Y.fromSpecResidueField y).toLRSHom.toShHom ≫ f.toLRSHom.toShHom := by
  simpa only [Scheme.Hom.comp_toLRSHom, LocallyRingedSpace.comp_toShHom] using
    congrArg (fun k : Spec (Y.residueField y) ⟶ X ↦ k.toLRSHom.toShHom)
      (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField f y)

/-- The isomorphism `Lg^* Li_x^* E ≅ Lj_y^* Lf^* E` for `f : Y ⟶ X`, `y ∈ Y` and
`x = f(y)`. -/
public def residueSquareIso (y : Y) (E : DerivedCategory X.Modules) :
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
          (Spec.map (f.residueFieldMap y)).toLRSHom.toShHom).obj
        ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
          (X.fromSpecResidueField (f.base y)).toLRSHom.toShHom).obj E) ≅
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback (Y.fromSpecResidueField
        y).toLRSHom.toShHom).obj
        ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f.toLRSHom.toShHom).obj
          E) :=
  (DCAG.DerivedPullback.Composition.derivedPullbackCompIsoCanonical
        (Spec.map (f.residueFieldMap y)).toLRSHom.toShHom
        (X.fromSpecResidueField (f.base y)).toLRSHom.toShHom).app E ≪≫
    eqToIso (congrArg (fun k ↦
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback.{u, u + 1, u + 1} k).obj E)
      (residueSquare_toShHom f y)) ≪≫
    ((DCAG.DerivedPullback.Composition.derivedPullbackCompIsoCanonical
      (Y.fromSpecResidueField y).toLRSHom.toShHom f.toLRSHom.toShHom).app E).symm

/-- Across the residue square the dimension of the cohomology of the derived fibre does not
change.  The dimension over `κ(y)` of the `i`-th cohomology of the derived fibre of `Lf^* E` at
`y` is the dimension over `κ(x)` of the `i`-th cohomology of the derived fibre of `E` at
`x = f y`. -/
public theorem finrank_residueFibre_eq (E : DerivedCategory X.Modules) (y : Y) (i : ℤ) :
    Module.finrank (Y.residueField y)
        ((moduleSpecΓFunctor (R := Y.residueField y)).obj
          ((DerivedCategory.homologyFunctor (Spec (Y.residueField y)).Modules i).obj
            ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
              (Y.fromSpecResidueField y).toLRSHom.toShHom).obj
                ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
                  f.toLRSHom.toShHom).obj E)))) =
      Module.finrank (X.residueField (f.base y))
        ((moduleSpecΓFunctor (R := X.residueField (f.base y))).obj
          ((DerivedCategory.homologyFunctor
              (Spec (X.residueField (f.base y))).Modules i).obj
            ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
              (X.fromSpecResidueField (f.base y)).toLRSHom.toShHom).obj E))) := by
  have hsq := ((moduleSpecΓFunctor (R := Y.residueField y)).mapIso
    ((DerivedCategory.homologyFunctor (Spec (Y.residueField y)).Modules i).mapIso
      (residueSquareIso f y E))).toLinearEquiv.finrank_eq
  refine hsq.symm.trans ?_
  exact SpecField.finrank_derivedPullback (Field.toIsField _) (Field.toIsField _)
    (f.residueFieldMap y)
    ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
      (X.fromSpecResidueField (f.base y)).toLRSHom.toShHom).obj E) i

/-- The derived pullback of a pseudo-coherent object along a morphism of schemes is pseudo-coherent.
-/
@[stacks 08H4 "for morphisms of schemes"]
public theorem isPseudoCoherent_derivedPullback
    (E : DerivedCategory X.Modules)
    (hE : RingedSpace.IsPseudoCoherent (X := X.toRingedSpace) E) :
    RingedSpace.IsPseudoCoherent (X := Y.toRingedSpace)
      ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f.toLRSHom.toShHom).obj E)
        := by
  obtain ⟨K₀, hK₀, he₀⟩ := hE
  refine ⟨DerivedCategory.Q.objPreimage
      ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f.toLRSHom.toShHom).obj
        E), ?_,
    ⟨DerivedCategory.Q.objObjPreimageIso _⟩⟩
  intro m
  exact AlgebraicGeometry.RingedSpace.isPseudoCoherentComplexFrom_of_iso _ m
    (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.isPseudoCoherentFrom_derivedPullback
      f.toLRSHom.toShHom E m
      ⟨K₀, hK₀ m, he₀⟩) _ (DerivedCategory.Q.objObjPreimageIso _)

/-- For a morphism of schemes `f : Y ⟶ X` the `i`-th derived-fibre Betti function of `Lf^* E` is the
composite of `f` with that of `E`. This is part (1) of [Stacks, Tag 0BDI]. -/
@[stacks 0BDI "base_change"]
public theorem derivedFiberBetti_derivedPullback
    (E : DerivedCategory X.Modules)
    (hE : RingedSpace.IsPseudoCoherent (X := X.toRingedSpace) E)
    (i : ℤ) :
    derivedFiberBetti Y ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
      f.toLRSHom.toShHom).obj E)
        (isPseudoCoherent_derivedPullback f E hE) i =
      derivedFiberBetti X E hE i ∘ f.base := by
  funext y
  exact finrank_residueFibre_eq f E y i

end BaseChange

end AlgebraicGeometry.DerivedFibreBetti
