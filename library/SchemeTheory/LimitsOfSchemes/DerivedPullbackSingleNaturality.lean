/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/DerivedPullbackSingleNaturality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.LimitsOfSchemes.TopDegreePullbackIdentity
public import SchemeTheory.LimitsOfSchemes.TopDegreeTensorNaturality

/-!
# The comparison `H^d(Lf^*(M[-d])) ⟶ f^* M` is natural in `M`

For a morphism of ringed spaces `f` and a module `M`,
`DCAG.AlgebraicGeometry.TopDegreeBaseChange.homologyDerivedPullbackSingleMap` is the canonical map
`H^d(Lf^*(M[-d])) ⟶ f^* M`, which is an isomorphism. It is a morphism of functors of `M`: it is a
composite of four maps, each the component at `M` of a natural transformation.

## Main definitions

* `DCAG.AlgebraicGeometry.TopDegreeBaseChange.homologyDerivedPullbackSingleNatIso`: the natural
  isomorphism.

## Main results

* `DCAG.AlgebraicGeometry.TopDegreeBaseChange.homologyDerivedPullbackSingleMap_naturality`: the
  comparison `H^d(Lf^*(M[-d])) ⟶ f^* M` is natural in `M`.

## References

* [Stacks Project, Tag 0EX3](https://stacks.math.columbia.edu/tag/0EX3)
* [Stacks Project, Tag 0G0E](https://stacks.math.columbia.edu/tag/0G0E)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Category AlgebraicGeometry
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

namespace DCAG.AlgebraicGeometry.TopDegreeBaseChange

open _root_.DerivedCategory

universe u

/-! ### The two naturality statements -/

section Geometry

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

attribute [local instance] HasDerivedCategory.standard
attribute [-instance] DCAG.SheafOfModules.coefficientSheafification
  DCAG.SheafOfModules.coefficientLocallyBijective

/-- **The comparison `H^d(Lf^*(M[-d])) ⟶ f^* M` is natural in `M`.** This is
`derivedToOrdinaryPullbackSingle_naturality` (`TopDegreeTensorNaturality`) after `H^d`, together
with the naturality of `DCAG.AlgebraicGeometry.TopDegreeBaseChange.homologySingleIso`, which is a
component of `DerivedCategory.singleFunctorCompHomologyFunctorIso`. -/
theorem homologyDerivedPullbackSingleMap_naturality
    {M N : SheafOfModules.{u} (structureSheafRing Y)} (φ : M ⟶ N) (d : ℤ) :
    (homologyFunctor (SheafOfModules.{u} (structureSheafRing X)) d).map
        ((derivedPullback f).map
          ((singleFunctor (SheafOfModules.{u} (structureSheafRing Y)) d).map φ)) ≫
      homologyDerivedPullbackSingleMap f N d =
    homologyDerivedPullbackSingleMap f M d ≫ (modulePullback f).map φ := by
  rw [homologyDerivedPullbackSingleMap, homologyDerivedPullbackSingleMap,
    ← Functor.map_comp_assoc, derivedToOrdinaryPullbackSingle_naturality,
    Functor.map_comp_assoc, homologySingleIso_hom, homologySingleIso_hom,
    ← Functor.comp_map (singleFunctor (SheafOfModules.{u} (structureSheafRing X)) d)
      (homologyFunctor (SheafOfModules.{u} (structureSheafRing X)) d),
    NatTrans.naturality]
  rfl

/-- **`H^d(Lf^*(·[-d])) ≅ f^*` as functors.**  The isomorphism
`DCAG.AlgebraicGeometry.TopDegreeBaseChange.homologyDerivedPullbackSingleIso`, assembled over
all modules into an isomorphism of functors by
`homologyDerivedPullbackSingleMap_naturality`. -/
def homologyDerivedPullbackSingleNatIso (d : ℤ) :
    singleFunctor (SheafOfModules.{u} (structureSheafRing Y)) d ⋙ derivedPullback f ⋙
        homologyFunctor (SheafOfModules.{u} (structureSheafRing X)) d ≅
      modulePullback f :=
  NatIso.ofComponents (fun M => homologyDerivedPullbackSingleIso f M d)
    (fun φ => homologyDerivedPullbackSingleMap_naturality f φ d)

end Geometry

end DCAG.AlgebraicGeometry.TopDegreeBaseChange

end
