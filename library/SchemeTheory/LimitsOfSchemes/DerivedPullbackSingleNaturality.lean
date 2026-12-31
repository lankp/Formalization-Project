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

`DCAG.AlgebraicGeometry.TopDegreeBaseChange.homologyDerivedPullbackSingleMap` is the canonical
map `H^d(Lf^*(M[-d])) ⟶ f^* M` of a morphism of ringed spaces `f`, and
`...isIso_homologyDerivedPullbackSingleMap` shows it is invertible.  Both are stated for one
module `M` at a time, which is all the step of [Stacks, Tag 0EX3] they were written for needs.
This file adds what a *naturality* argument needs: the comparison is a morphism of functors of
`M`.

The distinction is not idle.  An isomorphism `f^* ℱ ≅ ℱ` for each coherent `ℱ`, one module at a
time, cannot tell the absolute Frobenius of a scheme over a finite field from the identity — over
`Spec 𝔽_4` the Frobenius twist of a module is always abstractly isomorphic to the module.  The
naturality of such a family does tell them apart, and the family that arises from a Fourier-Mukai
functor isomorphic to the identity is manufactured by composing `H^d` of this comparison with
isomorphisms of functors; so the comparison's naturality is exactly what has to be supplied for
the family to be natural.  That is the use made of this file in the proof of
[Stacks, Tag 0G0E].

## Main results

* `DCAG.AlgebraicGeometry.TopDegreeBaseChange.homologyDerivedPullbackSingleMap_naturality` —
  the comparison `H^d(Lf^*(M[-d])) ⟶ f^* M` is natural in `M`.

## Implementation notes

*Why the formal core is stated separately.*  `derivedToOrdinaryPullbackSingle` is a composite of
four factors, each the component at `M` of a natural transformation:

`Lf^*(α_M)`, `(Lf^*)^{comp}_{M[-d]}`, `Qh(μ_M)`, `β^{-1}_{f^* M}`,

for `α` the identification of `DerivedCategory.singleFunctor` with
`HomotopyCategory.singleFunctor ⋙ Qh`, `(Lf^*)^{comp}` the derived-pullback comparison
`DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison`, `μ` the
commutation `Functor.mapHomotopyCategorySingleFunctor` of degreewise pullback with the
homotopy-category single functor, and `β` the identification `α` at `X`.  So the naturality is a
formal consequence of theirs, and `app_comp_naturality` is that consequence with the four
transformations arbitrary.

Stating it that way is not only tidier: at the concrete spelling
`SheafOfModules (structureSheafRing _)` the rewrites that chain the four naturality squares run
into the same deterministic `isDefEq` timeout that
`DCAG.AlgebraicGeometry.TopDegreeBaseChange.homologyDerivedPullbackSingleMap_eq` records for
distributing `H^d` over the same composite — a cost, not a wall, and one that disappears when the
categories are abstract.  Instantiating the abstract lemma is then a single term.  The
naturality itself is
`DCAG.AlgebraicGeometry.TopDegreeBaseChange.derivedToOrdinaryPullbackSingle_naturality`, in
`SchemeTheory.LimitsOfSchemes.TopDegreeTensorNaturality`.

*The degree-`d` statement.*  Passing to `H^d` needs only that
`DCAG.AlgebraicGeometry.TopDegreeBaseChange.homologySingleIso` is the component of a natural
isomorphism, which is `...homologySingleIso_hom`: it is
`DerivedCategory.singleFunctorCompHomologyFunctorIso` at `M`.  Nothing else about `H^d` is used,
and in particular the composite stays under a single `H^d` throughout.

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
  DCAG.Cohomology.SiteModules.moduleSheavesAbelian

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
