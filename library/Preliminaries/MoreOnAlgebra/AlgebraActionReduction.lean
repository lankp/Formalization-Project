/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/BaseChangeComparison/AlgebraActionReduction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.ProjectionCompatibilityCanonical
public import Preliminaries.MoreOnAlgebra.ComparisonSquare
public import Preliminaries.MoreOnAlgebra.FiniteTorDimension

/-!
# The projection-formula compatibility, reduced to one equation at complexes of `A`-modules

`Dualizing.ProjectionFormulaCompatibility` is the one obligation on which
`StacksFrontier.RingTheory.Dualizing.BaseChangeComparison.ProjectionCompatibility` makes Stacks 0BZP
and both cases of Stacks 0BZM depend, and
`StacksFrontier.RingTheory.Dualizing.BaseChangeComparison.ProjectionCompatibilityReduction` reduces
it in the variable `K`: it holds everywhere as soon as it holds at the classes of K-flat complexes
of `R`-modules.  That reduction leaves two objects uncomputed, and they are the ones every factor
of the equation is evaluated at: the derived base change `baseChangeA.obj (RHom_R(A, K))` along
`A → A ⊗_R R'`, and the restriction `RHom_R(A, K)|_R`.  K-flatness of a representative of `K` says
nothing about either.

This file reduces the obligation in the *other* variable.  Both sides of
`Dualizing.projectionFormulaCompatibility_of_algebraActionSquare` — the sufficient condition in
which the evaluation counit of Stacks 0A70 does not occur — depend on `K` only through
`RHom_R(A, K)`, and they are the components at that object of two natural transformations of
functors of an *arbitrary* object `W` of `D(A)`:

`baseChangeA(W)|_{R'} ⊗ᴸ_{R'} (A ⊗ᴸ_R R') ⟶ (W|_R) ⊗ᴸ_R R'`.

One is the `A ⊗_R R'`-action on the restriction of a derived base change, transported by the
comparison of Stacks 0661; the other is the derived base change along `R → R'` of the `A`-action on
`W|_R`.  Their equality is therefore decided at `W = Q N` for `N` a cochain complex of
`A`-modules, and — since the obligation is invariant under isomorphism of `W` as well — at the
classes of **K-flat complexes of `A`-modules**.  At such an `N` the two objects the `K`-variable
reduction left uncomputed become `N ⊗_A (A ⊗_R R')` and `N|_R`.

The transposition in the `K` variable is not what is gained: that was already available and, as
recorded in `…ProjectionCompatibilityReduction`, both transposes of the comparison square of
Stacks 0E2A are available, so transposing again returns to the square.  What is gained is that the
object `RHom_R(A, K)`, which no hypothesis on `K` controls, is replaced by an arbitrary complex of
`A`-modules.

Three witnesses are also recorded, of a shape complementary to
`Dualizing.projectionFormulaCompatibility_of_isZero_baseChange`: there the hypothesis is that the
derived base change of `K` vanishes, here that the *source* of the equation does.  One of them,
`Dualizing.projectionFormulaCompatibility_of_isZero_baseChangeAlgebra`, is a condition on the
square alone and gives the obligation at **every** `K` at once.

## Main definitions

* `Dualizing.restrictionBaseChangeIsoGeneral` — the comparison of Stacks 0661 before it is
  whiskered by `RHom_R(A, -)`; `Dualizing.restrictionBaseChangeIso` is its whiskering.
* `Dualizing.algebraActionSource` — the common source of the two actions, as a functor of the
  object of `D(A)`.

## Implementation notes

`Dualizing.restrictionBaseChangeIso` is `Iso.trans` of two associators around the whiskering of the
unwhiskered comparison, and the associators contribute identity components; the component identity
`Dualizing.restrictionBaseChangeIso_hom_app` is therefore one `rfl` followed by
`CategoryTheory.Category.id_comp` and `CategoryTheory.Category.comp_id`.  The two comparisons are
built from the same call to
`RingTheory.TorIndependence.derivedBaseChangeComparison`; the proof of the commuting square of ring
maps and the `IsIso` instance are propositions, so they do not have to be reproduced on the nose.

The two natural transformations are composites of whiskerings only, so
`CategoryTheory.NatTrans.naturality` supplies every naturality square, and their components are the
two sides of `Dualizing.projectionFormulaCompatibility_of_algebraActionSquare` definitionally:
composition of natural transformations, `CategoryTheory.Functor.whiskerLeft` and
`CategoryTheory.Functor.whiskerRight` all compute their components by `rfl`, and the bracketing is
chosen to match.

`Dualizing.algebraAction_eq_of_qObj` is `CategoryTheory.Localization.natTrans_ext` for
`DerivedCategory.Q`, not the universal property of a left derived functor: neither side's target is
a left derived functor along the localization of complexes of `A`-modules — `(W|_R) ⊗ᴸ_R R'` is not
computed by a K-flat resolution over `A` — and faithfulness of restriction along a localization
functor is all that is needed.

The canonical forms pass the two `IsLeftDerivedFunctor` arguments explicitly as the fields of the
chosen models, as `…ProjectionCompatibilityCanonical` does and for the reason recorded there.

No `@[stacks]` attribute is placed here: the obligation is still open, so none of the three
statements of Stacks 0BZM and Stacks 0BZP that depend on it is unconditional.

## References

* [Stacks Project, Tag 0E2A](https://stacks.math.columbia.edu/tag/0E2A)
* [Stacks Project, Tag 0BZM](https://stacks.math.columbia.edu/tag/0BZM)
* [Stacks Project, Tag 0BZP](https://stacks.math.columbia.edu/tag/0BZP)
* [Stacks Project, Tag 0661](https://stacks.math.columbia.edu/tag/0661)
* [Stacks Project, Tag 0A70](https://stacks.math.columbia.edu/tag/0A70)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits DCAG.DerivedHom
open CochainComplex.DerivedExtensionScalars
open scoped ChangeOfRings

attribute [local instance] HasDerivedCategory.standard

universe uR uA uRp v

namespace Dualizing

attribute [local instance] Algebra.TensorProduct.rightAlgebra
attribute [local instance] extendScalarsAdditiveOfRingHom

variable {R : Type uR} {A : Type uA} {R' : Type uRp} [CommRing R] [CommRing A] [CommRing R']
  [Algebra R A] [Algebra R R']
  (hTor : RingTheory.TorIndependence.TorIndependent R A R')
  (baseChangeR :
    DerivedCategory (ModuleCat.{max v uR uA uRp} R) ⥤
      DerivedCategory (ModuleCat.{max v uR uA uRp} R'))
  (comparisonR :
    DerivedCategory.Q ⋙ baseChangeR ⟶
      (ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp}
        (algebraMap R R')).mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  (isLeftDerivedR : baseChangeR.IsLeftDerivedFunctor comparisonR
    (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA uRp} R) (ComplexShape.up ℤ)))
  (baseChangeA :
    DerivedCategory (ModuleCat.{max v uR uA uRp} A) ⥤
      DerivedCategory (ModuleCat.{max v uR uA uRp} (TensorProduct R A R')))
  (comparisonA :
    DerivedCategory.Q ⋙ baseChangeA ⟶
      (ModuleCat.extendScalars.{uA, max uA uRp, max v uR uA uRp}
        (algebraMap A (TensorProduct R A R'))).mapHomologicalComplex
          (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  (isLeftDerivedA : baseChangeA.IsLeftDerivedFunctor comparisonA
    (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA uRp} A) (ComplexShape.up ℤ)))

/-- The comparison of Stacks 0661 before whiskering. -/
noncomputable def restrictionBaseChangeIsoGeneral :
    baseChangeA ⋙
        (ModuleCat.restrictScalars
          (Algebra.TensorProduct.includeRight :
            R' →ₐ[R] TensorProduct R A R').toRingHom).mapDerivedCategory ≅
      (ModuleCat.restrictScalars.{max v uR uA uRp} (algebraMap R A)).mapDerivedCategory ⋙
        baseChangeR := by
  have := isLeftDerivedR
  have := isLeftDerivedA
  let c := RingTheory.TorIndependence.derivedBaseChangeComparison (algebraMap R A)
    (algebraMap R R') (algebraMap A (TensorProduct R A R'))
    (algebraMap R' (TensorProduct R A R'))
    ((IsScalarTower.algebraMap_eq R A (TensorProduct R A R')).symm.trans
      (IsScalarTower.algebraMap_eq R R' (TensorProduct R A R')))
    baseChangeR baseChangeA comparisonR comparisonA
  have hc : IsIso c.2.1 :=
    RingTheory.TorIndependence.derivedBaseChangeComparison_isIso_of_torIndependent
      hTor baseChangeR baseChangeA comparisonR comparisonA
  exact (asIso c.2.1).symm

/-- `Dualizing.restrictionBaseChangeIso` is `Dualizing.restrictionBaseChangeIsoGeneral`
whiskered by `RHom_R(A, -)`. -/
theorem restrictionBaseChangeIso_hom_app (K : DerivedCategory (ModuleCat.{max v uR uA uRp} R)) :
    (restrictionBaseChangeIso hTor baseChangeR comparisonR isLeftDerivedR baseChangeA
        comparisonA isLeftDerivedA).hom.app K =
      (restrictionBaseChangeIsoGeneral hTor baseChangeR comparisonR isLeftDerivedR baseChangeA
        comparisonA isLeftDerivedA).hom.app
        ((derivedHom.{uR, max v uRp, uA} (algebraMap R A)).obj K) := by
  have h : (restrictionBaseChangeIso hTor baseChangeR comparisonR isLeftDerivedR baseChangeA
        comparisonA isLeftDerivedA).hom.app K =
      𝟙 _ ≫ (restrictionBaseChangeIsoGeneral hTor baseChangeR comparisonR isLeftDerivedR
        baseChangeA comparisonA isLeftDerivedA).hom.app
          ((derivedHom.{uR, max v uRp, uA} (algebraMap R A)).obj K) ≫ 𝟙 _ := rfl
  rw [h, Category.id_comp, Category.comp_id]

variable
  (Ff : DerivedCategory (ModuleCat.{max v uR uA uRp} R) ⥤
    DerivedCategory (ModuleCat.{max v uR uA uRp} A))
  (alphaf : DerivedCategory.Q ⋙ Ff ⟶
    (ModuleCat.extendScalars.{uR, uA, max v uR uA uRp}
      (algebraMap R A)).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  [Ff.IsLeftDerivedFunctor alphaf
    (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA uRp} R) (ComplexShape.up ℤ))]

variable
  (Fi : DerivedCategory (ModuleCat.{max v uR uA uRp} R') ⥤
    DerivedCategory (ModuleCat.{max v uR uA uRp} (TensorProduct R A R')))
  (alphai : DerivedCategory.Q ⋙ Fi ⟶
    (ModuleCat.extendScalars.{uRp, max uA uRp, max v uR uA uRp}
      (Algebra.TensorProduct.includeRight :
        R' →ₐ[R] TensorProduct R A R').toRingHom).mapHomologicalComplex
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  [Fi.IsLeftDerivedFunctor alphai
    (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA uRp} R') (ComplexShape.up ℤ))]

/-- Source of the two algebra actions, as a functor of the object of `D(A)`. -/
noncomputable def algebraActionSource :
    DerivedCategory (ModuleCat.{max v uR uA uRp} A) ⥤
      DerivedCategory (ModuleCat.{max v uR uA uRp} R') :=
  (baseChangeA ⋙
      (ModuleCat.restrictScalars
        (Algebra.TensorProduct.includeRight :
          R' →ₐ[R] TensorProduct R A R').toRingHom).mapDerivedCategory) ⋙
    (derivedHomAdjunctionOverRing.{uRp, max v uR uA uRp, max v uR uA uRp + 1} R').tensorAt
      (baseChangeR.obj (derivedAlgebraSingle.{uR, uA, max v uRp} (algebraMap R A)))

end Dualizing

end
