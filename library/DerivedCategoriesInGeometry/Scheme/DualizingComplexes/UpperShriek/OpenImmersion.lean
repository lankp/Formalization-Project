/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/UpperShriek/OpenImmersion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import Preliminaries.CommutativeAlgebra.AdicCompletion.EvalFactorPow
public import Preliminaries.CommutativeAlgebra.Etale.Basic.FirstProperties
public import Preliminaries.CommutativeAlgebra.Module.LocallyFree.FiniteProjective
public import Preliminaries.CommutativeAlgebra.Module.Projective.Lifting
public import Preliminaries.CommutativeAlgebra.Nakayama
public import Preliminaries.CommutativeAlgebra.TensorProduct.IsBaseChangeSpan
public import Preliminaries.DerivedCategories.CompactObjects.CompactGenerators
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryEquivalence
public import Preliminaries.MoreOnAlgebra.Dualizing.TrivialDuality
public import Preliminaries.MoreOnAlgebra.Dualizing.UpperShriek.Defs
public import Preliminaries.MoreOnAlgebra.Dualizing.UpperShriek.RingEquivIso
public import Preliminaries.MoreOnAlgebra.KFlat.BaseChange
public import Preliminaries.MoreOnAlgebra.LiftAcyclicComplex
public import Preliminaries.MoreOnAlgebra.Perfect.BaseChange
public import Preliminaries.MoreOnAlgebra.Perfect.LargeUniverse
public import Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative
public import Preliminaries.MoreOnAlgebra.Projective.Nakayama
public import Preliminaries.MoreOnAlgebra.Projective.StablyFreeLift
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.BaseChange
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Ext
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRingsAdjunction
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Composition
public import Preliminaries.MoreOnAlgebra.ZariskiPair

/-!
# Derived Hom along an isomorphism of rings

For a bijective ring homomorphism `f : R → A`, the functor `RHom_R(A, -)` is `- ⊗_R^L A`.  This is
the case of an isomorphism in the computation of the upper shriek along an open immersion
([Stacks, Tag 0C0H]).

## Main definitions

* `Dualizing.derivedHomIsoDerivedExtensionScalarsOfBijective`: the isomorphism of functors.

## References

* [Stacks Project, Tag 0C0H](https://stacks.math.columbia.edu/tag/0C0H)
-/

@[expose] public section

open CategoryTheory
open CochainComplex.DerivedExtensionScalars

attribute [local instance] HasDerivedCategory.standard

universe u

namespace Dualizing

/-- A total left derived functor `F` of the extension of scalars along `f` is left adjoint to the
derived restriction of scalars. -/
private noncomputable def adjunctionOfIsLeftDerivedFunctor {R S : Type u} [CommRing R]
    [CommRing S] (f : R →+* S)
    (F : DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} S))
    (α : DerivedCategory.Q ⋙ F ⟶
      (ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q)
    (hF : F.IsLeftDerivedFunctor α
      (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ))) :
    F ⊣ (ModuleCat.restrictScalars.{u} f).mapDerivedCategory :=
  letI := hF
  derivedExtensionScalarsAdjunction.{u, u, u} f F α

/-- **`RHom_R(A, -) ≅ - ⊗_R^L A` for a bijective ring homomorphism `R → A`.** -/
@[no_expose]
noncomputable def derivedHomIsoDerivedExtensionScalarsOfBijective
    {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A) (hf : Function.Bijective f) :
    derivedHom.{u, u} f ≅
      (totalDerivedExtensionScalars.{u, u, u} f).functor := by
  let D := totalDerivedExtensionScalars.{u, u, u} f
  let F := (ModuleCat.restrictScalars.{u} f).mapDerivedCategory
  letI : (ModuleCat.restrictScalars.{u} f).IsEquivalence :=
    (ModuleCat.restrictScalarsEquivalenceOfRingEquiv
      (RingEquiv.ofBijective f hf)).isEquivalence_functor
  letI : F.IsEquivalence :=
    DCAG.Injectives.mapDerivedCategory_isEquivalence (ModuleCat.restrictScalars.{u} f)
  let adjD : D.functor ⊣ F :=
    adjunctionOfIsLeftDerivedFunctor f D.functor D.comparison D.isLeftDerived
  let adjH := Classical.choice (restrictScalarsDerived_adj_derivedHom.{u, u} f)
  exact adjH.rightAdjointUniq F.asEquivalence.toAdjunction ≪≫
    (adjD.leftAdjointUniq F.asEquivalence.symm.toAdjunction).symm

end Dualizing

end
