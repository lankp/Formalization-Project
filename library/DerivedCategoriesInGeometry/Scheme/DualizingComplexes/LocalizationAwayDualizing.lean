/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/LocalizationAwayDualizing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib
public import Preliminaries.CommutativeAlgebra.Homology.FiniteFreeComplex.ReductionModNonzerodivisor
public import Preliminaries.CommutativeAlgebra.Homology.FiniteFreeComplex.TrivialIsoOfExact
public import Preliminaries.MoreOnAlgebra.DerivedCategory.MapHomologyIso
public import Preliminaries.MoreOnAlgebra.LiftAcyclicComplex
public import Preliminaries.MoreOnAlgebra.Perfect.BaseChange
public import Preliminaries.MoreOnAlgebra.Projective.Nakayama
public import Preliminaries.MoreOnAlgebra.Projective.StablyFreeLift
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Ext
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Local
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Defs
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DualizingComplexes.PolynomialBaseChange.FiniteInjectiveDimension
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.Invertible
import all Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.Invertible

/-!
# Dualizing complexes over the localization away from an element

Let `A` be a Noetherian ring, `g : A` and `K` a dualizing complex over `A`. Then the derived
localization `K_g` is a dualizing complex over `A_g`.

## Main definitions

* `Dualizing.uliftDerivedSelfIso`: the functor on `D(R)` induced by `ULift` is the identity.
* `Dualizing.derivedExtensionScalarsIsoLocalizationAway`: derived extension of scalars to `A_g` is
  derived localization.

## Main results

* `Dualizing.isDualizingComplex_localizationAway`: the localization of a dualizing complex is
  dualizing.

## References

* [Stacks Project, Tag 0A7G](https://stacks.math.columbia.edu/tag/0A7G)
* [Stacks Project, Tag 0A7H](https://stacks.math.columbia.edu/tag/0A7H)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.PseudoCoherence (derivedExtensionScalars localizationAwayFunctorAux)

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace Dualizing

/-- The functor on `D(R)` induced by `ULift` is isomorphic to the identity. -/
noncomputable def uliftDerivedSelfIso (R : Type u) [CommRing R] :
    (ModuleCat.uliftFunctor.{v, v} R).mapDerivedCategory ≅
      𝟭 (DerivedCategory (ModuleCat.{v} R)) := by
  let U := ModuleCat.uliftFunctor.{v, v} R
  let Uc := U.mapHomologicalComplex (ComplexShape.up ℤ)
  let ηc : Uc ≅ 𝟭 (CochainComplex (ModuleCat.{v} R) ℤ) :=
    NatIso.ofComponents (fun K ↦
      HomologicalComplex.Hom.isoOfComponents
        (fun _ ↦ ULift.moduleEquiv.toModuleIso)
        (by intro i j hij; rfl)) (by
      intro K L f
      ext i x
      rfl)
  exact Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{v} R) (ComplexShape.up ℤ))
    (DerivedCategory.Q ⋙ U.mapDerivedCategory) (DerivedCategory.Q ⋙ 𝟭 _)
    U.mapDerivedCategory (𝟭 _)
    (U.mapDerivedCategoryFactors ≪≫
      Functor.isoWhiskerRight ηc DerivedCategory.Q ≪≫ Functor.leftUnitor _)

/-- Derived extension of scalars along `A ⟶ A_g` is derived localization. -/
@[no_expose] noncomputable def derivedExtensionScalarsIsoLocalizationAway
    (A : Type u) [CommRing A] (g : A) :
    derivedExtensionScalars.{u, u, u} (algebraMap A (Localization.Away g)) ≅
      localizationAwayFunctorAux.{u, u} g := by
  unfold derivedExtensionScalars
  exact Functor.isoWhiskerRight (uliftDerivedSelfIso A) _ ≪≫ Functor.leftUnitor _ ≪≫
    DerivedCategory.Invertible.localizationAwayIso.{u, u} g

/-- The derived localization of a dualizing complex away from an element is a dualizing complex. -/
theorem isDualizingComplex_localizationAway {A : Type u} [CommRing A] [IsNoetherianRing A]
    (g : A) (K : DerivedCategory (ModuleCat.{u} A)) (hK : IsDualizingComplex K) :
    IsDualizingComplex ((localizationAwayFunctorAux.{u, u} g).obj K) :=
  isDualizingComplex_of_iso ((derivedExtensionScalarsIsoLocalizationAway A g).app K)
    (isDualizingComplex_localization (B := Localization.Away g) (Submonoid.powers g) K hK)

end Dualizing

end
