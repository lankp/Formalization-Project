/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/BaseChangeComparison/MateReduction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.KFlat.BaseChange
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomBaseChange
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChangeIsomorphism

/-!
# Restriction of the base-change map of derived Hom out of an algebra

Let `R → A` and `R → R'` be Tor-independent ring maps and `A' = A ⊗_R R'`.  The base-change map
`RHom_R(A, K) ⊗ᴸ_A A' ⟶ RHom_{R'}(A', K ⊗ᴸ_R R')`, `Dualizing.derivedHomBaseChange`, is an
isomorphism if its restriction to `D(R')` is identified with one.

## Main results

* `Dualizing.restrictScalars_map_derivedHomBaseChange_app_comp_counit` — the restriction along
  `R' → A'` of the base-change map, composed with the counit of the derived
  restriction/Hom adjunction, is the derived base change of the evaluation counit.
* `Dualizing.isIso_derivedHomBaseChange_app_of_comparison` — a comparison square identifying the
  restricted map with an invertible morphism of `D(R')` makes the base-change map invertible.
* `Dualizing.isIso_derivedHomBaseChangeAtAlgebra_of_isPerfect` — the base-change map
  `RHom_R(L, K) ⊗ᴸ_R R' ⟶ RHom_{R'}(L ⊗ᴸ_R R', K ⊗ᴸ_R R')` at the algebra `L = A`, viewed as a
  degree-zero complex of `R`-modules, is invertible when `A` is perfect over `R`.

## References

* [Stacks Project, Tag 0E2A](https://stacks.math.columbia.edu/tag/0E2A)
* [Stacks Project, Tag 0E29](https://stacks.math.columbia.edu/tag/0E29)
* [Stacks Project, Tag 0E1X](https://stacks.math.columbia.edu/tag/0E1X)
* [Stacks Project, Tag 0A6A](https://stacks.math.columbia.edu/tag/0A6A)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor
open scoped ChangeOfRings

attribute [local instance] HasDerivedCategory.standard

universe uR uA uRp uS uT v w

namespace Dualizing

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Extension of scalars along a ring homomorphism `f : S →+* T` is an additive functor. -/
local instance {S : Type uS} {T : Type uT} [CommRing S] [CommRing T] (f : S →+* T) :
    (ModuleCat.extendScalars.{uS, uT, w} f).Additive := by
  let := f.toAlgebra
  constructor
  intro X Y a b
  ext x
  change (1 : T) ⊗ₜ[S,f] ((a + b) x) =
    (1 : T) ⊗ₜ[S,f] a x + (1 : T) ⊗ₜ[S,f] b x
  rw [show (a + b : X ⟶ Y) x = a x + b x by rfl, TensorProduct.tmul_add]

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

/-- The restriction of scalars along `R' → A ⊗_R R'` of the base-change map `derivedHomBaseChange`,
followed by the counit of the derived restriction/Hom adjunction over `R' → A ⊗_R R'`, is the
derived base change along `R → R'` of the evaluation counit `Res_A^R RHom_R(A, K) ⟶ K`. -/
theorem restrictScalars_map_derivedHomBaseChange_app_comp_counit
    (K : DerivedCategory (ModuleCat.{max v uR uA uRp} R)) :
    (ModuleCat.restrictScalars
          (Algebra.TensorProduct.includeRight :
            R' →ₐ[R] TensorProduct R A R').toRingHom).mapDerivedCategory.map
        ((derivedHomBaseChange.{uR, uA, uRp, v} hTor baseChangeR comparisonR isLeftDerivedR
          baseChangeA comparisonA isLeftDerivedA).app K) ≫
      (derivedHomAdjunction.{uRp, max uA uRp, max v uR}
        (Algebra.TensorProduct.includeRight :
          R' →ₐ[R] TensorProduct R A R').toRingHom).counit.app (baseChangeR.obj K) =
    (restrictionBaseChangeIso hTor baseChangeR comparisonR isLeftDerivedR baseChangeA
        comparisonA isLeftDerivedA).hom.app K ≫
      baseChangeR.map
        ((derivedHomAdjunction.{uR, uA, max v uRp} (algebraMap R A)).counit.app K) := by
  rw [derivedHomBaseChange_eq]
  have h := ((derivedHomAdjunction.{uRp, max uA uRp, max v uR}
      (Algebra.TensorProduct.includeRight :
        R' →ₐ[R] TensorProduct R A R').toRingHom).homEquiv
      (baseChangeA.obj ((derivedHom.{uR, max v uRp, uA} (algebraMap R A)).obj K))
      (baseChangeR.obj K)).symm_apply_apply
    ((restrictionBaseChangeIso hTor baseChangeR comparisonR isLeftDerivedR baseChangeA
        comparisonA isLeftDerivedA).hom.app K ≫
      baseChangeR.map
        ((derivedHomAdjunction.{uR, uA, max v uRp} (algebraMap R A)).counit.app K))
  rwa [Adjunction.homEquiv_counit] at h

/-- Invertibility of the base-change map `derivedHomBaseChange` follows from a comparison square:
an identification of the source and of the target of its restriction along `R' → A ⊗_R R'` with
the source and the target of an invertible morphism of `D(R')`. -/
theorem isIso_derivedHomBaseChange_app_of_comparison
    (K : DerivedCategory (ModuleCat.{max v uR uA uRp} R))
    {Z W : DerivedCategory (ModuleCat.{max v uR uA uRp} R')} (β : Z ⟶ W)
    (sourceIso :
      (ModuleCat.restrictScalars
          (Algebra.TensorProduct.includeRight :
            R' →ₐ[R] TensorProduct R A R').toRingHom).mapDerivedCategory.obj
        (baseChangeA.obj
          ((derivedHom.{uR, max v uRp, uA} (algebraMap R A)).obj K)) ≅ Z)
    (targetIso :
      (ModuleCat.restrictScalars
          (Algebra.TensorProduct.includeRight :
            R' →ₐ[R] TensorProduct R A R').toRingHom).mapDerivedCategory.obj
        ((derivedHom.{uRp, max v uR, max uA uRp}
          (Algebra.TensorProduct.includeRight :
            R' →ₐ[R] TensorProduct R A R').toRingHom).obj (baseChangeR.obj K)) ≅ W)
    (hComparison :
      (ModuleCat.restrictScalars
            (Algebra.TensorProduct.includeRight :
              R' →ₐ[R] TensorProduct R A R').toRingHom).mapDerivedCategory.map
          ((derivedHomBaseChange.{uR, uA, uRp, v} hTor baseChangeR comparisonR isLeftDerivedR
            baseChangeA comparisonA isLeftDerivedA).app K) =
        sourceIso.hom ≫ β ≫ targetIso.inv)
    (hβ : IsIso β) :
    IsIso ((derivedHomBaseChange.{uR, uA, uRp, v} hTor baseChangeR comparisonR isLeftDerivedR
      baseChangeA comparisonA isLeftDerivedA).app K) := by
  refine isIso_derivedHomBaseChange_app_of_restrictScalars hTor baseChangeR comparisonR
    isLeftDerivedR baseChangeA comparisonA isLeftDerivedA K ?_
  rw [hComparison]
  infer_instance

/-- The base-change map `RHom_R(A, K) ⊗ᴸ_R R' ⟶ RHom_{R'}(A ⊗ᴸ_R R', K ⊗ᴸ_R R')` of derived Hom,
with the algebra `A` viewed as a degree-zero complex of `R`-modules, is invertible for every `K`
when `A` is perfect as an `R`-module ([Stacks, Tag 0A6A]). -/
theorem isIso_derivedHomBaseChangeAtAlgebra_of_isPerfect
    (hA : DCAG.Perfect.IsPerfect
      ((DerivedCategory.singleFunctor (ModuleCat.{max v uR uA uRp} R) 0).obj
        ((ModuleCat.restrictScalars (algebraMap R A)).obj
          (ModuleCat.of A (ULift.{max v uR uA uRp} A)))))
    (K : DerivedCategory (ModuleCat.{max v uR uA uRp} R)) :
    IsIso (DCAG.DerivedHom.ExtensionOfScalars.derivedHomBaseChange.{uR, uRp, max v uA} (algebraMap
      R R')
      baseChangeR comparisonR
      ((DerivedCategory.singleFunctor (ModuleCat.{max v uR uA uRp} R) 0).obj
        ((ModuleCat.restrictScalars (algebraMap R A)).obj
          (ModuleCat.of A (ULift.{max v uR uA uRp} A)))) K) :=
  DCAG.DerivedHom.BaseChangeIso.isIso_derivedHomBaseChange.{uR, uRp, max v uA} (algebraMap R R')
    baseChangeR comparisonR _ K (Or.inl hA)

/-- If the restriction along `R' → A ⊗_R R'` of the base-change map `derivedHomBaseChange` is
identified with the base-change map of derived Hom over `R → R'` at the algebra `A`, then
`derivedHomBaseChange` is invertible at `K` as soon as `A` is perfect as an `R`-module. The
identification exists by `Dualizing.exists_restrictScalars_map_derivedHomBaseChange_app_eq`. -/
theorem isIso_derivedHomBaseChange_app_of_isPerfect_of_comparison
    (hA : DCAG.Perfect.IsPerfect
      ((DerivedCategory.singleFunctor (ModuleCat.{max v uR uA uRp} R) 0).obj
        ((ModuleCat.restrictScalars (algebraMap R A)).obj
          (ModuleCat.of A (ULift.{max v uR uA uRp} A)))))
    (K : DerivedCategory (ModuleCat.{max v uR uA uRp} R))
    (sourceIso :
      (ModuleCat.restrictScalars
          (Algebra.TensorProduct.includeRight :
            R' →ₐ[R] TensorProduct R A R').toRingHom).mapDerivedCategory.obj
          (baseChangeA.obj ((derivedHom.{uR, max v uRp, uA} (algebraMap R A)).obj K)) ≅
        baseChangeR.obj
          ((DCAG.DerivedHom.ScalarTransportedInternalHom.hom.{uR, max v uR uA uRp} R).obj
            (Opposite.op
              ((DerivedCategory.singleFunctor (ModuleCat.{max v uR uA uRp} R) 0).obj
                ((ModuleCat.restrictScalars (algebraMap R A)).obj
                  (ModuleCat.of A (ULift.{max v uR uA uRp} A)))), K)))
    (targetIso :
      (ModuleCat.restrictScalars
          (Algebra.TensorProduct.includeRight :
            R' →ₐ[R] TensorProduct R A R').toRingHom).mapDerivedCategory.obj
          ((derivedHom.{uRp, max v uR, max uA uRp}
            (Algebra.TensorProduct.includeRight :
              R' →ₐ[R] TensorProduct R A R').toRingHom).obj (baseChangeR.obj K)) ≅
        (DCAG.DerivedHom.ScalarTransportedInternalHom.hom.{uRp, max v uR uA uRp} R').obj
          (Opposite.op
            (baseChangeR.obj
              ((DerivedCategory.singleFunctor (ModuleCat.{max v uR uA uRp} R) 0).obj
                ((ModuleCat.restrictScalars (algebraMap R A)).obj
                  (ModuleCat.of A (ULift.{max v uR uA uRp} A))))),
            baseChangeR.obj K))
    (hComparison :
      (ModuleCat.restrictScalars
            (Algebra.TensorProduct.includeRight :
              R' →ₐ[R] TensorProduct R A R').toRingHom).mapDerivedCategory.map
          ((derivedHomBaseChange.{uR, uA, uRp, v} hTor baseChangeR comparisonR isLeftDerivedR
            baseChangeA comparisonA isLeftDerivedA).app K) =
        sourceIso.hom ≫
          DCAG.DerivedHom.ExtensionOfScalars.derivedHomBaseChange.{uR, uRp, max v uA} (algebraMap
            R R')
            baseChangeR comparisonR
            ((DerivedCategory.singleFunctor (ModuleCat.{max v uR uA uRp} R) 0).obj
              ((ModuleCat.restrictScalars (algebraMap R A)).obj
                (ModuleCat.of A (ULift.{max v uR uA uRp} A)))) K ≫
          targetIso.inv) :
    IsIso ((derivedHomBaseChange.{uR, uA, uRp, v} hTor baseChangeR comparisonR isLeftDerivedR
      baseChangeA comparisonA isLeftDerivedA).app K) :=
  isIso_derivedHomBaseChange_app_of_comparison hTor baseChangeR comparisonR isLeftDerivedR
    baseChangeA comparisonA isLeftDerivedA K _ sourceIso targetIso hComparison
    (isIso_derivedHomBaseChangeAtAlgebra_of_isPerfect baseChangeR comparisonR isLeftDerivedR
      hA K)

end Dualizing
