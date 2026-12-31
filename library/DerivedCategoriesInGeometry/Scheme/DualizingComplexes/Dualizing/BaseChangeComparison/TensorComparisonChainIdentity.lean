/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/BaseChangeComparison/TensorComparisonChainIdentity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.Dualizing.BaseChangeComparison.TensorComparisonChainIdentityBaseChange
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.Dualizing.BaseChangeComparison.TensorComparisonChainIdentitySwap
public import Preliminaries.MoreOnAlgebra.TensorComparisonChainIdentityVanishing
public import Preliminaries.MoreOnAlgebra.Tor.InDegree

/-!
# The projection formula and base change on complexes

Let `A` and `R'` be algebras over `R`, `p : P ⟶ A` a morphism of complexes of `R`-modules, and `K` a
complex of `R`-modules. The base change to `R'` of `K ⊗_R P ⟶ K ⊗_R A`, read through the projection
formulas over `R` and over `R'`, is the morphism that `Dualizing.baseChangeResolution` induces on
tensor products over `R'`.

## Main results

* `Dualizing.chainIdentity`

## Implementation notes

The identity is checked on the elements `(1 ⊗ k) ⊗ (1 ⊗ z)`. Auxiliary definitions fix one form of
the universe levels: without them Lean's kernel does not compare the terms in reasonable time.

## References

* [Stacks Project, Tag 0E2A](https://stacks.math.columbia.edu/tag/0E2A)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits DCAG.DerivedHom
open CochainComplex.DerivedExtensionScalars CochainComplex.DerivedTensor
open scoped ChangeOfRings

attribute [local instance] HasDerivedCategory.standard

namespace Dualizing

universe uR uA uRp v s

attribute [local instance] Algebra.TensorProduct.rightAlgebra
attribute [local instance] extendScalarsAdditiveOfRingHom

variable {R : Type uR} {A : Type uA} {R' : Type uRp} [CommRing R] [CommRing A] [CommRing R']
  [Algebra R A] [Algebra R R']
  (baseChangeR :
    DerivedCategory (ModuleCat.{max v uR uA uRp} R) ⥤
      DerivedCategory (ModuleCat.{max v uR uA uRp} R'))
  (comparisonR :
    DerivedCategory.Q ⋙ baseChangeR ⟶
      (ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp}
        (algebraMap R R')).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  (baseChangeA :
    DerivedCategory (ModuleCat.{max v uR uA uRp} A) ⥤
      DerivedCategory (ModuleCat.{max v uR uA uRp} (TensorProduct R A R')))
  (comparisonA :
    DerivedCategory.Q ⋙ baseChangeA ⟶
      (ModuleCat.extendScalars.{uA, max uA uRp, max v uR uA uRp}
        (algebraMap A (TensorProduct R A R'))).mapHomologicalComplex
          (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)

variable [hA : baseChangeA.IsLeftDerivedFunctor comparisonA
    (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA uRp} A) (ComplexShape.up ℤ))]
  [hR : baseChangeR.IsLeftDerivedFunctor comparisonR
    (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA uRp} R) (ComplexShape.up ℤ))]

variable (P : CochainComplex (ModuleCat.{max v uR uA uRp} R) ℤ)
  (p : P ⟶ algebraComplex.{max v uRp} (algebraMap R A))

/-- An element of a complex, as an element of its restriction of scalars. -/
private def resC.{u₁, u₂, w} {S : Type u₁} {T : Type u₂} [Ring S] [Ring T] (φ : S →+* T)
    (X : CochainComplex (ModuleCat.{w} T) ℤ) (i : ℤ) (x : X.X i) :
    (((ModuleCat.restrictScalars.{w} φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj X).X i :=
  x

/-- `chainIdentity_piece₁` with the value in terms of `resC`. -/
private theorem chainIdentity_piece₁' (K : CochainComplex (ModuleCat.{max v uR uA uRp} R) ℤ) (a : ℤ)
    (hab : (ComplexShape.up ℤ).π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (a, 0) = a)
    (k : K.X a) (z : P.X 0) : ((((ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp}
        (algebraMap R R')).mapHomologicalComplex
          (ComplexShape.up ℤ)).map
        (HomologicalComplex.mapBifunctorMap (𝟙 K) p
            (CochainComplex.Tor.moduleTensorBifunctor.{uR, max (max v uRp) uR uA} R)
          (ComplexShape.up ℤ) ≫ (extendRestrictComplexIso.{max v uRp} (algebraMap R A) K).inv)).f
              a).hom
        (bcTmulC.{uR, uRp, max v uR uA uRp} (algebraMap R R')
          (HomologicalComplex.mapBifunctor K P
              (CochainComplex.Tor.moduleTensorBifunctor.{uR, max (max v uRp) uR uA} R)
            (ComplexShape.up ℤ)) a 1
          ((HomologicalComplex.ιMapBifunctor K P
              (CochainComplex.Tor.moduleTensorBifunctor.{uR, max (max v uRp) uR uA} R)
            (ComplexShape.up ℤ) a 0 a hab).hom (k ⊗ₜ[R] z))) =
      bcTmulC.{uR, uRp, max v uR uA uRp} (algebraMap R R')
          (((ModuleCat.restrictScalars.{max v uR uA uRp} (algebraMap R A)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj (((ModuleCat.extendScalars.{uR, uA, max v uR uA uRp}
          (algebraMap R A)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) a 1
        (resC.{uR, uA, max v uR uA uRp} (algebraMap R A)
            (((ModuleCat.extendScalars.{uR, uA, max v uR uA uRp}
            (algebraMap R A)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) a
          (bcTmul.{uR, uA, max v uR uA uRp} (algebraMap R A)
            ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
          (algebraModule.{max v uRp} (algebraMap R A))).hom.hom ((p.f 0).hom z)).down k)) :=
  chainIdentity_piece₁ P p K a hab k z

/-- `chainIdentity_piece₂` with argument and value in terms of `resC`. -/
private theorem chainIdentity_piece₂' (K : CochainComplex (ModuleCat.{max v uR uA uRp} R) ℤ) (a : ℤ)
    (u : A) (k : K.X a) :
    ((HomologicalComplex.Hom.f
        (chainBaseChangeComparison.{uR, uA, uRp, v} baseChangeR comparisonR baseChangeA
          comparisonA (((ModuleCat.extendScalars.{uR, uA, max v uR uA uRp}
              (algebraMap R A)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) a)).hom
      (bcTmulC.{uR, uRp, max v uR uA uRp} (algebraMap R R')
          (((ModuleCat.restrictScalars.{max v uR uA uRp} (algebraMap R A)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj (((ModuleCat.extendScalars.{uR, uA, max v uR uA uRp}
          (algebraMap R A)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) a 1
        (resC.{uR, uA, max v uR uA uRp} (algebraMap R A)
            (((ModuleCat.extendScalars.{uR, uA, max v uR uA uRp}
            (algebraMap R A)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) a
          (bcTmul.{uR, uA, max v uR uA uRp} (algebraMap R A) u k))) =
      resC.{uRp, max uA uRp, max v uR uA uRp}
          (Algebra.TensorProduct.includeRight : R' →ₐ[R] TensorProduct R A R').toRingHom
        (((ModuleCat.extendScalars.{uA, max uA uRp, max v uR uA uRp}
          (algebraMap A (TensorProduct R A R'))).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (((ModuleCat.extendScalars.{uR, uA, max v uR uA uRp}
              (algebraMap R A)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) a
        (bcTmulC.{uA, max uA uRp, max v uR uA uRp} (algebraMap A (TensorProduct R A R'))
          (((ModuleCat.extendScalars.{uR, uA, max v uR uA uRp}
              (algebraMap R A)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) a 1
          (bcTmul.{uR, uA, max v uR uA uRp} (algebraMap R A) u k)) :=
  chainIdentity_piece₂ baseChangeR comparisonR baseChangeA comparisonA
    (((ModuleCat.extendScalars.{uR, uA, max v uR uA uRp} (algebraMap R A)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K) a (bcTmul.{uR, uA, max v uR uA uRp} (algebraMap R A) u k)

/-- The restriction of scalars of a morphism of complexes, on `resC`. -/
private theorem restrict_f_apply_resC.{u₁, u₂, w} {S : Type u₁} {T : Type u₂} [Ring S] [Ring T]
    (φ : S →+* T) {X Y : CochainComplex (ModuleCat.{w} T) ℤ} (f : X ⟶ Y) (a : ℤ) (x : X.X a)
    (y : Y.X a) (h : (f.f a).hom x = y) :
    ((((ModuleCat.restrictScalars.{w} φ).mapHomologicalComplex (ComplexShape.up ℤ)).map f).f a).hom
      (resC.{u₁, u₂, w} φ X a x) = resC.{u₁, u₂, w} φ Y a y :=
  h

/-- `chainExtendScalarsSwap_f_bcTmulC` after restriction of scalars. -/
private theorem chainIdentity_piece₃' (K : CochainComplex (ModuleCat.{max v uR uA uRp} R) ℤ) (a : ℤ)
    (u : A) (k : K.X a) :
    ((((ModuleCat.restrictScalars.{max v uR uA uRp}
        (Algebra.TensorProduct.includeRight : R' →ₐ[R] TensorProduct R
        A R').toRingHom).mapHomologicalComplex
          (ComplexShape.up ℤ)).map (chainExtendScalarsSwap.{uR, uA, uRp, v} K)).f a).hom
      (resC.{uRp, max uA uRp, max v uR uA uRp}
          (Algebra.TensorProduct.includeRight : R' →ₐ[R] TensorProduct R A R').toRingHom
        (((ModuleCat.extendScalars.{uA, max uA uRp, max v uR uA uRp}
          (algebraMap A (TensorProduct R A R'))).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (((ModuleCat.extendScalars.{uR, uA, max v uR uA uRp}
              (algebraMap R A)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K)) a
        (bcTmulC.{uA, max uA uRp, max v uR uA uRp} (algebraMap A (TensorProduct R A R'))
          (((ModuleCat.extendScalars.{uR, uA, max v uR uA uRp}
              (algebraMap R A)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K) a 1
          (bcTmul.{uR, uA, max v uR uA uRp} (algebraMap R A) u k))) =
      resC.{uRp, max uA uRp, max v uR uA uRp}
          (Algebra.TensorProduct.includeRight : R' →ₐ[R] TensorProduct R A R').toRingHom
        (((ModuleCat.extendScalars.{uRp, max uA uRp, max v uR uA uRp}
            (Algebra.TensorProduct.includeRight : R' →ₐ[R] TensorProduct R
            A R').toRingHom).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj (((ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp}
              (algebraMap R R')).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K)) a
        (bcTmulC.{uRp, max uA uRp, max v uR uA uRp}
            (Algebra.TensorProduct.includeRight : R' →ₐ[R] TensorProduct R A R').toRingHom
            (((ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp}
            (algebraMap R R')).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K) a
          (algebraMap A (TensorProduct R A R') u)
          (bcTmul.{uR, uRp, max v uR uA uRp} (algebraMap R R') 1 k)) :=
  restrict_f_apply_resC.{uRp, max uA uRp, max v uR uA uRp}
      (Algebra.TensorProduct.includeRight : R' →ₐ[R] TensorProduct R A R').toRingHom
    (chainExtendScalarsSwap.{uR, uA, uRp, v} K) a _ _ (chainExtendScalarsSwap_f_bcTmulC K a u k)

/-- The element `(1 ⊗ k) ⊗ (1 ⊗ z)` of the tensor product of the base changes of `K` and `P`. -/
private def tmulBC (K P : CochainComplex (ModuleCat.{max s uR uRp} R) ℤ) (a b : ℤ) (k : K.X a)
    (z : P.X b) : (((CochainComplex.Tor.moduleTensorBifunctor.{uRp, max s uR uRp}
        R').obj
        ((((ModuleCat.extendScalars.{uR, uRp, max s uR uRp}
        (algebraMap R R')).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).X a)).obj
        ((((ModuleCat.extendScalars.{uR, uRp, max s uR uRp}
        (algebraMap R R')).mapHomologicalComplex (ComplexShape.up ℤ)).obj P).X b)) :=
  bcTmulC.{uR, uRp, max s uR uRp} (algebraMap R R') K a 1 k ⊗ₜ[R']
    bcTmulC.{uR, uRp, max s uR uRp} (algebraMap R R') P b 1 z

/-- Two morphisms from the tensor product of the base changes of `Kᵃ` and `Pᵇ` are equal if they
agree on the elements `tmulBC`. -/
private theorem extendScalars_tensor_hom_ext_tmulBC
    (K P : CochainComplex (ModuleCat.{max s uR uRp} R) ℤ)
    (a b : ℤ) {Z : ModuleCat.{max s uR uRp} R'}
    (α β : ((CochainComplex.Tor.moduleTensorBifunctor.{uRp, max s uR uRp} R').obj
        ((((ModuleCat.extendScalars.{uR, uRp, max s uR uRp}
        (algebraMap R R')).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).X a)).obj
        ((((ModuleCat.extendScalars.{uR, uRp, max s uR uRp}
        (algebraMap R R')).mapHomologicalComplex (ComplexShape.up ℤ)).obj P).X b) ⟶ Z)
    (h : ∀ (k : K.X a) (z : P.X b), α.hom (tmulBC.{uR, uRp, s} K P a b k z) = β.hom
        (tmulBC.{uR, uRp, s} K P a b k z)) :
    α = β :=
  extendScalars_tensor_hom_ext_complex.{uR, uRp, s} (algebraMap R R') K P a b α β h

/-- The element `(1 ⊗ k) ⊗ t` of the tensor product over `R'` of the base change of `K` with
`A ⊗_R R'`. -/
private def tmulBaseChange
    (K : CochainComplex (ModuleCat.{max v uR uA uRp} R) ℤ) (a : ℤ) (t : TensorProduct R A R')
    (k : K.X a) :
    @HomologicalComplex.X ℤ (ModuleCat.{max v uR uA uRp} R') _ _ (ComplexShape.up ℤ)
      (tensorComplex.{uRp, max (max v uR) uA uRp}
          (((ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp}
          (algebraMap R R')).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
        (algebraComplex.{max v uR} (Algebra.TensorProduct.includeRight : R' →ₐ[R] TensorProduct R
            A R').toRingHom)) a :=
  (HomologicalComplex.singleRightι
      (CochainComplex.Tor.moduleTensorBifunctor.{uRp, max (max v uR) uRp (max uA uRp)} R')
      (((ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp} (algebraMap R R')).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K)
          (algebraModule.{max v uR} (Algebra.TensorProduct.includeRight : R' →ₐ[R] TensorProduct R
              A R').toRingHom) a).hom
        (bcTmulC.{uR, uRp, max v uR uA uRp} (algebraMap R R') K a 1 k ⊗ₜ[R']
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
            (algebraModule.{max v uR} (Algebra.TensorProduct.includeRight : R' →ₐ[R] TensorProduct R
                A R').toRingHom)).inv.hom
            (ULift.up t : ULift.{max v uR uA uRp} (TensorProduct R A R')))

/-- `chainIdentity_piece₄` with the argument in terms of `resC`. -/
private theorem chainIdentity_piece₄' (K : CochainComplex (ModuleCat.{max v uR uA uRp} R) ℤ) (a : ℤ)
    (t : TensorProduct R A R') (k : K.X a) :
    ((HomologicalComplex.Hom.f (A := (((ModuleCat.restrictScalars.{max v uR uA uRp}
        (Algebra.TensorProduct.includeRight : R' →ₐ[R] TensorProduct R
        A R').toRingHom).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((ModuleCat.extendScalars.{uRp, max uA uRp, max v uR uA uRp}
        (Algebra.TensorProduct.includeRight : R' →ₐ[R] TensorProduct R
        A R').toRingHom).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp}
        (algebraMap R R')).mapHomologicalComplex (ComplexShape.up ℤ)).obj K))))
        (extendRestrictComplexIso.{max v uR}
            (Algebra.TensorProduct.includeRight : R' →ₐ[R] TensorProduct R A R').toRingHom
            (((ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp}
            (algebraMap R R')).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)).hom a)).hom
      (resC.{uRp, max uA uRp, max v uR uA uRp}
          (Algebra.TensorProduct.includeRight : R' →ₐ[R] TensorProduct R A R').toRingHom
        (((ModuleCat.extendScalars.{uRp, max uA uRp, max v uR uA uRp}
          (Algebra.TensorProduct.includeRight : R' →ₐ[R] TensorProduct R
              A R').toRingHom).mapHomologicalComplex (ComplexShape.up ℤ)).obj
              (((ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp}
              (algebraMap R R')).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K)) a
        (bcTmulC.{uRp, max uA uRp, max v uR uA uRp}
            (Algebra.TensorProduct.includeRight : R' →ₐ[R] TensorProduct R A R').toRingHom
            (((ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp}
            (algebraMap R R')).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K) a t
          (bcTmul.{uR, uRp, max v uR uA uRp} (algebraMap R R') 1 k))) =
      tmulBaseChange.{uR, uA, uRp, v} K a t k :=
  chainIdentity_piece₄ K a t k

/-- The value of the base change isomorphism `e` on `tmulBC`. -/
private theorem baseChangeIso_hom_f_tmulBC (P K : CochainComplex (ModuleCat.{max s uR uRp} R) ℤ)
    (e : HomologicalComplex.mapBifunctor
        (((ModuleCat.extendScalars.{uR, uRp, max s uR uRp}
            (algebraMap R R')).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K)
        (((ModuleCat.extendScalars.{uR, uRp, max s uR uRp}
            (algebraMap R R')).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj P)
        (CochainComplex.Tor.moduleTensorBifunctor.{uRp, max s uR uRp} R')
            (ComplexShape.up ℤ) ≅
      ((ModuleCat.extendScalars.{uR, uRp, max s uR uRp} (algebraMap R R')).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj
        (HomologicalComplex.mapBifunctor K P
            (CochainComplex.Tor.moduleTensorBifunctor.{uR, max s uR uRp} R)
          (ComplexShape.up ℤ)))
    (he : ∀ (a b n : ℤ) (hab : (ComplexShape.up ℤ).π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (a, b)
        = n)
      (k : K.X a) (z : P.X b),
      (e.hom.f n).hom ((HomologicalComplex.ιMapBifunctor
          (((ModuleCat.extendScalars.{uR, uRp, max s uR uRp}
              (algebraMap R R')).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj K)
          (((ModuleCat.extendScalars.{uR, uRp, max s uR uRp}
              (algebraMap R R')).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj P)
          (CochainComplex.Tor.moduleTensorBifunctor.{uRp, max s uR uRp} R')
              (ComplexShape.up ℤ) a b
              n hab).hom
        ((bcTmulC.{uR, uRp, max s uR uRp} (algebraMap R R') K a 1 k) ⊗ₜ[R']
          (bcTmulC.{uR, uRp, max s uR uRp} (algebraMap R R') P b 1 z))) =
      bcTmulC.{uR, uRp, max s uR uRp} (algebraMap R R')
        (HomologicalComplex.mapBifunctor K P
            (CochainComplex.Tor.moduleTensorBifunctor.{uR, max s uR uRp} R)
          (ComplexShape.up ℤ)) n 1
        ((HomologicalComplex.ιMapBifunctor K P
            (CochainComplex.Tor.moduleTensorBifunctor.{uR, max s uR uRp} R)
          (ComplexShape.up ℤ) a b n hab).hom (k ⊗ₜ[R] z)))
    (a b n : ℤ) (hab : (ComplexShape.up ℤ).π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (a, b) = n)
    (k : K.X a) (z : P.X b) :
    (e.hom.f n).hom ((HomologicalComplex.ιMapBifunctor
        (((ModuleCat.extendScalars.{uR, uRp, max s uR uRp}
        (algebraMap R R')).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
        (((ModuleCat.extendScalars.{uR, uRp, max s uR uRp}
        (algebraMap R R')).mapHomologicalComplex (ComplexShape.up ℤ)).obj P)
        (CochainComplex.Tor.moduleTensorBifunctor.{uRp, max s uR uRp} R')
        (ComplexShape.up ℤ) a b n hab).hom (tmulBC.{uR, uRp, s} K P a b k z)) =
      bcTmulC.{uR, uRp, max s uR uRp} (algebraMap R R')
        (HomologicalComplex.mapBifunctor K P
            (CochainComplex.Tor.moduleTensorBifunctor.{uR, max s uR uRp} R)
            (ComplexShape.up ℤ)) n 1
        ((HomologicalComplex.ιMapBifunctor K P
            (CochainComplex.Tor.moduleTensorBifunctor.{uR, max s uR uRp} R)
            (ComplexShape.up ℤ) a b n hab).hom (k ⊗ₜ[R] z)) :=
  he a b n hab k z

/-- The right side of `chainIdentity` on `tmulBC`, in degree `0` of `P`. -/
private theorem chainIdentity_rhs_tmulBC
    (K : CochainComplex (ModuleCat.{max v uR uA uRp} R) ℤ) (a : ℤ)
    (hab : (ComplexShape.up ℤ).π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (a, 0) = a)
    (k : K.X a) (z : P.X 0) :
    (HomologicalComplex.ιMapBifunctor (((ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp}
        (algebraMap R R')).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
        (((ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp}
        (algebraMap R R')).mapHomologicalComplex (ComplexShape.up ℤ)).obj P)
        (CochainComplex.Tor.moduleTensorBifunctor.{uRp, max (max v uR) uRp (max uA uRp)} R')
            (ComplexShape.up ℤ) a 0 a hab ≫
        (HomologicalComplex.mapBifunctorMap (𝟙 _)
          (baseChangeResolution.{uR, uA, uRp, v} baseChangeR comparisonR baseChangeA comparisonA
              P p)
          (CochainComplex.Tor.moduleTensorBifunctor.{uRp, max (max v uR) uRp (max uA uRp)} R')
              (ComplexShape.up ℤ)).f a).hom
              (tmulBC.{uR, uRp, max v uA} K P a 0 k z) =
      tmulBaseChange.{uR, uA, uRp, v} K a (algebraMap A (TensorProduct R A R')
          ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
          (algebraModule.{max v uRp} (algebraMap R A))).hom.hom ((p.f 0).hom z)).down) k :=
  chainIdentity_rhs baseChangeR comparisonR baseChangeA comparisonA P p K a hab k z

/-- The value of a morphism of complexes of `R'`-modules on an element of degree `n`. -/
private def evalB {X Y : HomologicalComplex (ModuleCat.{s} R') (ComplexShape.up ℤ)}
    (φ : X ⟶ Y) (n : ℤ) (x : X.X n) : Y.X n :=
  (φ.f n).hom x

/-- A composite of five morphisms from the tensor product of the base changes of `K` and `P` is
equal to `ψ` if both agree on the elements `tmulBC`. -/
private theorem comp₅_hom_ext_evalB (K P : CochainComplex (ModuleCat.{max s uR uRp} R) ℤ)
    {X₂ X₃ X₄ X₅ Z : HomologicalComplex (ModuleCat.{max s uR uRp} R') (ComplexShape.up ℤ)}
    (φ₁ : HomologicalComplex.mapBifunctor
        (((ModuleCat.extendScalars.{uR, uRp, max s uR uRp}
        (algebraMap R R')).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
        (((ModuleCat.extendScalars.{uR, uRp, max s uR uRp}
        (algebraMap R R')).mapHomologicalComplex (ComplexShape.up ℤ)).obj P)
        (CochainComplex.Tor.moduleTensorBifunctor.{uRp, max s uR uRp} R')
      (ComplexShape.up ℤ) ⟶ X₂) (φ₂ : X₂ ⟶ X₃) (φ₃ : X₃ ⟶ X₄) (φ₄ : X₄ ⟶ X₅) (φ₅ : X₅ ⟶ Z)
    (ψ : HomologicalComplex.mapBifunctor
        (((ModuleCat.extendScalars.{uR, uRp, max s uR uRp}
        (algebraMap R R')).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
        (((ModuleCat.extendScalars.{uR, uRp, max s uR uRp}
        (algebraMap R R')).mapHomologicalComplex (ComplexShape.up ℤ)).obj P)
        (CochainComplex.Tor.moduleTensorBifunctor.{uRp, max s uR uRp} R')
      (ComplexShape.up ℤ) ⟶ Z)
    (h : ∀ (a b n : ℤ) (hab : (ComplexShape.up ℤ).π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (a, b)
        = n)
      (k : K.X a) (z : P.X b),
      evalB.{uRp, max s uR uRp} φ₅ n (evalB.{uRp, max s uR uRp} φ₄ n
          (evalB.{uRp, max s uR uRp} φ₃ n (evalB.{uRp, max s uR uRp} φ₂ n
          (evalB.{uRp, max s uR uRp} φ₁ n
        ((HomologicalComplex.ιMapBifunctor
            (((ModuleCat.extendScalars.{uR, uRp, max s uR uRp}
            (algebraMap R R')).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
            (((ModuleCat.extendScalars.{uR, uRp, max s uR uRp}
            (algebraMap R R')).mapHomologicalComplex (ComplexShape.up ℤ)).obj P)
            (CochainComplex.Tor.moduleTensorBifunctor.{uRp, max s uR uRp} R')
          (ComplexShape.up ℤ) a b n hab).hom (tmulBC.{uR, uRp, s} K P a b k z)))))) =
      evalB.{uRp, max s uR uRp} ψ n ((HomologicalComplex.ιMapBifunctor
          (((ModuleCat.extendScalars.{uR, uRp, max s uR uRp}
          (algebraMap R R')).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
          (((ModuleCat.extendScalars.{uR, uRp, max s uR uRp}
          (algebraMap R R')).mapHomologicalComplex (ComplexShape.up ℤ)).obj P)
          (CochainComplex.Tor.moduleTensorBifunctor.{uRp, max s uR uRp} R')
          (ComplexShape.up ℤ) a b n hab).hom (tmulBC.{uR, uRp, s} K P a b k z))) :
    φ₁ ≫ φ₂ ≫ φ₃ ≫ φ₄ ≫ φ₅ = ψ := by
  ext n : 1
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro a b hab
  exact extendScalars_tensor_hom_ext_tmulBC.{uR, uRp, s} K P a b _ _
    fun k z ↦ h a b n hab k z

/-- `chainIdentity_piece₁'` in terms of `evalB`. -/
private theorem chainIdentity_evalB_piece₁
    (K : CochainComplex (ModuleCat.{max v uR uA uRp} R) ℤ) (a : ℤ)
    (hab : (ComplexShape.up ℤ).π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (a, 0) = a)
    (k : K.X a) (z : P.X 0) : evalB.{uRp, max v uR uA uRp}
        (((ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp}
        (algebraMap R R')).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (HomologicalComplex.mapBifunctorMap (𝟙 K) p
            (CochainComplex.Tor.moduleTensorBifunctor.{uR, max (max v uRp) uR uA} R)
        (ComplexShape.up ℤ) ≫ (extendRestrictComplexIso.{max v uRp} (algebraMap R A) K).inv)) a
        (bcTmulC.{uR, uRp, max v uR uA uRp} (algebraMap R R')
        (HomologicalComplex.mapBifunctor K P
            (CochainComplex.Tor.moduleTensorBifunctor.{uR, max (max v uRp) uR uA} R)
        (ComplexShape.up ℤ)) a 1 ((HomologicalComplex.ιMapBifunctor K P
        (CochainComplex.Tor.moduleTensorBifunctor.{uR, max (max v uRp) uR uA} R) (ComplexShape.up ℤ)
            a 0 a hab).hom
        (k ⊗ₜ[R] z))) = (bcTmulC.{uR, uRp, max v uR uA uRp} (algebraMap R R')
        (((ModuleCat.restrictScalars.{max v uR uA uRp} (algebraMap R A)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (((ModuleCat.extendScalars.{uR, uA, max v uR uA uRp}
        (algebraMap R A)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) a 1
        (resC.{uR, uA, max v uR uA uRp} (algebraMap R A)
        (((ModuleCat.extendScalars.{uR, uA, max v uR uA uRp} (algebraMap R A)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K) a (bcTmul.{uR, uA, max v uR uA uRp} (algebraMap R A)
        ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
        (algebraModule.{max v uRp} (algebraMap R A))).hom.hom ((p.f 0).hom z)).down k))) :=
  chainIdentity_piece₁' P p K a hab k z

/-- `chainIdentity_piece₂'` in terms of `evalB`. -/
private theorem chainIdentity_evalB_piece₂
    (K : CochainComplex (ModuleCat.{max v uR uA uRp} R) ℤ) (a : ℤ)
    (k : K.X a) (z : P.X 0) : evalB.{uRp, max v uR uA uRp}
        (chainBaseChangeComparison.{uR, uA, uRp, v} baseChangeR comparisonR baseChangeA comparisonA
        (((ModuleCat.extendScalars.{uR, uA, max v uR uA uRp} (algebraMap R A)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K)) a (bcTmulC.{uR, uRp, max v uR uA uRp} (algebraMap R R')
        (((ModuleCat.restrictScalars.{max v uR uA uRp} (algebraMap R A)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (((ModuleCat.extendScalars.{uR, uA, max v uR uA uRp}
        (algebraMap R A)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) a 1
        (resC.{uR, uA, max v uR uA uRp} (algebraMap R A)
        (((ModuleCat.extendScalars.{uR, uA, max v uR uA uRp} (algebraMap R A)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K) a (bcTmul.{uR, uA, max v uR uA uRp} (algebraMap R A)
        ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
        (algebraModule.{max v uRp} (algebraMap R A))).hom.hom ((p.f 0).hom z)).down k))) =
        (resC.{uRp, max uA uRp, max v uR uA uRp}
        (Algebra.TensorProduct.includeRight : R' →ₐ[R] TensorProduct R A R').toRingHom
        (((ModuleCat.extendScalars.{uA, max uA uRp, max v uR uA uRp}
        (algebraMap A (TensorProduct R A R'))).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((ModuleCat.extendScalars.{uR, uA, max v uR uA uRp} (algebraMap R A)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K)) a (bcTmulC.{uA, max uA uRp, max v uR uA uRp}
        (algebraMap A (TensorProduct R A R'))
        (((ModuleCat.extendScalars.{uR, uA, max v uR uA uRp} (algebraMap R A)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K) a 1 (bcTmul.{uR, uA, max v uR uA uRp} (algebraMap R A)
        ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
        (algebraModule.{max v uRp} (algebraMap R A))).hom.hom ((p.f 0).hom z)).down k))) :=
  chainIdentity_piece₂' baseChangeR comparisonR baseChangeA comparisonA K a
      ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
      (algebraModule.{max v uRp} (algebraMap R A))).hom.hom ((p.f 0).hom z)).down k

/-- `chainIdentity_piece₃'` in terms of `evalB`. -/
private theorem chainIdentity_evalB_piece₃
    (K : CochainComplex (ModuleCat.{max v uR uA uRp} R) ℤ) (a : ℤ)
    (k : K.X a) (z : P.X 0) : evalB.{uRp, max v uR uA uRp}
        (((ModuleCat.restrictScalars.{max v uR uA uRp}
        (Algebra.TensorProduct.includeRight : R' →ₐ[R] TensorProduct R
        A R').toRingHom).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (chainExtendScalarsSwap.{uR, uA, uRp, v} K)) a
        (resC.{uRp, max uA uRp, max v uR uA uRp}
        (Algebra.TensorProduct.includeRight : R' →ₐ[R] TensorProduct R A R').toRingHom
        (((ModuleCat.extendScalars.{uA, max uA uRp, max v uR uA uRp}
        (algebraMap A (TensorProduct R A R'))).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((ModuleCat.extendScalars.{uR, uA, max v uR uA uRp} (algebraMap R A)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K)) a (bcTmulC.{uA, max uA uRp, max v uR uA uRp}
        (algebraMap A (TensorProduct R A R'))
        (((ModuleCat.extendScalars.{uR, uA, max v uR uA uRp} (algebraMap R A)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K) a 1 (bcTmul.{uR, uA, max v uR uA uRp} (algebraMap R A)
        ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
        (algebraModule.{max v uRp} (algebraMap R A))).hom.hom ((p.f 0).hom z)).down k))) =
        (resC.{uRp, max uA uRp, max v uR uA uRp}
        (Algebra.TensorProduct.includeRight : R' →ₐ[R] TensorProduct R A R').toRingHom
        (((ModuleCat.extendScalars.{uRp, max uA uRp, max v uR uA uRp}
        (Algebra.TensorProduct.includeRight : R' →ₐ[R] TensorProduct R
        A R').toRingHom).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp}
        (algebraMap R R')).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) a
        (bcTmulC.{uRp, max uA uRp, max v uR uA uRp}
        (Algebra.TensorProduct.includeRight : R' →ₐ[R] TensorProduct R A R').toRingHom
        (((ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp}
        (algebraMap R R')).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) a
        (algebraMap A (TensorProduct R A R')
        ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
        (algebraModule.{max v uRp} (algebraMap R A))).hom.hom ((p.f 0).hom z)).down)
        (bcTmul.{uR, uRp, max v uR uA uRp} (algebraMap R R') 1 k))) :=
  chainIdentity_piece₃' K a ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
      (algebraModule.{max v uRp} (algebraMap R A))).hom.hom ((p.f 0).hom z)).down k

/-- `chainIdentity_piece₄'` in terms of `evalB`. -/
private theorem chainIdentity_evalB_piece₄
    (K : CochainComplex (ModuleCat.{max v uR uA uRp} R) ℤ) (a : ℤ)
    (k : K.X a) (z : P.X 0) : evalB.{uRp, max v uR uA uRp}
        (extendRestrictComplexIso.{max v uR}
        (Algebra.TensorProduct.includeRight : R' →ₐ[R] TensorProduct R A R').toRingHom
        (((ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp}
        (algebraMap R R')).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)).hom a
        (resC.{uRp, max uA uRp, max v uR uA uRp}
        (Algebra.TensorProduct.includeRight : R' →ₐ[R] TensorProduct R A R').toRingHom
        (((ModuleCat.extendScalars.{uRp, max uA uRp, max v uR uA uRp}
        (Algebra.TensorProduct.includeRight : R' →ₐ[R] TensorProduct R
        A R').toRingHom).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp}
        (algebraMap R R')).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) a
        (bcTmulC.{uRp, max uA uRp, max v uR uA uRp}
        (Algebra.TensorProduct.includeRight : R' →ₐ[R] TensorProduct R A R').toRingHom
        (((ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp}
        (algebraMap R R')).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) a
        (algebraMap A (TensorProduct R A R')
        ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
        (algebraModule.{max v uRp} (algebraMap R A))).hom.hom ((p.f 0).hom z)).down)
        (bcTmul.{uR, uRp, max v uR uA uRp} (algebraMap R R') 1 k))) =
        (tmulBaseChange.{uR, uA, uRp, v} K a (algebraMap A (TensorProduct R A R')
        ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
        (algebraModule.{max v uRp} (algebraMap R A))).hom.hom ((p.f 0).hom z)).down) k) :=
  chainIdentity_piece₄' K a (algebraMap A (TensorProduct R A R')
      ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
      (algebraModule.{max v uRp} (algebraMap R A))).hom.hom ((p.f 0).hom z)).down) k

/-- `chainIdentity_rhs_tmulBC` in terms of `evalB`. -/
private theorem chainIdentity_evalB_rhs
    (K : CochainComplex (ModuleCat.{max v uR uA uRp} R) ℤ) (a : ℤ)
    (hab : (ComplexShape.up ℤ).π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (a, 0) = a)
    (k : K.X a) (z : P.X 0) : evalB.{uRp, max v uR uA uRp}
        (HomologicalComplex.mapBifunctorMap (𝟙 _)
        (baseChangeResolution.{uR, uA, uRp, v} baseChangeR comparisonR baseChangeA comparisonA P p)
        (CochainComplex.Tor.moduleTensorBifunctor.{uRp, max (max v uR) uRp (max uA uRp)} R')
            (ComplexShape.up ℤ)) a
        ((HomologicalComplex.ιMapBifunctor
        (((ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp}
        (algebraMap R R')).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
        (((ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp}
        (algebraMap R R')).mapHomologicalComplex (ComplexShape.up ℤ)).obj P)
        (CochainComplex.Tor.moduleTensorBifunctor.{uRp, max (max v uR) uRp (max uA uRp)} R')
            (ComplexShape.up ℤ) a 0 a hab).hom
        (tmulBC.{uR, uRp, max v uA} K P a 0 k z)) =
        (tmulBaseChange.{uR, uA, uRp, v} K a (algebraMap A (TensorProduct R A R')
        ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
        (algebraModule.{max v uRp} (algebraMap R A))).hom.hom ((p.f 0).hom z)).down) k) :=
  chainIdentity_rhs_tmulBC baseChangeR comparisonR baseChangeA comparisonA P p K a hab k z

/-- The value of a morphism on zero is zero. -/
private theorem evalB_zero {X Y : HomologicalComplex (ModuleCat.{s} R') (ComplexShape.up ℤ)}
    (φ : X ⟶ Y) (n : ℤ) : evalB.{uRp, s} φ n 0 = 0 :=
  map_zero _

/-- If `φ₂` maps `x` to zero, then so does its composite with three further morphisms. -/
private theorem evalB₃_zero {X₃ X₄ X₅ Z : HomologicalComplex (ModuleCat.{s} R')
    (ComplexShape.up ℤ)} {X₂ : HomologicalComplex (ModuleCat.{s} R')
    (ComplexShape.up ℤ)} (φ₂ : X₂ ⟶ X₃) (φ₃ : X₃ ⟶ X₄)
    (φ₄ : X₄ ⟶ X₅) (φ₅ : X₅ ⟶ Z) (n : ℤ) (x : X₂.X n) (hx : evalB.{uRp, s} φ₂ n x = 0) :
    evalB.{uRp, s} φ₅ n (evalB.{uRp, s} φ₄ n (evalB.{uRp, s} φ₃ n
      (evalB.{uRp, s} φ₂ n x))) = 0 := by
  rw [hx, evalB_zero, evalB_zero, evalB_zero]

/-- If `x = x'` and `φ` maps `x'` to `y`, then `φ` maps `x` to `y`. -/
private theorem evalB_eq_trans {X Y : HomologicalComplex (ModuleCat.{s} R')
    (ComplexShape.up ℤ)} {n : ℤ} {x x' : X.X n} {y : Y.X n} (φ : X ⟶ Y) (h : x = x')
    (h' : evalB.{uRp, s} φ n x' = y) : evalB.{uRp, s} φ n x = y :=
  h ▸ h'

/-- `t ⊗ 0 = 0`. -/
private theorem bcTmulC_zero {S : Type uR} {T : Type uA} [CommRing S] [CommRing T] (f : S →+* T)
    (X : CochainComplex (ModuleCat.{v} S) ℤ) (i : ℤ) (t : T) :
    bcTmulC.{uR, uA, v} f X i t 0 = 0 :=
  TensorProduct.tmul_zero _ _

/-- `baseChangeIso_hom_f_tmulBC` in terms of `evalB`. -/
private theorem chainIdentity_evalB_tensor (P K : CochainComplex (ModuleCat.{max s uR uRp} R) ℤ)
    (e : HomologicalComplex.mapBifunctor
        (((ModuleCat.extendScalars.{uR, uRp, max s uR uRp}
            (algebraMap R R')).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K)
        (((ModuleCat.extendScalars.{uR, uRp, max s uR uRp}
            (algebraMap R R')).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj P)
        (CochainComplex.Tor.moduleTensorBifunctor.{uRp, max s uR uRp} R')
            (ComplexShape.up ℤ) ≅
      ((ModuleCat.extendScalars.{uR, uRp, max s uR uRp} (algebraMap R R')).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj
        (HomologicalComplex.mapBifunctor K P
            (CochainComplex.Tor.moduleTensorBifunctor.{uR, max s uR uRp} R)
          (ComplexShape.up ℤ)))
    (he : ∀ (a b n : ℤ) (hab : (ComplexShape.up ℤ).π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (a, b)
        = n)
      (k : K.X a) (z : P.X b),
      (e.hom.f n).hom ((HomologicalComplex.ιMapBifunctor
          (((ModuleCat.extendScalars.{uR, uRp, max s uR uRp}
              (algebraMap R R')).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj K)
          (((ModuleCat.extendScalars.{uR, uRp, max s uR uRp}
              (algebraMap R R')).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj P)
          (CochainComplex.Tor.moduleTensorBifunctor.{uRp, max s uR uRp} R')
              (ComplexShape.up ℤ) a b
              n hab).hom
        ((bcTmulC.{uR, uRp, max s uR uRp} (algebraMap R R') K a 1 k) ⊗ₜ[R']
          (bcTmulC.{uR, uRp, max s uR uRp} (algebraMap R R') P b 1 z))) =
      bcTmulC.{uR, uRp, max s uR uRp} (algebraMap R R')
        (HomologicalComplex.mapBifunctor K P
            (CochainComplex.Tor.moduleTensorBifunctor.{uR, max s uR uRp} R)
          (ComplexShape.up ℤ)) n 1
        ((HomologicalComplex.ιMapBifunctor K P
            (CochainComplex.Tor.moduleTensorBifunctor.{uR, max s uR uRp} R)
          (ComplexShape.up ℤ) a b n hab).hom (k ⊗ₜ[R] z)))
    (a b n : ℤ) (hab : (ComplexShape.up ℤ).π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (a, b) = n)
    (k : K.X a) (z : P.X b) :
    evalB.{uRp, max s uR uRp} e.hom n ((HomologicalComplex.ιMapBifunctor
        (((ModuleCat.extendScalars.{uR, uRp, max s uR uRp}
        (algebraMap R R')).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
        (((ModuleCat.extendScalars.{uR, uRp, max s uR uRp}
        (algebraMap R R')).mapHomologicalComplex (ComplexShape.up ℤ)).obj P)
        (CochainComplex.Tor.moduleTensorBifunctor.{uRp, max s uR uRp} R')
            (ComplexShape.up ℤ) a b n hab).hom
        (tmulBC.{uR, uRp, s} K P a b k z)) =
        (bcTmulC.{uR, uRp, max s uR uRp} (algebraMap R R')
        (HomologicalComplex.mapBifunctor K P
            (CochainComplex.Tor.moduleTensorBifunctor.{uR, max s uR uRp} R)
        (ComplexShape.up ℤ)) n 1 ((HomologicalComplex.ιMapBifunctor K P
        (CochainComplex.Tor.moduleTensorBifunctor.{uR, max s uR uRp} R) (ComplexShape.up ℤ)
            a b n hab).hom
        (k ⊗ₜ[R] z))) :=
  baseChangeIso_hom_f_tmulBC P K e he a b n hab k z

/-- The second morphism of `chainIdentity` maps `1 ⊗ (k ⊗ z)` to zero if `z` has degree `b ≠ 0`. -/
private theorem chainIdentity_evalB_piece₁_of_ne_zero
    (K : CochainComplex (ModuleCat.{max v uR uA uRp} R) ℤ)
    (a b n : ℤ)
    (hab : (ComplexShape.up ℤ).π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (a, b) = n)
    (hb : b ≠ 0) (k : K.X a) (z : P.X b) : evalB.{uRp, max v uR uA uRp}
        (((ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp}
        (algebraMap R R')).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (HomologicalComplex.mapBifunctorMap (𝟙 K) p
            (CochainComplex.Tor.moduleTensorBifunctor.{uR, max (max v uRp) uR uA} R)
        (ComplexShape.up ℤ) ≫ (extendRestrictComplexIso.{max v uRp} (algebraMap R A) K).inv)) n
        (bcTmulC.{uR, uRp, max v uR uA uRp} (algebraMap R R')
        (HomologicalComplex.mapBifunctor K P
            (CochainComplex.Tor.moduleTensorBifunctor.{uR, max (max v uRp) uR uA} R)
        (ComplexShape.up ℤ)) n 1 ((HomologicalComplex.ιMapBifunctor K P
        (CochainComplex.Tor.moduleTensorBifunctor.{uR, max (max v uRp) uR uA} R) (ComplexShape.up ℤ)
            a b n hab).hom
        (k ⊗ₜ[R] z))) = 0 := by
  have h0 := mapBifunctorMap_f_ι_tmul_eq_zero_of_single.{uR, max (max v uRp) uR uA} K p a b n hab hb
      k z
  have h1 : ((((extendRestrictComplexIso.{max v uRp} (algebraMap R A) K).inv).f n).hom
      (((HomologicalComplex.mapBifunctorMap (𝟙 K) p
          (CochainComplex.Tor.moduleTensorBifunctor.{uR, max (max v uRp) uR uA} R)
          (ComplexShape.up ℤ)).f n).hom
        ((HomologicalComplex.ιMapBifunctor K P
            (CochainComplex.Tor.moduleTensorBifunctor.{uR, max (max v uRp) uR uA} R)
            (ComplexShape.up ℤ) a b n hab).hom
          (k ⊗ₜ[R] z)))) = 0 := by
    rw [h0, map_zero]
  exact (congrArg (bcTmulC.{uR, uRp, max v uR uA uRp} (algebraMap R R') _ n 1) h1).trans
      (bcTmulC_zero _ _ n 1)

/-- The right side of `chainIdentity` maps `tmulBC` to zero if `z` has degree `b ≠ 0`. -/
private theorem chainIdentity_evalB_rhs_of_ne_zero
    (K : CochainComplex (ModuleCat.{max v uR uA uRp} R) ℤ)
    (a b n : ℤ)
    (hab : (ComplexShape.up ℤ).π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (a, b) = n)
    (hb : b ≠ 0) (k : K.X a) (z : P.X b) : evalB.{uRp, max v uR uA uRp}
        (HomologicalComplex.mapBifunctorMap (𝟙 _)
        (baseChangeResolution.{uR, uA, uRp, v} baseChangeR comparisonR baseChangeA comparisonA P p)
        (CochainComplex.Tor.moduleTensorBifunctor.{uRp, max (max v uR) uRp (max uA uRp)} R')
            (ComplexShape.up ℤ)) n
        ((HomologicalComplex.ιMapBifunctor
        (((ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp}
        (algebraMap R R')).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
        (((ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp}
        (algebraMap R R')).mapHomologicalComplex (ComplexShape.up ℤ)).obj P)
        (CochainComplex.Tor.moduleTensorBifunctor.{uRp, max (max v uR) uRp (max uA uRp)} R')
            (ComplexShape.up ℤ) a b n hab).hom
        (tmulBC.{uR, uRp, max v uA} K P a b k z)) = 0 :=
  mapBifunctorMap_f_ι_tmul_eq_zero_of_single.{uRp, max (max v uR) uRp (max uA uRp)}
      (((ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp} (algebraMap R R')).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K)
    (baseChangeResolution.{uR, uA, uRp, v} baseChangeR comparisonR baseChangeA comparisonA P p)
    a b n hab hb _ _

/-- `chainIdentity` for an isomorphism that maps `(1 ⊗ k) ⊗ (1 ⊗ z)` to `1 ⊗ (k ⊗ z)`. -/
private theorem chainIdentity_aux (K : CochainComplex (ModuleCat.{max v uR uA uRp} R) ℤ)
    (e : HomologicalComplex.mapBifunctor
        (((ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp}
            (algebraMap R R')).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K)
        (((ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp}
            (algebraMap R R')).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj P)
        (CochainComplex.Tor.moduleTensorBifunctor.{uRp, max (max v uR) uRp (max uA uRp)} R')
            (ComplexShape.up ℤ) ≅
      ((ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp} (algebraMap R R')).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj
        (HomologicalComplex.mapBifunctor K P
            (CochainComplex.Tor.moduleTensorBifunctor.{uR, max (max v uRp) uR uA} R)
          (ComplexShape.up ℤ)))
    (he : ∀ (a b n : ℤ) (hab : (ComplexShape.up ℤ).π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (a, b)
        = n)
      (k : K.X a) (z : P.X b),
      (e.hom.f n).hom ((HomologicalComplex.ιMapBifunctor
          (((ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp}
              (algebraMap R R')).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj K)
          (((ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp}
              (algebraMap R R')).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj P)
          (CochainComplex.Tor.moduleTensorBifunctor.{uRp, max (max v uR) uRp (max uA uRp)} R')
              (ComplexShape.up ℤ) a b
              n hab).hom
        ((bcTmulC.{uR, uRp, max v uR uA uRp} (algebraMap R R') K a 1 k) ⊗ₜ[R']
          (bcTmulC.{uR, uRp, max v uR uA uRp} (algebraMap R R') P b 1 z))) =
      bcTmulC.{uR, uRp, max v uR uA uRp} (algebraMap R R')
        (HomologicalComplex.mapBifunctor K P
            (CochainComplex.Tor.moduleTensorBifunctor.{uR, max (max v uRp) uR uA} R)
          (ComplexShape.up ℤ)) n 1
        ((HomologicalComplex.ιMapBifunctor K P
            (CochainComplex.Tor.moduleTensorBifunctor.{uR, max (max v uRp) uR uA} R)
          (ComplexShape.up ℤ) a b n hab).hom (k ⊗ₜ[R] z))) :
    e.hom ≫
      ((ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp} (algebraMap R R')).mapHomologicalComplex
          (ComplexShape.up ℤ)).map
        (HomologicalComplex.mapBifunctorMap (𝟙 K) p
            (CochainComplex.Tor.moduleTensorBifunctor.{uR, max (max v uRp) uR uA} R)
          (ComplexShape.up ℤ) ≫ (extendRestrictComplexIso.{max v uRp} (algebraMap R A) K).inv) ≫
      chainBaseChangeComparison.{uR, uA, uRp, v} baseChangeR comparisonR baseChangeA comparisonA
        (((ModuleCat.extendScalars.{uR, uA, max v uR uA uRp} (algebraMap R A)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K) ≫
      ((ModuleCat.restrictScalars.{max v uR uA uRp}
          (Algebra.TensorProduct.includeRight :
            R' →ₐ[R] TensorProduct R A R').toRingHom).mapHomologicalComplex
          (ComplexShape.up ℤ)).map (chainExtendScalarsSwap.{uR, uA, uRp, v} K) ≫
      (extendRestrictComplexIso.{max v uR}
        (Algebra.TensorProduct.includeRight : R' →ₐ[R] TensorProduct R A R').toRingHom
        (((ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp}
          (algebraMap R R')).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)).hom =
    HomologicalComplex.mapBifunctorMap (𝟙 _)
      (baseChangeResolution.{uR, uA, uRp, v} baseChangeR comparisonR baseChangeA comparisonA P p)
      (CochainComplex.Tor.moduleTensorBifunctor.{uRp, max (max v uR) uRp (max uA uRp)} R')
          (ComplexShape.up ℤ) := by
  refine comp₅_hom_ext_evalB.{uR, uRp, max v uA} K P _ _ _ _ _ _ fun a b n hab k z ↦ ?_
  by_cases hb : b = 0
  swap
  · have h₂ := chainIdentity_evalB_tensor.{uR, uRp, max v uA} P K e he a b n hab k z
    have h₃ := chainIdentity_evalB_piece₁_of_ne_zero.{uR, uA, uRp, v} (R' := R') P p K a b n hab hb
        k z
    exact (evalB₃_zero _ _ _ _ n _ (evalB_eq_trans _ h₂ h₃)).trans
      (chainIdentity_evalB_rhs_of_ne_zero.{uR, uA, uRp, v} baseChangeR comparisonR baseChangeA
          comparisonA P p K a b n hab hb k z).symm
  subst hb
  obtain rfl : a = n := by
    rw [← hab]
    exact (add_zero a).symm
  -- the element `1 ⊗ (k ⊗ z)` after the tensor base-change isomorphism
  have h₂ := chainIdentity_evalB_tensor.{uR, uRp, max v uA} P K e he a 0 a hab k z
  have h₃ := chainIdentity_evalB_piece₁.{uR, uA, uRp, v} (R' := R') P p K a hab k z
  have h₄ := chainIdentity_evalB_piece₂.{uR, uA, uRp, v} baseChangeR comparisonR baseChangeA
      comparisonA P p K a k z
  have h₅ := chainIdentity_evalB_piece₃.{uR, uA, uRp, v} (R' := R') P p K a k z
  have h₆ := chainIdentity_evalB_piece₄.{uR, uA, uRp, v} (R' := R') P p K a k z
  have hr := chainIdentity_evalB_rhs.{uR, uA, uRp, v} baseChangeR comparisonR baseChangeA
      comparisonA P p K a hab k z
  exact (evalB_eq_trans _ (evalB_eq_trans _ (evalB_eq_trans _ (evalB_eq_trans _ h₂ h₃) h₄) h₅)
    h₆).trans hr.symm

/-- The base change to `R'` of `K ⊗_R P ⟶ K ⊗_R A`, composed with the base change isomorphism of the
tensor product, the projection formula over `R`, the comparison
`RingTheory.TorIndependence.derivedBaseChangeComparison` ([Stacks, Tag 0661]), the isomorphism of
the iterated extensions of scalars and the projection formula over `R'`, is the morphism that
`baseChangeResolution` induces on tensor products. -/
theorem chainIdentity (K : CochainComplex (ModuleCat.{max v uR uA uRp} R) ℤ)
    (e : tensorComplex.{uRp, max uR (max v uA)}
        ((extensionOfScalarsCochain.{uR, uRp, max v uA} (algebraMap R R')).obj K)
        ((extensionOfScalarsCochain.{uR, uRp, max v uA} (algebraMap R R')).obj P) ≅
      (extensionOfScalarsCochain.{uR, uRp, max v uA} (algebraMap R R')).obj
        (tensorComplex.{uR, max uRp (max v uA)} K P))
    (he : IsTensorBaseChangeIso.{uR, uRp, max v uA} (algebraMap R R') K P e) :
    e.hom ≫
      ((ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp} (algebraMap R R')).mapHomologicalComplex
          (ComplexShape.up ℤ)).map
        (HomologicalComplex.mapBifunctorMap (𝟙 K) p
            (CochainComplex.Tor.moduleTensorBifunctor.{uR, max v uR uA uRp} R)
          (ComplexShape.up ℤ) ≫ (extendRestrictComplexIso.{max v uRp} (algebraMap R A) K).inv) ≫
      (NatTrans.mapHomologicalComplex
        (RingTheory.TorIndependence.derivedBaseChangeComparison
          (algebraMap R A) (algebraMap R R')
          (algebraMap A (TensorProduct R A R')) (algebraMap R' (TensorProduct R A R'))
          ((IsScalarTower.algebraMap_eq R A (TensorProduct R A R')).symm.trans
            (IsScalarTower.algebraMap_eq R R' (TensorProduct R A R')))
          baseChangeR baseChangeA comparisonR comparisonA).1
        (ComplexShape.up ℤ)).app
        (((ModuleCat.extendScalars.{uR, uA, max v uR uA uRp} (algebraMap R A)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K) ≫
      ((ModuleCat.restrictScalars.{max v uR uA uRp}
          (Algebra.TensorProduct.includeRight :
            R' →ₐ[R] TensorProduct R A R').toRingHom).mapHomologicalComplex
          (ComplexShape.up ℤ)).map
        ((NatTrans.mapHomologicalComplex
            (RingTheory.TorIndependence.extendScalarsCompInvOfEq.{uR, uA, max uA uRp, max v uRp}
                (algebraMap R A)
              (algebraMap A (TensorProduct R A R')) (algebraMap R (TensorProduct R A R'))
              algebraMap_tensorProduct_comp_left) (ComplexShape.up ℤ)).app K ≫
          ((NatIso.mapHomologicalComplex
            (extendScalarsCompIsoOfEq.{uR, uRp, max uA uRp, max v uA} (algebraMap R R')
              (Algebra.TensorProduct.includeRight :
                R' →ₐ[R] TensorProduct R A R').toRingHom
              (algebraMap R (TensorProduct R A R')) algebraMap_tensorProduct_comp_right)
            (ComplexShape.up ℤ)).app K).inv) ≫
      (extendRestrictComplexIso.{max v uR}
        (Algebra.TensorProduct.includeRight : R' →ₐ[R] TensorProduct R A R').toRingHom
        (((ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp}
          (algebraMap R R')).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)).hom =
    HomologicalComplex.mapBifunctorMap (𝟙 _)
      (baseChangeResolution.{uR, uA, uRp, v} baseChangeR comparisonR baseChangeA comparisonA P p)
      (CochainComplex.Tor.moduleTensorBifunctor.{uRp, max (max v uR) uRp (max uA uRp)} R')
          (ComplexShape.up ℤ) := by
  rw [← chainExtendScalarsSwap_eq.{uR, uA, uRp, v} (R' := R') K]
  have hT : (NatTrans.mapHomologicalComplex
        (RingTheory.TorIndependence.derivedBaseChangeComparison
          (algebraMap R A) (algebraMap R R')
          (algebraMap A (TensorProduct R A R')) (algebraMap R' (TensorProduct R A R'))
          ((IsScalarTower.algebraMap_eq R A (TensorProduct R A R')).symm.trans
            (IsScalarTower.algebraMap_eq R R' (TensorProduct R A R')))
          baseChangeR baseChangeA comparisonR comparisonA).1
        (ComplexShape.up ℤ)).app
        (((ModuleCat.extendScalars.{uR, uA, max v uR uA uRp} (algebraMap R A)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K) =
      chainBaseChangeComparison.{uR, uA, uRp, v} baseChangeR comparisonR baseChangeA comparisonA
        (((ModuleCat.extendScalars.{uR, uA, max v uR uA uRp} (algebraMap R A)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K) := rfl
  rw [hT]
  have h := chainIdentity_aux.{uR, uA, uRp, v} baseChangeR comparisonR baseChangeA comparisonA P p
  exact h K e fun a b n hab k z ↦
    isTensorBaseChangeIso_apply_bcTmulC.{uR, uRp, max v uA} K P e he a b n hab k z

end Dualizing
