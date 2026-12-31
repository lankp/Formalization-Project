/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/BaseChangeComparison/ComparisonSquareOfProjection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Preliminaries.MoreOnAlgebra.AlgebraActionTensorComparison
public import Preliminaries.MoreOnAlgebra.ComparisonMateDualizing
public import Preliminaries.MoreOnAlgebra.Dualizing.Complexes.Uniqueness
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateDerived
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateUnitSquare
public import Preliminaries.MoreOnAlgebra.TensorBaseChangeBridge
public import Preliminaries.MoreOnAlgebra.TensorBaseChangeIdentification
public import Preliminaries.MoreOnAlgebra.TensorComparisonReduction

/-!
# The base change of derived Hom along a finite algebra, by two projection formulas

Let `R → A` and `R → R'` be homomorphisms of commutative rings with `A` and `R'` Tor independent
over `R`. The base change morphism of `RHom_R(A, K)` to `R'`, read over `R'`, is the base change
morphism of the internal Hom from `A` to `K`. This is a square of morphisms in the derived category
of `R'`-modules. Its sides use projection formulas `(M ⊗ᴸ_R A)|_R ≅ M ⊗ᴸ_R A` along `R → A` and
along `R' → A ⊗_R R'`.

Here the projection formulas are arbitrary isomorphisms `pf` and `pf'`. The square commutes if they
are compatible with the base change of tensor products at every K-flat complex.

## Main definitions

* `Dualizing.algebraActionLeftOf`, `Dualizing.algebraActionRightOf`: the two actions of the base
  change of `A` on a restricted complex.
* `Dualizing.TensorComparisonCompatibilityOf`: the compatibility of `pf` and `pf'` with base change.

## Main results

* `Dualizing.algebraAction_app_eq_of_tensorComparisonCompatibilityOf`: the two actions agree at `W`
  if the compatibility holds at `W|_R`.
* `Dualizing.tensorComparisonCompatibilityOf_of_kFlat`: K-flat complexes are enough.
* `Dualizing.restrictScalars_map_derivedHomBaseChange_app_eq_of_pf`: the square commutes.

## References

* [Stacks Project, Tag 0E2A](https://stacks.math.columbia.edu/tag/0E2A)
* [Stacks Project, Tag 0661](https://stacks.math.columbia.edu/tag/0661)
* [Stacks Project, Tag 0A63](https://stacks.math.columbia.edu/tag/0A63)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits DCAG.DerivedHom
open CochainComplex.DerivedExtensionScalars
open scoped ChangeOfRings

attribute [local instance] HasDerivedCategory.standard

namespace Dualizing

universe uR uA uRp v

attribute [local instance] Algebra.TensorProduct.rightAlgebra
attribute [local instance] extendScalarsAdditiveOfRingHom

/-- The homomorphism `R' → A ⊗_R R'`. -/
local notation "ι[" R ", " A ", " R' "]" =>
  AlgHom.toRingHom (Algebra.TensorProduct.includeRight : R' →ₐ[R] TensorProduct R A R')

variable {R : Type uR} {A : Type uA} {R' : Type uRp} [CommRing R] [CommRing A] [CommRing R']
  [Algebra R A] [Algebra R R']
  (hTor : RingTheory.TorIndependence.TorIndependent R A R')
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
  (Ff : DerivedCategory (ModuleCat.{max v uR uA uRp} R) ⥤
    DerivedCategory (ModuleCat.{max v uR uA uRp} A))
  (alphaf : DerivedCategory.Q ⋙ Ff ⟶
    (ModuleCat.extendScalars.{uR, uA, max v uR uA uRp}
      (algebraMap R A)).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  (Fi : DerivedCategory (ModuleCat.{max v uR uA uRp} R') ⥤
    DerivedCategory (ModuleCat.{max v uR uA uRp} (TensorProduct R A R')))
  (alphai : DerivedCategory.Q ⋙ Fi ⟶
    (ModuleCat.extendScalars.{uRp, max uA uRp, max v uR uA uRp}
      ι[R, A, R']).mapHomologicalComplex
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)

variable [hf : Ff.IsLeftDerivedFunctor alphaf
    (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA uRp} R) (ComplexShape.up ℤ))]
  [hA : baseChangeA.IsLeftDerivedFunctor comparisonA
    (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA uRp} A) (ComplexShape.up ℤ))]
  [hR : baseChangeR.IsLeftDerivedFunctor comparisonR
    (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA uRp} R) (ComplexShape.up ℤ))]
  [hi : Fi.IsLeftDerivedFunctor alphai
    (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA uRp} R') (ComplexShape.up ℤ))]

variable
  (pf : Ff ⋙ (ModuleCat.restrictScalars.{max v uR uA uRp} (algebraMap R A)).mapDerivedCategory ≅
    derivedExtendRestrictScalarsTensorFunctor.{uR, uA, max v uRp} (algebraMap R A))
  (pf' : Fi ⋙ (ModuleCat.restrictScalars.{max v uR uA uRp} ι[R, A, R']).mapDerivedCategory ≅
    derivedExtendRestrictScalarsTensorFunctor.{uRp, max uA uRp, max v uR}
      ι[R, A, R'])

section Transposes

/-- The transpose of the side of the square that passes through the base change of the internal Hom.
-/
theorem homEquiv_sourceIso_comp_derivedHomBaseChange_of_pf
    (K : DerivedCategory (ModuleCat.{max v uR uA uRp} R)) :
    (derivedHomAdjunctionOverRing.{uRp, max v uR uA uRp, max v uR uA uRp + 1} R').homEquiv
        ((ModuleCat.restrictScalars ι[R, A, R']).mapDerivedCategory.obj
          (baseChangeA.obj ((derivedHom.{uR, max v uRp, uA} (algebraMap R A)).obj K)))
        (baseChangeR.obj (derivedAlgebraSingle.{uR, uA, max v uRp} (algebraMap R A)))
        (baseChangeR.obj K)
        (((restrictionBaseChangeIso hTor baseChangeR comparisonR hR baseChangeA
              comparisonA hA).hom.app K ≫
            baseChangeR.map
              ((derivedHomRestrictScalarsInternalHomIso.{uR, uA, max v uRp}
                (algebraMap R A) Ff alphaf pf).hom.app K)) ≫
          DCAG.DerivedHom.ExtensionOfScalars.derivedHomBaseChange.{uR, uRp, max v uA}
            (algebraMap R R') baseChangeR comparisonR
            (derivedAlgebraSingle.{uR, uA, max v uRp} (algebraMap R A)) K) =
      (derivedHomAdjunctionOverRing.{uRp, max v uR uA uRp, max v uR uA uRp + 1} R').tensor.map
          (((restrictionBaseChangeIso hTor baseChangeR comparisonR hR baseChangeA
                comparisonA hA).hom.app K,
              𝟙 (baseChangeR.obj
                (derivedAlgebraSingle.{uR, uA, max v uRp} (algebraMap R A)))) :
            ((ModuleCat.restrictScalars ι[R, A, R']).mapDerivedCategory.obj
                (baseChangeA.obj ((derivedHom.{uR, max v uRp, uA} (algebraMap R A)).obj K)),
              baseChangeR.obj
                (derivedAlgebraSingle.{uR, uA, max v uRp} (algebraMap R A))) ⟶
              (baseChangeR.obj
                  ((ModuleCat.restrictScalars.{max v uR uA uRp}
                      (algebraMap R A)).mapDerivedCategory.obj
                    ((derivedHom.{uR, max v uRp, uA} (algebraMap R A)).obj K)),
                baseChangeR.obj
                  (derivedAlgebraSingle.{uR, uA, max v uRp} (algebraMap R A)))) ≫
        derivedTensorBaseChange.{uR, uRp, max v uA} (algebraMap R R') baseChangeR comparisonR
            ((ModuleCat.restrictScalars.{max v uR uA uRp}
                (algebraMap R A)).mapDerivedCategory.obj
              ((derivedHom.{uR, max v uRp, uA} (algebraMap R A)).obj K))
            (derivedAlgebraSingle.{uR, uA, max v uRp} (algebraMap R A)) ≫
          baseChangeR.map
            (pf.inv.app
                ((ModuleCat.restrictScalars.{max v uR uA uRp}
                    (algebraMap R A)).mapDerivedCategory.obj
                  ((derivedHom.{uR, max v uRp, uA} (algebraMap R A)).obj K)) ≫
              (ModuleCat.restrictScalars.{max v uR uA uRp}
                  (algebraMap R A)).mapDerivedCategory.map
                ((derivedExtensionScalarsAdjunction.{uR, uA, max v uRp} (algebraMap R A) Ff
                  alphaf).counit.app
                  ((derivedHom.{uR, max v uRp, uA} (algebraMap R A)).obj K)) ≫
              (derivedHomAdjunction.{uR, uA, max v uRp} (algebraMap R A)).counit.app K) :=
  DerivedHomAdjunction.homEquiv_comp_rightAdjointUniq_comp_homEquiv_symm_app
    (derivedHomAdjunctionOverRing.{uR, max v uR uA uRp, max v uR uA uRp + 1} R)
    (derivedHomAdjunctionOverRing.{uRp, max v uR uA uRp, max v uR uA uRp + 1} R')
    (derivedExtensionScalarsAdjunction.{uR, uRp, max v uA} (algebraMap R R') baseChangeR
      comparisonR)
    (DCAG.DerivedHom.ExtensionOfScalars.derivedHomBaseChangeMate.{uR, uRp, max v uA}
      (algebraMap R R') baseChangeR comparisonR)
    (derivedExtensionScalarsAdjunction.{uR, uA, max v uRp} (algebraMap R A) Ff alphaf)
    (derivedHomAdjunction.{uR, uA, max v uRp} (algebraMap R A))
    pf K _

/-- The transpose of the side of the square that passes through the base change of `RHom_R(A, K)`.
-/
theorem homEquiv_restrictScalars_derivedHomBaseChange_comp_targetIso_of_pf
    (K : DerivedCategory (ModuleCat.{max v uR uA uRp} R)) :
    (derivedHomAdjunctionOverRing.{uRp, max v uR uA uRp, max v uR uA uRp + 1} R').homEquiv
        ((ModuleCat.restrictScalars ι[R, A, R']).mapDerivedCategory.obj
          (baseChangeA.obj ((derivedHom.{uR, max v uRp, uA} (algebraMap R A)).obj K)))
        (baseChangeR.obj (derivedAlgebraSingle.{uR, uA, max v uRp} (algebraMap R A)))
        (baseChangeR.obj K)
        ((ModuleCat.restrictScalars ι[R, A, R']).mapDerivedCategory.map
            ((derivedHomBaseChange.{uR, uA, uRp, v} hTor baseChangeR comparisonR hR
              baseChangeA comparisonA hA).app K) ≫
          ((derivedHomRestrictScalarsInternalHomIso.{uRp, max uA uRp, max v uR}
                ι[R, A, R'] Fi alphai pf').hom.app
              (baseChangeR.obj K) ≫
            (derivedHomAdjunctionOverRing.{uRp, max v uR uA uRp,
                max v uR uA uRp + 1} R').hom.map
              (((derivedBaseChangeAlgebraIso hTor baseChangeR comparisonR hR
                      baseChangeA comparisonA hA).hom.op,
                  𝟙 (baseChangeR.obj K)) :
                (Opposite.op (derivedAlgebraSingle.{uRp, max uA uRp, max v uR}
                    ι[R, A, R']),
                  baseChangeR.obj K) ⟶
                  (Opposite.op (baseChangeR.obj
                      (derivedAlgebraSingle.{uR, uA, max v uRp} (algebraMap R A))),
                    baseChangeR.obj K)))) =
      (derivedHomAdjunctionOverRing.{uRp, max v uR uA uRp, max v uR uA uRp + 1} R').tensor.map
          ((𝟙 ((ModuleCat.restrictScalars ι[R, A, R']).mapDerivedCategory.obj
                (baseChangeA.obj
                  ((derivedHom.{uR, max v uRp, uA} (algebraMap R A)).obj K))),
              (derivedBaseChangeAlgebraIso hTor baseChangeR comparisonR hR
                baseChangeA comparisonA hA).hom) :
            ((ModuleCat.restrictScalars ι[R, A, R']).mapDerivedCategory.obj
                (baseChangeA.obj ((derivedHom.{uR, max v uRp, uA} (algebraMap R A)).obj K)),
              baseChangeR.obj
                (derivedAlgebraSingle.{uR, uA, max v uRp} (algebraMap R A))) ⟶
              ((ModuleCat.restrictScalars ι[R, A, R']).mapDerivedCategory.obj
                  (baseChangeA.obj ((derivedHom.{uR, max v uRp, uA} (algebraMap R A)).obj K)),
                derivedAlgebraSingle.{uRp, max uA uRp, max v uR}
                  ι[R, A, R'])) ≫
        pf'.inv.app
            ((ModuleCat.restrictScalars ι[R, A, R']).mapDerivedCategory.obj
              (baseChangeA.obj ((derivedHom.{uR, max v uRp, uA} (algebraMap R A)).obj K))) ≫
          (ModuleCat.restrictScalars ι[R, A, R']).mapDerivedCategory.map
              ((derivedExtensionScalarsAdjunction.{uRp, max uA uRp, max v uR}
                  ι[R, A, R'] Fi alphai).counit.app
                (baseChangeA.obj ((derivedHom.{uR, max v uRp, uA} (algebraMap R A)).obj K))) ≫
            ((restrictionBaseChangeIso hTor baseChangeR comparisonR hR baseChangeA
                  comparisonA hA).hom.app K ≫
              baseChangeR.map
                ((derivedHomAdjunction.{uR, uA, max v uRp}
                  (algebraMap R A)).counit.app K)) :=
  DerivedHomAdjunction.homEquiv_map_comp_rightAdjointUniq_comp_hom_map
    (derivedHomAdjunctionOverRing.{uRp, max v uR uA uRp, max v uR uA uRp + 1} R')
    (derivedExtensionScalarsAdjunction.{uRp, max uA uRp, max v uR}
      ι[R, A, R'] Fi alphai)
    (derivedHomAdjunction.{uRp, max uA uRp, max v uR}
      ι[R, A, R'])
    pf'
    ((derivedHomBaseChange.{uR, uA, uRp, v} hTor baseChangeR comparisonR hR
      baseChangeA comparisonA hA).app K)
    (derivedBaseChangeAlgebraIso hTor baseChangeR comparisonR hR baseChangeA comparisonA hA)
    _
    (restrictScalars_map_derivedHomBaseChange_app_comp_counit hTor baseChangeR comparisonR
      hR baseChangeA comparisonA hA K)

end Transposes

section AlgebraAction

/-- A functor of two variables takes the same value on two compositions of pairs with equal
components. -/
private theorem map_prod_comp_eq_of_comp_eq {C : Type*} [Category C] (T : C × C ⥤ C)
    {A B E F B' D' C₁ D : C} (f : A ⟶ B) (g : C₁ ⟶ D) (h : B ⟶ E) (k : D ⟶ F)
    (f' : A ⟶ B') (g' : C₁ ⟶ D') (h' : B' ⟶ E) (k' : D' ⟶ F)
    (hfh : f ≫ h = f' ≫ h') (hgk : g ≫ k = g' ≫ k') :
    T.map (show (A, C₁) ⟶ (B, D) from (f, g)) ≫ T.map (show (B, D) ⟶ (E, F) from (h, k)) =
      T.map (show (A, C₁) ⟶ (B', D') from (f', g')) ≫
        T.map (show (B', D') ⟶ (E, F) from (h', k')) :=
  (T.map_comp _ _).symm.trans ((congrArg T.map (Prod.ext hfh hgk)).trans (T.map_comp _ _))

/-- If `a ≫ b ≫ c ≫ d = a' ≫ b' ≫ F (p ≫ q)`, then
`a ≫ b ≫ c ≫ d ≫ F e = a' ≫ b' ≫ F (p ≫ q ≫ e)`. -/
private theorem comp_map_comp_eq_of_eq {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {W X Y Z X' : D} {P Q S T : C} (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z) (d : Z ⟶ F.obj S)
    (a' : W ⟶ X') (b' : X' ⟶ F.obj P) (p : P ⟶ Q) (q : Q ⟶ S) (e : S ⟶ T)
    (h : a ≫ b ≫ c ≫ d = a' ≫ b' ≫ F.map (p ≫ q)) :
    a ≫ b ≫ c ≫ d ≫ F.map e = a' ≫ b' ≫ F.map (p ≫ q ≫ e) := by
  simpa only [Category.assoc, Functor.map_comp] using congrArg (· ≫ F.map e) h

/-- The action of `A ⊗_R R'` on the base change of a complex of `A`-modules, by the projection
formula `pf'`, read in the base change of the restricted complex. -/
def algebraActionLeftOf :
    algebraActionSource baseChangeR baseChangeA ⟶
      (ModuleCat.restrictScalars.{max v uR uA uRp} (algebraMap R A)).mapDerivedCategory ⋙
        baseChangeR :=
  Functor.whiskerLeft
      (baseChangeA ⋙
        (ModuleCat.restrictScalars ι[R, A, R']).mapDerivedCategory)
      ((Functor.curry.obj
        (derivedHomAdjunctionOverRing.{uRp, max v uR uA uRp,
          max v uR uA uRp + 1} R').tensor).flip.map
        (derivedBaseChangeAlgebraIso hTor baseChangeR comparisonR hR baseChangeA
          comparisonA hA).hom) ≫
    Functor.whiskerLeft
      (baseChangeA ⋙
        (ModuleCat.restrictScalars ι[R, A, R']).mapDerivedCategory)
      pf'.inv ≫
    Functor.whiskerRight
      (Functor.whiskerLeft baseChangeA
        (derivedExtensionScalarsAdjunction.{uRp, max uA uRp, max v uR}
          ι[R, A, R'] Fi alphai).counit)
      (ModuleCat.restrictScalars ι[R, A, R']).mapDerivedCategory ≫
    (restrictionBaseChangeIsoGeneral hTor baseChangeR comparisonR hR baseChangeA
      comparisonA hA).hom

/-- The base change of the action of `A` on a complex of `A`-modules, by the projection formula
`pf`. -/
def algebraActionRightOf :
    algebraActionSource baseChangeR baseChangeA ⟶
      (ModuleCat.restrictScalars.{max v uR uA uRp} (algebraMap R A)).mapDerivedCategory ⋙
        baseChangeR :=
  Functor.whiskerRight
      (restrictionBaseChangeIsoGeneral hTor baseChangeR comparisonR hR baseChangeA
        comparisonA hA).hom
      ((derivedHomAdjunctionOverRing.{uRp, max v uR uA uRp, max v uR uA uRp + 1} R').tensorAt
        (baseChangeR.obj (derivedAlgebraSingle.{uR, uA, max v uRp} (algebraMap R A)))) ≫
    Functor.whiskerLeft
        ((ModuleCat.restrictScalars.{max v uR uA uRp} (algebraMap R A)).mapDerivedCategory)
        (derivedTensorBaseChangeSquare.{uR, uRp, max v uA} (algebraMap R R') baseChangeR
          comparisonR (derivedAlgebraSingle.{uR, uA, max v uRp} (algebraMap R A))) ≫
      Functor.whiskerRight
        (Functor.whiskerLeft
            ((ModuleCat.restrictScalars.{max v uR uA uRp} (algebraMap R A)).mapDerivedCategory)
            pf.inv ≫
          Functor.whiskerRight
            (derivedExtensionScalarsAdjunction.{uR, uA, max v uRp}
              (algebraMap R A) Ff alphaf).counit
            ((ModuleCat.restrictScalars.{max v uR uA uRp} (algebraMap R A)).mapDerivedCategory))
        baseChangeR

/-- The components of `algebraActionLeftOf`. -/
theorem algebraActionLeftOf_app (W : DerivedCategory (ModuleCat.{max v uR uA uRp} A)) :
    (algebraActionLeftOf hTor baseChangeR comparisonR baseChangeA comparisonA Fi alphai pf').app W =
      (derivedHomAdjunctionOverRing.{uRp, max v uR uA uRp, max v uR uA uRp + 1} R').tensor.map
          ((𝟙 ((ModuleCat.restrictScalars ι[R, A, R']).mapDerivedCategory.obj
                (baseChangeA.obj W)),
              (derivedBaseChangeAlgebraIso hTor baseChangeR comparisonR hR
                baseChangeA comparisonA hA).hom) :
            ((ModuleCat.restrictScalars ι[R, A, R']).mapDerivedCategory.obj
                (baseChangeA.obj W),
              baseChangeR.obj
                (derivedAlgebraSingle.{uR, uA, max v uRp} (algebraMap R A))) ⟶
              ((ModuleCat.restrictScalars ι[R, A, R']).mapDerivedCategory.obj
                  (baseChangeA.obj W),
                derivedAlgebraSingle.{uRp, max uA uRp, max v uR}
                  ι[R, A, R'])) ≫
        pf'.inv.app
            ((ModuleCat.restrictScalars ι[R, A, R']).mapDerivedCategory.obj
              (baseChangeA.obj W)) ≫
          (ModuleCat.restrictScalars ι[R, A, R']).mapDerivedCategory.map
              ((derivedExtensionScalarsAdjunction.{uRp, max uA uRp, max v uR}
                  ι[R, A, R'] Fi alphai).counit.app
                (baseChangeA.obj W)) ≫
            (restrictionBaseChangeIsoGeneral hTor baseChangeR comparisonR hR
              baseChangeA comparisonA hA).hom.app W :=
  rfl

/-- The components of `algebraActionRightOf`. -/
theorem algebraActionRightOf_app (W : DerivedCategory (ModuleCat.{max v uR uA uRp} A)) :
    (algebraActionRightOf hTor baseChangeR comparisonR baseChangeA comparisonA Ff alphaf pf).app W =
      (derivedHomAdjunctionOverRing.{uRp, max v uR uA uRp, max v uR uA uRp + 1} R').tensor.map
          (((restrictionBaseChangeIsoGeneral hTor baseChangeR comparisonR hR
                baseChangeA comparisonA hA).hom.app W,
              𝟙 (baseChangeR.obj
                (derivedAlgebraSingle.{uR, uA, max v uRp} (algebraMap R A)))) :
            ((ModuleCat.restrictScalars ι[R, A, R']).mapDerivedCategory.obj
                (baseChangeA.obj W),
              baseChangeR.obj
                (derivedAlgebraSingle.{uR, uA, max v uRp} (algebraMap R A))) ⟶
              (baseChangeR.obj
                  ((ModuleCat.restrictScalars.{max v uR uA uRp}
                      (algebraMap R A)).mapDerivedCategory.obj W),
                baseChangeR.obj
                  (derivedAlgebraSingle.{uR, uA, max v uRp} (algebraMap R A)))) ≫
        derivedTensorBaseChange.{uR, uRp, max v uA} (algebraMap R R') baseChangeR comparisonR
            ((ModuleCat.restrictScalars.{max v uR uA uRp}
                (algebraMap R A)).mapDerivedCategory.obj W)
            (derivedAlgebraSingle.{uR, uA, max v uRp} (algebraMap R A)) ≫
          baseChangeR.map
            (pf.inv.app
                ((ModuleCat.restrictScalars.{max v uR uA uRp}
                    (algebraMap R A)).mapDerivedCategory.obj W) ≫
              (ModuleCat.restrictScalars.{max v uR uA uRp}
                  (algebraMap R A)).mapDerivedCategory.map
                ((derivedExtensionScalarsAdjunction.{uR, uA, max v uRp} (algebraMap R A) Ff
                  alphaf).counit.app W)) :=
  rfl

/-- If the two actions of the algebra agree at `RHom_R(A, K)`, then the comparison square commutes
at `K`. -/
theorem restrictScalars_map_derivedHomBaseChange_app_eq_of_algebraAction_app
    (K : DerivedCategory (ModuleCat.{max v uR uA uRp} R))
    (h : (algebraActionLeftOf hTor baseChangeR comparisonR baseChangeA comparisonA Fi alphai
        pf').app ((derivedHom.{uR, max v uRp, uA} (algebraMap R A)).obj K) =
      (algebraActionRightOf hTor baseChangeR comparisonR baseChangeA comparisonA Ff alphaf pf).app
        ((derivedHom.{uR, max v uRp, uA} (algebraMap R A)).obj K)) :
    (ModuleCat.restrictScalars ι[R, A, R']).mapDerivedCategory.map
        ((derivedHomBaseChange.{uR, uA, uRp, v} hTor baseChangeR comparisonR hR
          baseChangeA comparisonA hA).app K) =
      ((restrictionBaseChangeIso hTor baseChangeR comparisonR hR baseChangeA
              comparisonA hA).app K ≪≫
          baseChangeR.mapIso
            ((derivedHomRestrictScalarsInternalHomIso.{uR, uA, max v uRp}
              (algebraMap R A) Ff alphaf pf).app K)).hom ≫
        DCAG.DerivedHom.ExtensionOfScalars.derivedHomBaseChange.{uR, uRp, max v uA}
            (algebraMap R R') baseChangeR comparisonR
            (derivedAlgebraSingle.{uR, uA, max v uRp} (algebraMap R A)) K ≫
          ((derivedHomRestrictScalarsInternalHomIso.{uRp, max uA uRp, max v uR}
                ι[R, A, R'] Fi alphai pf').app
              (baseChangeR.obj K) ≪≫
            (derivedHomAdjunctionOverRing.{uRp, max v uR uA uRp,
                max v uR uA uRp + 1} R').hom.mapIso
              (Iso.prod
                (Iso.op (derivedBaseChangeAlgebraIso hTor baseChangeR comparisonR hR
                  baseChangeA comparisonA hA))
                (Iso.refl (baseChangeR.obj K)))).inv := by
  rw [algebraActionLeftOf_app, algebraActionRightOf_app,
    ← restrictionBaseChangeIso_hom_app hTor baseChangeR comparisonR hR baseChangeA comparisonA hA K]
    at h
  have h' := ((derivedHomAdjunctionOverRing.{uRp, max v uR uA uRp,
      max v uR uA uRp + 1} R').homEquiv _ _ _).injective
    ((homEquiv_restrictScalars_derivedHomBaseChange_comp_targetIso_of_pf hTor baseChangeR
        comparisonR baseChangeA comparisonA Fi alphai pf' K).trans
      ((comp_map_comp_eq_of_eq baseChangeR _ _ _ _ _ _ _ _ _ h).trans
        (homEquiv_sourceIso_comp_derivedHomBaseChange_of_pf hTor baseChangeR
          comparisonR baseChangeA comparisonA Ff alphaf pf K).symm))
  exact ((Iso.eq_comp_inv _).2 h').trans (Category.assoc _ _ _)

end AlgebraAction

section TensorComparison

include hf hA hR hi in
/-- The compatibility of `pf` and `pf'` with base change at an object `X` of the derived category of
`R`: the base change of `X ⊗ᴸ A`, followed by the comparison built from `pf` and `pf'`, is the
tensor product of the identity with the base change of `A`. -/
def TensorComparisonCompatibilityOf
    (X : DerivedCategory (ModuleCat.{max v uR uA uRp} R)) : Prop :=
  derivedTensorBaseChange.{uR, uRp, max v uA} (algebraMap R R') baseChangeR comparisonR X
        (derivedAlgebraSingle.{uR, uA, max v uRp} (algebraMap R A)) ≫
      DCAG.CategoryTheory.BaseChange.tensorComparisonOfIso
        pf pf'
        (derivedBaseChangeSquareIso Ff alphaf baseChangeA comparisonA baseChangeR comparisonR
          Fi alphai)
        (restrictionBaseChangeIsoGeneral hTor baseChangeR comparisonR hR baseChangeA
          comparisonA hA) X =
    (derivedHomAdjunctionOverRing.{uRp, max v uR uA uRp, max v uR uA uRp + 1} R').tensor.map
      ((𝟙 (baseChangeR.obj X),
          (derivedBaseChangeAlgebraIso hTor baseChangeR comparisonR hR baseChangeA
            comparisonA hA).hom) :
        (baseChangeR.obj X,
            baseChangeR.obj
              (derivedAlgebraSingle.{uR, uA, max v uRp} (algebraMap R A))) ⟶
          (baseChangeR.obj X,
            derivedAlgebraSingle.{uRp, max uA uRp, max v uR}
              ι[R, A, R']))

/-- The two actions agree at `W` if `pf` and `pf'` are compatible with base change at the
restriction of `W` to `R`. -/
theorem algebraAction_app_eq_of_tensorComparisonCompatibilityOf
    (W : DerivedCategory (ModuleCat.{max v uR uA uRp} A))
    (h : TensorComparisonCompatibilityOf hTor baseChangeR comparisonR baseChangeA comparisonA
      Ff alphaf Fi alphai pf pf'
      ((ModuleCat.restrictScalars.{max v uR uA uRp}
        (algebraMap R A)).mapDerivedCategory.obj W)) :
    (algebraActionLeftOf hTor baseChangeR comparisonR baseChangeA comparisonA Fi alphai
        pf').app W =
      (algebraActionRightOf hTor baseChangeR comparisonR baseChangeA comparisonA Ff alphaf
        pf).app W := by
  rw [algebraActionLeftOf_app hTor baseChangeR comparisonR baseChangeA comparisonA Fi alphai pf' W,
    algebraActionRightOf_app hTor baseChangeR comparisonR baseChangeA comparisonA Ff alphaf pf W]
  exact DCAG.CategoryTheory.BaseChange.comp_counit_eq_of_tensorComparisonOfIso
    (derivedExtensionScalarsAdjunction.{uR, uA, max v uRp} (algebraMap R A) Ff alphaf)
    (derivedExtensionScalarsAdjunction.{uRp, max uA uRp, max v uR}
      ι[R, A, R'] Fi alphai)
    pf pf'
    (derivedBaseChangeSquareIso Ff alphaf baseChangeA comparisonA baseChangeR comparisonR
      Fi alphai)
    (restrictionBaseChangeIsoGeneral hTor baseChangeR comparisonR hR baseChangeA comparisonA hA)
    (derivedBaseChangeSquareIso_mate_eq hTor baseChangeR comparisonR baseChangeA comparisonA
      Ff alphaf Fi alphai)
    W _ _ _ _
    (by
      rw [derivedExtendRestrictScalarsTensorFunctor_map]
      exact map_prod_comp_eq_of_comp_eq _ _ _ _ _ _ _ _ _
        ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Category.id_comp _).trans (Category.comp_id _).symm))
    h

/-- The compatibility with base change passes along an isomorphism. -/
theorem tensorComparisonCompatibilityOf_of_iso
    {X Y : DerivedCategory (ModuleCat.{max v uR uA uRp} R)} (e : X ≅ Y)
    (h : TensorComparisonCompatibilityOf hTor baseChangeR comparisonR baseChangeA comparisonA
      Ff alphaf Fi alphai pf pf' X) :
    TensorComparisonCompatibilityOf hTor baseChangeR comparisonR baseChangeA comparisonA
      Ff alphaf Fi alphai pf pf' Y := by
  replace h : _ = _ := h
  change _ = _
  have hmu := derivedTensorBaseChange_naturality.{uR, uRp, max v uA} (algebraMap R R') baseChangeR
    comparisonR e.hom (𝟙 (derivedAlgebraSingle.{uR, uA, max v uRp} (algebraMap R A)))
  rw [baseChangeR.map_id] at hmu
  have hcomp := DCAG.CategoryTheory.BaseChange.tensorComparisonOfIso_naturality pf pf'
    (derivedBaseChangeSquareIso Ff alphaf baseChangeA comparisonA baseChangeR comparisonR
      Fi alphai)
    (restrictionBaseChangeIsoGeneral hTor baseChangeR comparisonR hR baseChangeA
      comparisonA hA) e.hom
  rw [derivedExtendRestrictScalarsTensorFunctor_map,
    derivedExtendRestrictScalarsTensorFunctor_map] at hcomp
  refine (Iso.cancel_iso_hom_left
    ((derivedHomAdjunctionOverRing.{uRp, max v uR uA uRp, max v uR uA uRp + 1} R').tensor.mapIso
      ((baseChangeR.mapIso e).prod (Iso.refl (baseChangeR.obj
        (derivedAlgebraSingle.{uR, uA, max v uRp} (algebraMap R A)))))) _ _).mp ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hmu).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hcomp).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)))))
  exact map_prod_comp_eq_of_comp_eq _ _ _ _ _ _ _ _ _
    ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The compatibility with base change holds everywhere if it holds at K-flat complexes. -/
theorem tensorComparisonCompatibilityOf_of_kFlat
    (h : ∀ K : CochainComplex (ModuleCat.{max v uR uA uRp} R) ℤ,
      CochainComplex.KFlat.{uR, max v uA uRp} K →
      TensorComparisonCompatibilityOf hTor baseChangeR comparisonR baseChangeA comparisonA
        Ff alphaf Fi alphai pf pf' (DerivedCategory.Q.obj K))
    (X : DerivedCategory (ModuleCat.{max v uR uA uRp} R)) :
    TensorComparisonCompatibilityOf hTor baseChangeR comparisonR baseChangeA comparisonA
      Ff alphaf Fi alphai pf pf' X := by
  obtain ⟨K, hK, ⟨e⟩⟩ := exists_kFlat_iso.{uR, max v uA uRp} X
  exact tensorComparisonCompatibilityOf_of_iso hTor baseChangeR comparisonR baseChangeA comparisonA
    Ff alphaf Fi alphai pf pf' e.symm (h K hK)

end TensorComparison

section Square

/-- Let `pf` and `pf'` be compatible with base change at K-flat complexes. The restriction to `R'`
of the base change morphism of `RHom_R(A, K)` is the base change morphism of the internal Hom from
`A` to `K`. -/
theorem restrictScalars_map_derivedHomBaseChange_app_eq_of_pf
    (h : ∀ K : CochainComplex (ModuleCat.{max v uR uA uRp} R) ℤ,
      CochainComplex.KFlat.{uR, max v uA uRp} K →
      TensorComparisonCompatibilityOf hTor baseChangeR comparisonR baseChangeA comparisonA
        Ff alphaf Fi alphai pf pf' (DerivedCategory.Q.obj K))
    (K : DerivedCategory (ModuleCat.{max v uR uA uRp} R)) :
    (ModuleCat.restrictScalars ι[R, A, R']).mapDerivedCategory.map
        ((derivedHomBaseChange.{uR, uA, uRp, v} hTor baseChangeR comparisonR hR
          baseChangeA comparisonA hA).app K) =
      ((restrictionBaseChangeIso hTor baseChangeR comparisonR hR baseChangeA
              comparisonA hA).app K ≪≫
          baseChangeR.mapIso
            ((derivedHomRestrictScalarsInternalHomIso.{uR, uA, max v uRp}
              (algebraMap R A) Ff alphaf pf).app K)).hom ≫
        DCAG.DerivedHom.ExtensionOfScalars.derivedHomBaseChange.{uR, uRp, max v uA}
            (algebraMap R R') baseChangeR comparisonR
            (derivedAlgebraSingle.{uR, uA, max v uRp} (algebraMap R A)) K ≫
          ((derivedHomRestrictScalarsInternalHomIso.{uRp, max uA uRp, max v uR}
                ι[R, A, R'] Fi alphai pf').app
              (baseChangeR.obj K) ≪≫
            (derivedHomAdjunctionOverRing.{uRp, max v uR uA uRp,
                max v uR uA uRp + 1} R').hom.mapIso
              (Iso.prod
                (Iso.op (derivedBaseChangeAlgebraIso hTor baseChangeR comparisonR hR
                  baseChangeA comparisonA hA))
                (Iso.refl (baseChangeR.obj K)))).inv :=
  restrictScalars_map_derivedHomBaseChange_app_eq_of_algebraAction_app hTor baseChangeR comparisonR
    baseChangeA comparisonA Ff alphaf Fi alphai pf pf' K
    (algebraAction_app_eq_of_tensorComparisonCompatibilityOf hTor baseChangeR comparisonR
      baseChangeA comparisonA Ff alphaf Fi alphai pf pf' _
      (tensorComparisonCompatibilityOf_of_kFlat hTor baseChangeR comparisonR baseChangeA
        comparisonA Ff alphaf Fi alphai pf pf' h _))

end Square

end Dualizing
