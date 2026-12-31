/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/UpperShriek/RelativeDualizingBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.TrivialDuality.BaseChangeIsomorphism
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.FibreDimensionBound
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.FlatBaseChange
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.TorIndependentBaseChange
public import Preliminaries.CommutativeAlgebra.AdicCompletion.Basic
public import Preliminaries.DerivedCategories.TricomplexRotation
public import Preliminaries.MoreOnAlgebra.ExtendScalars.DerivedHomology
public import Preliminaries.MoreOnAlgebra.Flat
public import Preliminaries.MoreOnAlgebra.PerfectPresentation
public import Preliminaries.MoreOnAlgebra.Tor.Flat

/-!
# Base change of the relative dualizing complex

Let `R → R'` be a ring homomorphism, `f : R → A` a homomorphism of finite type, `A' = R' ⊗_R A` and
`f' : R' → A'`.  The relative dualizing complexes satisfy `f^!(R) ⊗_A^L A' ≅ f'^!(R')` in `D(A')` if
`f` is perfect and `A` and `R'` are Tor independent over `R`, or if `R` is Noetherian and `f` is
flat. These are two of the cases of [Stacks, Tag 0BZV].

## Main results

* `Dualizing.relativeDualizingComplexBaseChange_of_perfect`: the case of a perfect homomorphism.
* `Dualizing.relativeDualizingComplexBaseChange_of_flatAlgebra`: the case of a flat homomorphism.

## Implementation notes

The complexes `f^!(R)` and `f'^!(R')` are formed with a polynomial presentation of `f` and its base
change.  The functor `- ⊗_A^L A'` is any left derived functor of extension of scalars.

## References

* [Stacks Project, Tag 0BZV](https://stacks.math.columbia.edu/tag/0BZV)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
open CochainComplex.DerivedExtensionScalars
open RingTheory.TorIndependence

attribute [local instance] HasDerivedCategory.standard

universe u

namespace Dualizing

attribute [local implicit_reducible] extensionOfScalarsComplexGeneral

variable {R A R' : Type u} [CommRing R] [CommRing A] [CommRing R']
  [Algebra R A] [Algebra R R']

/-- For functors that commute with shifts, a natural isomorphism `F ≅ G ⋙ H` and isomorphisms
`G(X) ≅ Y` and `H(Y) ≅ Z` give an isomorphism `F(X[n]) ≅ Z[n]`. -/
private def shiftIsoOfFactorization {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [HasShift C ℤ] [HasShift D ℤ] [HasShift E ℤ] {F : C ⥤ E} {G : C ⥤ D} {H : D ⥤ E}
    [G.CommShift ℤ] [H.CommShift ℤ] (e : F ≅ G ⋙ H) (n : ℤ) {X : C} {Y : D} {Z : E}
    (eX : G.obj X ≅ Y) (eY : H.obj Y ≅ Z) : F.obj (X⟦n⟧) ≅ Z⟦n⟧ :=
  e.app _ ≪≫ H.mapIso ((G.commShiftIso n).app X) ≪≫ (H.commShiftIso n).app _ ≪≫
    (shiftFunctor E n).mapIso (H.mapIso eX ≪≫ eY)

/-- Let `A` and `P'` be Tor independent `P`-algebras with `A` perfect over `P`, and `T ≅ A ⊗_P P'`.
Then `RHom_P(A, K)[n] ⊗_A^L T ≅ RHom_{P'}(T, K ⊗_P^L P')[n]`. -/
private theorem nonempty_baseChange_shift_derivedHom_iso {P A P' T : Type u} [CommRing P]
    [CommRing A] [CommRing P'] [CommRing T] [Algebra P A] [Algebra P P']
    (hTor : TorIndependent P A P') (hA : DCAG.Perfect.IsPerfectModule (R := P) A)
    (e : TensorProduct P A P' ≃+* T) {g : A →+* T} {g' : P' →+* T}
    (hg : e.toRingHom.comp
      (Algebra.TensorProduct.includeLeft : A →ₐ[P] TensorProduct P A P').toRingHom = g)
    (hg' : e.toRingHom.comp
      (Algebra.TensorProduct.includeRight : P' →ₐ[P] TensorProduct P A P').toRingHom = g')
    (bcT : DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} T))
    (cmpT : DerivedCategory.Q ⋙ bcT ⟶
      (ModuleCat.extendScalars.{u, u, u} g).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q)
    (ldT : bcT.IsLeftDerivedFunctor cmpT
      (HomologicalComplex.quasiIso (ModuleCat.{u} A) (ComplexShape.up ℤ)))
    {K : DerivedCategory (ModuleCat.{u} P)} {K' : DerivedCategory (ModuleCat.{u} P')}
    (eK : (derivedExtensionScalarsGeneral.{u, u, u} (algebraMap P P')).functor.obj K ≅ K')
    (n : ℤ) :
    Nonempty (bcT.obj (((derivedHom.{u, 0} (algebraMap P A)).obj K)⟦n⟧) ≅
      ((derivedHom.{u, 0} g').obj K')⟦n⟧) := by
  let fA := (Algebra.TensorProduct.includeLeft : A →ₐ[P] TensorProduct P A P').toRingHom
  let fP := (Algebra.TensorProduct.includeRight : P' →ₐ[P] TensorProduct P A P').toRingHom
  let DP := derivedExtensionScalarsGeneral.{u, u, u} (algebraMap P P')
  let DA := derivedExtensionScalarsGeneral.{u, u, u} fA
  let δ := derivedHomBaseChange.{u, u, u, 0} hTor DP.functor DP.comparison DP.isLeftDerived
    DA.functor DA.comparison DA.isLeftDerived
  have : IsIso (δ.app K) := (NatTrans.isIso_iff_isIso_app _).mp
    (isIso_derivedHomBaseChange_of_isPerfect.{u, u, u, 0} hTor DP.functor DP.comparison
      DP.isLeftDerived DA.functor DA.comparison DA.isLeftDerived hA) K
  let eδ := asIso (δ.app K)
  let EC := (ModuleCat.restrictScalars.{u} e.symm.toRingHom).mapDerivedCategory
  let eA : bcT ≅ DA.functor ⋙ EC :=
    derivedExtensionRingEquivRight fA e DA.functor DA.comparison DA.isLeftDerived hg bcT cmpT ldT
  subst hg'
  let eH : derivedHom.{u, 0} (e.toRingHom.comp fP) ≅ derivedHom.{u, 0} fP ⋙ EC :=
    derivedHomRingEquivRight fP e
  exact ⟨shiftIsoOfFactorization eA n (eδ ≪≫ (derivedHom.{u, 0} fP).mapIso eK)
    (eH.app K').symm⟩

/-- **Base change of the relative dualizing complex of a perfect homomorphism**:
`f^!(R) ⊗_A^L A' ≅ f'^!(R')` in `D(A')` for `A' = R' ⊗_R A` and `f' : R' → A'`, if `f : R → A` is
perfect and `A` and `R'` are Tor independent over `R`. -/
@[stacks 0BZV "case (3)"]
theorem relativeDualizingComplexBaseChange_of_perfect [Algebra.Perfect R A]
    (p : PolynomialPresentation (algebraMap R A))
    (hTor : TorIndependent R A R')
    (bcT : DerivedCategory (ModuleCat.{u} A) ⥤
      DerivedCategory (ModuleCat.{u} (TensorProduct R R' A)))
    (cmpT : DerivedCategory.Q ⋙ bcT ⟶
      (ModuleCat.extendScalars.{u, u, u}
          (Algebra.TensorProduct.includeRight :
            A →ₐ[R] TensorProduct R R' A).toRingHom).mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (ldT : bcT.IsLeftDerivedFunctor cmpT
      (HomologicalComplex.quasiIso (ModuleCat.{u} A) (ComplexShape.up ℤ))) :
    Nonempty (bcT.obj (p.upperShriekFunctor.{u, 0}.obj
          ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R))) ≅
        (p.baseChange (R' := R')).upperShriekFunctor.{u, 0}.obj
          ((DerivedCategory.singleFunctor (ModuleCat.{u} R') 0).obj (ModuleCat.of R' R'))) := by
  let P := MvPolynomial (Fin p.variableCount) R
  let P' := MvPolynomial (Fin p.variableCount) R'
  let p' := p.baseChange (R' := R')
  let : Algebra P A := p.toRingHom.toAlgebra
  let : Algebra P P' := MvPolynomial.algebraMvPolynomial
  let : IsScalarTower R P A := .of_algebraMap_eq' p.commutes.symm
  let : IsScalarTower R P P' := inferInstance
  let : IsScalarTower R R' P' := inferInstance
  let : Algebra.IsPushout R R' P P' := inferInstance
  have hTorP : TorIndependent P A P' :=
    torIndependent_mvPolynomialBaseChange p.variableCount p.toAlgHom hTor
  have hperf : letI : Module P A := Module.compHom A p.toRingHom
      DCAG.Perfect.IsPerfectModule (R := P) A :=
    (DCAG.Perfect.isPerfectModule_iff_exists_finite_projective_resolution A).mpr
      (Algebra.Perfect.exists_finite_projective_resolution p.toAlgHom p.surjective)
  exact nonempty_baseChange_shift_derivedHom_iso hTorP hperf (pushoutEquiv p)
    (pushoutEquiv_comp_includeLeft p)
    (baseChange_toRingHom_eq p rfl MvPolynomial.algebraMap_def).symm bcT cmpT ldT
    ((derivedExtensionScalarsGeneral.{u, u, u} (algebraMap P P')).functor.mapIso
        p.derivedExtensionUnitIso ≪≫
      derivedExtensionScalarsRegularIso (algebraMap P P') ≪≫ p'.derivedExtensionUnitIso.symm)
    (p.variableCount : ℤ)

/-- **Base change of the relative dualizing complex of a flat homomorphism**:
`f^!(R) ⊗_A^L A' ≅ f'^!(R')` in `D(A')` for `A' = R' ⊗_R A` and `f' : R' → A'`, if `R` is Noetherian
and `f : R → A` is flat and of finite type. -/
@[stacks 0BZV "case (2)"]
theorem relativeDualizingComplexBaseChange_of_flatAlgebra [IsNoetherianRing R]
    (p : PolynomialPresentation (algebraMap R A))
    (hflat : (algebraMap R A).Flat)
    (bcT : DerivedCategory (ModuleCat.{u} A) ⥤
      DerivedCategory (ModuleCat.{u} (TensorProduct R R' A)))
    (cmpT : DerivedCategory.Q ⋙ bcT ⟶
      (ModuleCat.extendScalars.{u, u, u}
          (Algebra.TensorProduct.includeRight :
            A →ₐ[R] TensorProduct R R' A).toRingHom).mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (ldT : bcT.IsLeftDerivedFunctor cmpT
      (HomologicalComplex.quasiIso (ModuleCat.{u} A) (ComplexShape.up ℤ))) :
    Nonempty (bcT.obj (p.upperShriekFunctor.{u, 0}.obj
          ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R))) ≅
        (p.baseChange (R' := R')).upperShriekFunctor.{u, 0}.obj
          ((DerivedCategory.singleFunctor (ModuleCat.{u} R') 0).obj (ModuleCat.of R' R'))) := by
  let : Module.Flat R A := RingHom.flat_algebraMap_iff.mp hflat
  have hTor : TorIndependent R A R' := by
    rw [torIndependent_iff_isZero_tor]
    intro i hi
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by lia⟩
    exact isZero_Tor_succ_of_flat (ModuleCat.of R A) (ModuleCat.of R R') k
  have hft : Algebra.FiniteType R A := RingHom.finiteType_algebraMap.mp p.finiteType
  have hfp : Algebra.FinitePresentation R A := Algebra.FinitePresentation.of_finiteType.mp hft
  have := Algebra.Perfect.of_flat_of_finitePresentation R A
  exact relativeDualizingComplexBaseChange_of_perfect p hTor bcT cmpT ldT

end Dualizing

end
