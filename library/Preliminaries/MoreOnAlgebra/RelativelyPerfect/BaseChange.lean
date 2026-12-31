/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/RelativelyPerfect/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.BaseChange
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.RelativelyPerfect
public import Preliminaries.MoreOnAlgebra.Tor.IndependenceBaseChange
public import Preliminaries.MoreOnAlgebra.TorAmplitude.BaseChange

/-!
# Base change of relatively perfect complexes

Let `A` be a flat algebra of finite presentation over a commutative ring `R`, and let `R'` be an
`R`-algebra.  The derived extension of scalars along `A → A ⊗_R R'` takes complexes that are perfect
relative to `R` to complexes that are perfect relative to `R'`.

## Main results

* `PseudoCoherence.derivedExtensionScalars_isRelativelyPerfect`: the statement above.

## References

* [Stacks Project, Tag 0DHW](https://stacks.math.columbia.edu/tag/0DHW)
* [Stacks Project, Tag 0661](https://stacks.math.columbia.edu/tag/0661)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped TensorProduct

namespace PseudoCoherence

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Algebra.TensorProduct.rightAlgebra

open CochainComplex.DerivedExtensionScalars RingTheory.TorIndependence
open DCAG.PseudoCoherence DCAG.TorAmplitude

/-- A flat `R`-algebra is Tor independent of every `R`-algebra. See also [SGA, 6 VIII 1.4]. -/
lemma torIndependent_of_flat
    {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Module.Flat R A] :
    TorIndependent R A B := by
  rw [torIndependent_iff_isZero_tor]
  intro p hp
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by lia⟩
  let P := ModuleCat.of R A
  let N := ModuleCat.of R B
  refine IsZero.of_iso ?_ ((projectiveResolution N).isoLeftDerivedObj (tensorLeft P) (n + 1))
  refine (HomologicalComplex.exactAt_iff_isZero_homology _ _).mp ?_
  rw [HomologicalComplex.exactAt_iff]
  exact ((HomologicalComplex.exactAt_iff _ _).mp
    ((projectiveResolution N).complex_exactAt_succ n)).map_of_preservesLeftHomologyOf (tensorLeft P)

/-- An object isomorphic to one of Tor amplitude in `[a, b]` has Tor amplitude in `[a, b]`. -/
private lemma hasTorAmplitude_of_iso
    {R : Type u} [CommRing R]
    (derivedTensor :
      DerivedCategory (ModuleCat.{u} R) ⥤
        DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} R))
    (comparison : ∀ M : ModuleCat.{u} R,
      DerivedCategory.Q ⋙
          derivedTensor.flip.obj ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj M) ⟶
        (tensorModuleRight M).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (isLeftDerived : ∀ M : ModuleCat.{u} R,
      (derivedTensor.flip.obj
          ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj M)).IsLeftDerivedFunctor
        (comparison M)
        (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)))
    {X Y : DerivedCategory (ModuleCat.{u} R)} (e : X ≅ Y) {a b : ℤ}
    (hX : HasTorAmplitude derivedTensor comparison isLeftDerived X a b) :
    HasTorAmplitude derivedTensor comparison isLeftDerived Y a b := fun M i hi ↦
  (hX M i hi).of_iso
    ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).mapIso
      ((derivedTensor.mapIso e).app
        ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj M))).symm

/-- Let `A` be flat over `R`, and let `F` and `G` be left derived functors of the extensions of
scalars along `R → R'` and `A → A ⊗[R] R'`. If `K` has Tor amplitude in `[a, b]` over `R`, then
`G(K)` has Tor amplitude in `[a, b]` over `R'`. -/
private lemma hasTorAmplitude_restrictScalars_obj
    {R A R' : Type u} [CommRing R] [CommRing A] [CommRing R']
    [Algebra R A] [Algebra R R'] [Module.Flat R A]
    (derivedTensorR :
      DerivedCategory (ModuleCat.{u} R) ⥤
        DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} R))
    (comparisonR : ∀ M : ModuleCat.{u} R,
      DerivedCategory.Q ⋙
          derivedTensorR.flip.obj ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj M) ⟶
        (tensorModuleRight M).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (isLeftDerivedR : ∀ M : ModuleCat.{u} R,
      (derivedTensorR.flip.obj
          ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj M)).IsLeftDerivedFunctor
        (comparisonR M)
        (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)))
    (derivedTensorR' :
      DerivedCategory (ModuleCat.{u} R') ⥤
        DerivedCategory (ModuleCat.{u} R') ⥤ DerivedCategory (ModuleCat.{u} R'))
    (comparisonR' : ∀ M : ModuleCat.{u} R',
      DerivedCategory.Q ⋙
          derivedTensorR'.flip.obj ((DerivedCategory.singleFunctor (ModuleCat.{u} R') 0).obj M) ⟶
        (tensorModuleRight M).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (isLeftDerivedR' : ∀ M : ModuleCat.{u} R',
      (derivedTensorR'.flip.obj
          ((DerivedCategory.singleFunctor (ModuleCat.{u} R') 0).obj M)).IsLeftDerivedFunctor
        (comparisonR' M)
        (HomologicalComplex.quasiIso (ModuleCat.{u} R') (ComplexShape.up ℤ)))
    (F : DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} R'))
    (α : DerivedCategory.Q ⋙ F ⟶ (ModuleCat.extendScalars.{u, u, u}
      (algebraMap R R')).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    [hF : F.IsLeftDerivedFunctor α
      (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ))]
    (G : DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} (A ⊗[R] R')))
    (β : DerivedCategory.Q ⋙ G ⟶ (ModuleCat.extendScalars.{u, u, u}
      (algebraMap A (A ⊗[R] R'))).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    [hG : G.IsLeftDerivedFunctor β
      (HomologicalComplex.quasiIso (ModuleCat.{u} A) (ComplexShape.up ℤ))]
    (K : DerivedCategory (ModuleCat.{u} A)) {a b : ℤ}
    (hab : HasTorAmplitude derivedTensorR comparisonR isLeftDerivedR
      ((ModuleCat.restrictScalars (algebraMap R A)).mapDerivedCategory.obj K) a b) :
    HasTorAmplitude derivedTensorR' comparisonR' isLeftDerivedR'
      ((ModuleCat.restrictScalars (algebraMap R' (A ⊗[R] R'))).mapDerivedCategory.obj (G.obj K))
      a b := by
  let cmp := (derivedBaseChangeComparison.{u, u, u, u, u, u + 1, u + 1, u + 1, u + 1}
    (algebraMap R A) (algebraMap R R') (algebraMap A (A ⊗[R] R')) (algebraMap R' (A ⊗[R] R'))
    ((IsScalarTower.algebraMap_eq R A (A ⊗[R] R')).symm.trans
      (IsScalarTower.algebraMap_eq R R' (A ⊗[R] R'))) F G α β).2.1
  have : IsIso cmp := isIso_derivedBaseChangeComparison_of_torIndependent.{u, u, u, u, u,
      u + 1, u + 1, u + 1, u + 1} (R := R) (A := A) (R' := R') (A' := A ⊗[R] R')
    torIndependent_of_flat F G α β
  exact hasTorAmplitude_of_iso derivedTensorR' comparisonR' isLeftDerivedR' (asIso (cmp.app K))
    (hasTorAmplitude_derivedExtendScalars F α hF derivedTensorR comparisonR isLeftDerivedR
      derivedTensorR' comparisonR' isLeftDerivedR' _ a b hab)

/-- Let `A` be flat and of finite presentation over `R`. The derived extension of scalars along
`A → A ⊗[R] R'` takes an object of `D(A)` perfect relative to `R` to one perfect relative to `R'`.
-/
@[stacks 0DHW]
theorem derivedExtensionScalars_isRelativelyPerfect
    {R A R' : Type u} [CommRing R] [CommRing A] [CommRing R']
    [Algebra R A] [Algebra R R'] [Module.Flat R A] [Algebra.FinitePresentation R A]
    (derivedTensorR :
      DerivedCategory (ModuleCat.{u} R) ⥤
        DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} R))
    (comparisonR : ∀ M : ModuleCat.{u} R,
      DerivedCategory.Q ⋙
          derivedTensorR.flip.obj ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj M) ⟶
        (tensorModuleRight M).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (isLeftDerivedR : ∀ M : ModuleCat.{u} R,
      (derivedTensorR.flip.obj
          ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj M)).IsLeftDerivedFunctor
        (comparisonR M)
        (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)))
    (derivedTensorR' :
      DerivedCategory (ModuleCat.{u} R') ⥤
        DerivedCategory (ModuleCat.{u} R') ⥤ DerivedCategory (ModuleCat.{u} R'))
    (comparisonR' : ∀ M : ModuleCat.{u} R',
      DerivedCategory.Q ⋙
          derivedTensorR'.flip.obj ((DerivedCategory.singleFunctor (ModuleCat.{u} R') 0).obj M) ⟶
        (tensorModuleRight M).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (isLeftDerivedR' : ∀ M : ModuleCat.{u} R',
      (derivedTensorR'.flip.obj
          ((DerivedCategory.singleFunctor (ModuleCat.{u} R') 0).obj M)).IsLeftDerivedFunctor
        (comparisonR' M)
        (HomologicalComplex.quasiIso (ModuleCat.{u} R') (ComplexShape.up ℤ)))
    (K : DerivedCategory (ModuleCat.{u} A))
    (hK : IsRelativelyPerfect.{u, u, u} derivedTensorR comparisonR isLeftDerivedR K) :
    let A' := A ⊗[R] R'
    letI : Algebra R' A' := Algebra.TensorProduct.rightAlgebra
    let e : (R' ⊗[R] A) ≃ₐ[R'] A' :=
      AlgEquiv.ofRingEquiv (f := (Algebra.TensorProduct.comm R R' A).toRingEquiv)
        (fun r' ↦ by
          change (Algebra.TensorProduct.comm R R' A)
            (algebraMap R' (R' ⊗[R] A) r') = _
          rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply,
            Algebra.TensorProduct.comm_tmul]
          rfl)
    letI : Module.Flat R' A' := Module.Flat.of_linearEquiv e.symm.toLinearEquiv
    letI : Algebra.FinitePresentation R' A' := Algebra.FinitePresentation.equiv e
    let f : A →+* A' := Algebra.TensorProduct.includeLeftRingHom
    IsRelativelyPerfect.{u, u, u} derivedTensorR' comparisonR' isLeftDerivedR'
      ((totalDerivedExtensionScalars.{u, u, u} f).functor.obj K) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · let T := totalDerivedExtensionScalars.{u, u, u}
      (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[R] R')
    exact (baseChange_preserves_pseudoCoherent _ T.comparison T.isLeftDerived K).2 hK.1
  · obtain ⟨a, b, hab⟩ := hK.2
    refine ⟨a, b, ?_⟩
    let F := totalDerivedExtensionScalars.{u, u, u} (algebraMap R R')
    let G := totalDerivedExtensionScalars.{u, u, u} (algebraMap A (A ⊗[R] R'))
    exact hasTorAmplitude_restrictScalars_obj derivedTensorR comparisonR isLeftDerivedR
      derivedTensorR' comparisonR' isLeftDerivedR' F.functor F.comparison (hF := F.isLeftDerived)
      G.functor G.comparison (hG := G.isLeftDerived) K hab

end PseudoCoherence
