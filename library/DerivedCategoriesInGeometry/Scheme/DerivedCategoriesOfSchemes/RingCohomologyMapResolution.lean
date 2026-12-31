/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/RingCohomologyMapResolution.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Flat
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRings
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRingsResolution
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Comparison

/-!
# Derived extension of scalars and K-flat resolutions

Let `R → R'` be a ring map and `F → R'` a K-flat resolution over `R`.  Then `X ⊗ᴸ_R R'` is, over
`R`, the complex `X ⊗_R F`, naturally in `X`.

## Main definitions

* `RingTheory.TorIndependence.resolutionTensorLift`: the functor `- ⊗_R F` on `D(R)`.
* `RingTheory.TorIndependence.resolutionTensorToDerived`: the map from it to `- ⊗ᴸ_R R'`.

## Main results

* `RingTheory.TorIndependence.isIso_resolutionTensorToDerived`: this map is an isomorphism.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped TensorProduct

universe u

namespace RingTheory.TorIndependence

attribute [local instance] HasDerivedCategory.standard

section Resolution

variable {R R' : Type u} [CommRing R] [CommRing R'] (g : R →+* R')

/-- The extension of scalars of an `R`-module `M` to `R'` is, over `R`, the module `M ⊗_R R'`. -/
def restrictExtendScalarsTensorIso :
    ModuleCat.extendScalars.{u, u, u} g ⋙ ModuleCat.restrictScalars.{u} g ≅
      DCAG.TorAmplitude.tensorModuleRight
        ((ModuleCat.restrictScalars.{u} g).obj (ModuleCat.of R' R')) :=
  NatIso.ofComponents (fun M ↦ LinearEquiv.toModuleIso
    (show (ModuleCat.restrictScalars.{u} g).obj ((ModuleCat.extendScalars.{u, u, u} g).obj M) ≃ₗ[R]
        (DCAG.TorAmplitude.tensorModuleRight
          ((ModuleCat.restrictScalars.{u} g).obj (ModuleCat.of R' R'))).obj M from
    { toAddEquiv := (TensorProduct.comm R ((ModuleCat.restrictScalars.{u} g).obj
          (ModuleCat.of R' R')) M).toAddEquiv
      map_smul' := fun r x ↦ by
        change TensorProduct.comm R _ M (r • x) = r • TensorProduct.comm R _ M x
        induction x using TensorProduct.inductionOn with
        | add x y hx hy =>
          exact (congrArg (TensorProduct.comm R _ M)
            (smul_add (A := (ModuleCat.restrictScalars.{u} g).obj
              ((ModuleCat.extendScalars.{u, u, u} g).obj M)) r x y)).trans
              ((map_add _ _ _).trans ((congrArg₂ (· + ·) hx hy).trans
                ((smul_add r _ _).symm.trans (congrArg (r • ·) (map_add _ _ _).symm))))
        | tmul s m =>
          change TensorProduct.comm R _ M ((r • s) ⊗ₜ[R] m) =
            r • TensorProduct.comm R _ M (s ⊗ₜ[R] m)
          rw [TensorProduct.comm_tmul, TensorProduct.comm_tmul, TensorProduct.tmul_smul] }))
    fun {M N} φ ↦ by
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    induction x using TensorProduct.inductionOn with
    | add x y hx hy =>
      exact (LinearMap.map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans
        (LinearMap.map_add _ x y).symm)
    | tmul s m => rfl

variable (F : CochainComplex (ModuleCat.{u} R) ℤ) (hF : F.KFlat)

/-- The tensor product with a K-flat complex maps quasi-isomorphisms to isomorphisms of `D(R)`. -/
theorem tensorRight_inverts_of_kFlat (F : CochainComplex (ModuleCat.{u} R) ℤ) (hF : F.KFlat) :
    (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)).IsInvertedBy
      (tensorRight F ⋙ DerivedCategory.Q) := by
  intro X Y f hf
  have : QuasiIso f := hf
  have h : QuasiIso ((tensorRight F).map f) :=
    DCAG.TorAmplitude.quasiIso_tensorRight_map hF f
  exact inferInstanceAs (IsIso (DerivedCategory.Q.map ((tensorRight F).map f)))

/-- The functor `- ⊗_R F` on `D(R)`, for a K-flat complex `F`. -/
abbrev resolutionTensorLift :
    DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} R) :=
  Localization.lift (tensorRight F ⋙ DerivedCategory.Q) (tensorRight_inverts_of_kFlat F hF)
    DerivedCategory.Q

/-- The map `X ⊗_R F ⟶ X ⊗_R R'` in `D(R)` induced by `F → R'`, natural in the complex `X`. -/
def resolutionTensorComparison
    (q : F ⟶ (CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj
      ((ModuleCat.restrictScalars.{u} g).obj (ModuleCat.of R' R'))) :
    DerivedCategory.Q ⋙ resolutionTensorLift F hF ⟶
      (ModuleCat.extendScalars.{u, u, u} g).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q ⋙ (ModuleCat.restrictScalars.{u} g).mapDerivedCategory :=
  (Localization.fac (tensorRight F ⋙ DerivedCategory.Q) (tensorRight_inverts_of_kFlat F hF)
      DerivedCategory.Q).hom ≫
    Functor.whiskerRight ((curriedTensor (CochainComplex (ModuleCat.{u} R) ℤ)).flip.map q)
      DerivedCategory.Q ≫
    Functor.whiskerRight (DCAG.TorAmplitude.termwiseTensorSingleIso
      ((ModuleCat.restrictScalars.{u} g).obj (ModuleCat.of R' R'))).inv DerivedCategory.Q ≫
    Functor.whiskerRight (Functor.mapHomologicalComplexCompIso (restrictExtendScalarsTensorIso g)
      (ComplexShape.up ℤ)).inv DerivedCategory.Q ≫
    Functor.whiskerLeft
      ((ModuleCat.extendScalars.{u, u, u} g).mapHomologicalComplex (ComplexShape.up ℤ))
      (ModuleCat.restrictScalars.{u} g).mapDerivedCategoryFactors.inv

/-- The map `X ⊗ᴸ_R R' ⟶ X ⊗_R R'` in `D(R)`, natural in the complex `X`. -/
abbrev restrictDerivedExtensionComparison :
    DerivedCategory.Q ⋙
        (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
          g).functor ⋙ (ModuleCat.restrictScalars.{u} g).mapDerivedCategory ⟶
      (ModuleCat.extendScalars.{u, u, u} g).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q ⋙ (ModuleCat.restrictScalars.{u} g).mapDerivedCategory :=
  (Functor.associator _ _ _).inv ≫ Functor.whiskerRight
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} g).comparison
    (ModuleCat.restrictScalars.{u} g).mapDerivedCategory

/-- Derived extension of scalars to `R'`, over `R`, is the left derived functor of extension of
scalars, over `R`. -/
instance isLeftDerivedFunctor_restrictDerivedExtension :
    ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
        g).functor ⋙ (ModuleCat.restrictScalars.{u} g).mapDerivedCategory).IsLeftDerivedFunctor
      (restrictDerivedExtensionComparison g)
      (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)) := by
  let D := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} g
  let cmp : DerivedCategory.Q ⋙ D.functor ⟶
      CochainComplex.extendScalarsLarge.{u, u, u} g ⋙ DerivedCategory.Q := D.comparison
  have : D.functor.IsLeftDerivedFunctor cmp
      (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)) := D.isLeftDerived
  exact CochainComplex.DerivedTensor.KFlatDerived.isLeftDerivedFunctor_extension_postcomp.{u, u, u}
    g D.functor cmp (ModuleCat.restrictScalars.{u} g).mapDerivedCategory

/-- The map `X ⊗_R F ⟶ X ⊗ᴸ_R R'` in `D(R)`, natural in `X`. -/
def resolutionTensorToDerived
    (q : F ⟶ (CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj
      ((ModuleCat.restrictScalars.{u} g).obj (ModuleCat.of R' R'))) :
    resolutionTensorLift F hF ⟶
      (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
        g).functor ⋙ (ModuleCat.restrictScalars.{u} g).mapDerivedCategory :=
  Functor.leftDerivedLift _ (restrictDerivedExtensionComparison g)
    (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)) _
    (resolutionTensorComparison g F hF q)

/-- The composite `X ⊗_R F ⟶ X ⊗ᴸ_R R' ⟶ X ⊗_R R'` is the map induced by `F → R'`. -/
theorem resolutionTensorToDerived_fac
    (q : F ⟶ (CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj
      ((ModuleCat.restrictScalars.{u} g).obj (ModuleCat.of R' R')))
    (X : CochainComplex (ModuleCat.{u} R) ℤ) :
    (resolutionTensorToDerived g F hF q).app (DerivedCategory.Q.obj X) ≫
        (restrictDerivedExtensionComparison g).app X =
      (resolutionTensorComparison g F hF q).app X :=
  Functor.leftDerived_fac_app _ _ _ _ _ X

/-- For a K-flat complex `X`, the map `X ⊗_R F ⟶ X ⊗ᴸ_R R'` is an isomorphism. -/
private theorem isIso_resolutionTensorToDerived_app_Q
    (q : F ⟶ (CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj
      ((ModuleCat.restrictScalars.{u} g).obj (ModuleCat.of R' R'))) [QuasiIso q]
    (X : CochainComplex (ModuleCat.{u} R) ℤ) (hX : CochainComplex.KFlat.{u, u} X) :
    IsIso ((resolutionTensorToDerived g F hF q).app (DerivedCategory.Q.obj X)) := by
  let D := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} g
  let cmp : DerivedCategory.Q ⋙ D.functor ⟶
      (ModuleCat.extendScalars.{u, u, u} g).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q := D.comparison
  have : D.functor.IsLeftDerivedFunctor cmp
      (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)) := D.isLeftDerived
  have h1 : IsIso ((restrictDerivedExtensionComparison g).app X) := by
    have : IsIso (cmp.app X) :=
      CochainComplex.DerivedExtensionScalars.isIso_comparison_app_of_kFlat.{u, u, u}
        g D.functor cmp X hX
    change IsIso (𝟙 _ ≫ (ModuleCat.restrictScalars.{u} g).mapDerivedCategory.map (cmp.app X))
    infer_instance
  have h2 : IsIso ((resolutionTensorComparison g F hF q).app X) := by
    have : QuasiIso ((tensorLeft X).map q) :=
      DCAG.TorAmplitude.quasiIso_tensorLeft_map X hX q
    have : IsIso (DerivedCategory.Q.map ((tensorLeft X).map q)) := inferInstance
    dsimp only [resolutionTensorComparison, NatTrans.comp_app, Functor.whiskerRight_app,
      Functor.whiskerLeft_app]
    exact IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' this inferInstance)
  have h3 := resolutionTensorToDerived_fac g F hF q X
  have : IsIso ((resolutionTensorToDerived g F hF q).app (DerivedCategory.Q.obj X) ≫
      (restrictDerivedExtensionComparison g).app X) := by
    rw [h3]
    exact h2
  exact IsIso.of_isIso_comp_right _ ((restrictDerivedExtensionComparison g).app X)

/-- For a K-flat resolution `F → R'`, the map `X ⊗_R F ⟶ X ⊗ᴸ_R R'` is an isomorphism. -/
instance isIso_resolutionTensorToDerived
    (q : F ⟶ (CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj
      ((ModuleCat.restrictScalars.{u} g).obj (ModuleCat.of R' R'))) [QuasiIso q] :
    IsIso (resolutionTensorToDerived g F hF q) := by
  let γ := resolutionTensorToDerived g F hF q
  suffices ∀ Y, IsIso (γ.app Y) from NatIso.isIso_of_isIso_app γ
  intro Y
  obtain ⟨X, hX, ⟨e⟩⟩ := CochainComplex.DerivedExtensionScalars.exists_kFlat_model.{u, u, u} Y
  have := isIso_resolutionTensorToDerived_app_Q g F hF q X hX
  have h := γ.naturality e.inv
  have h' : γ.app Y = (resolutionTensorLift F hF).map e.hom ≫ γ.app (DerivedCategory.Q.obj X) ≫
      ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
        g).functor ⋙ (ModuleCat.restrictScalars.{u} g).mapDerivedCategory).map e.inv := by
    rw [← h, ← Category.assoc, ← Functor.map_comp, e.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
  rw [h']
  infer_instance

end Resolution

end RingTheory.TorIndependence

end
