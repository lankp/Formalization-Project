/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/BaseChangeExtendScalarsLift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Composition
public import Preliminaries.MoreOnAlgebra.Tor.InDegree
public import Preliminaries.MoreOnAlgebra.Tor.BaseChangeTensorMonoidalIso
public import Preliminaries.MoreOnAlgebra.Tor.BaseChangeTensorScalarLift

/-!
# Extension of scalars and lifting the rings to a larger universe

For a homomorphism `f : R →+* A` of commutative rings, let `f' : ULift R →+* ULift A` be its lift.
Viewing an `R`-module as a `ULift R`-module and extending scalars along `f'` agrees with extending
scalars along `f` and viewing the result as a `ULift A`-module: both functors are left adjoint to
the same one. The isomorphism carries `1 ⊗ m` to `1 ⊗ m`, and it is compatible with tensor products.

## Main definitions

* `CochainComplex.DerivedTensor.extendScalarsLiftNatIso`,
  `CochainComplex.DerivedTensor.extendScalarsLiftChainIso`: the isomorphism for modules and for
  complexes.

## Main results

* `CochainComplex.DerivedTensor.extendScalarsLiftNatIso_hom_app_one_tmul`: its value at `1 ⊗ m`.
* `CochainComplex.DerivedTensor.extendScalarsLiftNatIso_monoidal`: its compatibility with tensor
  products.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
open CochainComplex.Tor (moduleTensorBifunctor)
open scoped TensorProduct ChangeOfRings

universe uR uA v

namespace CochainComplex.DerivedTensor

variable {R : Type uR} {A : Type uA} [CommRing R] [CommRing A] (f : R →+* A)

/-- The lift `ULift R →+* ULift A` of a ring map. An abbreviation, so that `simp` sees the
composite. -/
abbrev liftRingHom : ULift.{max uR uA v} R →+* ULift.{max uR uA v} A :=
  (ULift.ringEquiv.symm.toRingHom.comp f).comp ULift.ringEquiv.toRingHom

/-- A `B`-module as a module over `ULift B`. An abbreviation, so that the instances of
`restrictScalars` apply. -/
abbrev scalarLiftFunctor (B : Type uR) [CommRing B] :
    ModuleCat.{max uR v} B ⥤ ModuleCat.{max uR v} (ULift.{max uR v} B) :=
  ModuleCat.restrictScalars (ULift.ringEquiv : ULift.{max uR v} B ≃+* B).toRingHom

/-- The adjunction of the lift over `R`, followed by extension of scalars along `liftRingHom f`. An
abbreviation, so that its unit is computed. -/
abbrev liftExtendAdj :=
  (ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{max uR uA v}
      (ULift.ringEquiv : ULift.{max uR uA v} R ≃+* R)).toAdjunction.comp
    (ModuleCat.extendRestrictScalarsAdj.{max uR uA v, max uR uA v, max uR uA v}
      (liftRingHom.{uR, uA, v} f))

/-- The adjunction of extension of scalars along `f`, followed by the lift over `A`. An
abbreviation, so that its unit is computed. -/
abbrev extendLiftAdj :=
  (ModuleCat.extendRestrictScalarsAdj.{max uR uA v, uR, uA} f).comp
    (ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{max uR uA v}
      (ULift.ringEquiv : ULift.{max uR uA v} A ≃+* A)).toAdjunction

/-- Lifting and then extending scalars along `liftRingHom f` agrees with extending scalars along `f`
and then lifting. -/
def extendScalarsLiftNatIso :
    scalarLiftFunctor.{uR, max uA v} R ⋙
        ModuleCat.extendScalars.{max uR uA v, max uR uA v, max uR uA v}
          (liftRingHom.{uR, uA, v} f) ≅
      ModuleCat.extendScalars.{uR, uA, max uR uA v} f ⋙ scalarLiftFunctor.{uA, max uR v} A :=
  Adjunction.leftAdjointUniq (liftExtendAdj.{uR, uA, v} f) (extendLiftAdj.{uR, uA, v} f)

/-- The isomorphism `extendScalarsLiftNatIso` carries `1 ⊗ m` to `1 ⊗ m`. -/
theorem extendScalarsLiftNatIso_hom_app_one_tmul
    (M : ModuleCat.{max uR uA v} R) (m : M) :
    (extendScalarsLiftNatIso.{uR, uA, v} f).hom.app M
        ((1 : ULift.{max uR uA v} A) ⊗ₜ[ULift.{max uR uA v} R, liftRingHom.{uR, uA, v} f] m) =
      ((1 : A) ⊗ₜ[R, f] m) := by
  have h := congrArg (fun φ ↦ ModuleCat.Hom.hom φ m)
    (Adjunction.unit_leftAdjointUniq_hom_app (liftExtendAdj.{uR, uA, v} f)
      (extendLiftAdj.{uR, uA, v} f) M)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  exact h

/-- Two maps from the extension of scalars of a tensor product are equal if they agree at `1 ⊗ (x ⊗
y)`. -/
private theorem ext_tensor_hom_ext (X Y : ModuleCat.{max uR uA v} R)
    {T : ModuleCat.{max uR uA v} (ULift.{max uR uA v} A)}
    (F G : (ModuleCat.extendScalars.{max uR uA v, max uR uA v, max uR uA v}
          (liftRingHom.{uR, uA, v} f)).obj
        (MonoidalCategory.tensorObj ((scalarLiftFunctor.{uR, max uA v} R).obj X)
          ((scalarLiftFunctor.{uR, max uA v} R).obj Y)) ⟶ T)
    (h : ∀ (x : (scalarLiftFunctor.{uR, max uA v} R).obj X)
      (y : (scalarLiftFunctor.{uR, max uA v} R).obj Y),
      F.hom ((1 : ULift.{max uR uA v} A) ⊗ₜ[ULift.{max uR uA v} R,liftRingHom.{uR, uA, v} f]
        (x ⊗ₜ[ULift.{max uR uA v} R] y)) =
      G.hom ((1 : ULift.{max uR uA v} A) ⊗ₜ[ULift.{max uR uA v} R,liftRingHom.{uR, uA, v} f]
        (x ⊗ₜ[ULift.{max uR uA v} R] y))) :
    F = G :=
  ((ModuleCat.extendRestrictScalarsAdj.{max uR uA v, max uR uA v, max uR uA v}
      (liftRingHom.{uR, uA, v} f)).homEquiv _ _).injective
    (ModuleCat.MonoidalCategory.tensor_ext (fun x y ↦ h x y))

set_option linter.checkUnivs false in
/-- A pure tensor over `A` depends only on its two factors. -/
private theorem tmulA_congr (M N : ModuleCat.{max uR uA v} A)
    {u u' : M} {w w' : N} (hu : u = u') (hw : w = w') :
    (u ⊗ₜ[A] w) = (u' ⊗ₜ[A] w') := by
  rw [hu, hw]

/-- The compatibility of `extendScalarsLiftNatIso` with tensor products, in the form with `δ`. -/
theorem extendScalarsLiftNatIso_monoidal_key (X Y : ModuleCat.{max uR uA v} R) :
    (ModuleCat.extendScalars.{max uR uA v, max uR uA v, max uR uA v}
          (liftRingHom.{uR, uA, v} f)).map
        (restrictScalarsTensorIso
          (ULift.ringEquiv : ULift.{max uR uA v} R ≃+* R) X Y).hom ≫
      (extendScalarsLiftNatIso.{uR, uA, v} f).hom.app
        (((moduleTensorBifunctor.{uR, max uA v} R).obj X).obj Y) =
    Functor.OplaxMonoidal.δ
        (ModuleCat.extendScalars.{max uR uA v, max uR uA v, max uR uA v}
          (liftRingHom.{uR, uA, v} f))
        ((scalarLiftFunctor.{uR, max uA v} R).obj X)
        ((scalarLiftFunctor.{uR, max uA v} R).obj Y) ≫
      ((extendScalarsLiftNatIso.{uR, uA, v} f).hom.app X ⊗ₘ
          (extendScalarsLiftNatIso.{uR, uA, v} f).hom.app Y) ≫
        (restrictScalarsTensorIso
            (ULift.ringEquiv : ULift.{max uR uA v} A ≃+* A)
            ((ModuleCat.extendScalars.{uR, uA, max uR uA v} f).obj X)
            ((ModuleCat.extendScalars.{uR, uA, max uR uA v} f).obj Y)).hom ≫
          (scalarLiftFunctor.{uA, max uR v} A).map
            (letI := f.toAlgebra
             (TensorProduct.AlgebraTensorModule.distribBaseChange R A X
               Y).symm.toModuleIso.hom) := by
  apply ext_tensor_hom_ext
  intro x y
  have hcXY := extendScalarsLiftNatIso_hom_app_one_tmul.{uR, uA, v} f
    (((moduleTensorBifunctor.{uR, max uA v} R).obj X).obj Y) (x ⊗ₜ[R] y)
  have hcX := extendScalarsLiftNatIso_hom_app_one_tmul.{uR, uA, v} f X x
  have hcY := extendScalarsLiftNatIso_hom_app_one_tmul.{uR, uA, v} f Y y
  let := f.toAlgebra
  have hstep := tmulA_congr.{uR, uA, v} ((ModuleCat.extendScalars.{uR, uA, max uR uA v} f).obj X)
    ((ModuleCat.extendScalars.{uR, uA, max uR uA v} f).obj Y) hcX hcY
  have hdbc := TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul
    R A (N := X) (Q := Y) x y 1 1
  refine Eq.trans hcXY (Eq.symm ?_)
  refine Eq.trans ?_ (congrArg (· ⊗ₜ[R, f] (x ⊗ₜ[R] y)) (mul_one (1 : A)))
  exact Eq.trans (congrArg
    (fun z ↦ (TensorProduct.AlgebraTensorModule.distribBaseChange R A X Y).symm z) hstep) hdbc

/-- The isomorphism `extendScalarsLiftNatIso` is compatible with tensor products. -/
theorem extendScalarsLiftNatIso_monoidal (X Y : ModuleCat.{max uR uA v} R) :
    (Functor.LaxMonoidal.μ
          (ModuleCat.extendScalars.{max uR uA v, max uR uA v, max uR uA v}
            (liftRingHom.{uR, uA, v} f))
          ((scalarLiftFunctor.{uR, max uA v} R).obj X)
          ((scalarLiftFunctor.{uR, max uA v} R).obj Y)) ≫
        (ModuleCat.extendScalars.{max uR uA v, max uR uA v, max uR uA v}
            (liftRingHom.{uR, uA, v} f)).map
          (restrictScalarsTensorIso
            (ULift.ringEquiv : ULift.{max uR uA v} R ≃+* R) X Y).hom ≫
          (extendScalarsLiftNatIso.{uR, uA, v} f).hom.app
            (((moduleTensorBifunctor.{uR, max uA v} R).obj X).obj Y) =
      ((extendScalarsLiftNatIso.{uR, uA, v} f).hom.app X ⊗ₘ
          (extendScalarsLiftNatIso.{uR, uA, v} f).hom.app Y) ≫
        (restrictScalarsTensorIso
            (ULift.ringEquiv : ULift.{max uR uA v} A ≃+* A)
            ((ModuleCat.extendScalars.{uR, uA, max uR uA v} f).obj X)
            ((ModuleCat.extendScalars.{uR, uA, max uR uA v} f).obj Y)).hom ≫
          (scalarLiftFunctor.{uA, max uR v} A).map
            (letI := f.toAlgebra
             (TensorProduct.AlgebraTensorModule.distribBaseChange R A X
               Y).symm.toModuleIso.hom) := by
  rw [extendScalarsLiftNatIso_monoidal_key.{uR, uA, v} f X Y]
  exact Functor.Monoidal.μ_δ_assoc _ _ _ _

/-- The isomorphism `extendScalarsLiftNatIso` for complexes, degree by degree. -/
def extendScalarsLiftChainIso (K : CochainComplex (ModuleCat.{max uR uA v} R) ℤ) :
    ((ModuleCat.extendScalars.{max uR uA v, max uR uA v, max uR uA v}
          (liftRingHom.{uR, uA, v} f)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((scalarLiftFunctor.{uR, max uA v} R).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K) ≅
      ((scalarLiftFunctor.{uA, max uR v} A).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((extensionOfScalarsCochain.{uR, uA, v} f).obj K) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (extendScalarsLiftNatIso.{uR, uA, v} f).app (K.X n))
    (fun i j _ ↦ ((extendScalarsLiftNatIso.{uR, uA, v} f).hom.naturality (K.d i j)).symm)

end CochainComplex.DerivedTensor
