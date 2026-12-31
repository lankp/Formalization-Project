/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/BaseChangeTensorMonoidalIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.ExtendScalars.Monoidal
public import Preliminaries.MoreOnAlgebra.Tor.BaseChangeTensorIso

/-!
# The base change of a tensor product of complexes is unique

For `f : R →+* A` and complexes `K`, `L` of `R`-modules, an isomorphism `(A ⊗_R K) ⊗_A (A ⊗_R L) ≅ A
⊗_R (K ⊗_R L)` that satisfies `CochainComplex.DerivedTensor.IsTensorBaseChangeIso` is determined by
it. The isomorphism `CochainComplex.ExtendScalars.extendScalarsMonoidalIso` satisfies it, so it is
the only one.

## Main results

* `CochainComplex.DerivedTensor.IsTensorBaseChangeIso.hom_eq`: uniqueness, for rings in any
  universes.
* `CochainComplex.DerivedTensor.IsTensorBaseChangeIso.hom_eq_extendScalarsMonoidalIso_hom`: the
  isomorphism is `extendScalarsMonoidalIso`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
open CochainComplex.ExtendScalars
open scoped TensorProduct

universe u

namespace CochainComplex.DerivedTensor

variable {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A)

/-- The map `δ` of extension of scalars is `TensorProduct.AlgebraTensorModule.distribBaseChange`. -/
theorem extendScalars_delta_eq (M N : ModuleCat.{u} R) :
    letI := f.toAlgebra
    Functor.OplaxMonoidal.δ (ModuleCat.extendScalars.{u, u, u} f) M N =
      (TensorProduct.AlgebraTensorModule.distribBaseChange R A M N).toModuleIso.hom := by
  let := f.toAlgebra
  exact ((ModuleCat.extendRestrictScalarsAdj.{u, u, u} f).homEquiv _ _).injective
    (ModuleCat.hom_ext (TensorProduct.ext' (ModuleCat.extendScalars_δ_tmul f M N)))

/-- The map `μ` of extension of scalars is the inverse of
`TensorProduct.AlgebraTensorModule.distribBaseChange`. -/
theorem extendScalars_mu_eq (M N : ModuleCat.{u} R) :
    letI := f.toAlgebra
    Functor.LaxMonoidal.μ (ModuleCat.extendScalars.{u, u, u} f) M N =
      (TensorProduct.AlgebraTensorModule.distribBaseChange R A M N).symm.toModuleIso.hom := by
  let := f.toAlgebra
  refine (cancel_mono (Functor.OplaxMonoidal.δ (ModuleCat.extendScalars.{u, u, u} f) M N)).mp
    ((Functor.Monoidal.μ_δ _ _ _).trans ?_)
  rw [extendScalars_delta_eq f M N]
  exact ModuleCat.hom_ext (LinearMap.ext fun z ↦
    ((TensorProduct.AlgebraTensorModule.distribBaseChange R A M N).apply_symm_apply z).symm)

section Uniqueness

universe uR uA v

/-- Two isomorphisms that satisfy `IsTensorBaseChangeIso` are equal. -/
theorem IsTensorBaseChangeIso.hom_eq {R : Type uR} {A : Type uA} [CommRing R] [CommRing A]
    (g : R →+* A) (K L : CochainComplex (ModuleCat.{max uR uA v} R) ℤ)
    {e e' : tensorComplex.{uA, max uR v} ((extensionOfScalarsCochain.{uR, uA, v} g).obj K)
        ((extensionOfScalarsCochain.{uR, uA, v} g).obj L) ≅
      (extensionOfScalarsCochain.{uR, uA, v} g).obj (tensorComplex.{uR, max uA v} K L)}
    (he : IsTensorBaseChangeIso.{uR, uA, v} g K L e)
    (he' : IsTensorBaseChangeIso.{uR, uA, v} g K L e') :
    e.hom = e'.hom := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ HomologicalComplex.mapBifunctor.hom_ext ?_
  intro p q h
  rw [he p q n h, he' p q n h]

end Uniqueness

/-- The isomorphism `extendScalarsMonoidalIso` satisfies `IsTensorBaseChangeIso`. -/
theorem isTensorBaseChangeIso_extendScalarsMonoidalIso
    (K L : CochainComplex (ModuleCat.{u} R) ℤ) :
    IsTensorBaseChangeIso.{u, u, u} f K L (extendScalarsMonoidalIso f K L) := by
  intro p q n h
  rw [← extendScalars_mu_eq f (K.X p) (L.X q)]
  exact ι_extendScalarsMonoidalIso_hom f K L n p q h

/-- An isomorphism that satisfies `IsTensorBaseChangeIso` is `extendScalarsMonoidalIso`. -/
theorem IsTensorBaseChangeIso.hom_eq_extendScalarsMonoidalIso_hom
    (K L : CochainComplex (ModuleCat.{u} R) ℤ)
    {e : tensorComplex.{u, u} ((extensionOfScalarsCochain.{u, u, u} f).obj K)
        ((extensionOfScalarsCochain.{u, u, u} f).obj L) ≅
      (extensionOfScalarsCochain.{u, u, u} f).obj (tensorComplex.{u, u} K L)}
    (he : IsTensorBaseChangeIso.{u, u, u} f K L e) :
    e.hom = (extendScalarsMonoidalIso f K L).hom :=
  IsTensorBaseChangeIso.hom_eq.{u, u, u} f K L he
    (isTensorBaseChangeIso_extendScalarsMonoidalIso f K L)

end CochainComplex.DerivedTensor
