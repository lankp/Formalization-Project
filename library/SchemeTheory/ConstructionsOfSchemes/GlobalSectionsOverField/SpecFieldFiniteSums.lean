/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GlobalSectionsOverField/SpecFieldFiniteSums.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Mathlib.AlgebraicGeometry.Noetherian
public import SchemeTheory.MoreOnMorphisms.LocalRing
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.Schemes.PseudoCoherentRelative.TildeFiniteFree
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# Complexes on the spectrum of a field concentrated in one degree

Let `k` be a field. A quasi-coherent module of finite type on `Spec k` is a finite direct sum of
copies of the structure sheaf. Hence an object of `D(𝒪_{Spec k})` concentrated in degree `d`, with
quasi-coherent cohomology of finite type, is a finite direct sum of copies of `𝒪_{Spec k}[-d]`.

## Main results

* `AlgebraicGeometry.exists_iso_biproduct_tilde_of_isFiniteType`: the statement for modules, with
  the summands written as `k^~`.
* `AlgebraicGeometry.exists_iso_biproduct_singleFunctor_unit_of_isGE_of_isLE`: the statement for the
  derived category.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {k : Type u} [Field k]

/-- A quasi-coherent module of finite type on the spectrum of a field `k` is a finite direct sum of
copies of `k^~`. -/
theorem exists_iso_biproduct_tilde_of_isFiniteType (M : (Spec (.of k)).Modules)
    [M.IsQuasicoherent] [M.IsFiniteType] :
    ∃ n : ℕ, Nonempty (M ≅ ⨁ fun _ : Fin n ↦
      (tilde.functor (.of k)).obj (ModuleCat.of (CommRingCat.of k) (CommRingCat.of k))) := by
  let R : CommRingCat.{u} := CommRingCat.of k
  let V : ModuleCat.{u} R := moduleSpecΓFunctor.obj M
  have : Module.Finite R V := moduleFinite_of_isFiniteType_qc R M
  let _ : Field (R : Type u) := inferInstanceAs (Field k)
  let b := Module.finBasis R V
  exact ⟨_, ⟨(asIso M.fromTildeΓ).symm ≪≫ (tilde.functor R).mapIso b.equivFun.toModuleIso ≪≫
    DCAG.AffineTilde.tildeFinPi R _⟩⟩

attribute [local instance 100000] HasDerivedCategory.standard

/-- An object of `D(𝒪_{Spec k})` concentrated in degree `d`, whose cohomology in degree `d` is
quasi-coherent of finite type, is a finite direct sum of copies of `𝒪_{Spec k}[-d]`. -/
theorem exists_iso_biproduct_singleFunctor_unit_of_isGE_of_isLE
    (K : DerivedCategory (Spec (.of k)).Modules) (d : ℤ) [K.IsGE d] [K.IsLE d]
    [((DerivedCategory.homologyFunctor (Spec (.of k)).Modules d).obj K).IsQuasicoherent]
    [((DerivedCategory.homologyFunctor (Spec (.of k)).Modules d).obj K).IsFiniteType] :
    ∃ n : ℕ, Nonempty (K ≅ ⨁ fun _ : Fin n ↦
      (DerivedCategory.singleFunctor (Spec (.of k)).Modules d).obj
        (SheafOfModules.unit (Spec (.of k)).ringCatSheaf)) := by
  obtain ⟨Y, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE K d
  let eH : (DerivedCategory.homologyFunctor (Spec (.of k)).Modules d).obj K ≅ Y :=
    (DerivedCategory.homologyFunctor _ d).mapIso e ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso _ d).app Y
  have : Y.IsQuasicoherent :=
    ObjectProperty.prop_of_iso (SheafOfModules.isQuasicoherent (Spec (.of k)).ringCatSheaf) eH
      (inferInstanceAs ((DerivedCategory.homologyFunctor _ d).obj K).IsQuasicoherent)
  have : Y.IsFiniteType := isFiniteType_of_scheme_iso eH
  obtain ⟨n, ⟨f⟩⟩ := exists_iso_biproduct_tilde_of_isFiniteType Y
  exact ⟨n, ⟨e ≪≫ (DerivedCategory.singleFunctor _ d).mapIso f ≪≫
    (DerivedCategory.singleFunctor _ d).mapBiproduct _⟩⟩

end AlgebraicGeometry

end
