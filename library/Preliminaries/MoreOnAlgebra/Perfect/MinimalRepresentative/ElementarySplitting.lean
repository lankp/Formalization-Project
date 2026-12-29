/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Perfect/MinimalRepresentative/ElementarySplitting.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Homology.HomologicalComplexBiprod
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.RingTheory.Extension.Presentation.Submersive
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
public import Preliminaries.CommutativeAlgebra.Matrix.CommSemiring
public import Preliminaries.CommutativeAlgebra.Homology.FiniteFreeComplex.BoundedFreeComplex
public import Preliminaries.CommutativeAlgebra.Homology.FiniteFreeComplex.TrivialIsoOfExact
public import Preliminaries.CommutativeAlgebra.Homology.FiniteFreeComplex.ReductionModNonzerodivisor
public import Preliminaries.MoreOnAlgebra.Projective.Nakayama
public import Preliminaries.MoreOnAlgebra.Projective.StablyFreeLift
public import Preliminaries.MoreOnAlgebra.DerivedCategory.MapHomologyIso
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Flat
public import Preliminaries.MoreOnAlgebra.Perfect.Basic
public import Preliminaries.MoreOnAlgebra.Perfect.Defs
public import Preliminaries.MoreOnAlgebra.Perfect.FibreCriterion.FibreCohomologyVanishing
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Smooth.Local
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Locality
public import Preliminaries.MoreOnAlgebra.Perfect.Lifting
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Characterization
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalars

/-!
# Minimal representatives: splitting off elementary complexes

Two bounded complexes of finite projective modules with isomorphic images in the derived category
are homotopy equivalent, and stay so after extension of scalars to a localization. Over a local
ring a bounded complex of finite free modules is isomorphic to the direct sum of a complex whose
differential entries lie in the maximal ideal and finitely many elementary two-term complexes, and
each elementary complex is the mapping cone of the identity of a rank-one free module concentrated
in one degree (`cochainComplex_exists_iso_biprod_mappingCone_single`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CochainComplex.DerivedExtensionScalars

open scoped TensorProduct ChangeOfRings

universe u v

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.Perfect

private theorem homotopyEquivOfDerivedIso
    {R : Type u} [CommRing R]
    (M N : CochainComplex (ModuleCat.{max v u} R) ℤ)
    [M.IsKProjective] [N.IsKProjective]
    (e : (DerivedCategory.Q).obj M ≅ (DerivedCategory.Q).obj N) :
    Nonempty (HomotopyEquiv M N) := by
  let E : (DerivedCategory.Qh).obj ((HomotopyCategory.quotient _ _).obj M) ≅
      (DerivedCategory.Qh).obj ((HomotopyCategory.quotient _ _).obj N) :=
    (DerivedCategory.quotientCompQhIso _).app M ≪≫ e ≪≫
      ((DerivedCategory.quotientCompQhIso _).app N).symm
  obtain ⟨f, hf⟩ :=
    (CochainComplex.IsKProjective.Qh_map_bijective M
      ((HomotopyCategory.quotient _ _).obj N)).surjective E.hom
  obtain ⟨g, hg⟩ :=
    (CochainComplex.IsKProjective.Qh_map_bijective N
      ((HomotopyCategory.quotient _ _).obj M)).surjective E.inv
  have hfg : f ≫ g = 𝟙 _ :=
    (CochainComplex.IsKProjective.Qh_map_bijective M
      ((HomotopyCategory.quotient _ _).obj M)).injective (by
      rw [Functor.map_comp, hf, hg, E.hom_inv_id]
      simp)
  have hgf : g ≫ f = 𝟙 _ :=
    (CochainComplex.IsKProjective.Qh_map_bijective N
      ((HomotopyCategory.quotient _ _).obj N)).injective (by
      rw [Functor.map_comp, hg, hf, E.inv_hom_id]
      simp)
  exact ⟨HomotopyCategory.homotopyEquivOfIso
    { hom := f, inv := g, hom_inv_id := hfg, inv_hom_id := hgf }⟩

private theorem restrictScalars_preservesEpimorphisms
    {R : Type u} {S : Type u} [CommRing R] [CommRing S] (f : R →+* S) :
    (ModuleCat.restrictScalars.{max v u, u, u} f).PreservesEpimorphisms :=
  ⟨fun g hg => (ModuleCat.epi_iff_surjective _).mpr
    ((ModuleCat.epi_iff_surjective g).mp hg)⟩

private theorem projective_extendScalars
    {R : Type u} {S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (P : ModuleCat.{max v u} R) (hprojective : Projective P) :
    Projective ((ModuleCat.extendScalars.{u, u, max v u} f).obj P) := by
  let := restrictScalars_preservesEpimorphisms.{u, v} f
  exact (ModuleCat.extendRestrictScalarsAdj f).map_projective P hprojective

private theorem finite_extendScalars
    {R : Type u} {S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (P : ModuleCat.{max v u} R) (hfinite : Module.Finite R P) :
    Module.Finite S ((ModuleCat.extendScalars.{u, u, max v u} f).obj P) := by
  let : Module.Finite R P := hfinite
  let : Algebra R S := f.toAlgebra
  have heq : (inferInstance : Module R S) = Module.compHom S f :=
    Module.ext' _ _ (by intro r s; rfl)
  cases heq
  exact Module.Finite.base_change R S P

private lemma isIso_of_isIso_reduction
    {R : Type u} [CommRing R] (I : Ideal R)
    (hI : ∀ x ∈ I, IsUnit (1 + x))
    {M N : ModuleCat.{max v u} R}
    [Module.Finite R M] [Module.Projective R M]
    [Module.Finite R N] [Module.Projective R N]
    (f : M ⟶ N) [IsIso ((ModuleCat.extendScalars (Ideal.Quotient.mk I)).map f)] :
    IsIso f := by
  rw [ConcreteCategory.isIso_iff_bijective]
  apply lift_iso_of_quot_iso I hI f.hom
  let eM := TensorProduct.quotTensorEquivQuotSMul M I
  let eN := TensorProduct.quotTensorEquivQuotSMul N I
  have h : inducedQuot I f.hom =
      eN.toLinearMap ∘ₗ
        ((f.hom.baseChange (R ⧸ I)).restrictScalars R) ∘ₗ
          eM.symm.toLinearMap := by
    apply LinearMap.ext
    intro x
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    simp [eM, eN, inducedQuot]
  rw [h]
  have ht : Function.Bijective (f.hom.baseChange (R ⧸ I)) :=
    (ConcreteCategory.isIso_iff_bijective
      ((ModuleCat.extendScalars (Ideal.Quotient.mk I)).map f)).mp inferInstance
  exact eN.bijective.comp (ht.comp eM.symm.bijective)

end DCAG.Perfect
