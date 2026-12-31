/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/DualizingComplexes/PolynomialBaseChange/
FiniteInjectiveDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.Dualizing.Complex
public import Preliminaries.MoreOnAlgebra.Homology.InjectiveDimension.Criteria

/-!
# Dualizing complexes and exact functors

Being a dualizing complex is invariant under isomorphism. An exact functor between categories of
modules that preserves finite modules, or modules of finite injective dimension, induces a functor
on derived categories with the same property.

## Main results

* `Dualizing.isDualizingComplex_of_iso`: a complex isomorphic to a dualizing complex is dualizing.
* `Dualizing.finiteInjectiveDimension_mapDerivedCategory`: finite injective dimension under an exact
  functor.
* `Dualizing.finite_homology_mapDerivedCategory`: finite cohomology under an exact functor.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

namespace Dualizing

universe u v w x

/-- A complex isomorphic to a dualizing complex is a dualizing complex. -/
theorem isDualizingComplex_of_iso {A : Type u} [CommRing A] [IsNoetherianRing A]
    {K L : DerivedCategory (ModuleCat.{v} A)} (e : K ≅ L) (hK : IsDualizingComplex K) :
    IsDualizingComplex L where
  finiteInjectiveDimension := by
    obtain ⟨a, b, I, hge, hle, hinj, ⟨eI⟩⟩ := hK.finiteInjectiveDimension
    exact ⟨a, b, I, hge, hle, hinj, ⟨e.symm ≪≫ eI⟩⟩
  finiteCohomology i :=
    have := hK.finiteCohomology i
    Module.Finite.equiv ((DerivedCategory.homologyFunctor _ i).mapIso e).toLinearEquiv
  homothetyQuasiIso I hI := hK.homothetyQuasiIso I (hI.map (· ≪≫ e.symm))

/-- An exact functor that preserves finite modules preserves complexes with finite cohomology. -/
theorem finite_homology_mapDerivedCategory {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (F : ModuleCat.{w} R ⥤ ModuleCat.{x} S) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (hF : ∀ M : ModuleCat.{w} R, Module.Finite R M → Module.Finite S (F.obj M))
    (K : DerivedCategory (ModuleCat.{w} R)) (i : ℤ)
    (hK : Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat.{w} R) i).obj K)) :
    Module.Finite S
      ((DerivedCategory.homologyFunctor (ModuleCat.{x} S) i).obj (F.mapDerivedCategory.obj K)) :=
  (Module.Finite.equiv_iff
    ((DCAG.PseudoCoherence.mapDerivedCategoryHomologyIso F i).app K).toLinearEquiv).mpr (hF _ hK)

/-- An exact functor that sends injective modules to modules of finite injective dimension preserves
the complexes of finite injective dimension. -/
theorem finiteInjectiveDimension_mapDerivedCategory
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Small.{x} S]
    (F : ModuleCat.{w} R ⥤ ModuleCat.{x} S) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (hF : ∀ (M : ModuleCat.{w} R), Injective M →
      ∃ n : ℕ, HasInjectiveDimensionLE (F.obj M) n)
    (K : DerivedCategory (ModuleCat.{w} R))
    (hK : DCAG.InjectiveDimension.HasFiniteInjectiveDimension K) :
    DCAG.InjectiveDimension.HasFiniteInjectiveDimension (F.mapDerivedCategory.obj K) := by
  obtain ⟨a, b, I, hGE, hLE, hI, ⟨e⟩⟩ := hK
  let L : CochainComplex (ModuleCat.{x} S) ℤ :=
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I
  have hGE' : L.IsStrictlyGE a := (CochainComplex.isStrictlyGE_iff L a).mpr fun i hi ↦
    F.map_isZero ((CochainComplex.isStrictlyGE_iff I a).mp hGE i hi)
  have hLE' : L.IsStrictlyLE b := (CochainComplex.isStrictlyLE_iff L b).mpr fun i hi ↦
    F.map_isZero ((CochainComplex.isStrictlyLE_iff I b).mp hLE i hi)
  exact (DCAG.InjectiveDimension.hasFiniteInjectiveDimension_of_bounded
    (F.mapDerivedCategory.obj K)).2 L
    ⟨(F.mapDerivedCategoryFactors.app I).symm ≪≫ F.mapDerivedCategory.mapIso e.symm⟩
    ⟨a, b, hGE', hLE'⟩ fun i ↦ hF _ (hI i)

end Dualizing
