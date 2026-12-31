/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/DerivedTilde/SchemeBiduality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineBiduality
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SchemeCoherentDerivedHom
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackTensorOfToposHom
public import Preliminaries.CohomologyOnSites.DerivedTensor.ExtensionByZeroDerivedAdjunction
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomAdditive
public import Preliminaries.CohomologyOnSites.InternalHom.GlobalDerivedHomLocalization
public import Preliminaries.CohomologyOnSites.InternalHom.StrictlyPerfectInduction
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons
public import Preliminaries.DerivedCategories.HomotopyColimitCoprojections
public import Preliminaries.DerivedCategories.InternalHomComplex
public import Preliminaries.ModulesOnSites.Sheaf.SitePointStalkAdditive
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.CohomologyOfSchemes.Devissage
public import SchemeTheory.CohomologyOfSchemes.IdealPowerSmul.Splitting
public import SchemeTheory.CohomologyOfSchemes.IrreducibleDevissage.IntegralSupport

/-!
# Biduality for complexes with coherent cohomology on a locally Noetherian scheme

Let `X` be a locally Noetherian scheme, `K` a dualizing complex on `X` and `L` an object of `D(𝒪_X)`
with coherent cohomology sheaves. The biduality morphism `L ⟶ R𝓗om(R𝓗om(L, K), K)` of
[Stacks, Tag 0A89] is an isomorphism. The statement is local, and on an affine open `K` and `L` are
associated to a dualizing complex and to a complex with finite cohomology modules
([Stacks, Tag 06Z0]).

## Main results

* `DCAG.Duality.exists_finite_iso_restrictFunctor_of_isCoherent`: over an affine open, an
  object with coherent cohomology is associated to a complex with finite cohomology modules.
* `DCAG.Duality.isIso_derivedBiduality_of_isDualizingComplex`: the biduality morphism is an
  isomorphism.

## References

* [Stacks, Tag 0A89](https://stacks.math.columbia.edu/tag/0A89)
* [Stacks, Tag 06Z0](https://stacks.math.columbia.edu/tag/06Z0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] DCAG.AffineTilde.preservesFiniteColimits_tildeFunctor
  Scheme.Modules.restrictFunctor_preservesFiniteLimits

namespace DCAG.Duality

/-- Affine models of objects with coherent cohomology. Over an affine open `V` of a locally
Noetherian scheme, an object of `D(𝒪_X)` with coherent cohomology sheaves restricts to the
complex associated to an object of `D(Γ(X, V))` with finite cohomology modules, transported along
`V ≅ Spec Γ(X, V)`. -/
theorem exists_finite_iso_restrictFunctor_of_isCoherent {X : Scheme.{u}} [IsLocallyNoetherian X]
    (V : X.Opens) (hV : IsAffineOpen V) (L : DerivedCategory X.Modules)
    (hL : ∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj L).IsCoherent) :
    ∃ M : DerivedCategory (ModuleCat.{u} Γ(X, V)),
      (∀ i : ℤ, Module.Finite Γ(X, V)
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} Γ(X, V)) i).obj M)) ∧
      Nonempty ((Scheme.Modules.restrictFunctor V.ι).mapDerivedCategory.obj L ≅
        (Scheme.Modules.restrictFunctor hV.isoSpec.hom).mapDerivedCategory.obj
          ((tilde.functor Γ(X, V)).mapDerivedCategory.obj M)) := by
  have hR : IsNoetherianRing Γ(X, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  let L₁ := (Scheme.Modules.restrictFunctor V.ι).mapDerivedCategory.obj L
  let L₂ := (Scheme.Modules.restrictFunctor hV.isoSpec.inv).mapDerivedCategory.obj L₁
  have hL₁ := fun i ↦ isCoherent_homology_restrictFunctor_mapDerivedCategory V.ι L i (hL i)
  have hL₂ := fun i ↦
    isCoherent_homology_restrictFunctor_mapDerivedCategory hV.isoSpec.inv L₁ i (hL₁ i)
  obtain ⟨M, ⟨e⟩⟩ := exists_iso_tilde_mapDerivedCategory Γ(X, V) L₂ fun n ↦
    have := hL₂ n
    (DCAG.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent
      ((DerivedCategory.homologyFunctor (Spec Γ(X, V)).Modules n).obj L₂)).1
  refine ⟨M, fun i ↦ finite_homology_of_isCoherent_homology_tilde Γ(X, V) M i
    (isCoherent_of_modulesIso
      ((DerivedCategory.homologyFunctor (Spec Γ(X, V)).Modules i).mapIso e.symm) (hL₂ i)), ⟨?_⟩⟩
  let F := Scheme.Modules.restrictFunctor hV.isoSpec.inv
  let G := Scheme.Modules.restrictFunctor hV.isoSpec.hom
  exact ((DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _
    ((Scheme.Modules.restrictFunctorComp hV.isoSpec.hom hV.isoSpec.inv).symm ≪≫
          Scheme.Modules.restrictFunctorCongr hV.isoSpec.hom_inv_id ≪≫
          Scheme.Modules.restrictFunctorId)).app L₁ ≪≫
        (DCAG.Homology.mapDerivedCategoryIdIso).app L₁).symm ≪≫
    ((DCAG.DerivedFunctor.mapDerivedCategoryCompIso F G).app L₁).symm ≪≫
    G.mapDerivedCategory.mapIso e.symm

/-- Let `V` be an affine open and `L` an object of `D(𝒪_X)` with coherent cohomology. On the slice
site over `V` the restriction of `L` corresponds to the complex associated to an object of
`D(Γ(X, V))` with finite cohomology modules. -/
theorem exists_finite_iso_overFunctor_of_isCoherent {X : Scheme.{u}} [IsLocallyNoetherian X]
    (V : X.Opens) (hV : IsAffineOpen V) (L : DerivedCategory X.Modules)
    (hL : ∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj L).IsCoherent) :
    ∃ M : DerivedCategory (ModuleCat.{u} Γ(X, V)),
      (∀ i : ℤ, Module.Finite Γ(X, V)
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} Γ(X, V)) i).obj M)) ∧
      Nonempty (((Scheme.Modules.overEquiv V).functor).mapDerivedCategory.obj
          ((SheafOfModules.overFunctor.{u} X.ringCatSheaf V).mapDerivedCategory.obj L) ≅
        (tilde.functor Γ(X, V) ⋙
          Scheme.Modules.restrictFunctor hV.isoSpec.hom).mapDerivedCategory.obj M) := by
  let _ := DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteLimits
    (R := X.ringCatSheaf) V
  let _ := DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteColimits
    (R := X.ringCatSheaf) V
  obtain ⟨M, hM, ⟨e⟩⟩ := exists_finite_iso_restrictFunctor_of_isCoherent V hV L hL
  exact ⟨M, hM, ⟨(DCAG.SheafOfModules.derivedOverFunctorEquiv V).app L ≪≫ e ≪≫
    ((DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso (tilde.functor Γ(X, V))
      (Scheme.Modules.restrictFunctor hV.isoSpec.hom)).app M).symm⟩⟩

/-- Biduality on a locally Noetherian scheme. For a dualizing complex `K` on a locally
Noetherian scheme `X` and an object `L` of `D(𝒪_X)` with coherent cohomology sheaves, the
biduality morphism `L ⟶ R𝓗om(R𝓗om(L, K), K)` is an isomorphism. -/
theorem isIso_derivedBiduality_of_isDualizingComplex {X : Scheme.{u}} [IsLocallyNoetherian X]
    (K L : DerivedCategory X.Modules) (hK : IsDualizingComplex K)
    (hL : ∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj L).IsCoherent) :
    IsIso (RingedSite.derivedBiduality (DCAG.SheafOfModules.ringedSite X.sheaf) K L) := by
  refine isIso_derivedBiduality_of_affineModels K L fun V hV ↦ ?_
  have hR : IsNoetherianRing Γ(X, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  obtain ⟨ω, hω, iK⟩ := exists_isDualizingComplex_iso_overFunctor_of_isDualizingComplex V K hV hK
  obtain ⟨M, hM, iL⟩ := exists_finite_iso_overFunctor_of_isCoherent V hV L hL
  exact ⟨ω, M, iK, iL, isIso_derivedBiduality_derivedTilde Γ(X, V) ω M hω hM⟩

end DCAG.Duality
