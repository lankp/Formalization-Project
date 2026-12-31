/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Quot/TwistedEulerCharacteristic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.NumericalIntersection
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentModules
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.CoherentSituation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackInvertible
public import Preliminaries.Categories.Functor.ConjugateHom
public import Preliminaries.CohomologyOfSheaves.Category.ModuleCat.Sheaf.EtaSheaf
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.CohomologyOnSites.Perfect.PerfectObjects
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.Sheaf.RingPresheaf
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStandardOpenScalars
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.SymmetricAlgebraGrading
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineVeroneseNaturality
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistGlue.Basic
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly

/-!
# The Euler characteristic of a module along a ring map to the global functions

Let `F` be an algebraic space, `k` a field and `k ⟶ Γ(F, 𝒪_F)` a ring map.

## Main definitions

* `AlgebraicGeometry.Space.globalSectionsRingHom`: the ring map `Γ(V, 𝒪_V) ⟶ Γ(F, 𝒪_F)` of a
  morphism `F ⟶ V` to a scheme
* `AlgebraicGeometry.Space.eulerCharacteristicAlong`: `∑ᵢ (-1)ⁱ dim_k Hⁱ(F, M)`

## Main results

* `AlgebraicGeometry.Space.eulerCharacteristicAlong_congr`: it depends on `M` only up to isomorphism

## References

* [Stacks Project, Tag 0DNF](https://stacks.math.columbia.edu/tag/0DNF)
* [Stacks Project, Tag 0DN1](https://stacks.math.columbia.edu/tag/0DN1)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space

section GlobalSections

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- The composite of an étale chart `U ⟶ F` and a morphism `φ : F ⟶ V` to a scheme. -/
def chartToScheme {V : BigFppfOver B S hS} (φ : F ⟶ yoneda.obj V) (U : SmallEtale B S hS F) :
    (SmallEtale.toOver B S hS F).obj U ⟶ V :=
  Yoneda.fullyFaithful.preimage (U.obj.hom ≫ φ)

/-- Let `g : U ⟶ U'` be a morphism of étale charts of `F`, and `φ : F ⟶ V` a morphism to a scheme.
Then `U ⟶ U' ⟶ V` is `U ⟶ V`. -/
theorem chartToScheme_naturality {V : BigFppfOver B S hS} (φ : F ⟶ yoneda.obj V)
    {U U' : SmallEtale B S hS F} (g : U ⟶ U') :
    (SmallEtale.toOver B S hS F).map g ≫ chartToScheme B S hS F φ U' =
      chartToScheme B S hS F φ U := by
  apply Yoneda.fullyFaithful.map_injective
  simp only [chartToScheme, Functor.map_comp, Functor.FullyFaithful.map_preimage]
  rw [← Category.assoc]
  congr 1
  exact CostructuredArrow.w g.hom

/-- The ring map `Γ(V, 𝒪_V) ⟶ Γ(F, 𝒪_F)` of a morphism `φ : F ⟶ V` from an algebraic space to a
scheme. -/
def globalSectionsRingHom {V : BigFppfOver B S hS} (φ : F ⟶ yoneda.obj V) :
    Scheme.Γ.obj (op ((BigFppfOver.toScheme B S hS).obj V)) →+*
      DCAG.Cohomology.SiteModules.GlobalSectionRing
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)) :=
  (RingHom.pi fun U : (SmallEtale B S hS F)ᵒᵖ ↦ (Scheme.Γ.map
      ((BigFppfOver.toScheme B S hS).map (chartToScheme B S hS F φ U.unop)).op).hom).codRestrict _
    fun a U U' g ↦ by
      change (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map
          (chartToScheme B S hS F φ U.unop)).op ≫
        Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map
          ((SmallEtale.toOver B S hS F).map g.unop)).op).hom a = _
      rw [← Functor.map_comp, ← op_comp, ← Functor.map_comp]
      exact congrArg (fun k ↦ (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map k).op).hom a)
        (chartToScheme_naturality B S hS F φ (U := U'.unop) (U' := U.unop) g.unop)

/-- The sum `∑ᵢ (-1)ⁱ dim_k Hⁱ(F, M)` for an `𝒪_F`-module `M`, with the cohomology groups as vector
spaces over `k` by a ring map `ψ : k ⟶ Γ(F, 𝒪_F)`. -/
def eulerCharacteristicAlong (k : Type u) [Field k]
    (ψ : k →+* DCAG.Cohomology.SiteModules.GlobalSectionRing
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)))
    (M : Modules.{u, u} B S hS F hF) : ℤ :=
  ∑ᶠ i : ℕ, (-1 : ℤ) ^ i * (Module.finrank k
    ((ModuleCat.restrictScalars ψ).obj
      ((DCAG.Cohomology.SiteModules.globalModuleCohomology.{u + 1, u, u, u + 1}
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)) i).obj
        (SheafOfModules.uliftForPresentation.{u + 1, u, u, u, u + 1} M))) : ℤ)

/-- Isomorphic modules have the same Euler characteristic. -/
theorem eulerCharacteristicAlong_congr (k : Type u) [Field k]
    (ψ : k →+* DCAG.Cohomology.SiteModules.GlobalSectionRing
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)))
    {M N : Modules.{u, u} B S hS F hF} (e : M ≅ N) :
    eulerCharacteristicAlong B S hS F hF k ψ M = eulerCharacteristicAlong B S hS F hF k ψ N := by
  unfold eulerCharacteristicAlong
  congr 1
  funext i
  congr 2
  exact LinearEquiv.finrank_eq
    ((ModuleCat.restrictScalars ψ).mapIso
      ((DCAG.Cohomology.SiteModules.globalModuleCohomology.{u + 1, u, u, u + 1}
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)) i).mapIso
        (uliftForPresentationMapIso.{u, 0} B S hS F hF e))).toLinearEquiv

end GlobalSections

end AlgebraicGeometry.Space
