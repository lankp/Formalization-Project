/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Quot/TwistedEulerCharacteristic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.CoherentStack
public import SchemeTheory.PropertiesOfSchemes.AlgebraicGeometry.Properties.Noetherian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardIdIso
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.LocallyConstant.Basic
public import Preliminaries.Topology.Noetherian.LocallyConnected
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Set.Finite.Basic
public import Preliminaries.CohomologyOfSheaves.Category.ModuleCat.Sheaf.EtaSheaf
public import Preliminaries.SheavesOfModules.Divisors.TensorPower
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import Preliminaries.CohomologyOnSites.Perfect.PerfectObjects
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerBridge
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerMultiplication
public import Preliminaries.SheavesOfModules.Ample.AmpleCriteria
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafChartRestriction
public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerRestriction
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleHigherPushforwardEtaleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackInvertible
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.NumericalIntersection
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardPresentationExact
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleCompare
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Coherence
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import Preliminaries.ModulesOnSites.Sheaf.SiteFiniteTypeBridge
public import Preliminaries.ModulesOnSites.Sheaf.UniverseLift
public import Preliminaries.ModulesOnSites.Sheaf.UliftTensorPresheaf
public import Preliminaries.ModulesOnSites.Sheaf.TensorEncodings
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionStructureSheafCoherent
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleSummandNoSliceSheafify
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleSummandSheafify
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentQuasicoherence
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FiniteLocallyFreeCoherent
public import SchemeTheory.Descent.LocalProperties.Noetherian
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CohomologyDegreeZero
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.FormalAlgebraization
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GlobalSectionsAlgebra
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianSpaces
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiCompactPointSpace
public import Preliminaries.Topology.Noetherian.Image
public import Preliminaries.Topology.Noetherian.QuasiCompactLocally
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedGlobalFunctions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosed
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedAffineBase
public import Preliminaries.CohomologyOnSites.Topologies.CoherentSectionUniverseLift
public import Preliminaries.Categories.Abelian.RightDerivedPostcompose
public import Preliminaries.Categories.Adjunction.ProjectionFormulaMap
public import Preliminaries.DerivedCategories.Shift.TensorRightOfShiftedUnit
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology

/-!
# The twisted Euler characteristics of a family of coherent sheaves

Let `f : X ⟶ B` be a morphism of algebraic spaces of finite presentation and let `L` be an
invertible `𝒪_X`-module.  For an object `(T ⟶ B, 𝓕)` of `Coh_{X/B}` and a point `t ∈ T`, write
`X_t = X ×_B Spec κ(t)` for the fibre, `𝓕_t` for the pullback of `𝓕` to it and `L_t` for the
pullback of `L`.  Stacks 0DNF considers the function

`n ↦ χ(X_t, 𝓕_t ⊗_{𝒪_{X_t}} L_t^{⊗ n}) = ∑ᵢ (-1)ⁱ dim_{κ(t)} Hⁱ(X_t, 𝓕_t ⊗ L_t^{⊗ n})`.

This file constructs that function.

## Main definitions

* `AlgebraicGeometry.Space.globalSectionsRingHom`: for an algebraic space `F` over `S` and a
  morphism `F ⟶ V` to a scheme over `S`, the ring map `Γ(V, 𝒪_V) ⟶ Γ(F, 𝒪_F)`.
* `AlgebraicGeometry.Space.eulerCharacteristicAlong`: the alternating sum
  `∑ᵢ (-1)ⁱ dim_k Hⁱ(F, M)` of the dimensions of the cohomology of an `𝒪_F`-module over a field
  `k` mapping to `Γ(F, 𝒪_F)`.

## Main results

* `AlgebraicGeometry.Space.eulerCharacteristicAlong_congr`: the Euler characteristic depends on
  the module only up to isomorphism.

## Implementation notes

The cohomology `Hⁱ(X_t, -)` is the cohomology of modules on the small étale ringed site of the
fibre, a module over the ring `Γ(X_t, 𝒪_{X_t})` of global functions; it is regarded as a
`κ(t)`-vector space along the ring map `κ(t) = Γ(Spec κ(t)) ⟶ Γ(X_t, 𝒪_{X_t})` induced by the
projection `X_t ⟶ Spec κ(t)`.  This is `AlgebraicGeometry.Space.cohomologyOverBase` with the
base scheme of the algebraic space replaced by a scheme over it: the fibre `X_t` is an algebraic
space over the same scheme `S` as `X`, and over `Spec κ(t)` through a morphism.

The dimension is `Module.finrank` and the sum is a `finsum`, so the function is defined for every
module; for `𝓕` in `Coh_{X/B}` the cohomology of `𝓕_t ⊗ L_t^{⊗ n}` is finite dimensional and
vanishes in large degrees, the support of `𝓕_t` being proper over `κ(t)`, and then this is the
Euler characteristic of the source.

The twist `L_t^{⊗ n}` is taken as the pullback of `L^{⊗ n}` along the projection `X_t ⟶ X`.
Pullback commutes with tensor products, so this is canonically the `n`-th tensor power of `L_t`,
which is `AlgebraicGeometry.Space.CoherentObject.twistedEuler_eq_fibreTensorPower`; taking it in
this form spares the invertibility of `L_t` as an instance in the definition.

The cohomology is taken with the module universe raised to the universe of the objects of the
small étale site, the universe in which `AlgebraicGeometry.Space.cohomologyOverBase` lives.

## References

* [Stacks Project, Tag 0DNF](https://stacks.math.columbia.edu/tag/0DNF)
* [Stacks Project, Tag 0DN1](https://stacks.math.columbia.edu/tag/0DN1)
* [Stacks Project, Tag 08KB](https://stacks.math.columbia.edu/tag/08KB)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space

section GlobalSections

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- The morphism to a scheme `V` over `S` from the scheme underlying an étale chart of `F`,
through a morphism `φ : F ⟶ V`. -/
def chartToScheme {V : BigFppfOver B S hS} (φ : F ⟶ yoneda.obj V) (U : SmallEtale B S hS F) :
    (SmallEtale.toOver B S hS F).obj U ⟶ V :=
  Yoneda.fullyFaithful.preimage (U.obj.hom ≫ φ)

/-- For a morphism `g : U ⟶ U'` of étale charts of `F`, the composite of the induced morphism of
schemes with `chartToScheme B S hS F φ U'` is `chartToScheme B S hS F φ U`. -/
theorem chartToScheme_naturality {V : BigFppfOver B S hS} (φ : F ⟶ yoneda.obj V)
    {U U' : SmallEtale B S hS F} (g : U ⟶ U') :
    (SmallEtale.toOver B S hS F).map g ≫ chartToScheme B S hS F φ U' =
      chartToScheme B S hS F φ U := by
  apply Yoneda.fullyFaithful.map_injective
  simp only [chartToScheme, Functor.map_comp, Functor.FullyFaithful.map_preimage]
  rw [← Category.assoc]
  congr 1
  exact CostructuredArrow.w g.hom

/-- The ring map `Γ(V, 𝒪_V) ⟶ Γ(F, 𝒪_F)` induced by a morphism `φ : F ⟶ V` from an algebraic
space to a scheme over `S`: a function on `V` is sent to the family of its pullbacks to the étale
charts of `F`. -/
def globalSectionsRingHom {V : BigFppfOver B S hS} (φ : F ⟶ yoneda.obj V) :
    Scheme.Γ.obj (op ((BigFppfOver.toScheme B S hS).obj V)) →+*
      DCAG.Cohomology.SiteModules.GlobalSectionRing
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)) :=
  (RingHom.pi fun U : (SmallEtale B S hS F)ᵒᵖ => (Scheme.Γ.map
      ((BigFppfOver.toScheme B S hS).map (chartToScheme B S hS F φ U.unop)).op).hom).codRestrict _
    fun a U U' g => by
      change (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map
          (chartToScheme B S hS F φ U.unop)).op ≫
        Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map
          ((SmallEtale.toOver B S hS F).map g.unop)).op).hom a = _
      rw [← Functor.map_comp, ← op_comp, ← Functor.map_comp]
      exact congrArg (fun k => (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map k).op).hom a)
        (chartToScheme_naturality B S hS F φ (U := U'.unop) (U' := U.unop) g.unop)

/-- The alternating sum `∑ᵢ (-1)ⁱ dim_k Hⁱ(F, M)` of the dimensions of the cohomology modules
of an `𝒪_F`-module `M` on the small étale site of `F`, each regarded as a `k`-vector space along
a ring map `ψ : k ⟶ Γ(F, 𝒪_F)`. -/
def eulerCharacteristicAlong (k : Type u) [Field k]
    (ψ : k →+* DCAG.Cohomology.SiteModules.GlobalSectionRing
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)))
    (M : Modules.{u, u} B S hS F hF) : ℤ :=
  ∑ᶠ i : ℕ, (-1 : ℤ) ^ i * (Module.finrank k
    ((ModuleCat.restrictScalars ψ).obj
      ((DCAG.Cohomology.SiteModules.globalModuleCohomology.{u + 1, u, u, u + 1}
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)) i).obj
        (SheafOfModules.uliftForPresentation.{u + 1, u, u, u, u + 1} M))) : ℤ)

/-- **The Euler characteristic depends on the module only up to isomorphism.** -/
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

end
