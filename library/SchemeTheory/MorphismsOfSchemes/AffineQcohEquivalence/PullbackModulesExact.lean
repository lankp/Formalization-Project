/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineQcohEquivalence/PullbackModulesExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ConnectivityOnABasis
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedExtOnAnOpen
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.CohomologyOnSites.DerivedSections.SheafificationOfTheCohomologyPresheaf
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.DerivedCategories.ComponentIso
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatColimits
public import Preliminaries.SheavesOnSpaces.OpenImmersion.Restriction
public import Preliminaries.SheavesOnSpaces.RingedSpace.FlatModulePullback
public import Preliminaries.SheavesOnSpaces.RingedSpace.PushforwardStructureSheaf
public import Preliminaries.SitesAndSheaves.GlobalSections
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.ClosedImmersion
public import SchemeTheory.MorphismsOfSchemes.AffinePushforwardStalk.Basic
public import SchemeTheory.MorphismsOfSchemes.AffineQcohEquivalence.Basic

/-!
# Exactness of the left adjoint of an affine direct image

Let `f : X ⟶ S` be an affine morphism. The functor `𝒢 ↦ f^*𝒢 ⊗_{f^* f_* 𝒪_X} 𝒪_X` from `f_*
𝒪_X`-modules to `𝒪_X`-modules is exact.

## Main results

* `DCAG.AlgebraicGeometry.AffineQcohEquivalence.isFlat_pushforwardRingedMap`: the morphism of ringed
  spaces `(X, 𝒪_X) ⟶ (S, f_* 𝒪_X)` is flat.
* `DCAG.AlgebraicGeometry.AffineQcohEquivalence.pullbackModulesIsoModulePullback`: the functor is
  the pullback under this morphism.
* `DCAG.AlgebraicGeometry.AffineQcohEquivalence.preservesFiniteLimits_pullbackModules`: it preserves
  finite limits.

## References

* [Stacks Project, Tag 0AVW](https://stacks.math.columbia.edu/tag/0AVW)
* [Stacks Project, Tag 02N4](https://stacks.math.columbia.edu/tag/02N4)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.AlgebraicGeometry.AffineQcohEquivalence

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- For an affine open `U` of `S` and a point `x` over `U`, the complement of the prime of `f x`
maps into the complement of the prime of `x`. -/
private theorem algebraMapSubmonoid_primeCompl_le {f : X ⟶ S} {U : S.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen (f ⁻¹ᵁ U)) {x : X} (hx : f x ∈ U) :
    letI := (f.app U).hom.toAlgebra
    Algebra.algebraMapSubmonoid Γ(X, f ⁻¹ᵁ U) (hU.primeIdealOf ⟨f x, hx⟩).asIdeal.primeCompl ≤
      (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl := by
  rintro _ ⟨r, hr, rfl⟩
  refine (hV.mem_primeCompl_iff_mem_basicOpen hx _).mpr ?_
  change x ∈ X.basicOpen (f.app U r)
  rw [← Scheme.preimage_basicOpen]
  exact (hU.mem_primeCompl_iff_mem_basicOpen hx r).mp hr

/-- The germ at `f x` of a section of `f_* 𝒪_X` over `U` goes to its germ at `x` as a section of
`𝒪_X` over `f⁻¹(U)`. -/
private theorem germ_comp_stalkMap_pushforwardRingedMap {U : S.Opens} {x : X} (hx : f.base x ∈ U) :
    (f.base _* X.presheaf).germ U (f.base x) hx ≫
        (RingedSpace.toPushforward (X := X.toRingedSpace) f.base).hom.stalkMap x =
      X.presheaf.germ (f ⁻¹ᵁ U) x hx :=
  (PresheafedSpace.stalkMap_germ (RingedSpace.toPushforward (X := X.toRingedSpace) f.base).hom
    U x hx).trans (Category.id_comp _)

/-- For an affine morphism `f : X ⟶ S`, the morphism of ringed spaces `(X, 𝒪_X) ⟶ (S, f_* 𝒪_X)` is
flat. -/
theorem isFlat_pushforwardRingedMap [IsAffineHom f] :
    AlgebraicGeometry.IsFlat (RingedSpace.toPushforward (X := X.toRingedSpace) f.base) := by
  intro x
  obtain ⟨U, (hU : IsAffineOpen U), hsU, -⟩ :=
    Opens.isBasis_iff_nbhd.mp S.isBasis_affineOpens (Opens.mem_top (f.base x))
  have hV : IsAffineOpen (f ⁻¹ᵁ U) := hU.preimage f
  have hxV : x ∈ f ⁻¹ᵁ U := hsU
  let _ : Algebra Γ(S, U) Γ(X, f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
  let _ : Algebra Γ(X, f ⁻¹ᵁ U) ((f.base _* X.presheaf).stalk (f.base x)) :=
    ((f.base _* X.presheaf).germ U (f.base x) hsU).hom.toAlgebra
  let _ : Algebra Γ(X, f ⁻¹ᵁ U) (X.presheaf.stalk x) :=
    (X.presheaf.germ (f ⁻¹ᵁ U) x hxV).hom.toAlgebra
  let φ : (f.base _* X.presheaf).stalk (f.base x) ⟶ X.presheaf.stalk x :=
    (RingedSpace.toPushforward (X := X.toRingedSpace) f.base).hom.stalkMap x
  let _ : Algebra ((f.base _* X.presheaf).stalk (f.base x)) (X.presheaf.stalk x) := φ.hom.toAlgebra
  have : IsSeparated f := .of_isAffineHom f
  have h1 := hU.isLocalization_pushforwardStalk f hsU
  have h2 : IsLocalization.AtPrime (X.presheaf.stalk x) (hV.primeIdealOf ⟨x, hxV⟩).asIdeal :=
    hV.isLocalization_stalk ⟨x, hxV⟩
  have htower : IsScalarTower Γ(X, f ⁻¹ᵁ U) ((f.base _* X.presheaf).stalk (f.base x))
      (X.presheaf.stalk x) := by
    exact IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom
      (germ_comp_stalkMap_pushforwardRingedMap f hsU).symm)
  have := IsLocalization.isLocalization_of_submonoid_le
    ((f.base _* X.presheaf).stalk (f.base x)) (X.presheaf.stalk x) _ _
    (algebraMapSubmonoid_primeCompl_le hU hV hsU)
  exact (IsLocalization.flat (X.presheaf.stalk x) ((hV.primeIdealOf ⟨x, hxV⟩).asIdeal.primeCompl.map
      (algebraMap Γ(X, f ⁻¹ᵁ U) ((f.base _* X.presheaf).stalk (f.base x)))) :
    Module.Flat ((f.base _* X.presheaf).stalk (f.base x)) (X.presheaf.stalk x))

/-- The functor `pullbackModules f` is the pullback of modules under `(X, 𝒪_X) ⟶ (S, f_* 𝒪_X)`. -/
def pullbackModulesIsoModulePullback :
    pullbackModules f ≅ modulePullback (RingedSpace.toPushforward (X := X.toRingedSpace) f.base) :=
  (pullbackPushforwardAdjunction f).leftAdjointUniq
    (modulePullbackPushforwardAdjunction (RingedSpace.toPushforward (X := X.toRingedSpace) f.base))

/-- For an affine morphism `f`, the functor `pullbackModules f` preserves finite limits. -/
instance preservesFiniteLimits_pullbackModules [IsAffineHom f] :
    PreservesFiniteLimits (pullbackModules f) :=
  @preservesFiniteLimits_of_natIso _ _ _ _ _ _ (pullbackModulesIsoModulePullback f).symm
    (preservesFiniteLimits_modulePullback_of_isFlat
      (RingedSpace.toPushforward (X := X.toRingedSpace) f.base) (isFlat_pushforwardRingedMap f))

end DCAG.AlgebraicGeometry.AffineQcohEquivalence

end
