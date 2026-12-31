/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QcohShortExact/QcohExtension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.RingTheory.Flat.LocallyFree
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.MorphismsOfSchemes.AffineQcohPushforward.Basic
public import Preliminaries.SheavesOfModules.SheafRankOne.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOneLocal
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Preliminaries.CohomologyOfSheaves.CechVanishingCriteria.SurjectiveOnSections
public import Preliminaries.CohomologyOfSheaves.SectionsExact.LongExactSequence
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.Modules.CoherentLocal
public import SchemeTheory.CohomologyOfSchemes.SectionEpiAffine.Basic
public import SchemeTheory.Schemes.AffineQcohPushforward.Colimits
public import SchemeTheory.Schemes.ModuleSpecGammaAdditive
public import SchemeTheory.Schemes.Modules.TildeExactness
public import SchemeTheory.Schemes.QcohLimits.Basic

/-!
# Extensions of quasi-coherent modules

## Main results

* `DCAG.SectionEpiAffine.surjective_app_of_shortExact`: for a short exact sequence of
  modules `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` on a scheme with `F₁` quasi-coherent, `F₂(U) → F₃(U)` is surjective
  for every affine open `U`.
* `DCAG.AlgebraicGeometry.QcohExtension.shortExact_map_moduleSpecΓFunctor`: on `Spec R` the sequence
  of the modules of global sections is short exact.
* `DCAG.AlgebraicGeometry.QcohExtension.isQuasicoherent_X₂_of_shortExact`: if `F₁` and `F₃` are
  quasi-coherent, so is `F₂`.

## References

* [Stacks Project, Tag 01IE](https://stacks.math.columbia.edu/tag/01IE)
* [Stacks Project, Tag 01EU](https://stacks.math.columbia.edu/tag/01EU)
* [Stacks Project, Tag 01XB](https://stacks.math.columbia.edu/tag/01XB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.QcohExtension

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryProducts
attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryCoproducts

/-! ### Sections over an affine open -/

/-- A finite-limit-preserving additive functor sends a short exact sequence to a short exact
sequence as soon as it preserves the epimorphism `S.g`. -/
private theorem shortExact_map_of_preservesFiniteLimits {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    (S : ShortComplex C) (hS : S.ShortExact) (hg : Epi (F.map S.g)) : (S.map F).ShortExact :=
  let hL := (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono F).1 inferInstance S hS
  { exact := hL.1, mono_f := hL.2, epi_g := hg }

section Spec

variable {R : CommRingCat.{u}}

/-- The functor of global sections on `Spec R`, with values in `R`-modules, is a right adjoint. -/
instance isRightAdjoint_moduleSpecΓFunctor : (moduleSpecΓFunctor (R := R)).IsRightAdjoint :=
  ⟨_, ⟨tilde.adjunction⟩⟩

/-- The global sections of a short exact sequence on `Spec R` with quasi-coherent first term form a
short exact sequence. -/
theorem shortExact_map_moduleSpecΓFunctor (S : ShortComplex (Spec R).Modules)
    (hS : S.ShortExact) (h₁ : S.X₁.IsQuasicoherent) :
    (S.map (moduleSpecΓFunctor (R := R))).ShortExact := by
  refine shortExact_map_of_preservesFiniteLimits _ S hS ((ModuleCat.epi_iff_surjective _).2 ?_)
  exact DCAG.SectionEpiAffine.surjective_app_of_shortExact _ hS ⊤ (isAffineOpen_top _)

/-- An extension of quasi-coherent modules on `Spec R` is quasi-coherent. -/
@[stacks 01IE, ega "III 1.4.17" "affine case"]
theorem isQuasicoherent_X₂_of_shortExact_spec (S : ShortComplex (Spec R).Modules)
    (hS : S.ShortExact) (h₁ : S.X₁.IsQuasicoherent) (h₃ : S.X₃.IsQuasicoherent) :
    S.X₂.IsQuasicoherent := by
  have hΓ := shortExact_map_moduleSpecΓFunctor S hS h₁
  have := hΓ.epi_g
  have hT : ((S.map (moduleSpecΓFunctor (R := R))).map (tilde.functor R)).ShortExact :=
    shortExact_map_of_preservesFiniteLimits _ _ hΓ inferInstance
  let φ : (S.map (moduleSpecΓFunctor (R := R))).map (tilde.functor R) ⟶ S :=
    { τ₁ := Scheme.Modules.fromTildeΓ S.X₁
      τ₂ := Scheme.Modules.fromTildeΓ S.X₂
      τ₃ := Scheme.Modules.fromTildeΓ S.X₃
      comm₁₂ := ((Scheme.Modules.fromTildeΓNatTrans (R := R)).naturality S.f).symm
      comm₂₃ := ((Scheme.Modules.fromTildeΓNatTrans (R := R)).naturality S.g).symm }
  rw [isQuasicoherent_iff_isIso_fromTildeΓ]
  exact ShortComplex.isIso₂_of_shortExact_of_isIso₁₃' φ hT hS
    ((isQuasicoherent_iff_isIso_fromTildeΓ _).1 h₁)
    ((isQuasicoherent_iff_isIso_fromTildeΓ _).1 h₃)

end Spec

/-- An extension of quasi-coherent modules on a scheme is quasi-coherent. -/
@[stacks 01LA "the section's item (6), the extension case on an arbitrary scheme: in a short exact
sequence, if the two outer terms are quasi-coherent then so is the middle one"]
theorem isQuasicoherent_X₂_of_shortExact {X : Scheme.{u}} (S : ShortComplex X.Modules)
    (hS : S.ShortExact) (h₁ : S.X₁.IsQuasicoherent) (h₃ : S.X₃.IsQuasicoherent) :
    S.X₂.IsQuasicoherent := by
  refine QuasicoherentColimits.isQuasicoherent_of_restrict_affineOpens _ fun ⟨U, hU⟩ ↦ ?_
  replace hU : IsAffineOpen U := hU
  have hexact : PreservesFiniteLimits (Scheme.Modules.restrictFunctor hU.fromSpec) := inferInstance
  have hadd : (Scheme.Modules.restrictFunctor hU.fromSpec).Additive :=
    Functor.additive_of_preservesBinaryBiproducts _
  have := hS.epi_g
  have hSpec : (S.map (Scheme.Modules.restrictFunctor hU.fromSpec)).ShortExact :=
    shortExact_map_of_preservesFiniteLimits _ S hS (Functor.map_epi _ S.g)
  have h1 : (S.X₂.restrict hU.fromSpec).IsQuasicoherent :=
    isQuasicoherent_X₂_of_shortExact_spec _ hSpec
      (Scheme.Modules.isQuasicoherent_restrictFunctor hU.fromSpec S.X₁)
      (Scheme.Modules.isQuasicoherent_restrictFunctor hU.fromSpec S.X₃)
  have iso : (S.X₂.restrict hU.fromSpec).restrict hU.isoSpec.hom ≅ S.X₂.restrict U.ι :=
    ((Scheme.Modules.restrictFunctorComp hU.isoSpec.hom hU.fromSpec).app S.X₂).symm ≪≫
      (Scheme.Modules.restrictFunctorCongr hU.isoSpec_hom_fromSpec).app S.X₂
  exact (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf).prop_of_iso iso inferInstance

end DCAG.AlgebraicGeometry.QcohExtension
