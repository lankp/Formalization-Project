/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/SupportedSections/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.Topology.Constructible
public import SchemeTheory.Schemes.QcohLimits.Basic
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentBaseChange
public import SchemeTheory.PropertiesOfSchemes.SupportedSections
public import SchemeTheory.MoreOnFlatness.MoreMorphisms.AlmostBlowUp.SupportedSections
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.SliceRestriction
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.PresentationDescent
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.BasicOpenLocalization
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.Pushforward
public import Preliminaries.Tags.StacksAttribute

/-!
# Quasi-coherence of the sections supported in a closed subset

Let `Z` be a closed subset of a scheme whose open complement is retrocompact, and let `F` be a
quasi-coherent module. The subsheaf of `F` of sections all of whose germs outside `Z` vanish is
again quasi-coherent.

On an affine open the supported sections admit a purely algebraic description: they are the
sections annihilated by a power of any finitely generated ideal cutting out the closed subset
there.

## Main results

* `AlgebraicGeometry.supportedSectionsSubmodule_isQuasicoherent`: the supported-sections
  submodule sheaf of a quasi-coherent module is quasi-coherent.

## Implementation notes

The submodule sheaf is `AlgebraicGeometry.Scheme.Modules.supportedSectionsSubmodule`, the
construction of [Stacks, Tag 084L]. It is identified with the kernel of the unit
`F ⟶ j_* (F|_{Zᶜ})` of the restriction-pushforward adjunction along the inclusion `j` of the
complement: a section over `U` has all its germs outside `Z` zero exactly when its restriction
to `U ∩ Zᶜ` is zero, which is what that unit computes. Quasi-coherence then comes from the two
closure properties of quasi-coherent modules the kernel is built out of — pushforward along a
quasi-compact quasi-separated morphism, which is [Stacks, Tag 01LC], and kernels. Retrocompactness
of `Zᶜ` is exactly quasi-compactness of `j`, by `IsRetrocompact_iff_isSpectralMap_subtypeVal`;
quasi-separatedness is automatic for the inclusion of an open.

The torsion description is the two implications of the tag read through the annihilator ideal
of the section, `LinearMap.ker (LinearMap.toSpanSingleton _ _ s)`. For the direction that
needs quasi-coherence, every `g` in the ideal has its basic open disjoint from the closed
subset, so the section restricts to zero there; the sections over a basic open of an affine
open are the localization away from `g`
(`DCAG.AlgebraicGeometry.QuasicoherentBaseChange.isLocalizedModule_restrictₗ`), so a power
of `g` annihilates the section, the ideal lies in the radical of the annihilator, and
`Ideal.exists_pow_le_of_le_radical_of_fg` converts that into a single power of the ideal — this
is where finite generation is used. The other direction needs no quasi-coherence: at a point
outside the closed subset some `g` of the ideal is invertible, and then so is the restriction
of `g ^ n`, which kills the restricted section.

## References

* [Stacks Project, Tag 07ZP](https://stacks.math.columbia.edu/tag/07ZP)
* [Stacks Project, Tag 084L](https://stacks.math.columbia.edu/tag/084L)
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry

private noncomputable def complementOpen {X : Scheme.{u}} (Z : Set X)
    (hZ : IsClosed Z) : X.Opens := ⟨Zᶜ, hZ.isOpen_compl⟩

/-- The subsheaf of sections supported on a closed subset with retrocompact complement is
quasicoherent. -/
@[stacks 07ZP "supported_sections_is_quasicoherent"]
public theorem supportedSectionsSubmodule_isQuasicoherent {X : Scheme.{u}} (Z : Set X)
    (hZ : IsClosed Z) (hZc : IsRetrocompact Zᶜ) (F : X.Modules) [F.IsQuasicoherent] :
    (AlgebraicGeometry.Scheme.Modules.supportedSectionsSubmodule Z
      F).toSheafOfModules.IsQuasicoherent := by
  classical
  let V : X.Opens := complementOpen Z hZ
  let j : V.toScheme ⟶ X := V.ι
  let N := AlgebraicGeometry.Scheme.Modules.supportedSectionsSubmodule Z F
  let N' : X.Modules := N.toSheafOfModules
  let ι' : N' ⟶ F := N.ι
  let g : F ⟶ ((Scheme.Modules.pushforward j).obj
      ((Scheme.Modules.restrictFunctor j).obj F)) :=
    (Scheme.Modules.restrictAdjunction j).unit.app F
  have : QuasiCompact j := quasiCompact_iff_isSpectralMap.mpr (by
    change IsSpectralMap (Subtype.val : V → X)
    exact (IsRetrocompact_iff_isSpectralMap_subtypeVal).mp hZc)
  have : ((Scheme.Modules.pushforward j).obj
      ((Scheme.Modules.restrictFunctor j).obj F)).IsQuasicoherent :=
    AlgebraicGeometry.pushforward_isQuasicoherent j ((Scheme.Modules.restrictFunctor j).obj F)
  have hzero : ι' ≫ g = 0 := by
    refine Scheme.Modules.hom_ext _ _ fun U => ?_
    ext s
    exact (supported_iff_restrict_eq_zero Z hZ F U s.1).mp s.2
  let k : N' ⟶ kernel g := kernel.lift g ι' hzero
  have hk : IsIso k := by
    refine Scheme.Modules.Hom.isIso_iff_isIso_app.mpr fun U =>
      (ConcreteCategory.isIso_iff_bijective _).mpr ?_
    have hc : Scheme.Modules.Hom.app k U ≫ (kernel.ι g).app U =
        Scheme.Modules.Hom.app ι' U :=
      congrArg (fun q : N' ⟶ F => Scheme.Modules.Hom.app q U) (kernel.lift_ι g ι' hzero)
    have hcomp (x : Γ(N', U)) := congrArg (fun q => q x) hc
    refine ⟨fun s t hst => Subtype.ext <|
      (hcomp s).symm.trans ((congrArg ((kernel.ι g).app U) hst).trans (hcomp t)), fun t => ?_⟩
    let s : Γ(F, U) := (kernel.ι g).app U t
    have hs : s ∈ N.toSubmodule.obj (op U) := by
      apply (supported_iff_restrict_eq_zero Z hZ F U s).2
      have hz := congrArg
        (fun q : kernel g ⟶ (Scheme.Modules.pushforward j).obj
          ((Scheme.Modules.restrictFunctor j).obj F) => Scheme.Modules.Hom.app q U)
        (kernel.condition g)
      change (kernel.ι g).app U ≫ Scheme.Modules.Hom.app g U = 0 at hz
      have hzt := congrArg (fun q => (ConcreteCategory.hom q) t) hz
      simp only [ConcreteCategory.comp_apply, AddCommGrpCat.hom_zero,
        AddMonoidHom.zero_apply] at hzt
      exact hzt
    have hm : Mono ((Scheme.Modules.toPresheaf X).map (kernel.ι g)) := inferInstance
    exact ⟨⟨s, hs⟩, (AddCommGrpCat.mono_iff_injective _).mp
      ((NatTrans.mono_iff_mono_app _).mp hm (op U)) (hcomp ⟨s, hs⟩)⟩
  exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso (asIso k).symm
    (DCAG.AlgebraicGeometry.QcohLimits.isQuasicoherent_kernel g)

end AlgebraicGeometry

end
