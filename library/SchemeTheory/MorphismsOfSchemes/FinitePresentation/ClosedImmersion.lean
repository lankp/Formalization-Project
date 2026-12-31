/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/FinitePresentation/ClosedImmersion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.IdealSheafSections.Basic
public import SchemeTheory.MoreOnFlatness.SubschemeFinitePresentation
public import SchemeTheory.MorphismsOfSchemes.ClosedImmersionTFAE.Basic
public import SchemeTheory.MorphismsOfSchemes.ConormalComparison.Locality
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic

/-!
# Closed immersions of finite presentation

* `AlgebraicGeometry.finitePresentation_iff_isFiniteType_idealSheaf`: a closed immersion is of
  finite presentation if and only if its ideal sheaf is of finite type.

## References

* [Stacks Project, Tag 01TV](https://stacks.math.columbia.edu/tag/01TV)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits RingedSpaceModuleAdjunction
open DCAG.AlgebraicGeometry.CoherentFinite DCAG.AlgebraicGeometry.CoherentTFAE

universe u

namespace AlgebraicGeometry

/-- A quasi-coherent module is of finite type if and only if its sections over every affine open
form a finite module. -/
private lemma isFiniteType_iff_forall_moduleFinite_sections {X : Scheme.{u}} (F : X.Modules)
    [F.IsQuasicoherent] :
    SheafOfModules.IsFiniteType.{u, u, u} F ↔
      ∀ U : X.affineOpens, Module.Finite Γ(X, U.1) Γ(F, U.1) := by
  refine ⟨fun _ U => finite_sections F U.2, fun h => ?_⟩
  refine (isQuasicoherent_isFiniteType_of_cover_isFiniteTildeOn F
    (exists_affineOpenCover_isFiniteTildeOn F fun U hU => ?_)).2
  have := h ⟨U, hU⟩
  exact isFiniteTildeOn_of_finite_specModule F U hU
    (Module.Finite.equiv (specSectionsEquiv F hU).symm)

/-- For a morphism `i` and an affine open `U`, the sections over `U` of the kernel of
`𝒪_X ⟶ i_* 𝒪_Z` are a finite module if and only if the kernel of the map on sections over `U` is
finitely generated. -/
private theorem finite_sections_idealSheaf_iff_fg_ker {X Z : Scheme.{u}} (i : Z ⟶ X)
    (U : X.affineOpens) :
    Module.Finite Γ(X, U.1) Γ((kernel (SheafOfModules.unitToPushforwardObjUnit
      (structureSheafHom i.toLRSHom.toShHom)) : X.Modules), U.1) ↔
        (RingHom.ker (i.app U.1).hom).FG := by
  let α := SheafOfModules.unitToPushforwardObjUnit (structureSheafHom i.toLRSHom.toShHom)
  let F : X.Modules := kernel α
  let κ : Γ(F, U.1) →ₗ[Γ(X, U.1)] Γ(X, U.1) :=
    { toFun := fun t => ((kernel.ι α).val.app (Opposite.op (U.1 : X.Opens))).hom t
      map_add' := fun a b => map_add _ a b
      map_smul' := fun r t =>
        ((kernel.ι α).val.app (Opposite.op (U.1 : X.Opens))).hom.map_smul r t }
  have hκ : (kernel.ι α ≫ α).val.app (Opposite.op U.1) = 0 :=
    congrArg (fun k => k.val.app (Opposite.op U.1)) (kernel.condition α)
  have hrange : LinearMap.range κ = RingHom.ker (i.app U.1).hom := by
    refine le_antisymm ?_ fun s hs => ?_
    · rintro s ⟨t, rfl⟩
      exact congrArg (fun φ : _ ⟶ _ => ModuleCat.Hom.hom φ t) hκ
    · exact DCAG.ClosedImmersion.exists_idealSheaf_section i U.1 s hs
  let e := LinearEquiv.ofInjective κ (DCAG.Conormal.Locality.idealSheaf_section_injective i U.1)
  rw [← hrange]
  exact ⟨fun _ => Module.Finite.iff_fg.mp (.equiv e),
    fun h => have := Module.Finite.iff_fg.mpr h; .equiv e.symm⟩

/-- A closed immersion is of finite presentation if and only if its ideal sheaf is a module of
finite type (compare Stacks 01TV). -/
@[ega "IV 1.4.5" "closed immersion case"]
public theorem finitePresentation_iff_isFiniteType_idealSheaf {X Z : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] :
    FinitePresentation i ↔
      (DCAG.ClosedImmersion.idealSheaf i.toLRSHom.toShHom).IsFiniteType := by
  let α := SheafOfModules.unitToPushforwardObjUnit (structureSheafHom i.toLRSHom.toShHom)
  let F : X.Modules := kernel α
  have hqc : F.IsQuasicoherent :=
    DCAG.AlgebraicGeometry.ClosedImmersionTFAE.isQuasicoherent_idealSheaf i
  have key (U : X.affineOpens) : Module.Finite Γ(X, U.1) Γ(F, U.1) ↔
      (RingHom.ker (i.app U.1).hom).FG := finite_sections_idealSheaf_iff_fg_ker i U
  refine Iff.trans ?_ (Iff.rfl : SheafOfModules.IsFiniteType.{u, u, u} F ↔
    (DCAG.ClosedImmersion.idealSheaf i.toLRSHom.toShHom).IsFiniteType)
  rw [isFiniteType_iff_forall_moduleFinite_sections F,
    show FinitePresentation i ↔ LocallyOfFinitePresentation i from
      ⟨fun h => h.1, fun h => ⟨h, inferInstance, inferInstance⟩⟩,
    DCAG.Flatness.locallyOfFinitePresentation_iff_app]
  exact ⟨fun h U => (key U).mpr
      (DCAG.Flatness.fg_ker_of_finitePresentation (h U.1 U.2) (i.app_surjective U.1 U.2)),
    fun h U hU => RingHom.FinitePresentation.of_surjective _ (i.app_surjective U hU)
      ((key ⟨U, hU⟩).mp (h ⟨U, hU⟩))⟩

end AlgebraicGeometry

end
