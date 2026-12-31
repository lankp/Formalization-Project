/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ColimitClose/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.PropertiesOfSchemes.AffineExtend.Induction
public import SchemeTheory.PropertiesOfSchemes.Colimit.Basic

/-!
# A quasi-coherent module is the colimit of its submodules of finite type

Let `F` be a quasi-coherent module on a quasi-compact and quasi-separated scheme.

## Main definitions

* `DCAG.AlgebraicGeometry.SpanSubsheafSections.isColimitFiniteTypeQuasicoherentSubobjectCocone`: `F`
  is the colimit of its quasi-coherent submodules of finite type.

## Main results

* `DCAG.AlgebraicGeometry.SpanSubsheafSections.affineSections_of_qcqs`: every section of `F` over an
  affine open is a section of a quasi-coherent submodule of finite type of `F`.

## References

* [Stacks Project, Tag 01PG](https://stacks.math.columbia.edu/tag/01PG)
* [Stacks Project, Tag 01PF](https://stacks.math.columbia.edu/tag/01PF)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.SpanSubsheafSections

open DCAG.AlgebraicGeometry.SubmodulePrimitives DCAG.AlgebraicGeometry.SubmoduleRestrict
open DCAG.AlgebraicGeometry.FiniteTypeSubsheafExtension
open DCAG.AlgebraicGeometry.SpanSubsheaf

/-- A global section `t` lies in the span over `⊤` of the restrictions of `t`. -/
theorem mem_spanRestrictFamily_top {Y : Scheme.{u}} [IsAffine Y] (M : Y.Modules)
    [M.IsQuasicoherent] (t : Γ(M, ⊤)) :
    t ∈ spanRestrictFamily M {t} ⟨⊤, isAffineOpen_top Y⟩ := by
  refine Submodule.subset_span ⟨t, rfl, ?_⟩
  simp

/-- A global section of a quasi-coherent module on an affine scheme is a section of the submodule it
generates. -/
theorem mem_obj_spanRestrictSubsheaf_top {Y : Scheme.{u}} [IsAffine Y] (M : Y.Modules)
    [M.IsQuasicoherent] (t : Γ(M, ⊤)) :
    t ∈ (spanRestrictSubsheaf M {t}).obj (op (⊤ : Y.Opens)) :=
  (obj_spanRestrictSubsheaf M {t} ⟨⊤, isAffineOpen_top Y⟩).ge (mem_spanRestrictFamily_top M t)

/-- Every section over an affine open of a quasi-coherent module on a quasi-compact and
quasi-separated scheme is a section of a quasi-coherent submodule of finite type. -/
theorem affineSections_of_qcqs {X : Scheme.{u}} (F : X.Modules)
    [CompactSpace X] [QuasiSeparatedSpace X] [F.IsQuasicoherent] :
    FiniteTypeSubobjectColimit.AffineSections F := by
  intro U s
  have : IsAffine U.1.toScheme := U.2
  set s' : Γ(F.restrict U.1.ι, ⊤) := F.presheaf.map (homOfLE (U.1.ι_image_le ⊤)).op s
  obtain ⟨N, hNqc, hNft, hNres⟩ :=
    exists_isFiniteType_submodule_restrictTo_eq_of_qcqs U.2.isCompact
      (spanRestrictSubsheaf (F.restrict U.1.ι) {s'})
      (isQuasicoherent_spanRestrictSubsheaf _ _)
      (isFiniteType_spanRestrictSubsheaf _ (Set.finite_singleton _))
  have hres : s' ∈ (restrictTo U.1.ι N).obj (op (⊤ : U.1.toScheme.Opens)) :=
    Eq.mpr
      (congrArg (fun Q : (F.restrict U.1.ι).Submodule ↦
          s' ∈ Q.obj (op (⊤ : U.1.toScheme.Opens))) hNres)
      (mem_obj_spanRestrictSubsheaf_top (F.restrict U.1.ι) _)
  have hsU : s ∈ N.obj (op U.1) := by
    refine N.isSheaf s fun x hx ↦ ?_
    exact ⟨U.1.ι ''ᵁ ⊤, homOfLE (U.1.ι_image_le ⊤),
      (mem_restrictTo U.1.ι N _).1 hres, ⟨⟨x, hx⟩, trivial, rfl⟩⟩
  have hobj := @obj_ofHom_of_mono X F _ (submoduleι N) (mono_submoduleι N) U.1
  rw [ofHom_submoduleι N] at hobj
  obtain ⟨t, ht⟩ := hobj.le hsU
  refine ⟨⟨N.toSubobject,
    SubmoduleRelativeLocality.isQuasicoherent_of_iso (toSubobjectIso N).symm hNqc,
    AlgebraicGeometry.Modules.isFiniteType_of_iso (toSubobjectIso N).symm hNft⟩,
    (toSubobjectIso N).inv.app U.1 t, ?_⟩
  have hinv : (toSubobjectIso N).inv ≫ (N.toSubobject).arrow = submoduleι N :=
    (Iso.inv_comp_eq _).2 (toSubobjectIso_hom_comp N).symm
  exact (congrArg (fun f : (N.toSheafOfModules : X.Modules) ⟶ F ↦
    Scheme.Modules.Hom.app f U.1 t) hinv).trans ht

/-- A quasi-coherent module on a quasi-compact and quasi-separated scheme is the colimit of its
quasi-coherent submodules of finite type. -/
@[stacks 01PG "colimit"]
def isColimitFiniteTypeQuasicoherentSubobjectCocone {X : Scheme.{u}} (F : X.Modules)
    [CompactSpace X] [QuasiSeparatedSpace X] [F.IsQuasicoherent] :
    Limits.IsColimit (finiteTypeQuasicoherentSubobjectCocone F) :=
  FiniteTypeSubobjectColimit.isColimitOfAffineSections F (affineSections_of_qcqs F)

end DCAG.AlgebraicGeometry.SpanSubsheafSections
