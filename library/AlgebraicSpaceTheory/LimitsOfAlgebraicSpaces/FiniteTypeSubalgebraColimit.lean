/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/FiniteTypeSubalgebraColimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.AffineSectionsOfColimit
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.AlgebraSheafColimits
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FiniteAlgebraSurjectiveSystem
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.QuasicoherentAlgebraFinitePresentationColimit
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.SubalgebraJoinFiniteType
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SymmetricSectionsAlgebraAffine
public import SchemeTheory.TopologiesOnSchemes.FinitePresentationOnSite

/-!
# A quasi-coherent algebra as the colimit of its finite type quasi-coherent subalgebras

Let `𝒜` be a quasi-coherent algebra on an algebraic space whose underlying module is a filtered
colimit of modules of finite presentation. Then `𝒜` is the colimit of its finite type quasi-coherent
subalgebras. If `𝒜` is integral, it is the directed colimit of its finite quasi-coherent
subalgebras.

## Main results

* `AlgebraicGeometry.Space.nonempty_isColimit_finiteTypeSubalgebraCocone_of_presentation`: a
  quasi-coherent algebra sheaf whose underlying module is a filtered colimit of modules of finite
  presentation is the colimit of the cocone of its finite type quasi-coherent subalgebras.

## References

* [Stacks Project, Tag 082B](https://stacks.math.columbia.edu/tag/082B)
* [Stacks Project, Tag 082C](https://stacks.math.columbia.edu/tag/082C)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A quasi-coherent algebra sheaf whose underlying module is a filtered colimit of modules of
finite presentation is the colimit of the cocone of its finite type quasi-coherent subalgebras. -/
theorem nonempty_isColimit_finiteTypeSubalgebraCocone_of_presentation
    (Y : AlgebraicSpaces B S hS) (A : AlgebraSheaf.{u, u} B S hS Y.1 Y.2)
    (hA : A.IsQuasicoherent) {K : Type u} [SmallCategory K] [IsFiltered K]
    {D : K ⥤ Modules.{u, u} B S hS Y.1 Y.2}
    (φ : D ⟶ (Functor.const K).obj (AlgebraSheaf.underlyingModule A))
    (hfp : ∀ k, (D.obj k).IsFinitePresentation) (hc : IsColimit (Cocone.mk _ φ)) :
    Nonempty (IsColimit (finiteTypeSubalgebraCocone B S hS Y.1 Y.2 A)) := by
  have := isFiltered_finiteTypeSubalgebra Y A hA
  refine AlgebraSheaf.nonempty_isColimit_of_affineChartSections_of_injective _
    (fun U _ C ↦ AlgebraSheaf.injective_subobject_arrow_app C.obj (.op U)) fun U hU x ↦ ?_
  have hD : ∀ k, (D.obj k).IsQuasicoherentOnSite := fun k ↦
    have := hfp k
    DCAG.SheafOfModules.isQuasicoherentOnSite_of_isFinitePresentation (D.obj k)
  obtain ⟨k, y, hy⟩ := exists_eq_of_isColimit_of_isQuasicoherentOnSite φ hc hD hA hU x
  let ψ := SymSections.lift (φ.app k)
  have hSq : (SymSections.algebra (D.obj k)).IsQuasicoherent :=
    SymSections.isQuasicoherent_algebra _ (hD k)
  have hSft : (SymSections.algebra (D.obj k)).IsFiniteType :=
    (SymSections.isFinitePresentation_algebra _ (hD k)
      (SheafOfModules.isFinitePresentationOnSite_of_isFinitePresentation (D.obj k)
        (h := hfp k))).isFiniteType
  refine ⟨⟨imageSubobject ψ,
      AlgebraSheaf.IsQuasicoherent.of_iso (imageSubobjectIso ψ).symm
        (AlgebraSheaf.isQuasicoherent_image ψ hSq hA),
      AlgebraSheaf.IsFiniteType.of_iso (imageSubobjectIso ψ).symm
        (AlgebraSheaf.isFiniteType_image ψ hSq hA hSft)⟩,
    (factorThruImageSubobject ψ).right.hom.app (op U)
      (SymSections.genApp (D.obj k) (op U) y), ?_⟩
  have h := ConcreteCategory.congr_hom
    (congrArg (fun g ↦ g.right.hom.app (op U)) (imageSubobject_arrow_comp ψ))
    (SymSections.genApp (D.obj k) (op U) y)
  exact h.trans ((SymSections.gen_lift_apply (φ.app k) (op U) y).trans hy)

/-- An integral quasi-coherent algebra sheaf whose underlying module is a filtered colimit of
modules of finite presentation is the filtered colimit of its finite quasi-coherent subalgebras. -/
theorem isFiltered_and_nonempty_isColimit_finiteSubalgebraCocone_of_presentation
    (Y : AlgebraicSpaces B S hS) (A : AlgebraSheaf.{u, u} B S hS Y.1 Y.2)
    (hA : A.IsQuasicoherent) (hint : A.IsIntegral) {K : Type u} [SmallCategory K]
    [IsFiltered K] {D : K ⥤ Modules.{u, u} B S hS Y.1 Y.2}
    (φ : D ⟶ (Functor.const K).obj (AlgebraSheaf.underlyingModule A))
    (hfp : ∀ k, (D.obj k).IsFinitePresentation) (hc : IsColimit (Cocone.mk _ φ)) :
    IsFiltered (FiniteSubalgebra B S hS Y.1 Y.2 A) ∧
      Nonempty (IsColimit (finiteSubalgebraCocone B S hS Y.1 Y.2 A)) :=
  ⟨isFiltered_finiteSubalgebra_of_isFiltered_finiteTypeSubalgebra B S hS Y.1 Y.2 A hint
      (isFiltered_finiteTypeSubalgebra Y A hA),
    nonempty_isColimit_finiteSubalgebraCocone_of_finiteTypeSubalgebraCocone B S hS Y.1 Y.2 A
      hint (nonempty_isColimit_finiteTypeSubalgebraCocone_of_presentation B S hS Y A hA φ hfp hc)⟩

end AlgebraicGeometry.Space

end
