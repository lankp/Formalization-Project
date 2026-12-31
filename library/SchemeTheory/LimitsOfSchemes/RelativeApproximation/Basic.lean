/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/RelativeApproximation/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.IntegralApproximation.Basic
public import SchemeTheory.MorphismsOfSchemes.FinitePresentation.LocallyNoetherian
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Immersion
public import SchemeTheory.LimitsOfSchemes.ObjectDescent.Basic

/-!
# Relative approximation of a scheme over a base

A quasi-compact and quasi-separated scheme over a quasi-separated base is a directed inverse limit
of quasi-compact and quasi-separated schemes of finite presentation over that base, with affine
transition morphisms over the base.

## Main results

* `AlgebraicGeometry.exists_isLimit_finitePresentation` gives the relative approximation by schemes
  of finite presentation.

## References

* [Stacks Project, Tag 09MV](https://stacks.math.columbia.edu/tag/09MV)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- A morphism of quasi-compact and quasi-separated schemes is the limit of a directed system of
morphisms of finite presentation to the same target, with affine transition morphisms. -/
private theorem exists_isLimit_over_finitePresentation {X S : Scheme.{u}} (f : X ⟶ S)
    [CompactSpace X]
    [QuasiSeparatedSpace X] [CompactSpace S] [QuasiSeparatedSpace S] :
    ∃ (J : Type u) (_ : Preorder J) (_ : Nonempty J) (_ : IsDirectedOrder J)
      (E : Jᵒᵖ ⥤ Over S) (p : (Functor.const Jᵒᵖ).obj (Over.mk f) ⟶ E),
      Nonempty (IsLimit (Cone.mk _ p)) ∧ (∀ j, FinitePresentation (E.obj j).hom) ∧
      ∀ {j k : Jᵒᵖ} (e : j ⟶ k), IsAffineHom (E.map e).left := by
  obtain ⟨J, hJ, hJn, hJd, A, p, hl, hr, haff, ⟨hl'⟩, ⟨hr'⟩⟩ :=
    LimitFPObjectDescent.exists_isLimit_projections_finiteType_arrow f
  let c : Cone A := ⟨_, p⟩
  have {j k : Jᵒᵖ} (e : j ⟶ k) : IsAffineHom ((A ⋙ Arrow.rightFunc).map e) := (haff e).2
  have (j : Jᵒᵖ) : IsAffineHom (c.π.app j).right :=
    isAffineHom_π_app (A ⋙ Arrow.rightFunc) (Arrow.rightFunc.mapCone c) hr' j
  refine ⟨J, hJ, hJn, hJd, LimitFPObjectDescent.pullbackArrowDiagram A c,
    (LimitFPObjectDescent.pullbackArrowCone A c).π,
    ⟨LimitFPObjectDescent.pullbackArrowConeIsLimit A c hl' hr'⟩, fun j ↦ ?_, fun {j k} e ↦ ?_⟩
  · obtain ⟨_, _⟩ := hl j
    obtain ⟨_, _⟩ := hr j
    exact finitePresentation_overPullbackObj (c.π.app j).right
      (Over.mk (A.obj j).hom)
      (LimitFPObjectDescent.finitePresentation_of_finiteType_over_terminal (A.obj j).hom)
  · have : IsAffineHom (A.map e).left := (haff e).1
    exact LimitFPObjectDescent.isAffineHom_pullbackArrowDiagram_map A c e

/-- A quasi-compact and quasi-separated scheme over a quasi-separated base is a directed inverse
limit of quasi-compact and quasi-separated schemes of finite presentation over that base, with
affine transition morphisms. -/
@[stacks 09MV]
theorem exists_isLimit_finitePresentation
    {X S : Scheme.{u}} (f : X ⟶ S)
    [CompactSpace X] [QuasiSeparatedSpace X] [QuasiSeparatedSpace S] :
    ∃ (I : Type u) (_ : Preorder I) (_ : Nonempty I)
      (_ : IsDirectedOrder I) (D : Iᵒᵖ ⥤ Scheme.{u})
      (t : D ⟶ (Functor.const Iᵒᵖ).obj S)
      (p : (Functor.const Iᵒᵖ).obj X ⟶ D) (_ : IsLimit (Cone.mk X p)),
      p ≫ t = (Functor.const Iᵒᵖ).map f ∧
        (∀ i, FinitePresentation (t.app i)) ∧
        (∀ i, CompactSpace (D.obj i) ∧ QuasiSeparatedSpace (D.obj i)) ∧
        ∀ {i j : Iᵒᵖ} (g : i ⟶ j), IsAffineHom (D.map g) := by
  obtain ⟨U, hU, -, hfU⟩ := exists_compactOpen_covering_range f (W := ⊤) (by simp)
  have hpre : (⊤ : X.Opens) ≤ f ⁻¹ᵁ U := fun x _ ↦ hfU ⟨x, rfl⟩
  let fU : X ⟶ U.toScheme := X.topIso.inv ≫ f.resLE U ⊤ hpre
  have hfU : fU ≫ U.ι = f := by simp [fU]
  have : CompactSpace U.toScheme := isCompact_iff_compactSpace.mp hU
  have : QuasiSeparatedSpace U.toScheme := quasiSeparatedSpace_of_quasiSeparated U.ι
  obtain ⟨J, hJ, hJn, hJd, E, p, ⟨hp⟩, hfp, haff⟩ := exists_isLimit_over_finitePresentation fU
  let t : E ⋙ Over.forget _ ⟶ (Functor.const Jᵒᵖ).obj S :=
    { app j := (E.obj j).hom ≫ U.ι
      naturality _ _ e := by
        change (E.map e).left ≫ (E.obj _).hom ≫ U.ι = ((E.obj _).hom ≫ U.ι) ≫ 𝟙 S
        rw [Over.w_assoc, Category.comp_id] }
  refine ⟨J, hJ, hJn, hJd, E ⋙ Over.forget _, t, { app j := (p.app j).left, naturality := ?_ },
    isLimitOfPreserves (Over.forget _) hp, ?_, fun j ↦ ?_, fun j ↦ ?_, haff⟩
  · exact fun _ _ e ↦ congrArg Over.Hom.left (p.naturality e)
  · ext j
    exact (Over.w_assoc (p.app j) U.ι).trans hfU
  · obtain ⟨_, _, _⟩ := hfp j
    exact FinitePresentation.mk
      (inferInstanceAs (LocallyOfFinitePresentation ((E.obj j).hom ≫ U.ι)))
      (inferInstanceAs (QuasiCompact ((E.obj j).hom ≫ U.ι)))
      (inferInstanceAs (QuasiSeparated ((E.obj j).hom ≫ U.ι)))
  · exact compactSpace_and_quasiSeparatedSpace_of_hom (E.obj j).hom (hfp j).2

end AlgebraicGeometry
