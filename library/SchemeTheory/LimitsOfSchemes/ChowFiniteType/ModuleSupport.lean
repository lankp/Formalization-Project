/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ChowFiniteType/ModuleSupport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.LimitsOfSchemes.ChowFiniteType.Basic

/-!
# Properness descends to a finite stage

Let `f₀ : X₀ ⟶ Y₀` be a morphism of quasi-compact quasi-separated schemes over a stage of a
cofiltered inverse system with affine transition morphisms. If its base change to the limit is
proper, so is that to some later stage.

## Main results

* `AlgebraicGeometry.exists_isProper_baseChange_of_isLimit`: the statement above.

## References

* [Stacks Project, Tag 081F](https://stacks.math.columbia.edu/tag/081F)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe v u

namespace AlgebraicGeometry

section Descent

variable {I : Type v} [Category.{v} I] [IsCofiltered I] [EssentiallySmall.{u} I]
  (D : I ⥤ Scheme.{u}) [∀ {i j : I} (g : i ⟶ j), IsAffineHom (D.map g)]
  (c : Cone D) (i₀ : I)

/-- Let `f₀ : X₀ ⟶ Y₀` be a morphism of quasi-compact quasi-separated schemes, of finite type, over
the quasi-compact quasi-separated stage `D.obj i₀`. If its base change to the limit is proper, then
so is its base change to some later stage. -/
@[stacks 081F]
theorem exists_isProper_baseChange_of_isLimit
    (hc : IsLimit c) (X₀ Y₀ : Over (D.obj i₀)) (f₀ : X₀ ⟶ Y₀)
    [CompactSpace (D.obj i₀)] [QuasiSeparatedSpace (D.obj i₀)]
    [CompactSpace X₀.left] [QuasiSeparatedSpace X₀.left]
    [CompactSpace Y₀.left] [QuasiSeparatedSpace Y₀.left]
    [LocallyOfFiniteType f₀.left]
    [IsProper ((Over.pullback (c.π.app i₀)).map f₀).left] :
    ∃ (i : I) (hi : i ⟶ i₀), IsProper ((Over.pullback (D.map hi)).map f₀).left := by
  obtain ⟨i₁, h₁, hsep₁⟩ := exists_isSeparated_baseChange_of_isLimit D c i₀ X₀ Y₀ f₀ hc
  let X₁ := (Over.pullback (D.map h₁)).obj X₀
  let Y₁ := (Over.pullback (D.map h₁)).obj Y₀
  let f₁ : X₁ ⟶ Y₁ := (Over.pullback (D.map h₁)).map f₀
  have : IsSeparated f₁.left := hsep₁
  have : CompactSpace (D.obj i₁) :=
    QuasiCompact.compactSpace_of_compactSpace (D.map h₁)
  have : QuasiSeparatedSpace (D.obj i₁) :=
    quasiSeparatedSpace_of_quasiSeparated (D.map h₁)
  have : CompactSpace X₁.left :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.fst X₀.hom (D.map h₁))
  have : QuasiSeparatedSpace X₁.left :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.fst X₀.hom (D.map h₁))
  have : CompactSpace Y₁.left :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.fst Y₀.hom (D.map h₁))
  have : QuasiSeparatedSpace Y₁.left :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.fst Y₀.hom (D.map h₁))
  have : LocallyOfFiniteType f₁.left :=
    MorphismProperty.overPullbackMap (P := @LocallyOfFiniteType) (D.map h₁) f₀ inferInstance
  have : IsProper ((Over.pullback (c.π.app i₁)).map f₁).left := by
    apply (overPullback_map_comp_iff (@IsProper) (D.map h₁) (c.π.app i₁) f₀).mp
    rw [c.w h₁]
    infer_instance
  obtain ⟨i, h, hp⟩ := exists_isProper_baseChange_of_isLimit_of_isSeparated D c hc i₁ X₁ Y₁ f₁
  refine ⟨i, h ≫ h₁, ?_⟩
  rw [D.map_comp]
  exact (overPullback_map_comp_iff (@IsProper) (D.map h₁) (D.map h) f₀).mpr hp

end Descent

end AlgebraicGeometry
