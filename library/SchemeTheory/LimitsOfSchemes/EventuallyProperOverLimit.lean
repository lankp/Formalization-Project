/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/EventuallyProperOverLimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.AffineSpaceImmersion.Projective
public import SchemeTheory.LimitsOfSchemes.ChowFiniteType.Basic

/-!
# Proper morphisms over a limit come from a stage

A proper morphism of finite presentation over a cofiltered limit of quasi-compact quasi-separated
schemes with affine transition morphisms is the base change of one over some stage.

## Main results

* `AlgebraicGeometry.exists_isProper_finitePresentation_overPullbackObj_of_isLimit`: the statement
  above.
* `AlgebraicGeometry.exists_isProper_overPullbackObj_of_isLimit`: properness of a scheme over a
  stage descends to a later stage.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Filter Opposite

universe v u

namespace AlgebraicGeometry

/-- Let `Z` be separated and of finite presentation over the quasi-compact quasi-separated stage
`D.obj i₀` of a cofiltered inverse system with affine transition morphisms. If its base change to
the limit is proper, so is that to some later stage. -/
@[sga "4 VII 5.4" "partial"]
theorem exists_isProper_overPullbackObj_of_isLimit
    {I : Type v} [Category.{v} I] [IsCofiltered I] [EssentiallySmall.{u} I]
    (D : I ⥤ Scheme.{u}) [∀ {i j : I} (g : i ⟶ j), IsAffineHom (D.map g)]
    (c : Cone D) (hc : IsLimit c) (i₀ : I) (Z : Over (D.obj i₀))
    (hZ : FinitePresentation Z.hom) [IsSeparated Z.hom]
    [CompactSpace (D.obj i₀)] [QuasiSeparatedSpace (D.obj i₀)]
    [IsProper ((Over.pullback (c.π.app i₀)).obj Z).hom] :
    ∃ (i : I) (g : i ⟶ i₀), IsProper ((Over.pullback (D.map g)).obj Z).hom := by
  have : LocallyOfFinitePresentation Z.hom := hZ.1
  obtain ⟨_, _⟩ := compactSpace_and_quasiSeparatedSpace_of_hom Z.hom hZ.2
  let τ : Z ⟶ Over.mk (𝟙 (D.obj i₀)) := Over.homMk Z.hom
  have : CompactSpace (Over.mk (𝟙 (D.obj i₀))).left :=
    inferInstanceAs (CompactSpace (D.obj i₀))
  have : QuasiSeparatedSpace (Over.mk (𝟙 (D.obj i₀))).left :=
    inferInstanceAs (QuasiSeparatedSpace (D.obj i₀))
  have : LocallyOfFiniteType τ.left := inferInstanceAs (LocallyOfFiniteType Z.hom)
  have : IsSeparated τ.left := inferInstanceAs (IsSeparated Z.hom)
  have : IsProper ((Over.pullback (c.π.app i₀)).map τ).left :=
    (overPullback_map_terminal_iff (@IsProper) _ Z).mpr ‹_›
  obtain ⟨i, g, hproper⟩ :=
    exists_isProper_baseChange_of_isLimit_of_isSeparated D c hc i₀ Z
      (Over.mk (𝟙 (D.obj i₀))) τ
  exact ⟨i, g, (overPullback_map_terminal_iff (@IsProper) _ Z).mp hproper⟩

/-- A scheme proper and of finite presentation over a cofiltered limit of quasi-compact
quasi-separated schemes with affine transition morphisms is the base change of a scheme proper and
of finite presentation over a stage. -/
@[ega "IV 8.8.3" "essential surjectivity"]
theorem exists_isProper_finitePresentation_overPullbackObj_of_isLimit
    {I : Type v} [Category.{v} I] [IsCofiltered I] [EssentiallySmall.{u} I]
    (D : I ⥤ Scheme.{u}) [∀ {i j : I} (g : i ⟶ j), IsAffineHom (D.map g)]
    [∀ i : I, CompactSpace (D.obj i)] [∀ i : I, QuasiSeparatedSpace (D.obj i)]
    (c : Cone D) (hc : IsLimit c) (X : Over c.pt) [IsProper X.hom]
    (hX : FinitePresentation X.hom) :
    ∃ (j : I) (Xⱼ : Over (D.obj j)), FinitePresentation Xⱼ.hom ∧ IsProper Xⱼ.hom ∧
      Nonempty (X ≅ (Over.pullback (c.π.app j)).obj Xⱼ) := by
  obtain ⟨i, Xᵢ, hXᵢ, ⟨e⟩⟩ :=
    LimitFPObjectDescent.exists_model_of_finitePresentation D c hc X hX
  have : LocallyOfFinitePresentation Xᵢ.hom := hXᵢ.1
  obtain ⟨_, _⟩ := compactSpace_and_quasiSeparatedSpace_of_hom Xᵢ.hom hXᵢ.2
  have : IsSeparated ((Over.pullback (c.π.app i)).obj Xᵢ).hom :=
    prop_of_overIso (@IsSeparated) e inferInstance
  obtain ⟨j₁, a, hsep₁⟩ := exists_isSeparated_overPullbackObj_of_isLimit D c hc i Xᵢ
  have hfp₁ : FinitePresentation ((Over.pullback (D.map a)).obj Xᵢ).hom :=
    finitePresentation_overPullbackObj _ Xᵢ hXᵢ
  let e₁ : X ≅ (Over.pullback (c.π.app j₁)).obj ((Over.pullback (D.map a)).obj Xᵢ) :=
    e ≪≫ (overPullbackCompIso (D.map a) (c.π.app j₁) _ (c.w a) Xᵢ).symm
  have : IsSeparated ((Over.pullback (D.map a)).obj Xᵢ).hom := hsep₁
  have : IsProper ((Over.pullback (c.π.app j₁)).obj
      ((Over.pullback (D.map a)).obj Xᵢ)).hom := prop_of_overIso (@IsProper) e₁ ‹_›
  obtain ⟨j₂, b, hproper₂⟩ :=
    exists_isProper_overPullbackObj_of_isLimit D c hc j₁ ((Over.pullback (D.map a)).obj Xᵢ) hfp₁
  exact ⟨j₂, (Over.pullback (D.map b)).obj ((Over.pullback (D.map a)).obj Xᵢ),
    finitePresentation_overPullbackObj _ _ hfp₁, hproper₂,
    ⟨e₁ ≪≫ (overPullbackCompIso (D.map b) (c.π.app j₂) _ (c.w b) _).symm⟩⟩

end AlgebraicGeometry

end
