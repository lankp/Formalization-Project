/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/EventuallyProperOverLimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Presentable.Directed
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.LimitsOfSchemes.ChowFiniteType.Basic
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.BaseChange
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Diagonal
public import SchemeTheory.LimitsOfSchemes.EventualLimitProperties.ClosedImmersion
public import SchemeTheory.LimitsOfSchemes.LimitDescentGlueing.Glueing
public import SchemeTheory.LimitsOfSchemes.ProperFinitePresentationLimit
public import SchemeTheory.LimitsOfSchemes.ProperImageSystemModels
public import SchemeTheory.LimitsOfSchemes.ProperLimitStage.AffineModel

/-!
# Properness of a morphism to a limit at a finite stage

Let `X = lim Xᵢ` be a cofiltered limit of quasi-compact and quasi-separated schemes over a base
scheme `S` with affine transition morphisms. A proper morphism `Y ⟶ X` whose source is locally of
finite type over `S` is already proper over `Xᵢ` for every sufficiently late stage `i`.

## Main results

* `AlgebraicGeometry.exists_isProper_finitePresentation_overPullbackObj_of_isLimit`: a proper
  morphism of finite presentation over the limit is the base change of a proper morphism of
  finite presentation over a stage, the isomorphism included. This is the quasi-compact
  quasi-separated counterpart of
  `AlgebraicGeometry.exists_isProper_finitePresentation_model_of_isLimit`, which asks the stages
  to be Noetherian.
* `AlgebraicGeometry.exists_isProper_overPullbackObj_of_isLimit` and
  `AlgebraicGeometry.exists_isSeparated_overPullbackObj_of_isLimit`: [Stacks, Tag 081F] and
  [Stacks, Tag 01ZQ] for the structure morphism of an object over a stage.

## Implementation notes

The route is the Stacks proof. [Stacks, Tag 09ZR] factors `Y ⟶ X` as a closed immersion into a
morphism `Y' ⟶ X` which is proper and of finite presentation; part (1) of [Stacks, Tag 01ZM]
descends `Y'` to a scheme of finite presentation over a stage, [Stacks, Tag 01ZQ] makes that model
separated over a later stage and [Stacks, Tag 081F] makes it proper over a later stage still; and
[Stacks, Tag 081B] part (1) then makes `Y ⟶ Y'ᵢ` a closed immersion for `i` large, so that
`Y ⟶ Xᵢ` factors as a closed immersion followed by a proper morphism.

The system of base changes of the model along the transition morphisms is
`AlgebraicGeometry.baseChangeDiagram`, whose limit is the base change of the model to `X`. Tag
081B is stated for a system indexed by the opposite of a directed preorder, while that diagram is
indexed by the cofiltered over category of a stage;
`AlgebraicGeometry.exists_directed_cofinal_over` supplies the directed cofinal reindexing, and the
conclusion is transported back along it, a cofinal reindexing of an inverse system having the same
limit.

Three auxiliary statements are proved here rather than reused because the available forms tie the
index category to the universe of the schemes: `exists_isSeparated_overPullbackObj_of_isLimit` is
`AlgebraicGeometry.exists_isSeparated_overPullback_of_isLimit` with the index category allowed to
live in its own universe, and `overPullbackObjTransitionIso` is
`AlgebraicGeometry.overPullbackObj_shiftIso` likewise. The index hypothesis used instead is
`CategoryTheory.EssentiallySmall.{u} I`, which is what [Stacks, Tag 081F] and part (1) of
[Stacks, Tag 01ZM] carry.

Chow's lemma over a quasi-compact quasi-separated base enters through
`AlgebraicGeometry.exists_isProper_baseChange_of_isLimit_of_isOneAffineOpenStep`, whose
single-affine-step hypothesis is discharged by
`AlgebraicGeometry.Scheme.FiniteTypeApproximation.isOneAffineOpenStep`; no Noetherian hypothesis
on the stages is needed.

## References

* [Stacks Project, Tag 0EX1](https://stacks.math.columbia.edu/tag/0EX1)
* [Stacks Project, Tag 09ZR](https://stacks.math.columbia.edu/tag/09ZR)
* [Stacks Project, Tag 01ZM](https://stacks.math.columbia.edu/tag/01ZM)
* [Stacks Project, Tag 01ZQ](https://stacks.math.columbia.edu/tag/01ZQ)
* [Stacks Project, Tag 081B](https://stacks.math.columbia.edu/tag/081B)
* [Stacks Project, Tag 081F](https://stacks.math.columbia.edu/tag/081F)
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Filter Opposite

universe v u

namespace AlgebraicGeometry

/-! ### Descending the structure morphism of an object over a stage -/

/-- Base changing a scheme over a stage to the limit is base changing it along a transition
morphism and then to the limit. -/
def overPullbackObjTransitionIso {I : Type v} [Category.{v} I] (D : I ⥤ Scheme.{u})
    (c : Cone D) {i j : I} (a : j ⟶ i) (Z : Over (D.obj i)) :
    (Over.pullback (c.π.app i)).obj Z ≅
      (Over.pullback (c.π.app j)).obj ((Over.pullback (D.map a)).obj Z) :=
  (eqToIso (by rw [c.w a]) :
      (Over.pullback (c.π.app i)).obj Z ≅ (Over.pullback (c.π.app j ≫ D.map a)).obj Z) ≪≫
    (Over.pullbackComp (c.π.app j) (D.map a)).app Z

/-- The source of a morphism of finite presentation over a quasi-compact quasi-separated scheme is
quasi-compact and quasi-separated. -/
private theorem compactSpace_and_quasiSeparatedSpace_left_of_finitePresentation {X : Scheme.{u}}
    [CompactSpace X] [QuasiSeparatedSpace X] (Z : Over X) (hZ : FinitePresentation Z.hom) :
    CompactSpace Z.left ∧ QuasiSeparatedSpace Z.left :=
  have : QuasiCompact Z.hom := hZ.2.1
  have : QuasiSeparated Z.hom := hZ.2.2
  ⟨QuasiCompact.compactSpace_of_compactSpace Z.hom, quasiSeparatedSpace_of_quasiSeparated Z.hom⟩

/-- **[Stacks, Tag 01ZQ] for the structure morphism of an object over a stage.** Let `D` be a
cofiltered inverse system of quasi-compact quasi-separated schemes with affine transition
morphisms and limit cone `c`, and let `Z` be a quasi-compact quasi-separated scheme over the stage
`D.obj i₀`. If the base change of `Z` to the limit is separated over the limit, then the base
change of `Z` to `D.obj i` is separated over `D.obj i` for some later stage `i`. -/
theorem exists_isSeparated_overPullbackObj_of_isLimit
    {I : Type v} [Category.{v} I] [IsCofiltered I] [EssentiallySmall.{u} I]
    (D : I ⥤ Scheme.{u}) [∀ {i j : I} (g : i ⟶ j), IsAffineHom (D.map g)]
    (c : Cone D) (hc : IsLimit c) (i₀ : I) (Z : Over (D.obj i₀))
    [CompactSpace (D.obj i₀)] [QuasiSeparatedSpace (D.obj i₀)]
    [CompactSpace Z.left] [QuasiSeparatedSpace Z.left]
    [IsSeparated ((Over.pullback (c.π.app i₀)).obj Z).hom] :
    ∃ (i : I) (g : i ⟶ i₀), IsSeparated ((Over.pullback (D.map g)).obj Z).hom := by
  let τ : Z ⟶ Over.mk (𝟙 (D.obj i₀)) := Over.homMk Z.hom
  have : CompactSpace (Over.mk (𝟙 (D.obj i₀))).left :=
    inferInstanceAs (CompactSpace (D.obj i₀))
  have : QuasiSeparatedSpace (Over.mk (𝟙 (D.obj i₀))).left :=
    inferInstanceAs (QuasiSeparatedSpace (D.obj i₀))
  have : IsSeparated ((Over.pullback (c.π.app i₀)).map τ).left :=
    (overPullback_map_terminal_iff (@IsSeparated) _ Z).mpr ‹_›
  obtain ⟨i, g, hsep⟩ :=
    exists_isSeparated_baseChange_of_isLimit D c i₀ Z (Over.mk (𝟙 (D.obj i₀))) τ hc
  exact ⟨i, g, (overPullback_map_terminal_iff (@IsSeparated) _ Z).mp hsep⟩

/-- **[Stacks, Tag 081F] for the structure morphism of an object over a stage.** Let `D` be a
cofiltered inverse system with affine transition morphisms and limit cone `c`, let the stage
`D.obj i₀` be quasi-compact and quasi-separated, and let `Z` be separated and of finite
presentation over it. If the base change of `Z` to the limit is proper over the limit, then the
base change of `Z` to `D.obj i` is proper over `D.obj i` for some later stage `i`.

Chow's lemma over a quasi-compact quasi-separated base is what removes the Noetherian hypothesis
that `AlgebraicGeometry.exists_isProper_overPullbackObj_of_isLimit_of_isNoetherian` carries. -/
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
  obtain ⟨_, _⟩ := compactSpace_and_quasiSeparatedSpace_left_of_finitePresentation Z hZ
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
    exists_isProper_baseChange_of_isLimit_of_isOneAffineOpenStep
      Scheme.FiniteTypeApproximation.isOneAffineOpenStep D c hc i₀ Z
      (Over.mk (𝟙 (D.obj i₀))) τ
  exact ⟨i, g, (overPullback_map_terminal_iff (@IsProper) _ Z).mp hproper⟩

/-- **A proper morphism of finite presentation over a cofiltered limit of quasi-compact
quasi-separated schemes has a proper model of finite presentation over a stage, and the source is
its base change.** Let `D` be a cofiltered inverse system of quasi-compact quasi-separated schemes
with affine transition morphisms and limit cone `c`, and let `X` be proper and of finite
presentation over `c.pt`. Then there are a stage `j` and a scheme `Xⱼ` over `D.obj j`, proper and
of finite presentation over it, together with an isomorphism
`X ≅ (Over.pullback (c.π.app j)).obj Xⱼ` over `c.pt`.

Part (1) of [Stacks, Tag 01ZM] produces a model of finite presentation,
`AlgebraicGeometry.exists_isSeparated_overPullbackObj_of_isLimit` makes it separated at a later
stage and `AlgebraicGeometry.exists_isProper_overPullbackObj_of_isLimit` makes it proper at a
later stage still; each replacement of the model by its base change along a transition keeps
finite presentation and keeps the isomorphism with `X`. -/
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
    LimitDescent.exists_model_of_finitePresentation_of_essentiallySmall D c hc X hX
  have : LocallyOfFinitePresentation Xᵢ.hom := hXᵢ.1
  obtain ⟨_, _⟩ := compactSpace_and_quasiSeparatedSpace_left_of_finitePresentation Xᵢ hXᵢ
  have : IsSeparated ((Over.pullback (c.π.app i)).obj Xᵢ).hom :=
    prop_of_overIso (@IsSeparated) e inferInstance
  obtain ⟨j₁, a, hsep₁⟩ := exists_isSeparated_overPullbackObj_of_isLimit D c hc i Xᵢ
  have hfp₁ : FinitePresentation ((Over.pullback (D.map a)).obj Xᵢ).hom :=
    finitePresentation_overPullbackObj _ Xᵢ hXᵢ
  let e₁ : X ≅ (Over.pullback (c.π.app j₁)).obj ((Over.pullback (D.map a)).obj Xᵢ) :=
    e ≪≫ overPullbackObjTransitionIso D c a Xᵢ
  have : IsSeparated ((Over.pullback (D.map a)).obj Xᵢ).hom := hsep₁
  have : IsProper ((Over.pullback (c.π.app j₁)).obj
      ((Over.pullback (D.map a)).obj Xᵢ)).hom := isProper_hom_of_overIso e₁
  obtain ⟨j₂, b, hproper₂⟩ :=
    exists_isProper_overPullbackObj_of_isLimit D c hc j₁ ((Over.pullback (D.map a)).obj Xᵢ) hfp₁
  exact ⟨j₂, (Over.pullback (D.map b)).obj ((Over.pullback (D.map a)).obj Xᵢ),
    finitePresentation_overPullbackObj _ _ hfp₁, hproper₂,
    ⟨e₁ ≪≫ overPullbackObjTransitionIso D c b ((Over.pullback (D.map a)).obj Xᵢ)⟩⟩

end AlgebraicGeometry

end

end
