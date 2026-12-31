/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ChowFiniteType/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.IntegralApproximation.Basic
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.FiniteSet
public import SchemeTheory.MorphismsOfSchemes.Flat.SchemeTheoreticImage
public import SchemeTheory.MorphismsOfSchemes.ClosedImmersionFinitePresentation.Basic
public import SchemeTheory.MorphismsOfSchemes.AffineSpaceImmersion.Projective
public import SchemeTheory.MoreOnFlatness.SubschemeLimitQcqs
public import SchemeTheory.LimitsOfSchemes.ProperModelFromClosedImmersion
public import SchemeTheory.LimitsOfSchemes.MorphismDescentGlue
public import SchemeTheory.LimitsOfSchemes.KerDetected.RingColimit
public import SchemeTheory.LimitsOfSchemes.ImageSystemComparison
public import SchemeTheory.LimitsOfSchemes.FlatImageSystem
public import SchemeTheory.LimitsOfSchemes.FiniteTypeApproximation.MapToFiniteType
public import SchemeTheory.LimitsOfSchemes.Descent.Finiteness.ClosedImmersionLimit
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Isomorphism
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Flat
public import SchemeTheory.LimitsOfSchemes.AffineNoetherianApproximation
public import SchemeTheory.GroupoidSchemes.IdealSheafComap
public import SchemeTheory.ConstructionsOfSchemes.LimitDescentGlueing.GlueingAux4
public import SchemeTheory.ConstructionsOfSchemes.LimitDescentGlueing.GlueingAux1
public import SchemeTheory.CohomologyOfSchemes.ProperLimitStage.NoetherianChow
public import Preliminaries.CommutativeAlgebra.Noetherian.ULift
public import Preliminaries.CommutativeAlgebra.ColimitPresentation.FinitePresentation
public import SchemeTheory.CohomologyOfSchemes.ChowNoetherian.Basic
public import SchemeTheory.LimitsOfSchemes.FiniteTypeLimitFinitePresentation.Basic
public import SchemeTheory.LimitsOfSchemes.ObjectDescent.Basic
public import SchemeTheory.MorphismsOfSchemes.ProperLimitStage.Basic

/-!
# Chow's lemma over a quasi-compact quasi-separated base

Chow's lemma for a separated morphism of finite type onto a quasi-compact quasi-separated scheme
([Stacks, Tag 0202]). The morphism is embedded in one of finite presentation, which comes from a
Noetherian stage.

## Main results

* `AlgebraicGeometry.exists_isSeparated_finitePresentation_model_of_isLimit`: a separated morphism
  of finite presentation over a limit of Noetherian schemes comes from a stage.
* `AlgebraicGeometry.hasChowModification_of_compactSpace`: Chow's lemma.
* `AlgebraicGeometry.exists_isProper_baseChange_of_isLimit_of_isSeparated`: properness
  descends to a stage.

## References

* [Stacks Project, Tag 081F](https://stacks.math.columbia.edu/tag/081F)
* [Stacks Project, Tag 0202](https://stacks.math.columbia.edu/tag/0202)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u

namespace AlgebraicGeometry

add_to_stacks 05LZ "the displayed diagram, as the predicate HasChowModification"
  AlgebraicGeometry.HasChowModification

/-- A separated morphism of finite presentation over a cofiltered limit of Noetherian schemes with
affine transition morphisms is the base change of a separated morphism of finite presentation over a
stage. -/
theorem exists_isSeparated_finitePresentation_model_of_isLimit
    {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) [∀ {i j : I} (g : i ⟶ j), IsAffineHom (D.map g)]
    [∀ i : I, IsNoetherian (D.obj i)]
    (c : Cone D) (hc : IsLimit c)
    (X : Over c.pt) [IsSeparated X.hom] (hX : FinitePresentation X.hom) :
    ∃ (j : I) (Xⱼ : Over (D.obj j)), FinitePresentation Xⱼ.hom ∧ IsSeparated Xⱼ.hom ∧
      Nonempty (X ≅ (Over.pullback (c.π.app j)).obj Xⱼ) := by
  obtain ⟨i, Xᵢ, hXᵢ, ⟨e⟩⟩ :=
    LimitFPObjectDescent.exists_model_of_finitePresentation D c hc X hX
  have hlfp : LocallyOfFinitePresentation Xᵢ.hom := hXᵢ.1
  have hqc : QuasiCompact Xᵢ.hom := hXᵢ.2.1
  have hqs : QuasiSeparated Xᵢ.hom := hXᵢ.2.2
  have hcs : CompactSpace Xᵢ.left := QuasiCompact.compactSpace_of_compactSpace Xᵢ.hom
  have hqss : QuasiSeparatedSpace Xᵢ.left := quasiSeparatedSpace_of_quasiSeparated Xᵢ.hom
  have hsep₀ : IsSeparated ((Over.pullback (c.π.app i)).obj Xᵢ).hom :=
    prop_of_overIso (@IsSeparated) e ‹IsSeparated X.hom›
  obtain ⟨j₁, a, hsep₁⟩ := exists_isSeparated_overPullbackObj_of_isLimit D c hc i Xᵢ
  exact ⟨j₁, (Over.pullback (D.map a)).obj Xᵢ,
    finitePresentation_overPullbackObj _ Xᵢ hXᵢ, hsep₁,
    ⟨e ≪≫ (overPullbackCompIso (D.map a) (c.π.app j₁) _ (c.w a) Xᵢ).symm⟩⟩

/-- Chow's lemma for a separated morphism of finite presentation over a cofiltered limit of
Noetherian schemes with affine transition morphisms. -/
theorem hasChowModification_of_isLimit_of_isNoetherian
    {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) [∀ {i j : I} (g : i ⟶ j), IsAffineHom (D.map g)]
    [∀ i : I, IsNoetherian (D.obj i)]
    (c : Cone D) (hc : IsLimit c)
    (X : Over c.pt) [IsSeparated X.hom] (hX : FinitePresentation X.hom) :
    HasChowModification X.hom := by
  obtain ⟨j, Xⱼ, hfp, hsep, ⟨e⟩⟩ :=
    exists_isSeparated_finitePresentation_model_of_isLimit D c hc X hX
  have := hfp.1
  have := hfp.2.1
  have hbase : HasChowModification ((Over.pullback (c.π.app j)).obj Xⱼ).hom :=
    HasChowModification.of_isPullback
      (IsPullback.of_hasPullback Xⱼ.hom (c.π.app j)) (hasChowModification Xⱼ.hom)
  have : IsIso e.hom.left := (Over.forget _).map_isIso e.hom
  have : IsClosedImmersion e.hom.left := inferInstance
  exact HasChowModification.of_isClosedImmersion (j := e.hom.left) (Over.w e.hom) hbase

variable {X S : Scheme.{u}}

/-- Chow's lemma for a separated morphism of finite presentation onto a quasi-compact
quasi-separated base. -/
theorem hasChowModification_of_finitePresentation
    (f : X ⟶ S)
    [IsSeparated f] (hf : FinitePresentation f)
    [CompactSpace S] [QuasiSeparatedSpace S] : HasChowModification f := by
  obtain ⟨J, _, _, _, D, hEq, _⟩ :=
    exists_limitNoetherianSituation S
  subst hEq
  have haff : ∀ {i j : Jᵒᵖ} (g : i ⟶ j), IsAffineHom (D.system.map g) :=
    D.transition_affine
  have hnoeth : ∀ i : Jᵒᵖ, IsNoetherian (D.system.obj i) := fun i ↦ D.noetherian i.unop
  have hsepm : IsSeparated (Over.mk f).hom := ‹IsSeparated f›
  exact hasChowModification_of_isLimit_of_isNoetherian D.system D.limitCone D.isLimit
    (Over.mk f) hf

/-- Chow's lemma for a separated morphism of finite type onto a quasi-compact quasi-separated
scheme. -/
theorem hasChowModification_of_compactSpace
    (f : X ⟶ S)
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    [CompactSpace S] [QuasiSeparatedSpace S] : HasChowModification f := by
  obtain ⟨X', p, ι, hsep, hp, hι, hfac⟩ :=
    exists_isClosedImmersion_into_isSeparated_finitePresentation f
  exact HasChowModification.of_isClosedImmersion hfac
    (hasChowModification_of_finitePresentation p hp)

/-- A separated morphism of finite type over a stage that becomes proper over the limit is proper
over some later stage (compare [Stacks, Tag 081F]). -/
theorem exists_isProper_baseChange_of_isLimit_of_isSeparated
    {I : Type v} [Category.{v} I] [IsCofiltered I] [EssentiallySmall.{u} I]
    (D : I ⥤ Scheme.{u}) [∀ {i j : I} (g : i ⟶ j), IsAffineHom (D.map g)]
    (c : Cone D) (hc : IsLimit c) (i₀ : I)
    (X₀ Y₀ : Over (D.obj i₀)) (f₀ : X₀ ⟶ Y₀)
    [CompactSpace (D.obj i₀)] [QuasiSeparatedSpace (D.obj i₀)]
    [CompactSpace X₀.left] [QuasiSeparatedSpace X₀.left]
    [CompactSpace Y₀.left] [QuasiSeparatedSpace Y₀.left]
    [LocallyOfFiniteType f₀.left] [IsSeparated f₀.left]
    [IsProper ((Over.pullback (c.π.app i₀)).map f₀).left] :
    ∃ (i : I) (hi : i ⟶ i₀), IsProper ((Over.pullback (D.map hi)).map f₀).left :=
  exists_isProper_baseChange_of_isLimit_of_hasChowModification D c hc i₀ X₀ Y₀ f₀
    (hasChowModification_of_compactSpace f₀.left)

end AlgebraicGeometry
