/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProperLimitStage/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Colimit.Ring
public import Preliminaries.CommutativeAlgebra.Algebra.DirectLimit.Descent.Finite
public import Preliminaries.CommutativeAlgebra.Algebra.DirectLimit.IsDirectedColimit
public import SchemeTheory.ConstructionsOfSchemes.ChowNoetherian.RelativeProduct
public import SchemeTheory.MorphismsOfSchemes.Proper.Monomorphism
public import SchemeTheory.LimitsOfSchemes.ChowLemma
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Diagonal
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Relative
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Proper morphisms in a limit of schemes

Let `S` be the limit of a cofiltered system of schemes `S_i` with affine transition morphisms.

## Main results

* `AlgebraicGeometry.isProper_of_comp_surjective`: if `X ⟶ Y` is a surjective morphism over `S` with
  `X` universally closed and `Y` separated and locally of finite type over `S`, then `Y` is proper
  over `S`.
* `AlgebraicGeometry.exists_isProper_baseChange_of_isLimit_of_hasChowModification`: a morphism `f₀`
  over some `S_{i₀}` for which Chow's lemma holds is proper over some `S_i` if its base change to
  `S` is proper.

## References

* [Stacks Project, Tag 03GN](https://stacks.math.columbia.edu/tag/03GN)
* [Stacks Project, Tag 081F](https://stacks.math.columbia.edu/tag/081F)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe v u

/-- Let `X ⟶ Y` be a surjective morphism over `S`. If `X` is universally closed over `S` and `Y` is
separated and locally of finite type over `S`, then `Y` is proper over `S` ([Stacks, Tag 03GN]). -/
@[stacks 03GN "the properness conclusion: Y is proper over S when also separated and locally of \
finite type"]
lemma isProper_of_comp_surjective {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S)
    [UniversallyClosed (f ≫ g)] [Surjective f] [IsSeparated g] [LocallyOfFiniteType g] :
    IsProper g :=
  have := UniversallyClosed.of_comp_surjective f g
  ⟨⟩

add_to_stacks 03GN "the universal closedness conclusion"
  AlgebraicGeometry.UniversallyClosed.of_comp_surjective
add_to_sga "3 V 7.4" "partial" AlgebraicGeometry.UniversallyClosed.of_comp_surjective
add_to_ega "II 5.4.9" "more general" AlgebraicGeometry.UniversallyClosed.of_comp_surjective
add_to_ega "IV 2.4.3" "(v), universally closed"
  AlgebraicGeometry.UniversallyClosed.of_comp_surjective

section Chow

variable {B T : Scheme.{u}} (q : T ⟶ B) {X₀ Y₀ P X' : Over B} (f₀ : X₀ ⟶ Y₀) (pr : P ⟶ Y₀)
  (ρ : X' ⟶ X₀) (i : X' ⟶ P)

/-- Let `X' ⟶ P ⟶ Y₀` and `X' ⟶ X₀ ⟶ Y₀` have the same composite, with `X' ⟶ P` an immersion and
`P ⟶ Y₀` and `X' ⟶ X₀` proper. If the base change of `X₀ ⟶ Y₀` along `q` is proper, then that of
`X' ⟶ P` is a closed immersion. -/
private theorem isClosedImmersion_overPullback_map (h : i ≫ pr = ρ ≫ f₀) [IsImmersion i.left]
    [IsProper pr.left] [IsProper ρ.left] [IsProper ((Over.pullback q).map f₀).left] :
    IsClosedImmersion ((Over.pullback q).map i).left := by
  have : IsImmersion ((Over.pullback q).map i).left :=
    MorphismProperty.overPullbackMap (P := @IsImmersion) q i inferInstance
  have : IsProper ((Over.pullback q).map ρ).left :=
    MorphismProperty.overPullbackMap (P := @IsProper) q ρ inferInstance
  have : IsProper ((Over.pullback q).map pr).left :=
    MorphismProperty.overPullbackMap (P := @IsProper) q pr inferInstance
  have : IsProper (((Over.pullback q).map i).left ≫ ((Over.pullback q).map pr).left) := by
    rw [← Over.comp_left, ← Functor.map_comp, h, Functor.map_comp, Over.comp_left]
    infer_instance
  exact isClosedImmersion_of_mono_of_isProper_of_comp _ ((Over.pullback q).map pr).left _ rfl

/-- Let `X' ⟶ P ⟶ Y₀` and `X' ⟶ X₀ ⟶ Y₀` have the same composite, with `P ⟶ Y₀` proper, `X' ⟶ X₀`
surjective and `X₀ ⟶ Y₀` locally of finite type. If the base change of `X' ⟶ P` along `q` is a
closed immersion and that of `X₀ ⟶ Y₀` is separated, then the latter is proper. -/
private theorem isProper_overPullback_map (h : i ≫ pr = ρ ≫ f₀) [IsProper pr.left]
    [Surjective ρ.left] [LocallyOfFiniteType f₀.left]
    [IsClosedImmersion ((Over.pullback q).map i).left]
    [IsSeparated ((Over.pullback q).map f₀).left] :
    IsProper ((Over.pullback q).map f₀).left := by
  have : IsProper ((Over.pullback q).map pr).left :=
    MorphismProperty.overPullbackMap (P := @IsProper) q pr inferInstance
  have : IsProper (((Over.pullback q).map ρ).left ≫ ((Over.pullback q).map f₀).left) := by
    rw [← Over.comp_left, ← Functor.map_comp, ← h, Functor.map_comp, Over.comp_left]
    infer_instance
  have : Surjective ((Over.pullback q).map ρ).left :=
    MorphismProperty.overPullbackMap (P := @Surjective) q ρ inferInstance
  have : LocallyOfFiniteType ((Over.pullback q).map f₀).left :=
    MorphismProperty.overPullbackMap (P := @LocallyOfFiniteType) q f₀ inferInstance
  exact isProper_of_comp_surjective ((Over.pullback q).map ρ).left
    ((Over.pullback q).map f₀).left

/-- A property stable under base change that holds over a stage of an inverse system holds over
every later stage. -/
private theorem overPullback_map_of_le {I : Type v} [Category.{v} I] (D : I ⥤ Scheme.{u}) {i₀ : I}
    (R : MorphismProperty Scheme.{u}) [R.IsStableUnderBaseChange] {X Y : Over (D.obj i₀)}
    (f : X ⟶ Y) {a b : Over i₀} (g : a ⟶ b)
    (h : R ((Over.pullback (D.map b.hom)).map f).left) :
    R ((Over.pullback (D.map a.hom)).map f).left := by
  have hc := overPullback_map_comp R (D.map b.hom) (D.map g.left) f h
  rwa [← D.map_comp, Over.w g] at hc

end Chow

/-- Let `D` be a cofiltered system of schemes with affine transition morphisms and limit `S`, and
`f₀ : X₀ ⟶ Y₀` a morphism locally of finite type over a stage, with quasi-compact and
quasi-separated schemes. If Chow's lemma holds for `f₀` and the base change of `f₀` to `S` is
proper, then the base change of `f₀` to some later stage is proper ([Stacks, Tag 081F]). -/
theorem exists_isProper_baseChange_of_isLimit_of_hasChowModification
    {I : Type v} [Category.{v} I] [IsCofiltered I] [EssentiallySmall.{u} I]
    (D : I ⥤ Scheme.{u}) [∀ {i j : I} (g : i ⟶ j), IsAffineHom (D.map g)]
    (c : Cone D) (hc : IsLimit c) (i₀ : I)
    (X₀ Y₀ : Over (D.obj i₀)) (f₀ : X₀ ⟶ Y₀)
    [CompactSpace (D.obj i₀)] [QuasiSeparatedSpace (D.obj i₀)]
    [CompactSpace X₀.left] [QuasiSeparatedSpace X₀.left]
    [CompactSpace Y₀.left] [QuasiSeparatedSpace Y₀.left]
    [LocallyOfFiniteType f₀.left]
    [IsProper ((Over.pullback (c.π.app i₀)).map f₀).left]
    (hchow : HasChowModification f₀.left) :
    ∃ (i : I) (hi : i ⟶ i₀), IsProper ((Over.pullback (D.map hi)).map f₀).left := by
  obtain ⟨n, X', π, j, hπ, hsurj, hj, hcomm⟩ := hchow
  let P : Over (D.obj i₀) := Over.mk ((ProjectiveSpace n Y₀.left ↘ Y₀.left) ≫ Y₀.hom)
  let X₁ : Over (D.obj i₀) := Over.mk (π ≫ X₀.hom)
  let pr : P ⟶ Y₀ := Over.homMk (ProjectiveSpace n Y₀.left ↘ Y₀.left) rfl
  let ρ : X₁ ⟶ X₀ := Over.homMk π rfl
  let u : X₁ ⟶ P := Over.homMk j (by
    change j ≫ (ProjectiveSpace n Y₀.left ↘ Y₀.left) ≫ Y₀.hom = π ≫ X₀.hom
    rw [← Category.assoc, ← hcomm, Category.assoc, Over.w f₀])
  have h : u ≫ pr = ρ ≫ f₀ := Over.OverMorphism.ext hcomm.symm
  have : IsImmersion u.left := hj
  have : IsProper ρ.left := hπ
  have : Surjective ρ.left := hsurj
  have : IsProper pr.left := inferInstanceAs (IsProper (ProjectiveSpace n Y₀.left ↘ Y₀.left))
  have : CompactSpace X₁.left := QuasiCompact.compactSpace_of_compactSpace π
  have : QuasiSeparatedSpace X₁.left := (quasiSeparated_iff_quasiSeparatedSpace π).mp inferInstance
  have : CompactSpace P.left := inferInstanceAs (CompactSpace (ProjectiveSpace n Y₀.left))
  have : QuasiSeparatedSpace P.left :=
    (quasiSeparated_iff_quasiSeparatedSpace (ProjectiveSpace n Y₀.left ↘ Y₀.left)).mp inferInstance
  have := isClosedImmersion_overPullback_map (c.π.app i₀) f₀ pr ρ u h
  obtain ⟨i₂, h₂, hu⟩ := exists_isClosedImmersion_baseChange_of_isLimit D c hc i₀ X₁ P u
  obtain ⟨i₁, h₁, hf⟩ := exists_isSeparated_baseChange_of_isLimit D c i₀ X₀ Y₀ f₀ hc
  let C : Over i₀ := IsCofiltered.min (Over.mk h₁) (Over.mk h₂)
  have := overPullback_map_of_le D _ f₀ (IsCofiltered.minToLeft (Over.mk h₁) (Over.mk h₂)) hf
  have := overPullback_map_of_le D _ u (IsCofiltered.minToRight (Over.mk h₁) (Over.mk h₂)) hu
  exact ⟨C.left, C.hom, isProper_overPullback_map (D.map C.hom) f₀ pr ρ u h⟩

end AlgebraicGeometry
