/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/FinitePresentationDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; split into modules; names.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FinitePresentationDescent.IteratedBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpacesEtaleBaseChange
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.CommutativeAlgebra.Algebra.DirectLimit.Descent.Finite
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Etale
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Monomorphism
public import SchemeTheory.LimitsOfSchemes.ObjectDescent.Basic

/-!
# Schemes of finite presentation over an affine limit

The descent of schemes of finite presentation along a cofiltered limit of schemes with affine
transition morphisms, and of the property to be affine or étale.

## Main results

* `AlgebraicGeometry.Space.exists_isAffine_model_of_finitePresentation`: an affine scheme of finite
  presentation over the limit is the base change of one over a stage.
* `AlgebraicGeometry.Space.exists_etale_pullback_of_etale_pullback_limit`: a scheme of finite
  presentation that is étale over the limit is étale over a stage.

## References

* [Stacks Project, Tag 01ZM](https://stacks.math.columbia.edu/tag/01ZM)
* [Stacks Project, Tag 01ZN](https://stacks.math.columbia.edu/tag/01ZN)
* [Stacks Project, Tag 07RP](https://stacks.math.columbia.edu/tag/07RP)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-- A scheme over a stage whose base change to the limit is affine has an affine base change to a
later stage. -/
theorem eventually_isAffine_pullback
    {J : Type u} [Category.{u} J] [IsCofiltered J]
    (E : J ⥤ Scheme.{u}) (c : Cone E) (hc : IsLimit c)
    [∀ {i j : J} (f : i ⟶ j), _root_.AlgebraicGeometry.IsAffineHom (E.map f)]
    (i : J) (X : Over (E.obj i))
    [CompactSpace X.left] [QuasiSeparatedSpace X.left]
    [IsAffine ((Over.pullback (c.π.app i)).obj X).left] :
    ∃ (j : J) (e : j ⟶ i), IsAffine ((Over.pullback (E.map e)).obj X).left := by
  let F := Over.post E ⋙ Over.pullback X.hom ⋙ Over.forget X.left
  let d := (Over.forget X.left).mapCone ((Over.pullback X.hom).mapCone (c.overPost i))
  have hd : IsLimit d := isLimitOfPreserves (Over.forget X.left)
    (isLimitOfPreserves (Over.pullback X.hom) (hc.overPost i))
  have : ∀ {j k : Over i} (e : j ⟶ k), _root_.AlgebraicGeometry.IsAffineHom (F.map e) :=
    fun {j k} e ↦ MorphismProperty.of_isPullback (P := @_root_.AlgebraicGeometry.IsAffineHom)
      (isPullback_overPullback_map X.hom ((Over.post E).map e)).flip
      (inferInstanceAs (_root_.AlgebraicGeometry.IsAffineHom (E.map e.left)))
  have hsnd (j : Over i) :
      _root_.AlgebraicGeometry.IsAffineHom (pullback.snd (E.map j.hom) X.hom) :=
    MorphismProperty.of_isPullback (P := @_root_.AlgebraicGeometry.IsAffineHom)
      (IsPullback.of_hasPullback (E.map j.hom) X.hom)
      (inferInstanceAs (_root_.AlgebraicGeometry.IsAffineHom (E.map j.hom)))
  have : ∀ j : Over i, CompactSpace (F.obj j) := fun j ↦
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd (E.map j.hom) X.hom)
  have : ∀ j : Over i, QuasiSeparatedSpace (F.obj j) := fun j ↦
    quasiSeparatedSpace_of_quasiSeparated (pullback.snd (E.map j.hom) X.hom)
  have : IsAffine (pullback X.hom (c.π.app i)) :=
    ‹IsAffine ((Over.pullback (c.π.app i)).obj X).left›
  have : IsAffine d.pt :=
    IsAffine.of_isIso (X := pullback (c.π.app i) X.hom) (pullbackSymmetry (c.π.app i) X.hom).hom
  obtain ⟨j, hj⟩ := Scheme.exists_isAffine_of_isLimit F d hd
  have : IsAffine (pullback (E.map j.hom) X.hom) := hj
  exact ⟨j.left, j.hom, IsAffine.of_isIso (pullbackSymmetry X.hom (E.map j.hom)).hom⟩

/-- An affine scheme of finite presentation over the limit is the base change of one over a stage.
-/
theorem exists_isAffine_model_of_finitePresentation
    {J : Type u} [Category.{u} J] [IsCofiltered J]
    (E : J ⥤ Scheme.{u}) (c : Cone E) (hc : IsLimit c)
    [∀ {i j : J} (f : i ⟶ j), _root_.AlgebraicGeometry.IsAffineHom (E.map f)]
    [∀ i, CompactSpace (E.obj i)] [∀ i, QuasiSeparatedSpace (E.obj i)]
    (X : Over c.pt) (hFp : AlgebraicGeometry.FinitePresentation X.hom)
    (hXaff : IsAffine X.left) :
    ∃ (i : J) (Xi : Over (E.obj i)), AlgebraicGeometry.FinitePresentation Xi.hom ∧
      IsAffine Xi.left ∧ Nonempty (X ≅ (Over.pullback (c.π.app i)).obj Xi) := by
  obtain ⟨i, Xi, hXi, ⟨e⟩⟩ := LimitFPObjectDescent.exists_model_of_finitePresentation E c hc X hFp
  have : LocallyOfFinitePresentation Xi.hom := hXi.1
  have : QuasiCompact Xi.hom := hXi.2.1
  have : QuasiSeparated Xi.hom := hXi.2.2
  have : CompactSpace Xi.left := QuasiCompact.compactSpace_of_compactSpace Xi.hom
  have : QuasiSeparatedSpace Xi.left := quasiSeparatedSpace_of_quasiSeparated Xi.hom
  have : IsIso e.inv.left := inferInstanceAs (IsIso ((Over.forget c.pt).map e.inv))
  have : IsAffine ((Over.pullback (c.π.app i)).obj Xi).left :=
    IsAffine.of_isIso e.inv.left
  obtain ⟨j, a, ha⟩ := eventually_isAffine_pullback E c hc i Xi
  refine ⟨j, (Over.pullback (E.map a)).obj Xi, ?_, ha,
    ⟨e ≪≫ (iteratedBaseChangeIso (E.map a) (c.π.app j) (c.π.app i)
      (c.w a) Xi).symm⟩⟩
  change AlgebraicGeometry.FinitePresentation (pullback.snd Xi.hom (E.map a))
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- Étaleness over `T` is invariant under isomorphism over `T`. -/
theorem etale_of_over_iso {T : Scheme.{u}} {X Y : Over T}
    (e : X ≅ Y) [Etale Y.hom] : Etale X.hom :=
  (MorphismProperty.over_iso_iff (@Etale.{u}) e).mpr inferInstance

/-- If the base change of `X` along `p` is étale, then so is that along `q ≫ p`. -/
theorem etale_pullback_of_etale_pullback
    {T T' T'' : Scheme.{u}} (p : T' ⟶ T) (q : T'' ⟶ T') (r : T'' ⟶ T)
    (h : q ≫ p = r) (X : Over T)
    [Etale ((Over.pullback p).obj X).hom] : Etale ((Over.pullback r).obj X).hom := by
  have : Etale ((Over.pullback q).obj ((Over.pullback p).obj X)).hom := by
    change Etale (pullback.snd ((Over.pullback p).obj X).hom q)
    infer_instance
  exact etale_of_over_iso (iteratedBaseChangeIso p q r h X).symm

/-- If the base change of `X` to the limit is étale, then so is that to a stage. -/
theorem exists_etale_pullback_of_etale_pullback_limit
    {J : Type u} [Category.{u} J] [IsCofiltered J] {T : Scheme.{u}}
    (E : J ⥤ Over T) (c : Cone E)
    (hc : IsLimit ((Over.forget T).mapCone c))
    [∀ {i j : J} (a : i ⟶ j), _root_.AlgebraicGeometry.IsAffineHom (E.map a).left]
    [∀ j, IsAffine (E.obj j).left]
    (X : Over T) (hX : AlgebraicGeometry.FinitePresentation X.hom)
    [Etale ((Over.pullback c.pt.hom).obj X).hom] :
    ∃ j, Etale ((Over.pullback (E.obj j).hom).obj X).hom := by
  obtain ⟨i⟩ := IsCofiltered.nonempty (C := J)
  let D := E ⋙ Over.forget T
  let d := (Over.forget T).mapCone c
  let X₀ := (Over.pullback (E.obj i).hom).obj X
  let f₀ : X₀ ⟶ Over.mk (𝟙 (D.obj i)) := Over.homMk X₀.hom
  have : ∀ {i j : J} (a : i ⟶ j), _root_.AlgebraicGeometry.IsAffineHom (D.map a) :=
    fun {_ _} a ↦ inferInstanceAs (_root_.AlgebraicGeometry.IsAffineHom (E.map a).left)
  have : IsAffine (D.obj i) := inferInstanceAs (IsAffine (E.obj i).left)
  obtain ⟨_, _, _⟩ := hX
  have : LocallyOfFinitePresentation X₀.hom :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd X.hom (E.obj i).hom))
  have : QuasiCompact X₀.hom := inferInstanceAs (QuasiCompact (pullback.snd X.hom (E.obj i).hom))
  have : QuasiSeparated X₀.hom :=
    inferInstanceAs (QuasiSeparated (pullback.snd X.hom (E.obj i).hom))
  have : CompactSpace X₀.left := QuasiCompact.compactSpace_of_compactSpace X₀.hom
  have : QuasiSeparatedSpace X₀.left := quasiSeparatedSpace_of_quasiSeparated X₀.hom
  have : CompactSpace (Over.mk (𝟙 (D.obj i))).left := inferInstanceAs (CompactSpace (D.obj i))
  have : QuasiSeparatedSpace (Over.mk (𝟙 (D.obj i))).left :=
    inferInstanceAs (QuasiSeparatedSpace (D.obj i))
  have : LocallyOfFinitePresentation f₀.left := ‹LocallyOfFinitePresentation X₀.hom›
  have : Etale ((Over.pullback (d.π.app i)).map f₀).left :=
    (prop_overPullback_map_left_iff_pullback_snd (@Etale) X₀.hom (d.π.app i)).mpr
      (etale_of_over_iso (iteratedBaseChangeIso (E.obj i).hom (c.π.app i).left c.pt.hom
        (c.π.app i).w X))
  obtain ⟨j, hj⟩ := exists_etale_pullback_of_isLimit D d hc i X₀ _ f₀
  have : Etale ((Over.pullback (E.map j.hom).left).obj ((Over.pullback (E.obj i).hom).obj X)).hom :=
    (prop_overPullback_map_left_iff_pullback_snd (@Etale) X₀.hom (D.map j.hom)).mp hj
  exact ⟨j.left, etale_of_over_iso (iteratedBaseChangeIso (E.obj i).hom (E.map j.hom).left
    (E.obj j.left).hom (E.map j.hom).w X).symm⟩

end AlgebraicGeometry.Space
