/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/NagataCompactification/HasCompactification.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
public import Mathlib.CategoryTheory.Sites.LocalProperties
public import Mathlib.CategoryTheory.Sites.Point.Comap
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Preliminaries.CommutativeAlgebra.EssentialFiniteness.Defs
public import SchemeTheory.EtaleCohomology.DerivedLowerShriek.InducedCompactification
public import SchemeTheory.MoreOnFlatness.Compactification.QuasiAffineSource

/-!
# Morphisms with a compactification

## Main definitions

* `AlgebraicGeometry.HasCompactification`: a morphism `X ⟶ S` has a compactification if `X` is a
  quasi-compact open subscheme of a scheme proper over `S`.

## Main results

* `AlgebraicGeometry.HasCompactification.of_isOpenImmersion`,
  `AlgebraicGeometry.HasCompactification.of_isClosedImmersion`: quasi-compact open subschemes and
  closed subschemes inherit a compactification.
* `AlgebraicGeometry.HasCompactification.of_isPullback`: so do base changes.
* `AlgebraicGeometry.HasCompactification.of_isQuasiAffine`: a quasi-affine scheme separated and of
  finite type over a quasi-compact and quasi-separated scheme has a compactification.

## References

* [Stacks Project, Tag 0F41](https://stacks.math.columbia.edu/tag/0F41)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- The morphism `f : X ⟶ S` factors through a quasi-compact open immersion of `X` into a scheme
proper over `S`.  See also [SGA, 4 XVII 3.2.7]. -/
def HasCompactification {X S : Scheme.{u}} (f : X ⟶ S) : Prop :=
  ∃ j : CompactificationOf (Over.mk f), QuasiCompact j.immersion

namespace HasCompactification

variable {X Y S S' : Scheme.{u}}

/-- A morphism equal to one with a compactification has a compactification. -/
theorem of_eq {f f' : X ⟶ S} (h : f = f') (hf : HasCompactification f) :
    HasCompactification f' := h ▸ hf

/-- The composite of a quasi-compact open immersion and a proper morphism has a compactification. -/
theorem of_isOpenImmersion_isProper {P : Scheme.{u}} (i : X ⟶ P) (p : P ⟶ S) [IsOpenImmersion i]
    [QuasiCompact i] [IsProper p] : HasCompactification (i ≫ p) :=
  ⟨⟨StructuredArrow.mk (Y := Over.mk p)
      (Over.homMk (U := Over.mk (i ≫ p)) (V := Over.mk p) i rfl),
    inferInstanceAs (IsOpenImmersion i), inferInstanceAs (IsProper p)⟩,
    inferInstanceAs (QuasiCompact i)⟩

/-- A quasi-compact open subscheme of a scheme with a compactification has a compactification.  See
also [SGA, 4 XVII 3.2.2]. -/
theorem of_isOpenImmersion {f : X ⟶ S} {U : Scheme.{u}} (jU : U ⟶ X) [IsOpenImmersion jU]
    [QuasiCompact jU] (hf : HasCompactification f) : HasCompactification (jU ≫ f) := by
  obtain ⟨j, hj⟩ := hf
  refine ⟨j.restrictOpen jU, ?_⟩
  rw [CompactificationOf.restrictOpen_immersion]
  exact MorphismProperty.comp_mem (W := @QuasiCompact) _ _ inferInstance hj

/-- A closed subscheme of a scheme with a compactification has a compactification.  See also
[SGA, 4 XVII 3.2.2]. -/
theorem of_isClosedImmersion {g : Y ⟶ S} (i : X ⟶ Y) [IsClosedImmersion i] [QuasiCompact g]
    (hg : HasCompactification g) : HasCompactification (i ≫ g) := by
  obtain ⟨j, -⟩ := hg
  have : QuasiCompact (i ≫ j.immersion) := MorphismProperty.comp_mem (W := @QuasiCompact) _ _
    inferInstance (CompactificationOf.quasiCompact_immersion j)
  refine ⟨j.restrictClosed i, ?_⟩
  rw [CompactificationOf.restrictClosed_immersion]
  exact inferInstanceAs (QuasiCompact (Scheme.Hom.toImage (i ≫ j.immersion)))

/-- A base change of a morphism with a compactification has a compactification. -/
theorem of_isPullback {X' : Scheme.{u}} {f : X ⟶ S} {g : S' ⟶ S} {f' : X' ⟶ S'} {p : X' ⟶ X}
    (hsq : IsPullback p f' f g) (hf : HasCompactification f) : HasCompactification f' := by
  obtain ⟨j, _⟩ := hf
  have hw : (p ≫ j.immersion) ≫ j.toBase = f' ≫ g := by
    rw [Category.assoc, CompactificationOf.immersion_toBase, hsq.w]
  let l : X' ⟶ pullback j.toBase g := pullback.lift (p ≫ j.immersion) f' hw
  have hl : l ≫ pullback.snd j.toBase g = f' := pullback.lift_snd _ _ _
  have h : IsPullback p l j.immersion (pullback.fst j.toBase g) := by
    refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm (.of_hasPullback j.toBase g)
    rwa [hl, CompactificationOf.immersion_toBase]
  have : IsOpenImmersion l := MorphismProperty.of_isPullback h inferInstance
  have : QuasiCompact l := MorphismProperty.of_isPullback h inferInstance
  exact of_eq hl (of_isOpenImmersion_isProper l (pullback.snd j.toBase g))

/-- A quasi-affine scheme separated and of finite type over a quasi-compact and quasi-separated
scheme has a compactification.  See also [SGA, 7 XIII 2.1.6]. -/
@[sga "4 XVII 3.2.2" "(ii)"]
theorem of_isQuasiAffine (f : X ⟶ S) [CompactSpace S] [QuasiSeparatedSpace S] [IsSeparated f]
    [LocallyOfFiniteType f] [QuasiCompact f] [X.IsQuasiAffine] : HasCompactification f :=
  exists_quasiCompact_compactificationOf_of_isQuasiAffine f

end HasCompactification

end AlgebraicGeometry
