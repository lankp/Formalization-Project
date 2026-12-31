/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasiSeparatedTfae.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactComposition

/-!
# Quasi-separated morphisms and quasi-compact relative diagonals

If the relative diagonal of a morphism is representable, then the morphism is quasi-separated if and
only if the relative diagonal is quasi-compact after every represented base change.

## Main results

* `AlgebraicGeometry.Space.isQuasiSeparated_iff_diagonalProp_quasiCompact`: this criterion.
* `AlgebraicGeometry.Space.isQuasiSeparated_yoneda_map_iff`: a morphism of schemes is
  quasi-separated as a morphism of algebraic spaces if and only if it is so as a morphism of
  schemes.
* `AlgebraicGeometry.Space.isQuasiSeparated_pullbackSnd_iff_isAbsolutelyQuasiSeparated`: for an
  affine object `T`, the base change `X ×[Y] T ⟶ T` is quasi-separated if and only if `X ×[Y] T` is
  quasi-separated.

## References

* [Stacks Project, Tag 03KM](https://stacks.math.columbia.edu/tag/03KM)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- A morphism from a quasi-compact scheme to an affine scheme is quasi-compact. -/
theorem quasiCompact_of_compactSpace_of_isAffine {W T : Scheme.{u}} (q : W ⟶ T)
    (hT : IsAffine T) (hW : CompactSpace W) : QuasiCompact q := by
  have := hT
  have := hW
  exact quasiCompact_of_compactSpace q

end AlgebraicGeometry

namespace AlgebraicGeometry.Space

open DCAG.SeparationLocal

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-! ### The bridge between the two readings of quasi-compactness of the relative diagonal -/

/-- A scheme that is quasi-compact as an algebraic space is quasi-compact. -/
theorem compactSpace_of_isQuasiCompactSpace_yoneda_obj {U : BigFppfOver B S hS}
    (h : IsQuasiCompactSpace B S hS (yoneda.obj U)) :
    CompactSpace ((BigFppfOver.toScheme B S hS).obj U) := by
  obtain ⟨V, a, hV, hsurj, -⟩ := h
  obtain ⟨m, rfl⟩ := (yoneda (C := BigFppfOver B S hS)).map_surjective a
  have hs : Surjective ((BigFppfOver.toScheme B S hS).map m) :=
    (BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ m).1 hsurj
  exact Function.Surjective.compactSpace
    (Scheme.Hom.continuous ((BigFppfOver.toScheme B S hS).map m)) hs.surj

/-- Let `k : h_a ⟶ X ×[Y] X` be a morphism from a quasi-compact scheme. If the base change of `f`
along `h_a ⟶ Y` is quasi-separated, then the fibre product of `k` with the relative diagonal of `f`
is a quasi-compact scheme. -/
private theorem compactSpace_pullback_diagonal_of_isQuasiSeparated_pullbackSnd {f : X ⟶ Y}
    (hu : yoneda.relativelyRepresentable (pullback.diagonal f)) {a : BigFppfOver B S hS}
    (ha : IsQuasiCompactSpace B S hS (yoneda.obj a)) (k : yoneda.obj a ⟶ pullback f f)
    (hP : IsQuasiSeparated B S hS (pullback.snd f (k ≫ pullback.fst f f ≫ f))) :
    CompactSpace ((BigFppfOver.toScheme B S hS).obj (hu.pullback k)) := by
  obtain ⟨h', hfac⟩ := exists_lift_diagonalObjMap f (k ≫ pullback.fst f f ≫ f) k
    (𝟙 (yoneda.obj a)) (Category.id_comp _).symm
  have key := hP (yoneda.obj a) (isAlgebraicSpace_yoneda B S hS a) ha h'
  have h1 := key.of_iso B S hS
    (isPullback_of_lift_diagonalObjMap f (k ≫ pullback.fst f f ≫ f) hfac).isoPullback
  exact compactSpace_of_isQuasiCompactSpace_yoneda_obj B S hS
    (h1.of_iso B S hS ((hu.isPullback k).flip.isoPullback).symm)

/-- If `f` is quasi-separated and its relative diagonal is representable, then the relative diagonal
is quasi-compact after every represented base change. -/
theorem diagonalProp_quasiCompact_of_isQuasiSeparated {f : X ⟶ Y}
    (hu : yoneda.relativelyRepresentable (pullback.diagonal f))
    (h : IsQuasiSeparated B S hS f) :
    DiagonalProp B S hS (@AlgebraicGeometry.QuasiCompact.{u}) f := by
  have : IsZariskiLocalAtTarget (@AlgebraicGeometry.QuasiCompact.{u}) :=
    MorphismProperty.IsLocalAtTarget.of_le Scheme.zariskiPrecoverage_le_fppfPrecoverage
  refine presheaf_of_affine B S hS hu fun a ha k ↦ ?_
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj a) := ha
  exact quasiCompact_of_compactSpace_of_isAffine _ ha
    (compactSpace_pullback_diagonal_of_isQuasiSeparated_pullbackSnd B S hS hu
      (isQuasiCompactSpace_yoneda_obj B S hS inferInstance) k
      (isQuasiSeparated_pullbackSnd B S hS _ h))

/-- If the relative diagonal of `f` is quasi-compact after every represented base change, then `f`
is quasi-separated. -/
theorem isQuasiSeparated_of_diagonalProp_quasiCompact {f : X ⟶ Y}
    (h : DiagonalProp B S hS (@AlgebraicGeometry.QuasiCompact.{u}) f) :
    IsQuasiSeparated B S hS f :=
  isQuasiCompact_of_presheaf_quasiCompact B S hS h

/-- A morphism with representable relative diagonal is quasi-separated if and only if the relative
diagonal is quasi-compact after every represented base change. -/
theorem isQuasiSeparated_iff_diagonalProp_quasiCompact {f : X ⟶ Y}
    (hu : yoneda.relativelyRepresentable (pullback.diagonal f)) :
    IsQuasiSeparated B S hS f ↔
      DiagonalProp B S hS (@AlgebraicGeometry.QuasiCompact.{u}) f :=
  ⟨diagonalProp_quasiCompact_of_isQuasiSeparated B S hS hu,
    isQuasiSeparated_of_diagonalProp_quasiCompact B S hS⟩

/-- A morphism of the site is quasi-separated as a morphism of presheaves if and only if it is
quasi-separated as a morphism of schemes. -/
theorem isQuasiSeparated_yoneda_map_iff {a b : BigFppfOver B S hS} (m : a ⟶ b) :
    IsQuasiSeparated B S hS (yoneda.map m) ↔
      _root_.AlgebraicGeometry.QuasiSeparated ((BigFppfOver.toScheme B S hS).map m) :=
  have : MorphismProperty.RespectsIso (@AlgebraicGeometry.QuasiCompact.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  (isQuasiSeparated_iff_diagonalProp_quasiCompact B S hS
    (relativelyRepresentable_pullbackDiagonal B S hS (yoneda.map m)
      (isAlgebraicSpace_yoneda B S hS a))).trans
    ((diagonalProp_yoneda_map_iff B S hS m).trans
      (_root_.AlgebraicGeometry.quasiSeparated_iff _).symm)


/-- For an affine object `T`, the base change of `f` to `T` is quasi-separated if and only if the
algebraic space `X ×[Y] T` is quasi-separated. See also [SGA, 4 VIII 5.1]. -/
theorem isQuasiSeparated_pullbackSnd_iff_isAbsolutelyQuasiSeparated
    (hX : IsAlgebraicSpace B S hS X) (f : X ⟶ Y) (T : BigFppfOver B S hS)
    (hT : IsAffine ((BigFppfOver.toScheme B S hS).obj T)) (g : yoneda.obj T ⟶ Y) :
    IsQuasiSeparated B S hS (pullback.snd f g) ↔
      IsAbsolutelyQuasiSeparated B S hS (pullback f g) :=
  (isQuasiSeparated_iff_diagonalProp_quasiCompact B S hS
    (relativelyRepresentable_diagonal_pullbackSnd B S hS hX f g)).trans
    (diagonalProp_pullbackSnd_iff_viewOverIntegers B S hS hX f
      (fun m ↦ (inferInstance : _root_.AlgebraicGeometry.QuasiSeparated m).quasiCompact_diagonal) g)

end AlgebraicGeometry.Space

end
