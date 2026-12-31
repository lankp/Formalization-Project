/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/FinitePresentationApproximation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FinitePresentationApproximationSmall
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.RelativeApproximationEnlargement
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.RelativeApproximation
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.RelativeFinitePresentationApproximation
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.AbsoluteNoetherianApproximation.Main

/-!
# Approximation of a morphism of algebraic spaces by morphisms of finite presentation

Let `f : X ⟶ Y` be a morphism of algebraic spaces over `S` with `X` quasi-compact and
quasi-separated and `Y` quasi-separated. Then `X` is the limit of a directed system of algebraic
spaces of finite presentation over `Y` with affine transition morphisms over `Y`.

## Main results

* `AlgebraicGeometry.Space.exists_isLimit_finitePresentation`: let `f : X ⟶ Y` be a morphism of
  algebraic spaces over a scheme `S`, with `X` quasi-compact and quasi-separated and `Y`
  quasi-separated. Then `X` is the limit of a directed inverse system of algebraic spaces of finite
  presentation over `Y` with affine transition morphisms over `Y`.
* `AlgebraicGeometry.Space.hasRelativeApproximation_of_isQuasiCompactSpace`: a morphism `f : X ⟶ Y`
  of quasi-compact and quasi-separated algebraic spaces over `Spec ℤ` is the limit of a directed
  inverse system of morphisms of quasi-separated algebraic spaces of finite type over `Spec ℤ` with
  affine transition morphisms.

## References

* [Stacks Project, Tag 09NS](https://stacks.math.columbia.edu/tag/09NS)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-- A morphism `f : X ⟶ Y` of quasi-compact and quasi-separated algebraic spaces over `Spec ℤ` is
the limit of a directed inverse system of morphisms of quasi-separated algebraic spaces of finite
type over `Spec ℤ` with affine transition morphisms. -/
@[stacks 0GS3]
theorem hasRelativeApproximation_of_isQuasiCompactSpace (B : BigFppfSite.{u})
    {X Y : (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u}
    (f : X ⟶ Y) (hX : IsAlgebraicSpace B (⊤_ Scheme.{u}) B.contains_terminal X)
    (hY : IsAlgebraicSpace B (⊤_ Scheme.{u}) B.contains_terminal Y)
    (hXqc : IsQuasiCompactSpace B (⊤_ Scheme.{u}) B.contains_terminal X)
    (hYqc : IsQuasiCompactSpace B (⊤_ Scheme.{u}) B.contains_terminal Y)
    (hXqs : IsAbsolutelyQuasiSeparated B (⊤_ Scheme.{u}) B.contains_terminal X)
    (hYqs : IsAbsolutelyQuasiSeparated B (⊤_ Scheme.{u}) B.contains_terminal Y) :
    HasRelativeApproximation B f := by
  classical
  obtain ⟨B', h, hcof⟩ := B.exists_isContained_lt_cof B.cutoff
  let cbs := changeBigSite B B' h (⊤_ Scheme.{u}) B.contains_terminal
  let XA : AlgebraicSpaces B (⊤_ Scheme.{u}) B.contains_terminal := ⟨X, hX⟩
  let YA : AlgebraicSpaces B (⊤_ Scheme.{u}) B.contains_terminal := ⟨Y, hY⟩
  let fA : XA ⟶ YA := ObjectProperty.homMk f
  -- on the enlarged site, every algebraic space coming from `B` has a small atlas
  have hsmall : ∀ (Z : AlgebraicSpaces B (⊤_ Scheme.{u}) B.contains_terminal),
      IsQuasiCompactSpace B (⊤_ Scheme.{u}) B.contains_terminal Z.obj →
      IsAbsolutelyQuasiSeparated B (⊤_ Scheme.{u}) B.contains_terminal Z.obj →
      HasSmallNoetherianApproximation B' (⊤_ Scheme.{u}) B'.contains_terminal (cbs.obj Z).obj := by
    intro Z hqc hqs
    obtain ⟨U, -, q, -, -, hqs', hqe', -, -, -⟩ :=
      exists_atlasKernelPair B (⊤_ Scheme.{u}) B.contains_terminal Z
    obtain ⟨-, -, -, q', hq's, hq'e, -, -⟩ :=
      changeBigSite_atlas B B' h (⊤_ Scheme.{u}) B.contains_terminal Z q hqs' hqe'
    exact hasSmallNoetherianApproximation_of_etaleAtlas (cbs.obj Z).property
      (Space.isQuasiCompactSpace_changeBigSite_obj B B' h (⊤_ Scheme.{u}) B.contains_terminal hqc)
      (Space.isAbsolutelyQuasiSeparated_changeBigSite_obj B B' h (⊤_ Scheme.{u}) B.contains_terminal
        hqc hqs) _ q'
        hq's
      ((isEtale_iff_presheaf_of_yoneda B' (⊤_ Scheme.{u}) B'.contains_terminal q').mpr hq'e)
      (lt_trans U.left.property hcof)
  exact hasRelativeApproximation_of_changeBigSite B B' h fA
    (hasRelativeApproximation_of_hasSmallNoetherianApproximation B' (cbs.map fA).hom
      (hsmall XA hXqc hXqs) (hsmall YA hYqc hYqs))

/-- Let `f : X ⟶ Y` be a morphism of algebraic spaces over a scheme `S`, with `X` quasi-compact and
quasi-separated and `Y` quasi-separated. Then `X` is the limit of a directed inverse system of
algebraic spaces of finite presentation over `Y` with affine transition morphisms over `Y`. -/
@[stacks 09NS]
theorem exists_isLimit_finitePresentation (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hXqc : IsQuasiCompactSpace B S hS X)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS X)
    (hYqs : IsAbsolutelyQuasiSeparated B S hS Y) :
    ∃ (I : Type (u + 1)) (_ : Preorder I) (_ : Nonempty I) (_ : IsDirectedOrder I)
      (D : Iᵒᵖ ⥤ ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u))
      (t : D ⟶ (Functor.const Iᵒᵖ).obj Y) (p : (Functor.const Iᵒᵖ).obj X ⟶ D)
      (_ : IsLimit (Cone.mk X p)),
      (p ≫ t = (Functor.const Iᵒᵖ).map f) ∧
        (∀ i, IsAlgebraicSpace B S hS (D.obj i)) ∧
        (∀ i, IsFinitePresentation B S hS (t.app i)) ∧
        (∀ {i j : Iᵒᵖ} (g : i ⟶ j), IsAffineHom B S hS (D.map g)) := by
  classical
  let k : B.obj hS ⟶ B.obj B.contains_terminal := ⟨terminal.from S⟩
  let L := OverShriek.relocalizePresheafFunctor k
  have hXZ := isAlgebraicSpace_viewOver B S (⊤_ Scheme.{u}) hS B.contains_terminal k X hX
  have hYZ := isAlgebraicSpace_viewOver B S (⊤_ Scheme.{u}) hS B.contains_terminal k Y hY
  have hXZqc := isQuasiCompactSpace_relocalize B S hS B.contains_terminal k hXqc
  have hXZqs := isAbsolutelyQuasiSeparated_viewOverIntegers B S hS X hXqs
  have hYZqs := isAbsolutelyQuasiSeparated_viewOverIntegers B S hS Y hYqs
  obtain ⟨V, hV, ⟨fV, hfV⟩, hVqc⟩ :=
    exists_quasiCompact_openSubspace_factor B (⊤_ Scheme.{u}) B.contains_terminal hXZ hYZ hXZqc
      (L.map f)
  have hVqs : IsAbsolutelyQuasiSeparated B (⊤_ Scheme.{u}) B.contains_terminal V.toFunctor :=
    isAbsolutelyQuasiSeparated_of_mono _ _ _ hV.1 V.ι inferInstance hYZqs
  exact exists_isLimit_finitePresentation_of_hasRelativeApproximation B S hS f hY hYqs V hV
    hVqc fV hfV (hasRelativeApproximation_of_isQuasiCompactSpace B fV hXZ hV.1 hXZqc hVqc
      hXZqs hVqs)

end AlgebraicGeometry.Space

end
