/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Smooth/AtPoint.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Henselian
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Algebra.TrivSqZeroExt.Ideal
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Tactic.ENatToNat
public import Std.Tactic.BVDecide.Normalize.Prop
public import Preliminaries.CommutativeAlgebra.Smooth.InfinitesimalLifting
public import SchemeTheory.MorphismsOfSchemes.Smooth.Defs

/-!
# Smoothness of a morphism at a point

## Main results

* `InfinitesimalLifting.smoothAt_iff_exists_affine`: a morphism is smooth at a point if and only if
  the ring map of some affine open neighbourhoods is smooth.
* `InfinitesimalLifting.smoothAt_iff_exists_affine_isStandardSmooth`: over a given affine
  neighbourhood of the image, the ring map can be taken standard smooth.

## References

* [Stacks Project, Tag 01V5](https://stacks.math.columbia.edu/tag/01V5)
* [Stacks Project, Tag 01V7](https://stacks.math.columbia.edu/tag/01V7)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace InfinitesimalLifting

add_to_stacks 01V5 "smooth_at_point" InfinitesimalLifting.SmoothAt

/-- A morphism is smooth at `x` if and only if there are affine open neighbourhoods of `x` and of
its image such that the ring map is smooth. -/
public theorem smoothAt_iff_exists_affine {X S : Scheme.{u}} (f : X ⟶ S) (x : X) :
    InfinitesimalLifting.SmoothAt f x ↔
      ∃ (U : X.Opens) (V : S.Opens) (_ : IsAffineOpen U) (_ : IsAffineOpen V)
        (_ : x ∈ U) (hUV : U ≤ f ⁻¹ᵁ V), (f.appLE V U hUV).hom.Smooth := by
  constructor
  · rintro ⟨W, hxW, hf⟩
    obtain ⟨V, hV, U, hU, hxU, hUV, -⟩ :=
      AlgebraicGeometry.Smooth.exists_isStandardSmooth (f.resLE ⊤ W le_top) ⟨x, hxW⟩
    have hs := (f.resLE ⊤ W le_top).smooth_appLE hV hU hUV
    rw [Scheme.Hom.resLE_appLE f (U := ⊤) (V := W) le_top V U hUV] at hs
    exact ⟨W.ι ''ᵁ U, (⊤ : S.Opens).ι ''ᵁ V, hU.image_of_isOpenImmersion _,
      hV.image_of_isOpenImmersion _, by simpa using W.mem_ι_image_iff.mpr hxU,
      (Scheme.Hom.le_resLE_preimage_iff f le_top V U).mp hUV, hs⟩
  · rintro ⟨U, V, hU, hV, hxU, hUV, hs⟩
    have : IsAffine U.toScheme := hU
    have : IsAffine V.toScheme := hV
    have hg : Smooth (f.resLE V U hUV) :=
      (HasRingHomProperty.iff_of_isAffine (P := @Smooth)).2
        ((RingHom.Smooth.propertyIsLocal.respectsIso.arrow_mk_iso_iff
          (arrowResLEAppIso f V U hUV)).mpr hs)
    refine ⟨U, hxU, ?_⟩
    rw [← f.resLE_map hUV le_top]
    infer_instance

/-- For an open subscheme `W` of `X` and an open `A` of `W`, the map from the sections of `𝒪_X` over
the image of `A` to the sections of `𝒪_W` over `A` is an isomorphism. -/
public lemma isIso_ι_appLE {X : Scheme.{u}} {W : X.Opens} (A : W.toScheme.Opens) :
    IsIso (W.ι.appLE (W.ι ''ᵁ A) A (W.ι.preimage_image_eq A).ge) :=
  inferInstanceAs (IsIso (W.ι.app _ ≫
    W.toScheme.presheaf.map (eqToHom (W.ι.preimage_image_eq A).symm).op))

/-- If the restriction of `f` to an open `W` of its source is smooth, so is the composite `W ⟶ X ⟶
S`. -/
private lemma smooth_ι_comp_of_smooth_resLE {X S : Scheme.{u}} (f : X ⟶ S) (W : X.Opens)
    (h : Smooth (f.resLE ⊤ W le_top)) : Smooth (W.ι ≫ f) := by
  rw [show W.ι ≫ f = f.resLE ⊤ W le_top ≫ (⊤ : S.Opens).ι from (f.resLE_comp_ι le_top).symm]
  infer_instance

/-- If `f` is smooth at `x` and `V` is an affine open neighbourhood of `f x`, there is an affine
open neighbourhood of `x` over `V` with smooth ring map. -/
private lemma exists_isAffineOpen_smooth_appLE_of_smoothAt
    {X S : Scheme.{u}} (f : X ⟶ S) (x : X) (V : S.Opens)
    (hV : IsAffineOpen V) (hxV : x ∈ f ⁻¹ᵁ V) (hf : InfinitesimalLifting.SmoothAt f x) :
    ∃ (A : X.Opens) (_ : IsAffineOpen A) (_ : x ∈ A) (hAV : A ≤ f ⁻¹ᵁ V),
      (f.appLE V A hAV).hom.Smooth := by
  obtain ⟨W, hxW, hfW⟩ := hf
  let g := W.ι ≫ f
  have : Smooth g := smooth_ι_comp_of_smooth_resLE f W hfW
  let xW : W.toScheme := ⟨x, hxW⟩
  have hxWV : xW ∈ g ⁻¹ᵁ V := by
    change f x ∈ V
    exact hxV
  obtain ⟨_, ⟨A, hA, rfl⟩, hxA, hAV⟩ :=
    W.toScheme.isBasis_affineOpens.exists_subset_of_mem_open hxWV
      (V.isOpen.preimage g.continuous)
  have hA'V : W.ι ''ᵁ A ≤ f ⁻¹ᵁ V := by
    intro y hy
    change y ∈ W.ι.base '' A at hy
    obtain ⟨z, hz, rfl⟩ := hy
    simpa [g] using hAV hz
  refine ⟨W.ι ''ᵁ A, hA.image_of_isOpenImmersion _,
    by simpa [xW] using W.mem_ι_image_iff.mpr hxA, hA'V, ?_⟩
  have hs := g.smooth_appLE hV hA hAV
  have := isIso_ι_appLE A
  rw [← RingHom.Smooth.propertyIsLocal.respectsIso.cancel_right_isIso
    (f.appLE V (W.ι ''ᵁ A) hA'V) (W.ι.appLE (W.ι ''ᵁ A) A (W.ι.preimage_image_eq A).ge),
    ← CommRingCat.hom_comp, Scheme.Hom.appLE_comp_appLE]
  dsimp [g] at hs
  convert hs using 1

/-- If the localization of `Γ(X, A)` at `r` is standard smooth over `Γ(S, V)`, so is the ring of
sections over the basic open of `r`. -/
private lemma isStandardSmooth_appLE_basicOpen {X S : Scheme.{u}} (f : X ⟶ S) {V : S.Opens}
    {A : X.Opens} (hA : IsAffineOpen A) (hAV : A ≤ f ⁻¹ᵁ V) (r : Γ(X, A))
    (h : letI := (f.appLE V A hAV).hom.toAlgebra
      Algebra.IsStandardSmooth Γ(S, V) (Localization.Away r)) :
    (f.appLE V (X.basicOpen r) ((X.basicOpen_le r).trans hAV)).hom.IsStandardSmooth := by
  have : IsLocalization.Away r Γ(X, X.basicOpen r) := hA.isLocalization_basicOpen r
  let : Algebra Γ(X, A) Γ(X, X.basicOpen r) :=
    (X.presheaf.map (homOfLE (X.basicOpen_le r)).op).hom.toAlgebra
  algebraize [(f.appLE V A hAV).hom,
    (f.appLE V (X.basicOpen r) ((X.basicOpen_le r).trans hAV)).hom]
  have : IsScalarTower Γ(S, V) Γ(X, A) Γ(X, X.basicOpen r) :=
    IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom
      (f.appLE_map hAV (homOfLE (X.basicOpen_le r)).op).symm)
  have : Algebra.IsStandardSmooth Γ(S, V) (Localization.Away r) := h
  exact Algebra.IsStandardSmooth.of_algEquiv
    ((IsLocalization.algEquiv (.powers r) (Localization.Away r) Γ(X, X.basicOpen r)).restrictScalars
      Γ(S, V))

/-- **Stacks 01V7.** Let `V` be an affine open neighbourhood of `f x`. The morphism `f` is smooth at
`x` if and only if its restriction to some affine open neighbourhood of `x` over `V` is standard
smooth. -/
@[stacks 01V7]
public lemma smoothAt_iff_exists_affine_isStandardSmooth
    {X S : Scheme.{u}} (f : X ⟶ S) (x : X) (V : S.Opens)
    (hV : IsAffineOpen V) (hxV : x ∈ f ⁻¹ᵁ V) :
    InfinitesimalLifting.SmoothAt f x ↔
      ∃ (U : X.Opens) (hU : IsAffineOpen U) (_ : x ∈ U)
        (hUV : U ≤ f ⁻¹ᵁ V),
        @AlgebraicGeometry.IsStandardSmooth
          U.toScheme V.toScheme hU hV (f.resLE V U hUV) := by
  constructor
  · intro hf
    obtain ⟨A', hA', hxA', hA'V, hsmooth⟩ :=
      exists_isAffineOpen_smooth_appLE_of_smoothAt f x V hV hxV hf
    algebraize [(f.appLE V A' hA'V).hom]
    have : Algebra.IsSmoothAt Γ(S, V) (hA'.primeIdealOf ⟨x, hxA'⟩).asIdeal :=
      inferInstance
    obtain ⟨r, hr, hrstd⟩ :=
      Algebra.IsSmoothAt.exists_notMem_isStandardSmooth Γ(S, V)
        (hA'.primeIdealOf ⟨x, hxA'⟩).asIdeal
    have hxU : x ∈ X.basicOpen r := by
      have hp : hA'.primeIdealOf ⟨x, hxA'⟩ ∈ hA'.fromSpec ⁻¹ᵁ X.basicOpen r := by
        rw [hA'.fromSpec_preimage_basicOpen]
        exact hr
      exact Set.mem_of_eq_of_mem (hA'.fromSpec_primeIdealOf ⟨x, hxA'⟩).symm hp
    exact ⟨X.basicOpen r, hA'.basicOpen r, hxU, (X.basicOpen_le r).trans hA'V,
      (RingHom.isStandardSmooth_respectsIso.arrow_mk_iso_iff
        (arrowResLEAppIso f V (X.basicOpen r) _)).mpr
        (isStandardSmooth_appLE_basicOpen f hA' hA'V r hrstd)⟩
  · rintro ⟨U, hU, hxU, hUV, hs⟩
    exact (smoothAt_iff_exists_affine f x).2
      ⟨U, V, hU, hV, hxU, hUV,
        (RingHom.isStandardSmooth_respectsIso.arrow_mk_iso_iff
          (arrowResLEAppIso f V U hUV)).mp hs |>.smooth⟩

/-- **A morphism of schemes is smooth if and only if it is smooth at every point of its source.**
The neighbourhoods witnessing smoothness at the individual points cover the source, and
smoothness is local on the source. -/
@[ega "IV 17.3.7" "partial"]
public theorem smooth_iff_forall_smoothAt {X S : Scheme.{u}} (f : X ⟶ S) :
    Smooth f ↔ ∀ x : X, InfinitesimalLifting.SmoothAt f x := by
  refine ⟨fun hf x => @smoothAt_of_smooth X S f hf x, fun hf => ?_⟩
  choose U hxU hU using hf
  have : IsZariskiLocalAtSource (@Smooth.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Smooth)
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @Smooth.{u}) U ?_ fun x => ?_
  · exact eq_top_iff.2 fun x _ => TopologicalSpace.Opens.mem_iSup.2 ⟨x, hxU x⟩
  · exact smooth_ι_comp_of_smooth_resLE f (U x) (hU x)

end InfinitesimalLifting
