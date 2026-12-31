/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import Preliminaries.Tags.Attribute
public import SchemeTheory.MorphismsOfSchemes.AlgebraicGeometry.Morphisms.Birational.Basic
public import SchemeTheory.PropertiesOfSchemes.Normal
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Birational.ConnectedFibers
import SchemeTheory.MorphismsOfSchemes.Birational.Stability
import SchemeTheory.PropertiesOfSchemes.NormalComponents
import SchemeTheory.ResolutionOfSurfaces.Boundedness.SeparableGoUpFiniteCase
import SchemeTheory.Varieties.NormalizationBaseChangeBirational.Basic

/-!
# The direct image of the structure sheaf along a proper birational morphism

Let $h \colon Y \to X$ be a proper birational morphism from a reduced scheme to a normal locally
Noetherian scheme.  Then $\mathcal{O}_X \to h_*\mathcal{O}_Y$ is an isomorphism.

## Main results

* `AlgebraicGeometry.IsBirational.bijective_appTop`: the case of a normal domain.
* `AlgebraicGeometry.IsBirational.isIso_app`: the isomorphism.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Remark 8.19.
* [Stacks Project](https://stacks.math.columbia.edu), Tag 033N.

## Tags

birational morphism, normal scheme, direct image
-/

public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}} {h : Y ⟶ X}

/-- Let $f \colon Y \to \operatorname{Spec}(B)$ be proper and birational, where $B$ is a normal
domain and $Y$ is reduced.  Then $B \to \Gamma(Y, \mathcal{O}_Y)$ is bijective: the sections of $Y$
lie in the fraction field of $B$ and are integral over $B$. -/
theorem IsBirational.bijective_appTop {B : CommRingCat.{u}} [IsDomain B] [IsIntegrallyClosed B]
    [IsReduced Y] {f : Y ⟶ Spec B} [IsProper f] (hf : IsBirational f) :
    Function.Bijective ((Scheme.ΓSpecIso B).inv ≫ f.appTop).hom := by
  have := hf.isIntegral
  let φ := ((Scheme.ΓSpecIso B).inv ≫ f.appTop).hom
  let γ := (Y.presheaf.germ ⊤ (genericPoint Y) trivial).hom
  have : Nonempty (⊤ : Y.Opens) := ⟨⟨genericPoint Y, trivial⟩⟩
  have hγ : Function.Injective γ := Y.germToFunctionField_injective ⊤
  let : Algebra B Y.functionField := (γ.comp φ).toAlgebra
  have : IsFractionRing B Y.functionField :=
    SeparableGoUp.isFractionRing_functionField_of_isBirational f hf
  refine ⟨.of_comp (f := γ) (IsFractionRing.injective B Y.functionField), fun s ↦ ?_⟩
  have hs : φ.IsIntegralElem s :=
    ((Scheme.ΓSpecIso B).inv.hom.isIntegral_of_surjective
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso B).inv).2).trans _ _
      (isIntegral_appTop_of_universallyClosed f) s
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.1 (hs.map γ :
    _root_.IsIntegral B (γ s))
  exact ⟨b, hγ hb⟩

/-- The case of an integral affine open subset $V$ of a normal scheme $X$: the sections of $Y$ over
$h^{-1}(V)$ are those of $X$ over $V$. -/
theorem IsBirational.isIso_app_of_isAffineOpen (hh : IsBirational h) [IsProper h] [IsNormal X]
    [IsReduced Y] {V : X.Opens} (hV : IsAffineOpen V) [IsIntegral V] : IsIso (h.app V) := by
  have : IsAffine V := hV
  have := normal_globalSections V
  have hb :=
    ((hh.morphismRestrict V).comp (isBirational_of_iso V.toScheme.isoSpec)).bijective_appTop
  have hi : IsIso ((Scheme.ΓSpecIso Γ(V, ⊤)).inv ≫ ((h ∣_ V) ≫ V.toScheme.isoSpec.hom).appTop) :=
    (ConcreteCategory.isIso_iff_bijective _).2 hb
  have : IsIso V.toScheme.isoSpec.hom.appTop :=
    inferInstanceAs (IsIso (V.toScheme.isoSpec.hom.app ⊤))
  rw [isIso_comp_left_iff, Scheme.Hom.comp_appTop, isIso_comp_left_iff,
    morphismRestrict_appTop] at hi
  exact V.ι_image_top ▸ (isIso_comp_right_iff (h.app _) (Y.presheaf.map _)).1 hi

/-- **Remark 8.19** (`rem:birational-definitions`), first claim: let $h \colon Y \to X$ be a proper
birational morphism from a reduced scheme to a normal locally Noetherian scheme.  Then
$\mathcal{O}_X \to h_*\mathcal{O}_Y$ is an isomorphism.

Source statement: "Let $h\colon \widetilde{X} \to X$ be a proper birational morphism of Noetherian
schemes.  Suppose that $X$ is normal and $\widetilde{X}$ is reduced.  Then
$\mathcal{O}_X \to h_\ast\mathcal{O}_{\widetilde{X}}$ is an isomorphism."

Birational is `AlgebraicGeometry.IsBirational`: `h` gives a bijection of the generic points of the
irreducible components and isomorphisms of their local rings ([Stacks, Tag 01RO]).  This is the
notion of the paper by Remark 8.3 (`DCAG.AlgebraicSpace.isBirationalHom_schemeSpaceMap_iff`).  The
isomorphism is stated on the sections over every open subset. -/
@[paper Lan26m "rem:birational-definitions" "(structure sheaf)"]
theorem IsBirational.isIso_app (hh : IsBirational h) [IsProper h] [IsLocallyNoetherian X]
    [IsNormal X] [IsReduced Y] (U : X.Opens) : IsIso (h.app U) := by
  let 𝓑 := {V : X.Opens // IsAffineOpen V ∧ IsIntegral V}
  have h𝓑 : Opens.IsBasis (Set.range (Subtype.val : 𝓑 → X.Opens)) := by
    refine Opens.isBasis_iff_nbhd.2 fun {W x} hx ↦ ?_
    let C : X.Opens := ⟨connectedComponent x, Scheme.isOpen_connectedComponent x⟩
    have : IsIntegral C := Scheme.isIntegral_of_eq_connectedComponent (U := C) rfl
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVW⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      (show x ∈ W ⊓ C from ⟨hx, mem_connectedComponent⟩) (W ⊓ C).isOpen
    have : Nonempty V := ⟨x, hxV⟩
    have hVC : V ≤ C := fun y hy ↦ (hVW hy).2
    exact ⟨V, ⟨⟨V, hV, isIntegral_of_isOpenImmersion (X.homOfLE hVC)⟩, rfl⟩, hxV,
      fun y hy ↦ (hVW hy).1⟩
  let φ : X.sheaf ⟶ (TopCat.Sheaf.pushforward _ h.base).obj Y.sheaf := ⟨h.c⟩
  have : IsIso φ := TopCat.Sheaf.isIso_iff_isIso_basis h𝓑 fun ⟨V, hV, hVi⟩ ↦
    hh.isIso_app_of_isAffineOpen hV
  exact inferInstanceAs (IsIso (((TopCat.Sheaf.forget _ _).map φ).app (.op U)))

end AlgebraicGeometry
