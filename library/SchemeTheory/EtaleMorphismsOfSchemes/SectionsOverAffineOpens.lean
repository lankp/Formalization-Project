/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Etale/AffineImageFlatSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import Mathlib.Topology.Sheaves.Sheafify
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineCoverVanishing.PreimageUniformBound

/-!
# Étale morphisms on the sections over affine opens

## Main results

* `AlgebraicGeometry.Etale.flat_appLE`: for an étale morphism, the map on sections from an affine
  open of the target to an affine open of the source over it is flat.
* `AlgebraicGeometry.Etale.flat_appLE_top`: for an étale morphism `f : X ⟶ Y` with `X` affine whose
  image is contained in an affine open `U`, the map `Γ(Y, U) → Γ(X, ⊤)` is flat.
* `AlgebraicGeometry.Etale.faithfullyFlat_appLE_top`: for an étale morphism `f : X ⟶ Y` with `X`
  affine whose image is an affine open `U`, the map `Γ(Y, U) → Γ(X, ⊤)` is faithfully flat.
* `AlgebraicGeometry.Etale.exists_isAffineOpen_image_isAffineOpen`: every point of the source of an
  étale morphism has an affine open neighbourhood whose image is affine open.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Etale

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- For an étale morphism, the map on sections from an affine open of the target to an affine open
of the source over it is flat. -/
theorem flat_appLE [Etale f] {U : Y.Opens} (hU : IsAffineOpen U) {V : X.Opens}
    (hV : IsAffineOpen V) (e : V ≤ f ⁻¹ᵁ U) : (f.appLE U V e).hom.Flat :=
  Flat.flat_appLE f hU hV e

/-- For an étale morphism `f : X ⟶ Y` with `X` affine whose image is contained in an affine open
`U`, the map `Γ(Y, U) → Γ(X, ⊤)` is flat. -/
theorem flat_appLE_top [Etale f] [IsAffine X] {U : Y.Opens} (hU : IsAffineOpen U)
    (e : (⊤ : X.Opens) ≤ f ⁻¹ᵁ U) : (f.appLE U ⊤ e).hom.Flat :=
  flat_appLE f hU (isAffineOpen_top X) e

/-- For an étale morphism `f : X ⟶ Y` with `X` affine whose image is an affine open `U`, the map
`Γ(Y, U) → Γ(X, ⊤)` is faithfully flat. -/
theorem faithfullyFlat_appLE_top [Etale f] [IsAffine X] {U : Y.Opens} (hU : IsAffineOpen U)
    (e : (⊤ : X.Opens) ≤ f ⁻¹ᵁ U) (hsurj : (U : Set Y) ⊆ Set.range f.base) :
    (f.appLE U ⊤ e).hom.FaithfullyFlat := by
  have : IsAffine (⊤ : X.Opens).toScheme := isAffineOpen_top X
  have : IsAffine U.toScheme := hU
  have hs : Surjective (f.resLE U ⊤ e) := ⟨fun u ↦ by
    obtain ⟨x, hx⟩ := hsurj u.2
    exact ⟨⟨x, trivial⟩, Subtype.ext <| by rw [Scheme.Hom.coe_resLE_apply]; exact hx⟩⟩
  exact (RingHom.FaithfullyFlat.respectsIso.arrow_mk_iso_iff (arrowResLEAppIso f U ⊤ e)).mp
    ((Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine _).mp ⟨inferInstance, hs⟩)

/-- Every point of the source of an étale morphism has an affine open neighbourhood whose image is
affine open. -/
theorem exists_isAffineOpen_image_isAffineOpen [Etale f] (x : X) :
    ∃ (V : X.Opens) (U : Y.Opens), x ∈ V ∧ IsAffineOpen V ∧ IsAffineOpen U ∧
      f.base '' (V : Set X) = (U : Set Y) := by
  obtain ⟨U₀, hU₀, hxU₀, -⟩ :=
    exists_isAffineOpen_mem_and_subset (X := Y) (x := f.base x) (U := (⊤ : Y.Opens)) trivial
  obtain ⟨V', hV', hxV', hV'U₀⟩ :=
    exists_isAffineOpen_mem_and_subset (X := X) (x := x) (U := f ⁻¹ᵁ U₀) hxU₀
  have hWopen : IsOpen (f.base '' (V' : Set X)) := f.isOpenMap _ V'.2
  have hxW : f.base x ∈ (⟨f.base '' (V' : Set X), hWopen⟩ : Y.Opens) := ⟨x, hxV', rfl⟩
  obtain ⟨U', hU', hxU', hU'W⟩ := exists_isAffineOpen_mem_and_subset
    (X := Y) (x := f.base x) (U := (⟨f.base '' (V' : Set X), hWopen⟩ : Y.Opens)) hxW
  have hWU₀ : f.base '' (V' : Set X) ⊆ (U₀ : Set Y) := Set.image_subset_iff.mpr hV'U₀
  refine ⟨V' ⊓ f ⁻¹ᵁ U', U', ⟨hxV', hxU'⟩,
    isAffineOpen_inf_preimage_of_le_preimage f hV' hU₀ hU' hV'U₀ (hU'W.trans hWU₀), hU', ?_⟩
  change f.base '' ((V' : Set X) ∩ f.base ⁻¹' (U' : Set Y)) = (U' : Set Y)
  rw [Set.image_inter_preimage]
  exact Set.inter_eq_right.mpr hU'W

end AlgebraicGeometry.Etale
