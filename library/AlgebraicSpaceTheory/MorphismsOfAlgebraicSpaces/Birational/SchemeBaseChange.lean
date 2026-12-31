/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.MorphismsOfSchemes.AlgebraicGeometry.Morphisms.Birational.Basic
public import SchemeTheory.MorphismsOfSchemes.Regular
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Birational.Schemes
import Preliminaries.Topology.Noetherian.GenericPointsDenseOpen
import SchemeTheory.MorphismsOfSchemes.Normalization.FlatCodimensionZero

/-!
# Flat and regular base change of birational morphisms of schemes

The base change of a proper birational morphism of Noetherian schemes along a flat morphism is
proper and birational.  Along a regular morphism, the base change of a regular scheme is regular.

## Main results

* `AlgebraicGeometry.dense_preimage_of_flat`: the inverse image of a dense open subset under a flat
  morphism to a Noetherian scheme is dense.
* `AlgebraicGeometry.IsBirational.of_isPullback_of_flat`: flat base change.
* `AlgebraicGeometry.isRegular_and_isProper_and_isBirational_of_isPullback`: regular base change.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemmas 8.4 and 9.31.
-/

public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {W W' Y Y' : Scheme.{u}} {p : W' ⟶ W} {p' : Y' ⟶ Y} {h : Y ⟶ W} {h' : Y' ⟶ W'}

/-- The inverse image of a dense open subset under a flat morphism to a Noetherian scheme is dense:
a flat morphism maps generic points to generic points. -/
theorem dense_preimage_of_flat [IsNoetherian W] (p : W' ⟶ W) [Flat p]
    {U : W.Opens} (hU : Dense (U : Set W)) : Dense (p ⁻¹ᵁ U : Set W') :=
  (dense_iff_closure_eq.2 (genericPoints.closure (α := W'))).mono fun _ hx ↦
    NoetherianSpace.mem_of_mem_genericPoints_of_dense U.isOpen hU (mem_genericPoints_of_flat p hx)

/-- If a morphism is an isomorphism over an open subset, then its base change is an isomorphism over
the inverse image. -/
theorem isIso_morphismRestrict_preimage_of_isPullback (sq : IsPullback p' h' h p) (U : W.Opens)
    [IsIso (h ∣_ U)] : IsIso (h' ∣_ p ⁻¹ᵁ U) := by
  have sq₁ : IsPullback ((h' ⁻¹ᵁ p ⁻¹ᵁ U).ι ≫ p') (h' ∣_ p ⁻¹ᵁ U) h ((p ∣_ U) ≫ U.ι) := by
    rw [morphismRestrict_ι]
    exact (isPullback_morphismRestrict h' (p ⁻¹ᵁ U)).flip.paste_horiz sq
  have sq₂ := (isPullback_morphismRestrict h U).flip
  exact MorphismProperty.of_isPullback (P := .isomorphisms Scheme.{u})
    (IsPullback.of_right' sq₁ sq₂) ‹IsIso (h ∣_ U)›

/-- **Flat base change of birational morphisms**, the case of schemes of [Lan26m, Lemma 8.4 (4)]
(`DCAG.AlgebraicSpace.IsBirationalHom.pullback_snd`). -/
theorem IsBirational.of_isPullback_of_flat [IsNoetherian W] [IsNoetherian W'] [Flat p]
    [IsProper h] (hh : IsBirational h) (sq : IsPullback p' h' h p) :
    IsProper h' ∧ IsBirational h' := by
  have : IsProper h' := MorphismProperty.of_isPullback sq ‹_›
  have : Flat p' := MorphismProperty.of_isPullback sq.flip ‹_›
  have : IsNoetherian Y := { LocallyOfFiniteType.isLocallyNoetherian h with
    toCompactSpace := QuasiCompact.compactSpace_of_compactSpace h }
  have : IsNoetherian Y' := { LocallyOfFiniteType.isLocallyNoetherian h' with
    toCompactSpace := QuasiCompact.compactSpace_of_compactSpace h' }
  refine ⟨‹_›, ?_⟩
  obtain ⟨U, hU, hU', _⟩ := (isBirational_iff_exists_dense_opens h).1 hh
  have := isIso_morphismRestrict_preimage_of_isPullback sq U
  refine isBirational_of_dense_of_isIso h' (p ⁻¹ᵁ U) (dense_preimage_of_flat p hU) ?_
  rw [← Scheme.Hom.comp_preimage, ← sq.w, Scheme.Hom.comp_preimage]
  exact dense_preimage_of_flat p' hU'

/-- **Lemma 9.31 (2)** (`lem:vanishing-canonical-base-change-model`), the base change of a
resolution.

Source statement: "Let $h\colon Y \to W$ be a proper birational morphism with $Y$ regular.  Denote
by $p^\prime\colon Y \times_W W^\prime \to Y$ and
$h^\prime\colon Y \times_W W^\prime \to W^\prime$ the projections.  Then $Y \times_W W^\prime$ is
regular, and $h^\prime$ is proper and birational."

The fibre product is given by a cartesian square. -/
@[paper Lan26m "lem:vanishing-canonical-base-change-model" "(regular, proper and birational)"]
theorem isRegular_and_isProper_and_isBirational_of_isPullback [IsNoetherian W] [IsNoetherian W']
    [IsProper h] (hp : p.IsRegular) (sq : IsPullback p' h' h p) (hh : IsBirational h)
    (hY : IsRegular Y) : IsRegular Y' ∧ IsProper h' ∧ IsBirational h' := by
  have := hp.flat
  obtain ⟨_, hh'⟩ := hh.of_isPullback_of_flat sq
  have := LocallyOfFiniteType.isLocallyNoetherian h'
  exact ⟨(hp.of_isPullback sq.flip).isRegular_source hY, ‹_›, hh'⟩

end AlgebraicGeometry
