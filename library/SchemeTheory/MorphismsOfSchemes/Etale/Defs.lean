/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Etale/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Preliminaries.Tags.StacksAttribute

/-!
# Étale morphisms at a point

A morphism of schemes is étale at a point if the map on coordinate rings of suitable affine open
neighbourhoods of the point and of its image is étale. It is étale if and only if it is étale at
every point of its source.

## Main definitions

* `AlgebraicGeometry.EtaleAt`: a morphism of schemes is étale at a point of its source.

## Main results

* `AlgebraicGeometry.etale_iff_forall_etaleAt`: étale means étale at every point.
* `AlgebraicGeometry.etale_resLE_of_appLE_etale`: if the map on sections over affine opens is étale,
  so is the morphism between them.

## References

* [Stacks Project, Tag 02GI](https://stacks.math.columbia.edu/tag/02GI)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry

variable {X S : Scheme.{u}}

add_to_stacks 02GI "etale_morphism" AlgebraicGeometry.Etale

/-- A morphism of schemes is étale at `x` if it induces an étale map on the
coordinate rings of some affine open neighbourhood of `x` and some affine
open neighbourhood of its image. -/
@[stacks 02GI "etale_at_point", sga "1 IX 1.1"]
public abbrev EtaleAt (f : X ⟶ S) (x : X) : Prop :=
  ∃ (U : X.Opens) (_ : IsAffineOpen U) (_ : x ∈ U) (V : S.Opens)
    (_ : IsAffineOpen V) (hUV : U ≤ f ⁻¹ᵁ V), (f.appLE V U hUV).hom.Etale

/-- If the map on sections over a pair of affine opens is étale, so is the induced morphism of
open subschemes. -/
public theorem etale_resLE_of_appLE_etale (f : X ⟶ S)
    (U : X.Opens) (hU : IsAffineOpen U) (V : S.Opens) (hV : IsAffineOpen V)
    (e : U ≤ f ⁻¹ᵁ V) (h : (f.appLE V U e).hom.Etale) : Etale (f.resLE V U e) := by
  let : IsAffine U.toScheme := hU
  let : IsAffine V.toScheme := hV
  exact (HasRingHomProperty.iff_of_isAffine (P := @Etale)).2
    ((RingHom.Etale.respectsIso.arrow_mk_iso_iff (arrowResLEAppIso f V U e)).2 h)

/-- A scheme morphism is étale if and only if it is étale at every point of its source. -/
public theorem etale_iff_forall_etaleAt (f : X ⟶ S) :
    Etale f ↔ ∀ x : X, EtaleAt f x := by
  rw [HasRingHomProperty.iff_exists_appLE (P := @Etale)
    (RingHom.Etale.stableUnderComposition.stableUnderCompositionWithLocalizationAway
      (RingHom.Etale.propertyIsLocal.HoldsForLocalizationAway
        RingHom.Etale.containsIdentities)).1]
  constructor <;> intro h x
  · obtain ⟨⟨V, hV⟩, ⟨U, hU⟩, hx, e, he⟩ := h x; exact ⟨U, hU, hx, V, hV, e, he⟩
  · obtain ⟨U, hU, hx, V, hV, e, he⟩ := h x; exact ⟨⟨V, hV⟩, ⟨U, hU⟩, hx, e, he⟩

end AlgebraicGeometry
