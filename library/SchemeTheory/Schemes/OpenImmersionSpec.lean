/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion

/-!
# Ring maps which are open immersions on spectra

A map $R \to R'$ of commutative rings for which $\operatorname{Spec}(R') \to
\operatorname{Spec}(R)$ is an open immersion is a flat epimorphism.

## Main results

* `CommRingCat.flat_of_isOpenImmersion_specMap`: the map is flat.
* `CommRingCat.epi_of_isOpenImmersion_specMap`: the map is an epimorphism of rings.
* `CommRingCat.isOpenImmersion_specMap_of_comp_eq`: a morphism between two affine open subschemes
  over the ambient scheme is an open immersion.

## Tags

open immersion, flat, epimorphism
-/

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace CommRingCat

/-- If $\operatorname{Spec}(R')$ and $\operatorname{Spec}(R)$ are open in $X$, a morphism between
them over $X$ is an open immersion. -/
theorem isOpenImmersion_specMap_of_comp_eq {X : Scheme.{u}} {R R' : CommRingCat.{u}}
    (j : Spec R ⟶ X) [IsOpenImmersion j] (j' : Spec R' ⟶ X) [IsOpenImmersion j'] (a : R ⟶ R')
    (ha : Spec.map a ≫ j = j') : IsOpenImmersion (Spec.map a) := by
  subst ha
  exact IsOpenImmersion.of_comp (Spec.map a) j

variable {R R' : CommRingCat.{u}} (a : R ⟶ R') [IsOpenImmersion (Spec.map a)]

/-- A map of rings which is an open immersion on spectra is flat. -/
theorem flat_of_isOpenImmersion_specMap : a.hom.Flat :=
  (HasRingHomProperty.Spec_iff (P := @Flat)).1 inferInstance

/-- A map of rings which is an open immersion on spectra is an epimorphism. -/
theorem epi_of_isOpenImmersion_specMap : Epi a := by
  have : Mono (Scheme.Spec.map a.op) := inferInstanceAs (Mono (Spec.map a))
  have := Scheme.Spec.mono_of_mono_map this
  exact unop_epi_of_mono a.op

end CommRingCat
