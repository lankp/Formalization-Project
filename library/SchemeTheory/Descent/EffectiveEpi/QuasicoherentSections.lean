/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/EffectiveEpi/QuasicoherentSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.CategoryTheory.Sites.EffectiveEpimorphic
public import Preliminaries.Tags.StacksAttribute

/-!
# Global sections along a family of morphisms of affine schemes

Effective descent of global sections of quasi-coherent modules along a family of morphisms
of affine schemes is phrased with the canonical pullback map on global sections and with the
pairwise fibre products of the family, taken in schemes after forgetting affineness. This
file provides those maps.

## Main definitions

* `AlgebraicGeometry.pullbackGlobalSections` is the canonical pullback map from the global
  sections of a module to the global sections of its pullback.

## Implementation notes

Pairwise intersections are taken in schemes after forgetting that the given schemes are
affine; these fibre products are affine and agree canonically with the fibre products formed
in affine schemes, so nothing is lost by working in schemes.

## References

* [Stacks Project, Lemma 35.13.2 (Tag 0EUA)](https://stacks.math.columbia.edu/tag/0EUA)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe w u

namespace AlgebraicGeometry

/-- The canonical pullback map from global sections of a module to global sections of
its pullback. -/
noncomputable def pullbackGlobalSections {X Y : Scheme.{u}} (f : X ⟶ Y)
    (F : Y.Modules) : Γ(F, ⊤) ⟶ Γ((Scheme.Modules.pullback f).obj F, ⊤) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app F).app ⊤ ≫
    ((Scheme.Modules.pullback f).obj F).presheaf.map (eqToHom (by simp)).op

end AlgebraicGeometry
