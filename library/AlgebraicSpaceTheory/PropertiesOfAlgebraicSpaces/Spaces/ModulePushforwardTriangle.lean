/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModulePushforwardTriangle.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardCompIsoAssoc

/-!
# The direct image along a morphism that equals a composite

Stacks 03LU compares the iterated direct image `f_* ∘ g_*` of `𝒪`-modules with the direct image
`(f ≫ g)_*` along the composite.  This file records that comparison for a morphism `k` which is
only *equal* to `f ≫ g`, taking `f ≫ g = k` as a hypothesis, together with its coherences; it is
the direct-image analogue of `AlgebraicGeometry.Space.modulePullbackTriangle`.

## Main definitions

* `AlgebraicGeometry.Space.modulePushforwardTriangle`: for `hk : f ≫ g = k`, the comparison
  `f_* ⋙ g_* ≅ k_*`.
* `AlgebraicGeometry.Space.modulePushforwardTriangleApp`: the same at a single module, with its
  type written as `g_*(f_*N) ≅ k_*N` rather than as `(f_* ⋙ g_*).obj N ≅ k_*.obj N`.

## Implementation notes

Composites are presented as single named morphisms so that the identification of the spellings
`(f ≫ g) ≫ h` and `f ≫ (g ≫ h)` never enters a statement: it is cheap as an equality of functors
and very expensive inside a composition of morphisms of `𝒪`-modules (see the implementation notes
of `StacksFrontier/AlgebraicGeometry/Spaces/ModulePullbackPresentationTail.lean`).

The orientation is the one of `AlgebraicGeometry.Space.modulePushforwardCompIso`, from the
iterated direct image to the direct image along the single morphism.

## References

* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03M8](https://stacks.math.columbia.edu/tag/03M8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor

namespace AlgebraicGeometry.Space

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {V W X Y Z : AlgebraicSpaces B S hS}

/-- The iterated direct image along `f` and then `g`, compared with the direct image along a
*single* morphism `k` with `f ≫ g = k`. -/
def modulePushforwardTriangle (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y Z : AlgebraicSpaces B S hS} {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z} (hk : f ≫ g = k) :
    modulePushforward B S hS f ⋙ modulePushforward B S hS g ≅ modulePushforward B S hS k :=
  modulePushforwardCompIso B S hS f g ≪≫ eqToIso (congrArg (modulePushforward B S hS) hk)

/-- **`AlgebraicGeometry.Space.modulePushforwardTriangle` at a single module**, with its type
written as `g_*(f_*N) ≅ k_*N` rather than as `(f_* ⋙ g_*).obj N ≅ k_*.obj N`. -/
def modulePushforwardTriangleApp (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y Z : AlgebraicSpaces B S hS} {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z} (hk : f ≫ g = k)
    (N : Modules.{u, u} B S hS X.1 X.2) :
    (modulePushforward B S hS g).obj ((modulePushforward B S hS f).obj N) ≅
      (modulePushforward B S hS k).obj N :=
  (modulePushforwardTriangle B S hS hk).app N

end AlgebraicGeometry.Space

end
