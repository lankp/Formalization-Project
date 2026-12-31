/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/FlatBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# The inverse-image square of a commutative square of schemes

Let
```
X' --g'--> X
|          |
f'         f
v          v
S' --g---> S
```
be a commutative square of schemes. The two composite pullback functors on sheaves of modules from
$S$ to $X'$ are canonically isomorphic.

## Main definitions

* `DCAG.Modules.pullbackSquareIso`: the isomorphism `g^* ⋙ (f')^* ≅ f^* ⋙ (g')^*`.
* `DCAG.Modules.pullbackTwoSquare`: the 2-square it forms.

## References

* [Stacks Project, Tag 02KH](https://stacks.math.columbia.edu/tag/02KH)
* [Stacks Project, Tag 02KF](https://stacks.math.columbia.edu/tag/02KF)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.Functor

universe u

namespace DCAG.Modules

variable {X X' S S' : Scheme.{u}} (f : X ⟶ S) (f' : X' ⟶ S') (g : S' ⟶ S) (g' : X' ⟶ X)

/-- For a commutative square `g' ≫ f = f' ≫ g` of schemes, the canonical isomorphism
`g^* ⋙ (f')^* ≅ f^* ⋙ (g')^*` of pullback functors. -/
def pullbackSquareIso (w : g' ≫ f = f' ≫ g) :
    Scheme.Modules.pullback g ⋙ Scheme.Modules.pullback f' ≅
      Scheme.Modules.pullback f ⋙ Scheme.Modules.pullback g' :=
  Scheme.Modules.pullbackComp f' g ≪≫ Scheme.Modules.pullbackCongr w.symm ≪≫
    (Scheme.Modules.pullbackComp g' f).symm

/-- The 2-square formed by `pullbackSquareIso`. -/
def pullbackTwoSquare (w : g' ≫ f = f' ≫ g) :
    TwoSquare (Scheme.Modules.pullback g) (Scheme.Modules.pullback f)
      (Scheme.Modules.pullback f') (Scheme.Modules.pullback g') :=
  .mk _ _ _ _ (pullbackSquareIso f f' g g' w).hom

/-- The 2-square of a commutative square of schemes is invertible. -/
instance isIso_pullbackTwoSquare_natTrans (w : g' ≫ f = f' ≫ g) :
    IsIso (pullbackTwoSquare f f' g g' w) :=
  inferInstanceAs (IsIso (pullbackSquareIso f f' g g' w).hom)

end DCAG.Modules
