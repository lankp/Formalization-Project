/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Chow/GenericFibreResidueFieldSquare.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartFppfDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteCriteria
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationBaseChange
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.ModuleFinitenessDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.IntegralFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedTfae
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ResidueField

/-!
# The fibre of a finite morphism of algebraic spaces over a field-valued point

Let `p : X ⟶ Y` be a relatively representable morphism of algebraic spaces over a scheme `S` of
a big fppf site `B`, and let `q` be a field-valued point of `Y` with field `κ`.  The fibre
`X ×_Y Spec κ` is then represented by an object `W` of the big fppf category over `S`, namely
`Functor.relativelyRepresentable.pullback` of `p` along `fieldMorphism B S hS Y q`, and the
projection `W ⟶ Spec κ` is the morphism `Functor.relativelyRepresentable.snd`.  This file
records what the fibre looks like when `p` is finite, and reduces the question whether

```
Spec κ(x) ⟶ X
    ↓         ↓ p
Spec κ(p x) ⟶ Y
```

is cartesian — the square of residue fields of `AlgebraicGeometry.Space.residueFieldHom` — to
the single question whether one morphism of the site is an isomorphism.

For `X` and `Y` integral and `p` dominant and finite this square is the space-level form of
`DCAG.GenericFibre.isPushout_fractionRing_of_isIntegral`: it says that the generic fibre of
`p` is `Spec R(X)`, where `R(X)` is the field of rational functions, identified with the residue
field at the generic point by `AlgebraicGeometry.Space.rationalFunctionsRingEquiv`.

## Implementation notes

Everything about the fibre is read off the representability witness `hrep` of `p`: the object
`hrep.pullback (fieldMorphism B S hS Y q)` of the site, the projections `hrep.fst` and
`hrep.snd`, and the cartesian square `hrep.isPullback`. The comparison morphism is
`Functor.relativelyRepresentable.lift`.

## References

* [Stacks Project, Tag 0EMW](https://stacks.math.columbia.edu/tag/0EMW)
* [Stacks Project, Tag 0EMX](https://stacks.math.columbia.edu/tag/0EMX)
* [Stacks Project, Tag 03ZP](https://stacks.math.columbia.edu/tag/03ZP)
* [Stacks Project, Tag 03ZQ](https://stacks.math.columbia.edu/tag/03ZQ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-! ### The fibre of a finite morphism over a field-valued point -/

section FieldFibre

variable {p : X ⟶ Y} (hrep : yoneda.relativelyRepresentable p)
  (q : FieldValuedPoint B S hS Y)

/-- The spectrum of the field of a field-valued point is an affine scheme. -/
theorem isAffine_toScheme_obj_siteObject :
    IsAffine ((BigFppfOver.toScheme B S hS).obj (q.siteObject B S hS Y)) :=
  inferInstanceAs (IsAffine (Spec (CommRingCat.of q.carrier)))

end FieldFibre

end AlgebraicGeometry.Space

end
