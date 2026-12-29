/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/GlobalBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.StalkCohomologyMap
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.BaseChangeMap
public import SchemeTheory.CohomologyOfSchemes.InductionPrinciple.Basic
import Preliminaries.Tags.StacksAttribute

/-!
# The global derived base-change map attached to a map out of a derived pullback

Let

```
X' --g'--> X
|          |
f'         f
v          v
S' --g---> S
```

be a cartesian diagram of schemes, let `K` be an object of `D(𝒪_X)` and let
`φ : L(g')^*K ⟶ K'` be a morphism in `D(𝒪_{X'})`.  The composition

`Lg^*Rf_*K ⟶ Rf'_*L(g')^*K ⟶ Rf'_*K'`

of the derived base-change map of Stacks 08HY with the derived direct image of `φ` is the
morphism whose invertibility Stacks 0DJ9 asserts, under the pointwise condition of
Stacks 0DJ8 (1) and quasi-compactness and quasi-separatedness of `f`.

## Main definitions

* `AlgebraicGeometry.derivedBaseChangeComp`: the composition
  `Lg^*Rf_*K ⟶ Rf'_*L(g')^*K ⟶ Rf'_*K'`.
* `AlgebraicGeometry.PointwiseBaseChange`: condition (1) of Stacks 0DJ8, that the pointwise
  map of Stacks 0DJ7 on stalkwise cohomology is invertible at every point of `X'` and in every
  degree.

## Implementation notes

*Why the globalization is carried.*  The source argument reduces to `g` a morphism of affine
schemes, runs the induction principle of Stacks 08DR over the quasi-compact opens of `X`,
settles the affine case from Stacks 0DJ8 (2) through Stacks 06Z0 and Stacks 08DW, and performs
the induction step with the four-row diagram of relative Mayer–Vietoris, Stacks 08HZ.  Neither
end of that is available yet.  The relative Mayer–Vietoris triangle is now available with its
five morphisms named, as
`DCAG.Cohomology.RelativeMayerVietoris.pushforwardTriangle_distinguished`, so the diagram of
the induction step can be written; but those morphisms are functions of a
`DCAG.Cohomology.RelativeMayerVietoris.RelativeMayerVietorisSequence` term, and Stacks 01EC
supplies that datum only as a `Nonempty`, so the triangle on `X` and the triangle on `X'`
cannot be pinned to one canonical choice and compared.  The affine case needs in addition the
identification of the chart comparison of Stacks 0DJ8 (2) with the affine form of the
base-change map, which the library does not have.  Hence `PointwiseBaseChangeGlobalizes`,
carried as a
hypothesis exactly as `AlgebraicGeometry.DerivedBaseChangeIsIsoOnQuasicoherent` is carried for
Stacks 08IB; `AlgebraicGeometry.DerivedBaseChangeIsoOfTorIndependent`, the Stacks 0E23 input, is
proved by `AlgebraicGeometry.derivedBaseChangeIsoOfTorIndependent`.

*The model of the derived category.*  `CategoryTheory.HasDerivedCategory.standard` is made a
local instance, as in the files that supply the base-change map and the pointwise map; the two
are then read against one model, which is what makes a single statement mentioning both
type-check.

## References

* [Stacks Project, Tag 0DJ9](https://stacks.math.columbia.edu/tag/0DJ9)
* [Stacks Project, Tag 0DJ8](https://stacks.math.columbia.edu/tag/0DJ8)
* [Stacks Project, Tag 0DJ7](https://stacks.math.columbia.edu/tag/0DJ7)
* [Stacks Project, Tag 08HY](https://stacks.math.columbia.edu/tag/08HY)
* [Stacks Project, Tag 08IB](https://stacks.math.columbia.edu/tag/08IB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces DCAG.Cohomology.DerivedBaseChange

namespace AlgebraicGeometry

universe u

attribute [local instance] HasDerivedCategory.standard

variable {X X' S S' : Scheme.{u}}

/-- Commutativity of a square of schemes, read on the underlying morphisms of ringed spaces. -/
public theorem comp_toShHom_of_comm {f : X ⟶ S} {g : S' ⟶ S} {f' : X' ⟶ S'} {g' : X' ⟶ X}
    (w : g' ≫ f = f' ≫ g) :
    g'.toLRSHom.toShHom ≫ f.toLRSHom.toShHom =
      f'.toLRSHom.toShHom ≫ g.toLRSHom.toShHom := by
  simpa only [Scheme.Hom.comp_toLRSHom, LocallyRingedSpace.comp_toShHom] using
    congrArg (fun k : X' ⟶ S => k.toLRSHom.toShHom) w

/-- **The composition `Lg^*Rf_*K ⟶ Rf'_*L(g')^*K ⟶ Rf'_*K'`** attached to a commutative square
of schemes and a morphism `φ : L(g')^*K ⟶ K'`: the derived base-change map of Stacks 08HY
followed by the derived direct image along `f'` of `φ`. -/
public def derivedBaseChangeComp (f : X ⟶ S) (g : S' ⟶ S) (f' : X' ⟶ S') (g' : X' ⟶ X)
    (w : g' ≫ f = f' ≫ g) (K : DerivedCategory X.Modules) (K' : DerivedCategory X'.Modules)
    (φ : (derivedPullback g'.toLRSHom.toShHom).obj K ⟶ K') :
    (derivedPullback g.toLRSHom.toShHom).obj
        ((derivedPushforward f.toLRSHom.toShHom).obj K) ⟶
      (derivedPushforward f'.toLRSHom.toShHom).obj K' :=
  derivedBaseChangeMap g'.toLRSHom.toShHom f'.toLRSHom.toShHom f.toLRSHom.toShHom
      g.toLRSHom.toShHom (comp_toShHom_of_comm w) K ≫
    (derivedPushforward f'.toLRSHom.toShHom).map φ

/-- **Condition (1) of Stacks 0DJ8**, as a predicate on the data: the pointwise base-change map
of Stacks 0DJ7 on stalkwise cohomology is invertible at every point of `X'` and in every degree.
Stacks 0DJ8 itself is registered on the chart declarations of
`DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineChart`. -/
public abbrev PointwiseBaseChange (f : X ⟶ S) (g : S' ⟶ S) (f' : X' ⟶ S') (g' : X' ⟶ X)
    (w : g' ≫ f = f' ≫ g) (K : DerivedCategory X.Modules) (K' : DerivedCategory X'.Modules)
    (φ : (derivedPullback g'.toLRSHom.toShHom).obj K ⟶ K') : Prop :=
  ∀ (x' : X') (n : ℤ), IsIso (baseChangeCohomologyMap f g f' g' w K K' φ x' n)

/-!
### Naturality of the composition in the pair, and the two inputs the induction still lacks

The Mayer–Vietoris induction of Stacks 0DJ9 compares the relative Mayer–Vietoris triangle of
Stacks 08HZ on `X`, pulled back along `g`, with the one on `X'`; its two restriction squares are
instances of `AlgebraicGeometry.derivedBaseChangeComp_naturality` below, and its five-lemma step
is `CategoryTheory.Pretriangulated.isIso₁_of_isIso₂₃`.  What is still missing is a *morphism of
triangles*, that is the square on the connecting morphisms, and it needs two inputs the library
does not have.  First, shift compatibility of the base-change transformation itself,
`NatTrans.CommShift (DCAG.Cohomology.DerivedBaseChange.derivedBaseChangeSquare ..).natTrans ℤ`:
the transformation is a mate, and neither this library nor Mathlib relates `mateEquiv` to the
shift.  Second, the connecting morphism of the absolute Mayer–Vietoris triangle of Stacks 08BV,
`DCAG.Cohomology.MayerVietoris.exists_distinguished_triangle_of_cover`, in a form with its
morphisms named, together with its compatibility with derived pullback: with
`w : Rj_{W*}(K|_W) ⟶ K⟦1⟧` on `X` and `w' : Rj_{W'*}(K'|_{W'}) ⟶ K'⟦1⟧` on `X'` and `ψ` the
comparison of the two restricted pushforwards, the equation `L(g')^* w ≫ φ⟦1⟧ = ψ ≫ w'`.  The
first reduces the connecting square of the pulled-back relative triangle to that equation; the
equation itself is irreducible, the three remaining squares of the induction being consequences
of naturality alone.
-/

/-!
### The induction of Stacks 0DJ9 over the quasi-compact opens of the source

The source proves Stacks 0DJ9 in three moves: it works locally on `S'` to reduce to a square over
an affine base, it settles an affine open of `X` from Stacks 0DJ8 (2), and it passes from two
quasi-compact opens and their intersection to their union with the relative Mayer--Vietoris
diagram.  The induction principle of Stacks 08DR joins the second and third into the affine-base
case, and that is what this section carries out.  The second and third moves are named
`BaseChangeAffineOpenCase` and `BaseChangeMayerVietorisStep`, and the affine-base case they join
into is `BaseChangeOverAffineBase`.
-/

end AlgebraicGeometry

end
