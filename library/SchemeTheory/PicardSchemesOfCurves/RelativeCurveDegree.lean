/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/RelativeCurveDegree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.PicardSchemesOfCurves.CurveDegreeHom
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# The degree of a Picard class on a proper relative curve, and the degree components

Let `π : Y ⟶ T` be proper with fibres of dimension at most one. Every point `t` of `T` gives a
fibre `Y_t`, proper of dimension at most one over the residue field `κ(t)`, and restriction of
invertible modules along `Y_t ⟶ Y` followed by the degree on `Y_t` is a homomorphism
`Pic(Y) ⟶ ℤ`. Collecting these over the points of `T` gives

`deg : Pic(Y) ⟶ (T → ℤ)`,

the degree of a Picard class as a `ℤ`-valued function on the base. Its fibres over the functions
`T → ℤ` are the *degree components*: `Pic⁰` is the kernel, hence a subgroup, and each other
component is one of its cosets.

## Main definitions

* `AlgebraicGeometry.relativeInvertibleDegreeHomAt` — the degree at one point of the base, as a
  homomorphism `Pic(Y) ⟶ ℤ`.
* `AlgebraicGeometry.relativeInvertibleDegreeHom` — the degree as a homomorphism
  `Pic(Y) ⟶ (T → ℤ)`.

## Implementation notes

**Why the target is `T → ℤ` and not `ℤ`.** The degree of an invertible module on a relative
curve is a function on the base, one integer for each fibre, and nothing in the construction
makes it constant. It is constant when `T` is connected *and* the function is locally constant,
and that is the content of
`AlgebraicGeometry.exists_mem_relativeDegreeComponentConst_of_isLocallyConstant` below: with
local constancy in hand, `Mathlib`'s `IsLocallyConstant.exists_eq_const` gives the integer. Local
constancy itself is **not proved here**, and is not available in this library at this spelling.
What is available is [Stacks, Tag 0B9T] in the derived-fibre form,
`AlgebraicGeometry.ProperFlatFibreEulerCharacteristic.isLocallyConstant_chiFibre`, which is
locally constant in `t` for the function `t ↦ ∑ (-1)ⁱ dim_{κ(t)} Hⁱ(Rπ_*ℒ ⊗^L 𝒪_T κ(t))`. That
function is not identified with `t ↦ χ(Y_t, ℒ_t)` anywhere in this library — the module
documentation of
`Scheme/DerivedCategoriesOfSchemes/ProperFlatFibreEulerCharacteristic.lean` records that the
only such comparison in the repository is an unproved statement — and the degree below is
built from `AlgebraicGeometry.invertibleCurveDegree` of the fibres, which is the difference of two
honest fibre Euler characteristics. So local constancy of this function is carried as a
hypothesis wherever it is needed, and never assumed silently. That identification, together with
the two clauses of [Stacks, Tag 0B9T] already granted in that file, is exactly what would
discharge it.

**Why the degree is a homomorphism without any further input.** It is a composite of two
homomorphisms, each already available: restriction of Picard classes to a fibre is
`DCAG.Picard.schemePullbackClassHom`, whose additivity is Tag 01CD, and the degree on the fibre
is `AlgebraicGeometry.invertibleCurveDegreeHom`, whose additivity is the invertible case of
[Stacks, Tag 0AYX]. Nothing has to be said about how the tensor product interacts with
restriction to the fibre: that is already inside the additivity of
`DCAG.Picard.schemePullbackClassHom`.

**Properness of the fibre map.** `π.fiberToSpecResidueField t` is `pullback.snd` of `π` along
`T.fromSpecResidueField t`, so it is proper because properness is stable under base change. The
instance is declared here because the library did not have it.

No Stacks tag is attached. The decomposition of a *relative Picard functor* into degree
components is clause (1) of Stacks Tag 0BA0, but that tag also asserts representability and
the smoothness, properness and dimension of the components, none of which is in sight here; and
the degree additivity this file consumes already carries [Stacks, Tag 0AYX] where it is proved.

## References

* [Stacks Project, Tag 0AYX](https://stacks.math.columbia.edu/tag/0AYX)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- The map from the scheme-theoretic fibre of a proper morphism to the residue field of the
point is proper: it is a base change of the morphism, and properness is stable under base
change. -/
instance isProper_fiberToSpecResidueField {Y T : Scheme.{u}} (π : Y ⟶ T) [IsProper π] (t : T) :
    IsProper (π.fiberToSpecResidueField t) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsProper)
    (IsPullback.of_hasPullback π (T.fromSpecResidueField t)) ‹_›

variable {Y T : Scheme.{u}} (π : Y ⟶ T) [IsProper π]
  (hdim : ∀ t : T, topologicalKrullDim ↥(π.fiber t) ≤ 1)

/-! ### The degree of a Picard class on a relative curve -/

/-- **The degree of a Picard class on the fibre over a point `t` of the base**, as a homomorphism
`Pic(Y) ⟶ ℤ`: restrict the class along `Y_t ⟶ Y` and take its degree on the fibre, which is
proper of dimension at most one over `κ(t)`. -/
def relativeInvertibleDegreeHomAt (t : T) : DCAG.Picard.ofScheme Y →+ ℤ :=
  (invertibleCurveDegreeHom (T.residueField t) (π.fiberToSpecResidueField t) (hdim t)).comp
    (DCAG.Picard.schemePullbackClassHom (π.fiberι t))

/-- The degree at a point of the base is the degree on the fibre of the restriction of the
class. -/
theorem relativeInvertibleDegreeHomAt_apply (t : T) (x : DCAG.Picard.ofScheme Y) :
    relativeInvertibleDegreeHomAt π hdim t x =
      invertibleCurveDegreeHom (T.residueField t) (π.fiberToSpecResidueField t) (hdim t)
        (DCAG.Picard.schemePullbackClass (π.fiberι t) x) :=
  rfl

/-- **The degree of a Picard class on a proper relative curve**, as a homomorphism
`Pic(Y) ⟶ (T → ℤ)`: the function sending a point `t` of the base to the degree of the class on
the fibre `Y_t`.

It is a homomorphism because each of its values is: restriction of Picard classes to a fibre is
additive (Tag 01CD) and the degree on a fibre is additive (the invertible case of
[Stacks, Tag 0AYX]). -/
def relativeInvertibleDegreeHom : DCAG.Picard.ofScheme Y →+ (T → ℤ) :=
  AddMonoidHom.pi fun t => relativeInvertibleDegreeHomAt π hdim t

/-- The value of the degree at a point of the base. -/
@[simp]
theorem relativeInvertibleDegreeHom_apply (x : DCAG.Picard.ofScheme Y) (t : T) :
    relativeInvertibleDegreeHom π hdim x t = relativeInvertibleDegreeHomAt π hdim t x :=
  rfl

end AlgebraicGeometry

end
