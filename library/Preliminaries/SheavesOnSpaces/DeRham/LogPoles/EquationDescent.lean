/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DeRham/LogPoles/EquationDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.DeRham.PolynomialQuasiIso
public import Preliminaries.CommutativeAlgebra.ExteriorPower.BaseChange
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Preliminaries.CommutativeAlgebra.ExteriorPower.Wedge
public import Preliminaries.CommutativeAlgebra.SymmetricPower.Presentation
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Algebra.Polynomial.Laurent
public import Preliminaries.CommutativeAlgebra.ExteriorPower.Koszul
public import Preliminaries.CommutativeAlgebra.DeRham.WeightComparison
public import Preliminaries.CommutativeAlgebra.DeRham.LogPolesComplex

/-!
# The descent datum of the de Rham complex of log poles

Let `A → R` be a ring map and let `t ∈ R` cut out an effective Cartier divisor `Y ⊆ X = Spec R`.
`DCAG.LogPoles.logComplex` builds the complex `Ω^•_{X/S}(log Y)` from the *chosen equation* `t`,
and the proof of Stacks Tag 0FMW glues those local complexes into a complex of sheaves. Gluing
needs three pieces of data, and two of them are constructed elsewhere:

* **restriction maps** along a tower `R → R'` carrying `t` to its image,
  `DCAG.LogPoles.logComplexTowerMap`;
* **transition isomorphisms** between the complexes of two equations `s = u · t` of one divisor,
  `DCAG.LogPoles.logComplexUnitIso`.

Neither alone is a presheaf: on a smaller affine open the *chosen* equation `t'` is not the image
of `t`, only a unit multiple of it, so the restriction map of the glued object is the composite

`Ω^•(log Y)(t) → Ω^•(log Y)(t|_{R'}) → Ω^•(log Y)(t')`

of a tower map with a transition isomorphism. This file supplies that composite, and the
**cocycle law** for it, which is the third piece: the composite restriction maps of a tower
`R → R' → R''` compose to the composite restriction map of `R → R''`. With it the descent datum
of Stacks Tag 0FMW is complete at the level of rings.

Nothing here is a sheaf: see the implementation notes for what still blocks the globalization.

## Implementation notes

The unit of the composite is `Units.map (algebraMap R' R'') w' * w''` and not `w' * w''`: the
first unit lives in `R'` and has to be pushed to `R''` before the two can be multiplied. That is
the only arithmetic in the cocycle law; everything else is the pair-model computation

`(ω, η) ↦ (ω + dlog u ∧ η, η)`,

whose own composition law is `DCAG.LogPoles.logPairUnit_mul`, deduced from
`dlog (u v) = dlog u + dlog v`.

### What still blocks the globalization

With the datum complete, the route through Stacks Tags 009T and 009U — restriction of module
sheaves to a basis is an equivalence, `DCAG.BasisRestriction.isEquivalence_restrictModuleSheaf`
— is still not available, for two reasons that are about the *interface* and not about the datum.

1. The basis datum that `DCAG.BasisRestriction.extModuleSheaf` consumes is a bundled
   `SheafOfModules` over the restriction of the sheaf of rings to the basis, so its terms are
   modules over `(f^{-1}𝒪_S)|_B`. The complex here is a complex in `ModuleCat.{u} A` for one
   fixed base ring `A`. Converting one into the other needs the sections of `Ω^p_{X/S}` over an
   affine open `U = Spec R` lying over an affine open `V = Spec A` to be identified with
   `⋀[R]^p (Ω[R⁄A])`. That identification is Stacks Tag 0FLW, which the library has only for a
   morphism that is globally `Spec φ`, only degreewise, and with no transport of the differential
   above degree zero — as `StacksFrontier.AlgebraicGeometry.AffineDifferentialsIso.DeRhamSections`
   records of itself.
2. The hypotheses the datum needs on each affine open are
   `∀ p, IsSMulRegular (⋀[R]^p (Ω[R⁄A])) t` and a retraction of `g ↦ g · dt`. Stacks Tag 0FMV,
   `AlgebraicGeometry.Scheme.Hom.HasLogPolesDeRhamComplex`, asserts both only at the *stalks* of
   the points of the divisor, and the only sheaf-to-ring crossing in the tree,
   `AlgebraicGeometry.Scheme.Hom.hasLogPolesDeRhamComplex_of_smooth`, also lands in stalks and
   derives the ring hypotheses from smoothness rather than from the predicate. A local-to-global
   step from stalk regularity to regularity on the sections of an affine open has no precedent
   here.

## References

* [Stacks Project, Tag 0FMW](https://stacks.math.columbia.edu/tag/0FMW), whose proof glues the
  complexes of the local equations; this file is its gluing datum, in the ring-level form
* [Stacks Project, Tag 0FMV](https://stacks.math.columbia.edu/tag/0FMV), the hypothesis under
  which the complex of log poles is defined
* [Stacks Project, Tag 0FUA](https://stacks.math.columbia.edu/tag/0FUA), the complex itself
* [Stacks Project, Tag 009T](https://stacks.math.columbia.edu/tag/009T) and
  [Stacks Project, Tag 009U](https://stacks.math.columbia.edu/tag/009U), the descent of module
  sheaves along a basis
* [Stacks Project, Tag 0FLW](https://stacks.math.columbia.edu/tag/0FLW), the affine local
  description of the de Rham complex, which the globalization of this datum still needs
-/

@[expose] public noncomputable section

open CategoryTheory KaehlerDifferential

universe u

namespace DCAG.LogPoles

/-! ### The change of equation is multiplicative in the unit -/

section Unit

variable {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]

/-- **`dlog` is multiplicative**: `dlog (u v) = dlog u + dlog v` for units `u`, `v` of `R`.  This
is the Leibniz rule `d(u v) = u dv + v du` divided by `u v`. -/
theorem dlogUnit_mul (u v : Rˣ) :
    dlogUnit A (u * v) = dlogUnit A u + dlogUnit A v := by
  have key : ∀ a b : Rˣ, (↑(a * b)⁻¹ : R) * (a : R) = (↑b⁻¹ : R) := by
    intro a b; rw [← Units.val_mul]; congr 1; group
  have h1 := key u v
  have h2 : (↑(u * v)⁻¹ : R) * (v : R) = (↑u⁻¹ : R) := by
    rw [mul_comm u v]; exact key v u
  have hl := (KaehlerDifferential.D A R).leibniz (u : R) (v : R)
  rw [dlogUnit, dlogUnit, dlogUnit, Units.val_mul, hl, smul_add, smul_smul, smul_smul, h1, h2]
  exact add_comm _ _

end Unit

end DCAG.LogPoles

end
