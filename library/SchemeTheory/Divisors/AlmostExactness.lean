/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/AlmostExactness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Algebra.Category.ModuleCat.Ext.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Basic.Countable.Small
public import Mathlib.GroupTheory.GroupAction.Ring
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Finiteness.Cardinality
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.Logic.Small.Basic
public import Mathlib.Logic.Small.Set
public import SchemeTheory.Divisors.ReesAlgebra.BlowUp
import SchemeTheory.Divisors.DivisorFlatPullback.Basic
import SchemeTheory.Divisors.RelativeAssassinTwo.AffineOpen
public import SchemeTheory.GroupoidSchemes.IdealSheafComap
public import SchemeTheory.MorphismsOfSchemes.Support.SchemeTheoretic
import SchemeTheory.Schemes.PullbackSections.Affine
public import SchemeTheory.Schemes.QuasiCoherent.AffineTilde
public import SchemeTheory.Divisors.Meromorphic.AffineSections

/-!
# Almost exactness of pullback to a blowup

Let `A` be a commutative ring, `I ⊆ A` an ideal, and `b : Bl_I(Spec A) → Spec A` the blowup of
`Spec A` in `I`. Pullback along `b` is right exact but not left exact, and this file bounds the
failure of left exactness for a short exact sequence of modules killed by `I ^ n`.

Let `0 → K → L → M → 0` be a short exact sequence of `A / I ^ n`-modules with `M` finite and
projective relative to the ideal `I ^ c / I ^ n`, where `c ≤ n`. Relative projectivity means
that multiplication by every element of `I ^ c` on `M` factors through a projective module, and
such a factorization lifts to a retraction of `K → L` up to that scalar. After pullback to the
blowup the exceptional ideal is generated locally by a single element coming from `I`, so the
kernel of the pulled-back map `K̃ → L̃` is killed by the `c`-th power of the exceptional ideal:
scheme-theoretically it is supported on the `c`-th thickening of the exceptional divisor.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.annihilatorIdeal` — the ideal sheaf of the
  scheme-theoretic support of a module, assembled from the annihilators of its sections over
  the affine opens.

## Main results

* `AlgebraicGeometry.Scheme.Modules.annihilatorIdeal_eq_schemeTheoreticSupport` and
  `AlgebraicGeometry.Scheme.Modules.coe_support_annihilatorIdeal` — for a quasi-coherent module
  of finite type the annihilator ideal sheaf is the ideal sheaf of the scheme-theoretic support,
  and the closed subset it cuts out is the support of the module.

## Implementation notes

Modules annihilated by `I ^ n` are presented as modules over `A / I ^ n`, which is what lets
the relative projectivity hypothesis be stated for the extended ideal `I ^ c / I ^ n`.
Everything is checked on an affine open of the blowup, where pullback of an associated sheaf is
extension of scalars (Stacks 01I9) and the sections of the exceptional ideal are the image of
the sections of `I`; the comparison of sections used for that reduction is
`AlgebraicGeometry.affinePullbackSectionsBaseChangeIso`, together with its naturality in the
module, `AlgebraicGeometry.affinePullbackSectionsBaseChangeIso_natural`.

## References

* [Stacks Project, Tag 05JU](https://stacks.math.columbia.edu/tag/05JU)
* [Stacks Project, Tag 0GA8](https://stacks.math.columbia.edu/tag/0GA8)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct ChangeOfRings

namespace AlgebraicGeometry

universe u

/-- The ideal sheaf of the scheme-theoretic support of a module: over an affine open it is the
annihilator of the sections of the module. -/
def Scheme.Modules.annihilatorIdeal {X : Scheme.{u}} (F : X.Modules) : X.IdealSheafData :=
  Scheme.IdealSheafData.ofIdeals fun U => Module.annihilator Γ(X, U.1) Γ(F, U.1)

/-- For a quasi-coherent module of finite type the annihilator ideal sheaf is exactly the ideal
sheaf of the scheme-theoretic support of [Stacks, Tag 05JU]: in that case the annihilators of
the sections over the affine opens are already compatible with localization, so the largest
ideal sheaf they contain has them as its components. -/
theorem Scheme.Modules.annihilatorIdeal_eq_schemeTheoreticSupport {X : Scheme.{u}}
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType] :
    Scheme.Modules.annihilatorIdeal F = Scheme.Modules.schemeTheoreticSupport F :=
  le_antisymm
    (Scheme.IdealSheafData.le_def.2 fun U =>
      (Scheme.IdealSheafData.ideal_ofIdeals_le _ U).trans
        (Scheme.Modules.schemeTheoreticSupport_ideal F U).ge)
    (Scheme.IdealSheafData.le_ofIdeals_iff.2 fun U =>
      (Scheme.Modules.schemeTheoreticSupport_ideal F U).le)

/-- The annihilator ideal sheaf of a quasi-coherent module of finite type cuts out its support:
the closed subset underlying the annihilator ideal sheaf is the support of the module. This is
[Stacks, Tag 05JU], part (4), read off the annihilator ideal sheaf. -/
theorem Scheme.Modules.coe_support_annihilatorIdeal {X : Scheme.{u}} (F : X.Modules)
    [F.IsQuasicoherent] [F.IsFiniteType] :
    ((Scheme.Modules.annihilatorIdeal F).support : Set X) = SheafOfModules.supp F := by
  rw [Scheme.Modules.annihilatorIdeal_eq_schemeTheoreticSupport F]
  exact (Scheme.Modules.supp_eq_support_schemeTheoreticSupport F).symm

end AlgebraicGeometry

end
