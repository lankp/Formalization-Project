/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksCore/FieldTheory/MvRatFunc/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; the docstrings.
-/
module

public import Mathlib.FieldTheory.RatFunc.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Rational functions in several variables

## Main definitions

* `MvRatFunc`: the field of rational functions over `R` in the variables indexed by `σ`.
* `MvRatFunc.ofRatFunc`: rational functions in one variable are those in the variables indexed by
  `Unit`.

## References

* [Stacks Project, Tag 030E](https://stacks.math.columbia.edu/tag/030E)
-/

@[expose] public section

/-- The ring of fractions of the polynomial ring over `R` in the variables indexed by `σ`. It is an
abbreviation, so that the instances of `FractionRing` apply. -/
@[stacks 030E "2", ega "0 21.9.7"]
abbrev MvRatFunc (σ R : Type*) [CommRing R] : Type _ :=
  FractionRing (MvPolynomial σ R)

namespace MvRatFunc
variable {R σ : Type*} [CommRing R] [IsDomain R]

/-- The isomorphism of `R`-algebras from rational functions in one variable to those in the
variables indexed by `Unit`. -/
noncomputable def ofRatFunc (R : Type*) [CommRing R] [IsDomain R] :
    RatFunc R ≃ₐ[R] MvRatFunc Unit R :=
  (RatFunc.toFractionRingAlgEquiv R R).trans <|
    IsFractionRing.algEquivOfAlgEquiv (MvPolynomial.uniqueAlgEquiv R Unit).symm

/-- Two ring homomorphisms on `MvRatFunc σ R` are equal if they agree on `R` and on the variables.
-/
@[ext high] theorem ext_ringHom {R σ A : Type*} [CommRing R] [Ring A]
    {f g : MvRatFunc σ R →+* A}
    (hC : f.comp (algebraMap R (MvRatFunc σ R)) = g.comp (algebraMap R (MvRatFunc σ R)))
    (hX : ∀ i, f (algebraMap (MvPolynomial σ R) (MvRatFunc σ R) (.X i)) =
      g (algebraMap (MvPolynomial σ R) (MvRatFunc σ R) (.X i))) :
    f = g :=
  IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial σ R)) <|
    MvPolynomial.ringHom_ext (fun r ↦ congr($hC r)) hX

/-- Two homomorphisms of `R`-algebras on `MvRatFunc σ R` are equal if they agree on the variables.
-/
@[ext high] theorem ext_algHom {R σ A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {f g : MvRatFunc σ R →ₐ[R] A}
    (hX : ∀ i, f (algebraMap (MvPolynomial σ R) (MvRatFunc σ R) (.X i)) =
      g (algebraMap (MvPolynomial σ R) (MvRatFunc σ R) (.X i))) :
    f = g := AlgHom.toRingHom_injective <| ext_ringHom (by simp) hX

end MvRatFunc
