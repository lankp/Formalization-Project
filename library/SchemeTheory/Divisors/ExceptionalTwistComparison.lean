/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/ExceptionalTwistComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjModelStructureMap.BaseChange
public import SchemeTheory.Divisors.ExceptionalTwistSequence
public import SchemeTheory.Divisors.ProjectiveSpaceEmbeddingTwist
public import SchemeTheory.Divisors.TwistedDirectSums
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly

/-!
# The twisting sheaves on the exceptional divisor

Let `I` be an ideal of a ring `R` with generators `x₀, …, x_{m-1}`, and `X` the blowup of `Spec R`
in `I`, which is a closed subscheme of the projective space over `R`. Let `ρ` be an isomorphism of
the exceptional divisor `E` with the projective space over `R ⧸ I`, compatible with this embedding.
The restriction of `𝒪_X(n)` to `E` is the pullback of `𝒪(n)` along `ρ`.

## Main definitions

* `DCAG.Blowup.specialFibrePullbackTwistIso`: the restriction of `𝒪(n)` on projective space over `R`
  to the one over `R ⧸ I`.
* `DCAG.Blowup.pullbackExceptionalTwistIso`: the restriction of `𝒪_X(n)` to `E`.

## References

* [Stacks Project, Tag 0AGQ](https://stacks.math.columbia.edu/tag/0AGQ)
* [Stacks Project, Tag 0AGS](https://stacks.math.columbia.edu/tag/0AGS)
* [Stacks Project, Tag 01N1](https://stacks.math.columbia.edu/tag/01N1)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace DCAG.Blowup

variable {R : Type u} [CommRing R] (I : Ideal R)

/-- The pullback of `𝒪(n)` from the projective space over `R` to that over `R ⧸ I` is `𝒪(n)`. -/
def specialFibrePullbackTwistIso (m : ℕ) (n : ℤ) :
    (Scheme.Modules.pullback
          (Proj.map (DCAG.ProjectiveCohomology.polyGradedMap (Fin m) (Ideal.Quotient.mk I))
            (DCAG.ProjectiveCohomology.irrelevant_le_map_polyGradedMap (Fin m)
              (Ideal.Quotient.mk I)))).obj
        (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin m) R) n) ≅
      twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin m) (R ⧸ I)) n :=
  DCAG.AlgebraicGeometry.ProjMapTwistDegreeSection.pullbackTwistIso
    (DCAG.ProjectiveCohomology.polyGradedMap (Fin m) (Ideal.Quotient.mk I)) _
    (MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective)
    (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin m) R) n

/-- Let `ρ` be an isomorphism of the exceptional divisor `E` with the projective space over `R ⧸ I`,
compatible with the morphisms to the projective space over `R`. The pullback of `𝒪(n)` from the
latter to `E` is the pullback along `ρ`. -/
def restrictionPullbackTwistIso {m : ℕ} (x : Fin m → R) (hx : ∀ i, x i ∈ I)
    (hspan : I = Ideal.span (Set.range x))
    (ρ : (exceptionalIdealData I).subscheme ≅
      Proj (MvPolynomial.homogeneousSubmodule (Fin m) (R ⧸ I)))
    (hcomp : (exceptionalIdealData I).subschemeι ≫ blowUpSpecToProjSpace I x hx hspan =
      ρ.hom ≫ Proj.map (DCAG.ProjectiveCohomology.polyGradedMap (Fin m) (Ideal.Quotient.mk I))
        (DCAG.ProjectiveCohomology.irrelevant_le_map_polyGradedMap (Fin m)
          (Ideal.Quotient.mk I)))
    (n : ℤ) :
    (Scheme.Modules.pullback
          ((exceptionalIdealData I).subschemeι ≫ blowUpSpecToProjSpace I x hx hspan)).obj
        (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin m) R) n) ≅
      (Scheme.Modules.pullback ρ.hom).obj
        (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin m) (R ⧸ I)) n) :=
  (Scheme.Modules.pullbackCongr hcomp).app _ ≪≫
    ((Scheme.Modules.pullbackComp ρ.hom
      (Proj.map (DCAG.ProjectiveCohomology.polyGradedMap (Fin m) (Ideal.Quotient.mk I))
        (DCAG.ProjectiveCohomology.irrelevant_le_map_polyGradedMap (Fin m)
          (Ideal.Quotient.mk I)))).app _).symm ≪≫
      (Scheme.Modules.pullback ρ.hom).mapIso (specialFibrePullbackTwistIso I m n)

/-- Let `ρ` be an isomorphism of the exceptional divisor `E` with the projective space over `R ⧸ I`,
compatible with the morphisms to the projective space over `R`. The restriction to `E` of `𝒪(n)` on
the blowup is the pullback of `𝒪(n)` along `ρ`. -/
def pullbackExceptionalTwistIso {m : ℕ} (x : Fin m → R) (hx : ∀ i, x i ∈ I)
    (hspan : I = Ideal.span (Set.range x))
    (ρ : (exceptionalIdealData I).subscheme ≅
      Proj (MvPolynomial.homogeneousSubmodule (Fin m) (R ⧸ I)))
    (hcomp : (exceptionalIdealData I).subschemeι ≫ blowUpSpecToProjSpace I x hx hspan =
      ρ.hom ≫ Proj.map (DCAG.ProjectiveCohomology.polyGradedMap (Fin m) (Ideal.Quotient.mk I))
        (DCAG.ProjectiveCohomology.irrelevant_le_map_polyGradedMap (Fin m)
          (Ideal.Quotient.mk I)))
    (n : ℤ) :
    (Scheme.Modules.pullback (exceptionalIdealData I).subschemeι).obj (blowUpTwist I n) ≅
      (Scheme.Modules.pullback ρ.hom).obj
        (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin m) (R ⧸ I)) n) :=
  (Scheme.Modules.pullback (exceptionalIdealData I).subschemeι).mapIso
      (blowUpSpecToProjSpacePullbackTwistIso I x hx hspan n).symm ≪≫
    (Scheme.Modules.pullbackComp (exceptionalIdealData I).subschemeι
        (blowUpSpecToProjSpace I x hx hspan)).app _ ≪≫
      restrictionPullbackTwistIso I x hx hspan ρ hcomp n

end DCAG.Blowup

end
