/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/RelativeTorAmplitudeBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FlatEtaleLocalRing
public import Preliminaries.MoreOnAlgebra.KFlat.Single
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale

/-!
# The étale local rings of a cartesian square

For a cartesian square of algebraic spaces and a geometric point `x̄'` of `X' = X ×_Y Y'`, the ring
`𝒪_{X', x̄'}` should be a flat algebra over `𝒪_{X, x̄} ⊗ 𝒪_{Y', ȳ'}`. This property is the input of
the tor amplitude of a base change (Stacks 0DKD).

## References

* [Stacks Project, Tag 0DKD](https://stacks.math.columbia.edu/tag/0DKD)
* [Stacks Project, Tag 0C0V](https://stacks.math.columbia.edu/tag/0C0V)
* [Stacks Project, Tag 08IP](https://stacks.math.columbia.edu/tag/08IP)
* [Stacks Project, Tag 04NG](https://stacks.math.columbia.edu/tag/04NG)
* [Stacks Project, Tag 04KG](https://stacks.math.columbia.edu/tag/04KG)
* [Stacks Project, Tag 0661](https://stacks.math.columbia.edu/tag/0661)
* [Stacks Project, Tag 066L](https://stacks.math.columbia.edu/tag/066L)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.TorAmplitude
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The cartesian input -/

/-- Let `X' = X ×_Y Y'` and let `x̄'` be a geometric point of `X'`. The ring `𝒪_{X', x̄'}` is flat
over `𝒪_{X, x̄} ⊗ 𝒪_{Y', ȳ'}`, the tensor product over `𝒪_{Y, ȳ}`, by a homomorphism that extends
the maps of étale local rings. -/
def IsEtaleStalkTensorFlat {X' X Y' Y : AlgebraicSpaces B S hS}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (hpb : IsPullback g' f' f g) (x' : GeometricPoint B S hS X'.1) : Prop :=
  let h : geometricPointMap f.hom (geometricPointMap g'.hom x') =
      geometricPointMap g.hom (geometricPointMap f'.hom x') :=
    congrArg (fun k : X' ⟶ Y ↦ geometricPointMap k.hom x') hpb.w
  letI : Algebra
      ↥(etaleLocalRing B S hS Y.1 (geometricPointMap f.hom (geometricPointMap g'.hom x')))
      ↥(etaleLocalRing B S hS X.1 (geometricPointMap g'.hom x')) :=
    (etaleLocalRingMap X.2 f.hom (geometricPointMap g'.hom x')).toAlgebra
  letI : Algebra
      ↥(etaleLocalRing B S hS Y.1 (geometricPointMap f.hom (geometricPointMap g'.hom x')))
      ↥(etaleLocalRing B S hS Y'.1 (geometricPointMap f'.hom x')) :=
    ((eqToHom (congrArg (etaleLocalRing B S hS Y.1) h) ≫
      CommRingCat.ofHom
        (etaleLocalRingMap Y'.2 g.hom (geometricPointMap f'.hom x'))).hom).toAlgebra
  ∃ φ : TensorProduct
      ↥(etaleLocalRing B S hS Y.1 (geometricPointMap f.hom (geometricPointMap g'.hom x')))
      ↥(etaleLocalRing B S hS X.1 (geometricPointMap g'.hom x'))
      ↥(etaleLocalRing B S hS Y'.1 (geometricPointMap f'.hom x')) →+*
      ↥(etaleLocalRing B S hS X'.1 x'),
    φ.comp Algebra.TensorProduct.includeLeftRingHom = etaleLocalRingMap X'.2 g'.hom x' ∧
      φ.comp Algebra.TensorProduct.includeRight.toRingHom =
        etaleLocalRingMap X'.2 f'.hom x' ∧ φ.Flat

end AlgebraicGeometry.Space

end
