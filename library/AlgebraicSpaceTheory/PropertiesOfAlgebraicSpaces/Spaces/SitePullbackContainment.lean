/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SitePullbackContainment.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RelationSize

/-!
# Fibre products of schemes in a big fppf site

## Main results

* `AlgebraicGeometry.BigFppfSite.contains_pullback_left`: a big fppf site contains the fibre
  products over `S` of the schemes that it contains.

## References

* [Stacks Project, Tag 000R](https://stacks.math.columbia.edu/tag/000R)
* [Stacks Project, Tag 021R](https://stacks.math.columbia.edu/tag/021R)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.BigFppfSite

variable {S : Scheme.{u}}

/-- The morphism from a fibre product of schemes over `S` to the product over `S`. -/
def pullbackToProd {X Y Z : Over S} (f : X ⟶ Z) (g : Y ⟶ Z) :
    pullback f g ⟶ (X ⨯ Y : Over S) :=
  prod.lift (pullback.fst f g) (pullback.snd f g)

/-- The morphism from a fibre product to the product is a monomorphism. -/
instance mono_pullbackToProd {X Y Z : Over S} (f : X ⟶ Z) (g : Y ⟶ Z) :
    Mono (pullbackToProd f g) where
  right_cancellation {_T} a b h := by
    refine pullback.hom_ext ?_ ?_
    · have h₁ := congrArg (fun k ↦ k ≫ prod.fst) h
      simpa only [Category.assoc, pullbackToProd, prod.lift_fst] using h₁
    · have h₂ := congrArg (fun k ↦ k ≫ prod.snd) h
      simpa only [Category.assoc, pullbackToProd, prod.lift_snd] using h₂

/-- A big fppf site contains the fibre products over `S` of the schemes that it contains. -/
theorem contains_pullback_left (B : BigFppfSite.{u}) {X Y Z : Over S} (f : X ⟶ Z) (g : Y ⟶ Z)
    (hX : B.Contains X.left) (hY : B.Contains Y.left) :
    B.Contains (pullback f g).left :=
  B.contains_of_mono (pullbackToProd f g).left
    (B.contains_prod_left X Y hX hY)

end AlgebraicGeometry.BigFppfSite
