/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Germs/FiberLocalRingDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.EtaleLocal.Fiber
public import SchemeTheory.Descent.Germ.PointInvariant
public import SchemeTheory.Descent.Germs.EtaleStalkDimension

/-!
# The dimension of the local ring of a fibre is étale local

The local ring of the fibre of a morphism of germs of schemes at the point has the same Krull
dimension after étale changes of the source and the target.

## Main definitions

* `AlgebraicGeometry.HasFiberLocalRingDimension`: this local ring has the Krull dimension `d`.

## Main results

* `AlgebraicGeometry.fiberLocalRingDimension_isEtaleLocalOnSourceAndTarget`: this property is étale
  local on the source and the target.
* `AlgebraicGeometry.ringKrullDim_stalk_fiber_eq_of_etale_square`: the same for a commutative square
  of schemes.

## References

* [Stacks Project, Tag 04NJ](https://stacks.math.columbia.edu/tag/04NJ)
-/

@[expose] public section

universe u v

namespace AlgebraicGeometry

open CategoryTheory
open MorphismOfGerms

/-- The morphism of fibres of a commutative square, followed by the immersion of the fibre of the
target, is the immersion of the fibre of the source followed by the left vertical morphism. -/
lemma fiberMap_fiberι {U' U V' V : Scheme.{u}}
    (f' : U' ⟶ V') (g' : U' ⟶ U) (g : V' ⟶ V) (f : U ⟶ V)
    (h : g' ≫ f = f' ≫ g) (v' : V') :
    fiberMap f' g' g f h v' ≫ f.fiberι (g v') = f'.fiberι v' ≫ g' :=
  Limits.pullback.lift_fst _ _ _

/-- For a commutative square, an invariant of schemes at points has the same value at the image of
the point `x'` in its fibre and at the image of `x'` as a point of its fibre. -/
lemma apply_fiberMap_asFiber {α : Type v} (ε : ∀ Z : Scheme.{u}, Z → α) {U' U V' V : Scheme.{u}}
    (f' : U' ⟶ V') (g' : U' ⟶ U) (g : V' ⟶ V) (f : U ⟶ V) (h : g' ≫ f = f' ≫ g) (x' : U') :
    ε _ (fiberMap f' g' g f h (f' x') (f'.asFiber x')) = ε _ (f.asFiber (g' x')) := by
  have key (y : V) (hy : f (g' x') = y) (p : f.fiber y) (hp : f.fiberι y p = g' x') :
      ε _ p = ε _ (f.asFiber (g' x')) := by
    subst hy
    exact congrArg _ ((f.fiberι _).isEmbedding.injective (hp.trans (f.fiberι_asFiber _).symm))
  exact key (g (f' x')) (congrArg (fun q : U' ⟶ V ↦ q x') h) _
    ((congrArg (fun q ↦ q (f'.asFiber x')) (fiberMap_fiberι f' g' g f h (f' x'))).trans
      (congrArg g' (f'.fiberι_asFiber x')))

/-- In a commutative square of schemes with étale vertical morphisms, the fibres of the horizontal
ones have local rings of the same Krull dimension at a point `x'` and at its image. -/
theorem ringKrullDim_stalk_fiber_eq_of_etale_square
    {U' U V' V : Scheme.{u}}
    (f' : U' ⟶ V') (g' : U' ⟶ U) (g : V' ⟶ V) (f : U ⟶ V)
    [Etale g'] [Etale g] (h : g' ≫ f = f' ≫ g) (x' : U') :
    ringKrullDim ((f'.fiber (f' x')).presheaf.stalk (f'.asFiber x')) =
      ringKrullDim ((f.fiber (f (g' x'))).presheaf.stalk (f.asFiber (g' x'))) :=
  have := etale_fiberMap f' g' g f h (f' x')
  (ringKrullDim_stalk_eq_of_etale (fiberMap f' g' g f h (f' x')) _).trans
    (apply_fiberMap_asFiber (fun Z z ↦ ringKrullDim (Z.presheaf.stalk z)) f' g' g f h x')

/-- The local ring of the fibre of a morphism of germs at the point has Krull dimension `d`. -/
abbrev HasFiberLocalRingDimension (d : ℕ∞)
    {X S : GermOfScheme.{u}} (f : MorphismOfGerms X S) : Prop :=
  ∃ g : MorphismOfGerms.Representative X S,
    MorphismOfGerms.mk g = f ∧
      ringKrullDim
          ((g.hom.fiber (g.hom ⟨X.point, g.mem_source⟩)).presheaf.stalk
            (g.hom.asFiber ⟨X.point, g.mem_source⟩)) = (d : WithBot ℕ∞)

/-- The dimension of the local ring of the fibre of a morphism of germs at the point is étale local
on the source and the target. -/
@[stacks 04NJ]
theorem fiberLocalRingDimension_isEtaleLocalOnSourceAndTarget (d : ℕ∞) :
    MorphismOfGerms.IsEtaleLocalOnSourceAndTarget
      (@HasFiberLocalRingDimension.{u} d) :=
  isEtaleLocalOnSourceAndTarget_of_pointInvariant
    (δ := fun f x ↦ ringKrullDim ((f.fiber (f x)).presheaf.stalk (f.asFiber x)))
    ringKrullDim_stalk_fiber_eq_of_etale_square (d : WithBot ℕ∞)

end AlgebraicGeometry
