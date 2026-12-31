/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FibreDimensionBaseChange/TrdegLift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.LocalRing

/-!
# Lifting a point of prescribed relative transcendence degree along a base change

Let `f : X ⟶ S` be locally of finite type and let `x : X` be a point whose residue field has
transcendence degree `r` over the residue field of `f x`. If `g : S' ⟶ S` is surjective and
`f' : X' ⟶ S'` is the base change of `f`, then `x` has a preimage `x' : X'` with the same
relative transcendence degree. Any two such preimages are the two images of a single point of
the base change `f'' : X'' ⟶ S''` of `f` to `S'' = S' ×_S S'`, again with the same relative
transcendence degree.

## References

* [Stacks Project, Tag 0H4W](https://stacks.math.columbia.edu/tag/0H4W)
* [Stacks Project, Tag 02FY](https://stacks.math.columbia.edu/tag/02FY)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- A point whose local ring is zero-dimensional has no proper generalisations. -/
public lemma eq_of_specializes_of_ringKrullDim_stalk_eq_zero {Y : Scheme.{u}} {a b : Y}
    (hab : a ⤳ b) (hb : ringKrullDim (Y.presheaf.stalk b) = 0) : a = b := by
  have hcb : Order.coheight b = 0 := by
    rw [ringKrullDim_stalk_eq_coheight] at hb
    exact WithBot.coe_eq_coe.mp hb
  exact (hab.antisymm (Scheme.le_iff_specializes.mp
    ((Order.coheight_eq_zero.mp hcb) (Scheme.le_iff_specializes.mpr hab)))).eq

end AlgebraicGeometry
