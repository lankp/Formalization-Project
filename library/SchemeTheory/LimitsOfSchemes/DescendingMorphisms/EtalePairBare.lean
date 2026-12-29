/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/DescendingMorphisms/EtalePairBare.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Etale
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Relative
public import SchemeTheory.LimitsOfSchemes.ObjectDescent.Basic
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.Tactic.TFAE
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CommutativeAlgebra.Category.Ring.FinitePresentation
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.CategoryTheory.Limits.Preserves.Over
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Limits.Over
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The descent of an étale pair over a cofiltered limit, in terms of bare pullbacks

`AlgebraicGeometry.exists_stage_etale_pair` states the descent step of tag 0GDX in the over
categories of the stages, so that base change is `CategoryTheory.Over.pullback` and the two
schemes `X₀` and `Y₀` over the stage are objects of an over category. This file restates it for
two morphisms `fX : X ⟶ S` and `gY : Y ⟶ T` of schemes and the *bare* fibre products
`pullback fX m` and `pullback gY n` over the vertex of the limit cone, which is the form in which
the step is consumed.

## Implementation notes

The translation instantiates `AlgebraicGeometry.exists_stage_etale_pair` at the stage `j` with
`X₀ := Over.mk (pullback.snd fX (p.app j))` and `Y₀ := Over.mk (pullback.snd gY tj)` and with
`U := Over.mk pU`, so that the base change of `X₀` along a morphism `g'` of bases has underlying
scheme `pullback (pullback.snd fX (p.app j)) g'`. Every comparison that is then needed is an
instance of `CategoryTheory.Limits.pullbackLeftPullbackSndIso` followed by
`CategoryTheory.Limits.pullback.congrHom`, which transports the pullback along an equality of the
two legs; `AlgebraicGeometry.pullbackSndPullbackIso` packages that composite together with its
four characterising identities, and nothing in the proof has to rewrite inside a type.

The three equalities of legs used are `hm j` at the limit, the naturality
`AlgebraicGeometry.map_comp_natTrans_app` of the structure morphisms at the later stage, and `hn`
for the `T`-side at the limit; on the `T`-side at the later stage the leg is already
`D.map e ≫ tj`, so there the comparison is `pullbackLeftPullbackSndIso` itself.

## References

* [Stacks Project, Tag 01ZM](https://stacks.math.columbia.edu/tag/01ZM)
* [Stacks Project, Tag 07RP](https://stacks.math.columbia.edu/tag/07RP)
* [Stacks Project, Tag 0GDX](https://stacks.math.columbia.edu/tag/0GDX)
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

/-- The base change of a morphism of finite presentation is of finite presentation, read on the
second projection of the fibre product. -/
@[ega "IV 1.6.2"]
lemma finitePresentation_pullback_snd {X S T : Scheme.{u}} (f : X ⟶ S) (g : T ⟶ S)
    (hf : FinitePresentation f) : FinitePresentation (pullback.snd f g) := by
  have : LocallyOfFinitePresentation f := hf.1
  have : QuasiCompact f := hf.2.1
  have : QuasiSeparated f := hf.2.2
  exact ⟨inferInstance, inferInstance, inferInstance⟩

end AlgebraicGeometry

end
