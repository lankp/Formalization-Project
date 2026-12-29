/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/BertiniGenericMember.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import SchemeTheory.Varieties.Morphisms.Fibres.BertiniFamilyDivisors
public import SchemeTheory.MoreOnMorphisms.GenericFibre.ShrinkingConsequences

/-!
# From the generic member of a linear system to its general members

Work in the standing situation of the Bertini theorems ([Stacks, Tag 0G47]): a finite
dimensional linear system `V` of sections of an invertible module `L` on a scheme `X` over a
field `k`, with a basis `v₁, …, v_r`. The universal divisor `H_univ ⊂ 𝔸^r_k ×_k X` is a scheme
over the parameter space `𝔸^r_k`, and the divisor `H_v` attached to a vector of `V ⊗_k k'` is
its fibre over the corresponding `k'`-point of `𝔸^r_k`.

This module turns a statement about the single *generic* member into a statement about
*general* members, in the precise sense of Tag 0G47: if the fibre of `H_univ → 𝔸^r_k` over the
generic point is geometrically irreducible, then there is one nonempty open `U ⊂ 𝔸^r_k`, over
the base field, such that `H_v` is geometrically irreducible over `k'` for every field
extension `k'/k` and every `k'`-point of `U`.

## Main definitions

* `DCAG.Bertini.FamilyDivisors.parameterBase` is the parameter space `𝔸^r_k`.

## Main results

* `DCAG.Bertini.FamilyDivisors.isPullback_fibreParameterMap` presents the base change
  `X_{k'}` as the fibre product `𝔸^r_X ×_{𝔸^r_k} Spec k'`.

## Implementation notes

The parameter space of Tag 0G47 is Mathlib's relative affine space `𝔸(ι; X)`, and the
projection to `𝔸^r_k = 𝔸(ι; Spec k)` is `AlgebraicGeometry.AffineSpace.map`, which
`AlgebraicGeometry.AffineSpace.isPullback_map` exhibits as the base change of the structure
morphism `X → Spec k`. Being of finite type and quasi-compact therefore pass from `X → Spec k`
to `𝔸^r_X → 𝔸^r_k`, and from there to `H_univ → 𝔸^r_k` because a closed immersion is of finite
type.

## References

* [Stacks Project, Tag 0G47](https://stacks.math.columbia.edu/tag/0G47)
* [Stacks Project, Tag 0559](https://stacks.math.columbia.edu/tag/0559)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u v

namespace DCAG.Bertini

/-- The subscheme cut out by the pullback of an ideal sheaf is the fibre product of the
subscheme with the base: `Z(I · 𝒪_X) = X ×_Y Z(I)`. -/
theorem isPullback_subschemeι_comap {X Y : Scheme.{u}} (I : Y.IdealSheafData) (f : X ⟶ Y) :
    IsPullback (I.comap f).subschemeι
      (Scheme.IdealSheafData.subschemeMap _ _ f (I.le_map_comap f)) f I.subschemeι :=
  IsPullback.of_iso_pullback
    ⟨(Scheme.IdealSheafData.subschemeMap_subschemeι _ _ f (I.le_map_comap f)).symm⟩
    (I.comapIso f) (Scheme.IdealSheafData.comapIso_hom_fst I f)
    (Scheme.IdealSheafData.comapIso_hom_snd I f)

end DCAG.Bertini

end
