/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjAndSpecBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import SchemeTheory.Divisors.RelativeProj
public import SchemeTheory.ConstructionsOfSchemes.Morphism.Nested
public import SchemeTheory.ConstructionsOfSchemes.ProjPolynomialSections.GradedIso
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjChain.EventualSurjective
public import SchemeTheory.ConstructionsOfSchemes.SegreEmbedding.SegreClosedImmersion
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The cone over a projective spectrum, and a closed immersion of the base

Let `c` be cone data `(ℬ, ψ, τ, σ)` for a nonnegatively graded ring `A`, with cone
`π : L = Proj ℬ ⟶ P = Proj 𝒜`, and let `c'` be cone data `(ℬ', ψ', τ', σ')` for a second graded
ring `A'`, with cone `π' : L' = Proj ℬ' ⟶ Q = Proj 𝒜'`. A morphism of cone data consists of
graded ring homomorphisms `α : A → A'` and `β : B → B'`, surjective in every degree, which
commute with `ψ`, with `τ` and with `σ`. It induces closed immersions `i : Q ⟶ P` and
`j : L' ⟶ L` for which the squares

```
L' ⟶ L        Q ⟶ L'
↓    ↓        ↓    ↓
Q  ⟶ P        P ⟶ L
```

commute, the horizontal maps being `j` and `i`, the vertical ones `π'`, `π` and the two zero
sections. The structure morphisms to the affine bases match as well, `j` followed by `L → Spec A`
being `L' → Spec A'` followed by `Spec A' → Spec A`, and therefore so do the punctured cones:
`j⁻¹(U_L) = U_{L'}`, and over a standard open `D₊(f)` of `P` the punctured chart
`D₊(σ f · ψ f)` of `L` pulls back to the punctured chart `D₊(σ' (α f) · ψ' (α f))` of `L'`.
This is the compatibility that lets a decomposition of the sections of `(π|_U)_* 𝒪_U` over
`D₊(f)` be read over `D₊(α f)`.

## Main definitions

* `DCAG.AlgebraicGeometry.ProjAndSpec.ConeDataHom.puncturedConeMap` is the induced morphism
  of punctured cones, and
  `DCAG.AlgebraicGeometry.ProjAndSpec.ConeDataHom.toPullback` the canonical morphism from
  `L'` to the base change `L ×_P Q`.

## Main results

* `DCAG.AlgebraicGeometry.ProjAndSpec.mapHomOfTop_preimage_basicOpen`: the inverse image of a
  standard open under the morphism induced by an everywhere-defined graded homomorphism.

## Implementation notes

The two closed immersions are built from
`DCAG.AlgebraicGeometry.RelativeProj.mapHomOfTop` rather than from
`AlgebraicGeometry.Proj.map`, so that they compose with `π` through
`DCAG.AlgebraicGeometry.ProjAndSpec.mapHomOfTop_comp_of_mapDomain_eq_top`, whose hypotheses
`ψ` meets while Mathlib's do not. Composability needs the domain of definition of a composite to
be everything, which is `mapDomain_comp_eq_top`.

`mapHomOfTop_preimage_basicOpen` is the inverse-image formula for `mapHomOfTop` at an arbitrary
everywhere-defined graded homomorphism; the corresponding statement for the cone projection,
`DCAG.AlgebraicGeometry.ProjAndSpec.pi_preimage_basicOpen`, is proved through declarations
private to its own file.

The compatibility of the punctured cones is read off the affine bases rather than from the
description of the punctured cone as a union of standard opens: the elements `σ f` are
homogeneous of degree zero, where the inverse-image formula for standard opens is unavailable,
whereas the open `U = Spec A ∖ V(A₊)` is a union of standard opens of an affine scheme, whose
inverse images are standard opens of the image elements.

That the square of `π` and the two closed immersions is *cartesian* does not follow from a
morphism of cone data: the data constrain `ℬ'` only through `ψ'`, `τ'` and `σ'`, and not as a
base change of `ℬ`. Only the canonical morphism `L' ⟶ L ×_P Q` is constructed here.

## References

* [Stacks Project, Tag 0EKG](https://stacks.math.columbia.edu/tag/0EKG)
* [Stacks Project, Tag 0EL1](https://stacks.math.columbia.edu/tag/0EL1)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open DCAG.AlgebraicGeometry.ProjPolynomialSections DCAG.AlgebraicGeometry.ProjShared
open DCAG.AlgebraicGeometry.ProjTwistChain DCAG.AlgebraicGeometry.RelativeProj

namespace DCAG.AlgebraicGeometry.ProjAndSpec

universe u

/-! ### Standard opens and everywhere-defined homomorphisms -/

section Charts

variable {A B : Type u} {σ τ : Type u} [CommRing A] [CommRing B]
  [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
  (𝒜 : ℕ → σ) (ℬ : ℕ → τ) [GradedRing 𝒜] [GradedRing ℬ]

/-- **The inverse image of a standard open under the morphism induced by an everywhere-defined
graded ring homomorphism** is the standard open of the image element. -/
@[ega "II 2.8.1" "(2.8.1.1)", ega "II 3.7.2" "more general"]
theorem mapHomOfTop_preimage_basicOpen (φ : 𝒜 →+*ᵍ ℬ) (hdom : mapDomain 𝒜 ℬ φ = ⊤) (f : A)
    (d : ℕ) (hf : f ∈ 𝒜 d) (hd : 0 < d) :
    mapHomOfTop 𝒜 ℬ φ hdom ⁻¹ᵁ Proj.basicOpen 𝒜 f = Proj.basicOpen ℬ (φ f) := by
  rw [mapHomOfTop, Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage,
    mapHom_preimage_basicOpen 𝒜 ℬ φ f d hf hd, ← Scheme.Hom.comp_preimage,
    ← Scheme.Hom.comp_preimage, Category.assoc, topIso_inv_isoOfEq_hom_ι 𝒜 ℬ φ hdom,
    Scheme.Hom.id_preimage]

end Charts

end DCAG.AlgebraicGeometry.ProjAndSpec

end
