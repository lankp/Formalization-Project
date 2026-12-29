/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ConormalAlgebraFunctorial.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.ConormalAlgebra
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.KernelIdealVanishing

/-!
# Functoriality of the conormal algebra of a morphism of algebraic spaces

Let
```
Z --i--→ X
|        |
f        g
↓        ↓
Z' -i'-→ X'
```
be a commutative square of algebraic spaces over a scheme `S` contained in a big fppf site `B`.
This file constructs the canonical homomorphism of sheaves of graded `𝒪_Z`-algebras

`(i ≫ g)^*(⨁_{n ≥ 0} (𝓘')ⁿ) ⟶ 𝒞_{Z/X',*}`,

where `𝓘' = Ker(𝒪_{X'} ⟶ i'_*𝒪_{Z'})` is the kernel ideal sheaf of `i'` and `𝒞_{Z/X',*}` is the
conormal algebra `AlgebraicGeometry.Space.conormalAlgebra` of the composite `i ≫ g : Z ⟶ X'`.
Since `i ≫ g = f ≫ i'`, the source is the inverse image along `f ≫ i'` of the graded algebra of
the powers of `𝓘'`, so this is the half of the canonical map of
[Stacks Project, Tag 09RS] that only moves the *source* of the two immersions; see
`What is not proved` for the half that moves the ambient space, which is not carried here.

The construction is the one the source proof opens with.  The composite
`i'^♯ : 𝒪_{X'} ⟶ i'_*𝒪_{Z'}` kills a regular function exactly when that function vanishes on
every point of `Z'` above the chart, and `g ∘ i = i' ∘ f` factors through `Z'`, so every function
killed by `i'^♯` is killed by `(i ≫ g)^♯`; that is the containment of sheaves of ideals
`𝓘' ⊆ Ker((i ≫ g)^♯)` of `AlgebraicGeometry.Space.kernelIdealSheaf_le_comp`.  Containment of
sheaves of ideals passes to all their powers, and the graded algebra of the powers of a sheaf of
ideals is functorial in the sheaf of ideals — its multiplication is multiplication of sections of
the structure sheaf, so a containment is automatically multiplicative.  Pulling the resulting
homomorphism of graded `𝒪_{X'}`-algebras back along `i ≫ g` gives the homomorphism of graded
`𝒪_Z`-algebras above, the pullback of sheaves of graded algebras of Stacks 0FQX being a functor.

## Main results

* `AlgebraicGeometry.Space.kernelIdealSheaf_le_comp`: **the arithmetic heart of the
  construction.** For a commutative square as above, the kernel ideal sheaf of `i'` is contained
  in the kernel ideal sheaf of `i ≫ g`.  This is the vanishing of the composite
  `g^{-1}𝓘' ⟶ 𝒪_X ⟶ i_*𝒪_Z` of the proof of [Stacks Project, Tag 09RS], read on `X'`: it is
  `AlgebraicGeometry.Space.kernelIdealSheaf_le_ker_of_lift` applied to the lift `W ⟶ Z ⟶ Z'` of
  an étale scheme chart `W` of `Z` above `Z ×_{X'} V`, which exists because the square commutes.

## Implementation notes

**Why the statement is for arbitrary morphisms and not for immersions.**
`AlgebraicGeometry.Space.conormalAlgebra` is defined for an arbitrary morphism of algebraic
spaces, as the inverse image of the graded algebra of the powers of its kernel ideal sheaf, and
nothing below uses any property of `i`, `i'`, `f` or `g`.  This is the generality in which
`AlgebraicGeometry.Space.conormalAlgebraEtaleRestrictionPieceIso` carries the companion
Lemma 09RR of the same section, and it specialises to the immersions of Stacks 09RS.

**Why the source is spelled as an inverse image along the composite.**  The source of the map of
Stacks 09RS is `f^*𝒞_{Z'/X',*} = f^*(i')^*(⨁ (𝓘')ⁿ)`, an inverse image along `f` of an inverse
image along `i'`.  Rewriting that as an inverse image along the composite `f ≫ i' = i ≫ g` asks
for the Stacks 03LU composition comparison of inverse images to be an isomorphism of sheaves of
*graded algebras*.  The spelling below is the one that needs no comparison: the pullback functor
of sheaves of graded algebras is applied once, to the morphism `i ≫ g`.  The graded comparison
is available, as `AlgebraicGeometry.Space.gradedAlgebraPullbackCompIso`, and
`AlgebraicGeometry.Space.conormalAlgebraPullbackCompMap` is the map below read through it; see
`What is not proved`.

**Containment of sheaves of ideals, not a morphism of modules.**  The homomorphism of graded
algebras is built from the containment `𝓘' ≤ Ker((i ≫ g)^♯)` through
`CategoryTheory.PresheafOfModules.Submodule.homOfLE`, so each of its degreewise components is an
inclusion of subsheaves of the structure sheaf and multiplicativity is an equality of underlying
sections — definitional, since the multiplication of
`SheafOfModules.reesGradedAlgebra` is multiplication of sections of the structure sheaf.

## What is not proved

* **The ambient half of Stacks 09RS is not carried as a map of graded algebras.**  The map of
  the source factors as `f^*𝒞_{Z'/X',*} ⟶ 𝒞_{Z/X',*} ⟶ 𝒞_{Z/X,*}`, and only the first factor is
  constructed here.  The second asks for `g^♯` to carry `Ker((i ≫ g)^♯)ⁿ` into `Ker(i^♯)ⁿ` chart
  by chart, which is
  `AlgebraicGeometry.Space.mem_idealSheafZPow_kernelIdealSheaf_chartDiagramPullback` of
  `library/AlgebraicSpaceTheory/MoreOnMorphismsOfSpaces/Spaces/ConormalAlgebraAmbient.lean`: there
  the covering sieve
  `SheafOfModules.powSieve` is transported across the two small étale sites by the pointwise
  criterion for covering sieves of the small étale site, and not by the étale postcomposition of
  `AlgebraicGeometry.Space.powSieve_etaleRestriction`, which needs the chart of the source and
  the chart of the target to be the same object of the big fppf site.  That file builds the
  ambient factor degreewise, as `AlgebraicGeometry.Space.conormalAlgebraAmbientPieceMap`; its
  own `What is not proved` section records what is still missing for the degreewise family to be
  multiplicative, and so for the factor to be a homomorphism of sheaves of graded algebras.

* **The source is identified with `f^*𝒞_{Z'/X',*}` elsewhere, not here.**  That identification
  asks for the Stacks 03LU composition comparison to be an isomorphism of sheaves of *graded
  algebras*, which `AlgebraicGeometry.Space.modulePullbackCompIso` is not known to be.  The
  graded comparison is `AlgebraicGeometry.Space.gradedAlgebraPullbackCompIso` of
  `PropertiesOfAlgebraicSpaces/Spaces/SmallEtaleGradedAlgebraPullbackComp.lean`, and the first
  factor of Stacks 09RS with its source spelled as Stacks 09RS spells it is
  `AlgebraicGeometry.Space.conormalAlgebraPullbackCompMap` of
  `StacksFrontier/AlgebraicGeometry/Spaces/ConormalAlgebraPullbackComp.lean`.  The spelling below
  is the one that needs no comparison.  The degreewise comparison of Stacks 09RR in the
  `What is not proved` section of
  `StacksFrontier/AlgebraicGeometry/Spaces/ConormalAlgebraEtaleRestriction.lean` is a different
  comparison, and is not promoted by it.

## References

* [Stacks Project, Tag 09RS](https://stacks.math.columbia.edu/tag/09RS)
* [Stacks Project, Tag 09RN](https://stacks.math.columbia.edu/tag/09RN)
* [Stacks Project, Tag 04CP](https://stacks.math.columbia.edu/tag/04CP)
* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
* [Stacks Project, Tag 03G3](https://stacks.math.columbia.edu/tag/03G3)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
* [Stacks Project, Tag 0FQX](https://stacks.math.columbia.edu/tag/0FQX)
-/

@[expose] public section

open CategoryTheory Opposite
open DCAG.Sheaves.GradedAlgebraPullback
  (toposPullbackGradedAlgebra toposPullbackGradedAlgebraFunctor)

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {Z X Z' X' : AlgebraicSpaces B S hS}

/-! ### The kernel ideal sheaf of a commutative square -/

/-- **A commutative square carries the kernel ideal sheaf of the lower edge into the kernel ideal
sheaf of the diagonal.**  Let `i ≫ g = f ≫ i'` be a commutative square of algebraic spaces.  Then
every regular function on an étale chart of `X'` killed by `i'^♯` is killed by `(i ≫ g)^♯`.

This is the vanishing of the composite `g^{-1}𝓘' ⟶ g^{-1}𝒪_{X'} ⟶ 𝒪_X ⟶ i_*𝒪_Z` of the proof of
[Stacks Project, Tag 09RS], read on `X'` rather than on `X`.  The kernel of `(i ≫ g)^♯` over a
chart `V` is computed chart by chart by
`AlgebraicGeometry.Space.mem_ker_structureSharp_iff`: it is the set of functions vanishing on
every étale scheme chart `W` of `Z` above `Z ×_{X'} V`.  Such a `W` maps to `Z`, hence through
`f` to `Z'`, compatibly with its map to `V` because the square commutes, so it is a scheme over
`V` lifting along `i'` and `AlgebraicGeometry.Space.kernelIdealSheaf_le_ker_of_lift` applies. -/
theorem kernelIdealSheaf_le_comp (i : Z ⟶ X) (i' : Z' ⟶ X') (f : Z ⟶ Z') (g : X ⟶ X')
    (hsq : i ≫ g = f ≫ i') :
    kernelIdealSheaf B S hS i' ≤ kernelIdealSheaf B S hS (i ≫ g) := by
  have hh : (i ≫ g).hom = f.hom ≫ i'.hom := by
    rw [← ObjectProperty.FullSubcategory.comp_hom, hsq]
  intro V s hs
  refine (mem_ker_structureSharp_iff B S hS (i ≫ g) V.unop s).2 fun j => ?_
  refine kernelIdealSheaf_le_ker_of_lift B S hS i' V.unop
    (chartBaseChangeMap B S hS (i ≫ g) V.unop j) (j.right.unop.1.hom ≫ f.hom) ?_ hs
  have hc : (unop j.right).1.hom ≫ (i ≫ g).hom =
      yoneda.map (chartBaseChangeMap B S hS (i ≫ g) V.unop j) ≫ (unop V).1.hom :=
    (chartDiagramOfIndex B S hS (i ≫ g) V.unop j).comm
  rw [← hc, hh]
  exact (Category.assoc _ _ _).symm

end AlgebraicGeometry.Space

end
