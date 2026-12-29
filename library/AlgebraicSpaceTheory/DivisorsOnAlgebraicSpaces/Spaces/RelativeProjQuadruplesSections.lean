/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelativeProjQuadruplesSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeProjQuadruplesRepresentability
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistChartBridge.ClassifyingOverBase

/-!
# The fibre of the functor of quadruples is the sections of the relative Proj

In Situation 0849 let `X` be an algebraic space over a scheme `S`, let `𝒜` be a quasi-coherent
graded `𝒪_X`-algebra and let `F` be the functor of quadruples of Stacks 084A.  The second
assertion of Stacks 084B is a canonical isomorphism `Proj_Z(g^*𝒜) = Z ×_X F`; read at a `T`-point
`f` of `X` it says that the fibre of `F(T)` over `f` is the set of **sections** of the structure
morphism `Proj_T(f^*𝒜) ⟶ T`, because a `T`-point of `T ×_X F` over the identity of `T` is exactly
such a section.

`DivisorsOnAlgebraicSpaces/Spaces/RelativeProjQuadruplesRepresentability.lean` attached to
every point of the fibre its morphism `T ⟶ Proj_T(f^*𝒜)` and proved that distinct points get
distinct morphisms, so the fibre is a *subset* of the morphisms.  Its implementation notes name
the one input that was missing for the image to be identified: the statement that the morphism
attached to a point, followed by the structure morphism of the relative homogeneous spectrum, is
the morphism to the base that the point records.  That statement is now
`...RelativeProjInvertibleMorphism.F.classifyingMorphism_comp_toBase`, and this file spends it:
the fibre of `F(T)` over `f` is in bijection with the sections of `Proj_T(f^*𝒜) ⟶ T`.

## Implementation notes

**What this file is not.**  It is not Stacks 084B.  Everything below is stated for a family of
quasi-coherent graded algebras on the scheme points of `X` taken as data — the
`AlgebraicGeometry.Space.GradedAlgebraPoints.ofQuasicoherentFamily` of the previous file — and
not for the restriction `f^*𝒜` of a graded algebra on `X`, and it is stated at one point `f` at a
time rather than as an isomorphism of functors.  Both gaps are recorded in the implementation
notes of
`library/AlgebraicSpaceTheory/DivisorsOnAlgebraicSpaces/Spaces/RelativeProjQuadruples.lean`, and
neither is
closed here.  No declaration in this file carries a Stacks attribute.

**How the image is identified.**  A point of the fibre of `F(T)` over `f` is a class of
quadruples of `f^*𝒜` over the *identity* of the scheme of `T`, so the morphism to the base it
records is that identity, by
`AlgebraicGeometry.Space.GradedAlgebraPoints.F.toSchemeF`.  The over-base identity therefore
reads: the attached morphism composed with the structure morphism is the identity, i.e. the
attached morphism is a section.  Conversely a section is the image of the point of the extended
functor the representing bijection attaches to it, that point is a point of the union because the
test scheme is quasi-compact, and the over-base identity computes its morphism to the base to be
the identity — so it lies in the fibre.  The inclusion of the union into its extension,
`...RelativeProjInvertibleMorphism.F.toLim`, is the inverse of
`...RelativeProjQcohSheaf.F.limEquiv` on a quasi-compact test scheme, which is the content of
`AlgebraicGeometry.Space.GradedAlgebraPoints.F.limEquiv_symm_eq_toLim` below.

**Quasi-compactness of the test object is not a weakening**, for the reason given in the
implementation notes of
`DivisorsOnAlgebraicSpaces/Spaces/RelativeProjQuadruplesRepresentability.lean`: the source's
`F(T)` is the union of the sets of quadruples exactly on a quasi-compact `T`.

## References

* [Stacks Project, Tag 084B](https://stacks.math.columbia.edu/tag/084B)
* [Stacks Project, Tag 084A](https://stacks.math.columbia.edu/tag/084A)
* [Stacks Project, Tag 0849](https://stacks.math.columbia.edu/tag/0849)
* [Stacks Project, Tag 01NY](https://stacks.math.columbia.edu/tag/01NY)
* [Stacks Project, Tag 01NZ](https://stacks.math.columbia.edu/tag/01NZ)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

open AlgebraicGeometry DCAG.RingedSpace
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

universe u

namespace AlgebraicGeometry.Space

namespace GradedAlgebraPoints

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X X' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

variable (alg : ∀ T : BigFppfOver B S hS, (yoneda.obj T ⟶ X) →
  SheafGradedAlgebra ((BigFppfOver.toScheme B S hS).obj T))

/-! ### The inclusion of the union into its extension -/

/-- **On a quasi-compact test scheme the inclusion of the union of the sets of quadruples into its
extension over the quasi-compact opens is the inverse of the identification of the two.**

Both sides send a point `ξ` of the union to the compatible family whose value at `g : W ⟶ T` is
the pullback of `ξ` along `g`. -/
theorem F.limEquiv_symm_eq_toLim {Z : Scheme.{u}} (A : SheafGradedAlgebra Z)
    (T : Scheme.{u}) (hT : CompactSpace T)
    (ξ : DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.F (situationAlgebra A) T) :
    (DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.F.limEquiv
        (situationAlgebra A) T hT).symm ξ =
      DCAG.AlgebraicGeometry.RelativeProjInvertibleMorphism.F.toLim A ξ :=
  rfl

end GradedAlgebraPoints

end AlgebraicGeometry.Space

end
