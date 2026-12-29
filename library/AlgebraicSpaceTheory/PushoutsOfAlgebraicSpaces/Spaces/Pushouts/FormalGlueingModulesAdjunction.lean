/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Pushouts/FormalGlueingModulesAdjunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Comma.Basic
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat.AtAPoint
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.OpenComplement
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SubspacePreimage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackQuasicoherence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentFiniteProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentKernelsOnSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardCoherence

/-!
# The adjunction of formal glueing of quasi-coherent modules

In the formal glueing situation `f : Y ⟶ X`, `Z ⊆ X` of Stacks 0AEV, the functor of Stacks 0AEW
sending a quasi-coherent `𝒪_X`-module `M` to the triple `(M|_U, f^*M, can)` is left adjoint to the
functor of Stacks 0AEX sending a triple `(H, G, φ)` to `Ker(j_*H ⊕ f_*G ⟶ (f ∘ j')_*(G|_V))`.
This file proves the inputs of Stacks 0AEY; the adjunction itself, with no hypothesis, is
`AlgebraicGeometry.Space.FormalGlueingSituation.glueingAdjunction` in
`StacksFrontier.AlgebraicGeometry.Spaces.Pushouts.FormalGlueingModulesUnconditional`.

## Main results

* `AlgebraicGeometry.Space.conjugateEquiv_eqToHom_modulePullback`: the mate of the transport of
  inverse images along an equality of morphisms is the transport of direct images.

## Implementation notes

**The adjunction is a term, with its unit and counit, and not an existence statement.**  It is
produced by `CategoryTheory.Adjunction.mkOfHomEquiv` from the natural bijection of hom-sets, so
every map obtained by transposing along it is a named morphism.

**All of the mathematics is proved over abstract categories.**  A morphism of glueing triples
`(M|_U, f^*M, can) ⟶ (H, G, φ)` is a pair of a map `j^*M ⟶ H` and a map `f^*M ⟶ G` making the
square over the overlap `V` commute.  Transposing the first along `j^* ⊣ j_*` and the second along
`f^* ⊣ f_*` gives a pair of maps `M ⟶ j_*H` and `M ⟶ f_*G`; the content of Stacks 0AEY is that
the commuting square becomes exactly the condition that the two composites into
`(f ∘ j')_*(G|_V)` agree, so that the pair is a map into the kernel of Stacks 0AEX.  The two
halves of that translation are `CategoryTheory.Adjunction.homEquiv_left_leg` and
`CategoryTheory.Adjunction.homEquiv_right_leg`: each says that one of the two canonical maps of
Stacks 0AEX is a mate, and each is proved from `CategoryTheory.conjugateEquiv` and the
compatibility of the comparison `g^* ∘ f^* ≅ (f ≫ g)^*` of Stacks 03LU with the comparison
`f_* ∘ g_* ≅ (f ≫ g)_*`, which is
`AlgebraicGeometry.Space.modulePullbackCompIso_eq_leftAdjointCompIso`.

This is the discipline the two files for Stacks 0AEW and Stacks 0AEX record, and here it is
forced rather than chosen.  At the concrete categories of modules the three operations that
reduce a term are each, on their own, out of reach:

* **Whole-functor identities.**  `rfl` on
  `ambientInclusion ⋙ glueingDiagram = quasicoherentGlueingDiagram`, an identity that holds
  definitionally, exhausts the heartbeat budget, and so does `rfl` on either of its two
  components at an object.  Every identification below is therefore stated in the shape that an
  abstract lemma, or an existing `rfl` lemma, delivers it in; in particular the two commutation
  identities of the restriction are identities between the two spellings the existing files
  already use, and `AlgebraicGeometry.Space.FormalGlueingSituation.restrictionOverlapMap_eq` and
  its companion state the two canonical maps of Stacks 0AEX as whiskered composites rather than
  pointwise, because the pointwise form is the one that does not reduce.
* **Reduction inside a concrete functor.**  `(F.whiskerRight α).app t = F.map (α.app t)` is
  `CategoryTheory.Functor.whiskerRight_app`, but `F.map ((G.whiskerLeft β).app t) =
  F.map (β.app (G.obj t))` — the same reduction performed *inside* `F.map` — does not terminate.
  That is why the abstract adjunction takes the two canonical maps as whiskered composites and
  does the pointwise computation itself, over abstract categories.
* **Re-synthesised additive structure.**  The identity
  `biprod.inr ≫ glueingKernelMap = -ambientOverlapMap`, an instance of
  `CategoryTheory.Limits.biprod.inr_desc`, cannot be checked by the kernel at the functor
  category over the `𝒪_X`-modules — the implementation notes of the file for Stacks 0AEX record
  the same measurement.  It *can* be checked one glueing triple at a time, which is what
  `AlgebraicGeometry.Space.FormalGlueingSituation.inr_comp_glueingKernelMap` does: `ext` first,
  then the instance.

The abstract adjunction accordingly takes the right adjoint as a functor `K` together with two
natural transformations to the two direct images forming a pullback square
(`CategoryTheory.Adjunction.toCommaPullbackAdjunction`), rather than as a literal kernel.  That
keeps the biproduct and kernel instances out of the abstract argument, and the kernel of
Stacks 0AEX is fitted to it by
`AlgebraicGeometry.Space.FormalGlueingSituation.isPullback_glueingKernel`.  The abstract
argument needs the square objectwise, and gets it from the square of natural transformations
along evaluation, which preserves pullbacks because limits in a functor category are computed
objectwise.

The restriction to the quasi-coherent modules and to the glueing data of Stacks 0AEW is
`CategoryTheory.Adjunction.restrictFullyFaithful` along the two inclusions of full subcategories;
the two commutation isomorphisms are identities, because both functors of the restricted
adjunction are `CategoryTheory.ObjectProperty.lift`s of the two ambient ones.

## References

* [Stacks Project, Tag 0AEY](https://stacks.math.columbia.edu/tag/0AEY)
* [Stacks Project, Tag 0AEV](https://stacks.math.columbia.edu/tag/0AEV)
* [Stacks Project, Tag 0AEW](https://stacks.math.columbia.edu/tag/0AEW)
* [Stacks Project, Tag 0AEX](https://stacks.math.columbia.edu/tag/0AEX)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The mate of the transport of inverse images along an equality of morphisms is the transport of
direct images along the same equality. -/
theorem conjugateEquiv_eqToHom_modulePullback {X Y : AlgebraicSpaces B S hS} {p q : X ⟶ Y}
    (h : p = q) :
    conjugateEquiv (modulePullbackAdjunction B S hS p) (modulePullbackAdjunction B S hS q)
        (eqToHom (congrArg (fun g : X ⟶ Y => modulePullback B S hS g) h).symm) =
      eqToHom (congrArg (fun g : X ⟶ Y => modulePushforward B S hS g) h) := by
  cases h
  simp

end AlgebraicGeometry.Space

end
