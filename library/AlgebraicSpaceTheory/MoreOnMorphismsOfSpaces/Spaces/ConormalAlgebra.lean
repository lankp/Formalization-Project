/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ConormalAlgebra.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedAlgebraPullback
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.IdealSheafPowers
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealCartesian
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardPresentationExact
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingFiniteTypeLimitImage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.MorphismKernelIdeal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Immersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompactImageIdeal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback

/-!
# The conormal algebra of an immersion of algebraic spaces

Let `i : Z ⟶ X` be a morphism of algebraic spaces over a scheme `S` contained in a big fppf
site `B`, and let `𝓘 = Ker(𝒪_X ⟶ i_*𝒪_Z)` be its kernel ideal sheaf on the small étale site of
`X`.  For a closed immersion this is the ideal sheaf of `Z` in `X` of Stacks 03MB.  The
**conormal algebra** `𝒞_{Z/X,*}` of `i` is the inverse image along `i` of the sheaf of graded
`𝒪_X`-algebras `⨁_{n ≥ 0} 𝓘ⁿ`: a sheaf of graded `𝒪_Z`-algebras whose degree-`n` piece is
`i^*(𝓘ⁿ)` and whose degree-one piece is the conormal module `𝒞_{Z/X}` of Stacks 04CN.

## Main definitions

* `AlgebraicGeometry.Space.kernelIdealSheafZPow`: the integer-indexed family of powers of the
  kernel ideal sheaf of a morphism of algebraic spaces.

## Main results

* `AlgebraicGeometry.Space.structureRingSheaf_mul_comm`: the sections of the structure sheaf of
  an algebraic space commute, which is what makes the graded algebra of the powers of a sheaf
  of ideals available on the small étale site.

## Implementation notes

Stacks 76.6 describes the degree-`n` piece as `𝓘ⁿ/𝓘ⁿ⁺¹`, an `𝒪_X/𝓘`-module, and takes the
`𝒪_Z`-module corresponding to it under the equivalence of Stacks 04CJ.  That `𝒪_Z`-module is
`i^*(𝓘ⁿ)`, because `i_*i^*(𝓘ⁿ) = 𝓘ⁿ ⊗_{𝒪_X} 𝒪_X/𝓘 = 𝓘ⁿ/𝓘ⁿ⁺¹`; the identification is standard
and is **not** formalized here, exactly as in the degree-one case
`AlgebraicGeometry.Space.conormalModule`, whose module documentation records why `i^*𝓘` is the
module the source describes and that the identification with `𝓘/𝓘²` is deferred.  The same
convention is the one the scheme-level `DCAG.Conormal.conormalGradedAlgebra` follows: there
too the conormal algebra is the pullback along the closed factorization of the graded algebra
of the powers of the ideal sheaf.

For an immersion the ambient space is replaced by the complement `X ∖ ∂Z` of the boundary of
the image, through which the immersion factors as a closed immersion by Stacks 04CE.  That
factorisation is `AlgebraicGeometry.Space.exists_isClosedImmersion_comp_ι_boundaryComplement`
in existence form only; the morphism itself is recovered without any choice, because the
containment of subfunctors `AlgebraicGeometry.Space.range_le_boundaryComplement` that the
existence statement yields is a proposition, and a morphism whose range lies in a subfunctor
factors through it by `CategoryTheory.Subfunctor.lift`.  Closedness of that canonical
factorisation then follows because the inclusion of an open subspace is a monomorphism, so the
factorisation agrees with the one the existence statement produces.

The graded algebra of the powers of the ideal sheaf is
`SheafOfModules.reesGradedAlgebra`, which needs the sections of the structure sheaf to commute;
on the small étale site they do, because the structure sheaf is a sheaf of commutative rings
with commutativity forgotten, which is
`AlgebraicGeometry.Space.structureRingSheaf_mul_comm`.  Its inverse image is
`DCAG.Sheaves.GradedAlgebraPullback.toposPullbackGradedAlgebra` at the morphism of small
étale ringed topoi of Stacks 03G8, whose homogeneous pieces are the module pullbacks of the
original ones on the nose, so `conormalAlgebra_piece` is a definitional equality.

**Why the conormal module of an immersion is not `conormalModule` applied to a subspace.**
`AlgebraicGeometry.Space.conormalModule` of Stacks 04CN takes a closed subspace and returns a
module on that subspace's own functor, whereas Stacks 04CN asks for an `𝒪_Z`-module on `Z`.
The closed factorisation of an immersion is a morphism out of `Z`, and its image
`AlgebraicGeometry.Space.immersionRangeSubspace` is only *isomorphic* to `Z`, so the module on
`Z` has to be an inverse image along
`AlgebraicGeometry.Space.immersionClosedFactorization`.  That is
`AlgebraicGeometry.Space.conormalModuleOfImmersion`, and the module on the range is
`AlgebraicGeometry.Space.conormalModuleOfImmersionRange`.

Because the factorisation and the inclusion of its image are two different morphisms — with
isomorphic but not equal sources — `AlgebraicGeometry.Space.kernelIdealSheaf_eq_definingIdealSheaf`
does not identify their ideal sheaves, and no invariance of
`AlgebraicGeometry.Space.kernelIdealSheaf` under an isomorphism of the source is available in
this development.  `AlgebraicGeometry.Space.kernelIdealSheaf_immersionClosedFactorization`
goes through the scheme-theoretic image instead: a closed immersion is quasi-compact by
Stacks 04CG, so Stacks 082Z identifies the kernel ideal sheaf of the factorisation with the
defining ideal sheaf of its scheme-theoretic image, and that image is the range because the
range is a closed subspace containing the image and the scheme-theoretic image is the least
such.  This is what makes the agreement with the conormal algebra provable.

## What is not proved

* **Quasi-coherence of the pieces is not established.**  The powers of the ideal sheaf are
  quasi-coherent only after a finiteness input, and the inverse image of a quasi-coherent
  module along a morphism of ringed topoi is known to preserve quasi-coherence only by
  Stacks 03DO, part (6), which no statement in this development carries; the same gap is
  recorded for the degree-one case in the module documentation of
  `StacksFrontier.AlgebraicGeometry.Spaces.ConormalModule`.
* **The identification of the direct image of the degree-`n` piece with `𝓘ⁿ/𝓘ⁿ⁺¹`** is not
  proved, for the reason given in the implementation notes.
* **The étale-restriction clause of Stacks 04CO is not transferred to the immersion case.**
  For a closed subspace it is `AlgebraicGeometry.Space.conormalModuleEtaleRestrictionIso`,
  stated for the inverse image `CategoryTheory.Subfunctor.preimage` of the subspace along an
  étale morphism.  Carrying it to `AlgebraicGeometry.Space.conormalModuleOfImmersion` needs
  the ambient space to commute with étale base change, that is
  `(X ∖ ∂Z) ×_X U = U ∖ ∂(Z ×_X U)` as subfunctors of `U`, and three inputs for it are
  missing: that the point set of the base-changed immersion is the preimage of the point set
  of `i`; that `closure` commutes with the preimage along the map on points of an étale
  morphism, which needs that map to be open — available as
  `AlgebraicGeometry.Space.isOpenMap_pointsMap_of_isEtale` — together with the topological
  statement, which is not in this development; and that the reduced induced structure of
  Stacks 06EC on a preimage point set is the inverse image of the reduced induced structure.
  What is available is the comparison of the range of a base change with the preimage of the
  range, `CategoryTheory.Subfunctor.range_snd_eq_preimage_range_of_isPullback`.

## References

* [Stacks Project, Tag 09RN](https://stacks.math.columbia.edu/tag/09RN)
* [Stacks Project, Tag 03MB](https://stacks.math.columbia.edu/tag/03MB)
* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 04CN](https://stacks.math.columbia.edu/tag/04CN)
* [Stacks Project, Tag 04CG](https://stacks.math.columbia.edu/tag/04CG)
* [Stacks Project, Tag 082Z](https://stacks.math.columbia.edu/tag/082Z)
* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
-/

@[expose] public section

open CategoryTheory Opposite
open DCAG.Sheaves.GradedAlgebraPullback (toposPullbackGradedAlgebra)

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **The sections of the structure sheaf of an algebraic space commute.**  The structure sheaf
of the small étale ringed site is a sheaf of commutative rings; the `RingCat`-valued sheaf over
which its modules are indexed is that sheaf with commutativity forgotten. -/
theorem structureRingSheaf_mul_comm (X : AlgebraicSpaces B S hS)
    (U : (SmallEtale B S hS X.1)ᵒᵖ)
    (a b : ToType ((structureRingSheaf B S hS X).obj.obj U)) : a * b = b * a :=
  mul_comm (G := ToType ((structureSheaf B S hS X.1 X.2).obj.obj U)) a b

variable {X Y Z : AlgebraicSpaces B S hS}

/-- The integer-indexed family of powers of the kernel ideal sheaf of a morphism of algebraic
spaces: `𝓘ⁿ` in degree `n ≥ 0` and the zero sheaf of ideals in negative degrees. -/
noncomputable def kernelIdealSheafZPow (f : X ⟶ Y) (n : ℤ) :
    (SheafOfModules.unit (structureRingSheaf B S hS Y)).Submodule :=
  SheafOfModules.idealSheafZPow (kernelIdealSheaf B S hS f) n

/-- The first power of the kernel ideal sheaf is the kernel ideal sheaf. -/
theorem kernelIdealSheafZPow_one (f : X ⟶ Y) :
    kernelIdealSheafZPow B S hS f 1 = kernelIdealSheaf B S hS f :=
  SheafOfModules.idealSheafZPow_one _

end AlgebraicGeometry.Space

end
