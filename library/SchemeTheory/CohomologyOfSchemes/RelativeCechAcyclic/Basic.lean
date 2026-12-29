/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeCechAcyclic/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.AffineHigherDirectImage.Vanishing
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import SchemeTheory.CohomologyOfSchemes.RelativeCech.Basic
public import SchemeTheory.CohomologyOfSchemes.RelativeCechComplex.Affine
public import Preliminaries.CohomologyOfSheaves.RelativeLeray.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineMorphismCohomology.Collapse
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Acyclicity of the terms of the relative Čech complex for the pushforward

Let `j : U ⟶ X` and `f : X ⟶ S` be morphisms of schemes with `j` affine and `j ≫ f` affine, and
let `F` be a quasi-coherent `𝒪_U`-module.  Then `R ᵠ f_*(j_* F) = 0` for every `q > 0`, so
`j_* F` is right acyclic for `f_*`.  This is the step

> Using `f ∘ j_{i_0 … i_p} = f_{i_0 … i_p}` and the spectral sequence of Cohomology, Lemma
> 01F6 we conclude that `R ᵠ f_*(j_{i_0 … i_p *} ℱ_{i_0 … i_p}) = 0` for `q > 0`

of the proof of [Stacks, Tag 01XL], and it is the predicate that Leray's acyclicity lemma
([Stacks, Tag 015E], `CategoryTheory.Functor.isIso_totalRightDerivedUnit_app_of_rightAcyclic`)
consumes.

**No spectral sequence is used.** The source invokes the composition spectral sequence
[Stacks, Tag 01F6] only to kill `R ᵠ f_*(j_* F)` from the vanishing of `R ᵠ j_*` and of
`R ᵠ (j ≫ f)_*`.  That consequence is the *collapse* of the derived functor of a composite at an
acyclic object, which is [Stacks, Tag 089W] and is `DCAG.AcyclicCollapse.objIso`:
`R ⁿ(G ⋙ T)(A) ≅ R ⁿ T(G A)` whenever `G` carries injectives to `T`-acyclics and `A` is
`G`-acyclic.  Read at `G = j_*`, `T = f_*`, `A = F`, and with `j_* ⋙ f_* = (j ≫ f)_*` on the
nose (`pushforward_comp`), the left-hand side is `R ⁿ(j ≫ f)_* F`, which [Stacks, Tag 01XC]
kills.  So nothing below depends on [Stacks, Tag 01F6].

## Main results

* `DCAG.AlgebraicGeometry.RelativeCechAcyclic.rightAcyclic_pushforward_obj_injective`: the
  pushforward of an injective module sheaf along a morphism of schemes is right acyclic for the
  pushforward along any further morphism.  This is the hypothesis `hacyc` of
  `DCAG.AcyclicCollapse`, and it is the acyclicity input of [Stacks, Tag 01F6] read at
  schemes.

## Implementation notes

`rightAcyclic_pushforward_obj_injective` is the ringed-space statement
`DCAG.RelativeLeray.rightAcyclic_modulePushforward_obj_injective` read at the morphisms of
ringed spaces underlying the two morphisms of schemes; every identification is `rfl`, by
`DCAG.SchemeCohomology.modulePushforward_hom`.  The instance `Injective I` has to be passed
positionally rather than found: `AlgebraicGeometry.Scheme.Modules` is a `def` carrying its own
`Category` instance, definitionally equal to but not syntactically the one on
`SheafOfModules (structureSheafRing (ringedSpace U))`, and instance *search* for `Injective`
across the two spellings exhausts its heartbeats where checking a supplied term against the
expected type does not.  This is the same obstruction met in the formalization of
[Stacks, Tag 089W], and the same cure.  For the same
reason the injectivity is an explicit hypothesis of the statement here, as it is in
`DCAG.LeraySections.rightAcyclic_secF_schemePushforward_obj`.

`rightAcyclic_relativeCechPresheaf_obj` is stated at `((relativeCechPresheaf f).obj F).obj (op
A)` rather than at the pushforward it unfolds to, so that it is directly about the
coefficient presheaf of [Stacks, Tag 01XL];
`DCAG.AlgebraicGeometry.RelativeCech.relativeCechPresheaf_obj_obj` holds by `rfl`, so the two
are interchangeable by `exact` and not by `rw`.

**What this file does not do.** The last part of [Stacks, Tag 01XL] asks for the derived
isomorphism, and Leray's acyclicity lemma needs the acyclicity of *every term* of the complex,
not of the single pushforwards the terms are assembled from.  The degree-`n` term of
`CategoryTheory.cechComplexFunctor` is the product, over `x : Fin (n + 1) → ι`, of the value of
the coefficient presheaf at the product of the `Over.mk (T.f (x a))`, and the missing step is
that `Functor.rightAcyclic` is closed under finite products — the exact analogue, for
acyclicity, of `DCAG.AlgebraicGeometry.MeromorphicQuasicoherent.isQuasicoherent_pi`, which is
what carries the quasi-coherence of the terms over the same product.  Nothing in this
repository or in pinned Mathlib states that closure: pinned Mathlib declares no `Functor.Additive`
instance for `Functor.rightDerived` and no `IsZero (∏ᶜ _)` from pointwise vanishing.

## References

* [Stacks Project, Tag 015E](https://stacks.math.columbia.edu/tag/015E)
* [Stacks Project, Tag 089W](https://stacks.math.columbia.edu/tag/089W)
* [Stacks Project, Tag 01F6](https://stacks.math.columbia.edu/tag/01F6)
* [Stacks Project, Tag 01XC](https://stacks.math.columbia.edu/tag/01XC)
* [Stacks Project, Tag 01XL](https://stacks.math.columbia.edu/tag/01XL)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.AlgebraicGeometry.RelativeCechAcyclic

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {U X S : Scheme.{u}}

/-- **The acyclicity input of [Stacks, Tag 01F6], read at morphisms of schemes.** The
pushforward along `j` of an injective `𝒪_U`-module is right acyclic for the pushforward
along `f`.

This is `DCAG.RelativeLeray.rightAcyclic_modulePushforward_obj_injective` at the underlying
morphisms of ringed spaces, and it is the hypothesis `hacyc` that `DCAG.AcyclicCollapse`
and `CategoryTheory.Functor.exists_spectralSequence_rightDerivedFunctorPlus_comp`
([Stacks, Tag 015N]) ask of the pair `(j_*, f_*)`. -/
@[ega "0 12.2.4" "special case"]
public theorem rightAcyclic_pushforward_obj_injective (j : U ⟶ X) (f : X ⟶ S) (I : U.Modules)
    (hI : Injective I) :
    (Scheme.Modules.pushforward f).rightAcyclic ((Scheme.Modules.pushforward j).obj I) :=
  @DCAG.RelativeLeray.rightAcyclic_modulePushforward_obj_injective.{u} _ _ _
    (DCAG.SchemeCohomology.hom j) (DCAG.SchemeCohomology.hom f) I hI

end DCAG.AlgebraicGeometry.RelativeCechAcyclic

end
