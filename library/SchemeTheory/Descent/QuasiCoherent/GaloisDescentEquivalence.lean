/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/QuasiCoherent/GaloisDescentEquivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.QuasiCoherent.ZariskiEssSurj
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import SchemeTheory.Descent.FpqcHomSheafRefinement
public import SchemeTheory.Descent.QuasiCoherent.FpqcEffective
public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
public import Mathlib.CategoryTheory.Sites.Descent.Precoverage
public import SchemeTheory.Descent.QuasiCoherent.Effective
public import SchemeTheory.Descent.QuasiCoherent.FpqcEffectiveUnconditional
public import SchemeTheory.Descent.QuasiCoherent.ZariskiGluing
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Galois descent for quasi-coherent modules: the fpqc stack condition and the Galois cover

Let `f : X ⟶ Y` be a surjective finite étale morphism of schemes, `G` a finite group, and
`a : Gᵐᵒᵖ →* Aut (Over.mk f)` an action of `G` on `X` over `Y` whose comparison map
`∐_{σ : G} X ⟶ X ×_Y X`, given on the summand indexed by `σ` by `(𝟙, f_σ)`, is an isomorphism.
This file supplies two of the inputs to Galois descent along such a cover: the fpqc stack
condition for quasi-coherent modules, and the identification of `∐_{(σ, τ) : G × G} X` with the
triple fibre product `X ×_Y X ×_Y X`.

## Main definitions

* `DCAG.Descent.galoisChosenPullback` and `DCAG.Descent.galoisChosenPullback₃` present
  `X ×_Y X` and `X ×_Y X ×_Y X` as chosen fibre products of the one-element family `{f}`.
* `DCAG.Descent.galoisTripleComparison` is the comparison `∐_{G × G} X ⟶ X ×_Y X ×_Y X` whose
  summand indexed by `(σ, τ)` has legs `𝟙`, `f_σ` and `f_(στ)`.

## Implementation notes

Gluing a morphism along the coproduct presentation uses
`DCAG.Descent.nonempty_fullyFaithful_canonicalDescentFunctor_openCover` for the open cover
`(AlgebraicGeometry.sigmaOpenCover _).pushforwardIso`.  The off-diagonal compatibility condition
is vacuous there: two distinct summands of a coproduct of schemes have empty intersection, and
the module hom-sets over an empty scheme are subsingletons.

`DCAG.Descent.galoisTripleComparison` is built as a composite of three maps, each an
isomorphism for its own reason — a coproduct of sections of the projections
`X ×_{f_σ, 𝟙} X ⟶ X`, the extensivity of `Scheme` through
`CategoryTheory.FinitaryPreExtensive.isIso_sigmaDesc_map`, and a base change of the Galois cover
comparison along itself.

## References

* [Stacks Project, Tag 023T](https://stacks.math.columbia.edu/tag/023T)
* [Stacks Project, Tag 0D1V](https://stacks.math.columbia.edu/tag/0D1V)
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

open AlgebraicGeometry

universe v u

namespace DCAG.Descent

/-! ### Gluing module morphisms along a coproduct presentation -/

/-- Morphisms of sheaves of modules over the empty scheme are unique. -/
theorem modules_hom_subsingleton_of_isEmpty {Z : Scheme.{u}} [IsEmpty Z] (M N : Z.Modules) :
    Subsingleton (M ⟶ N) := by
  refine ⟨fun φ ψ ↦ Scheme.Modules.hom_ext φ ψ fun U ↦ ?_⟩
  have hU : U = ⊥ := Subsingleton.elim _ _
  subst U
  have hterm := TopCat.Sheaf.isTerminalOfEmpty ((SheafOfModules.toSheaf Z.ringCatSheaf).obj N)
  have hzero : (𝟙 (N.presheaf.obj (.op ⊥)) : _ ⟶ _) = 0 := hterm.hom_ext _ _
  have h0 (x : N.presheaf.obj (.op ⊥)) : x = 0 := by
    simpa using congrArg (fun g : N.presheaf.obj (.op ⊥) ⟶ _ => g x) hzero
  have : Subsingleton (N.presheaf.obj (.op ⊥)) := ⟨fun x y ↦ (h0 x).trans (h0 y).symm⟩
  ext x
  exact Subsingleton.elim _ _

end DCAG.Descent

end

end
