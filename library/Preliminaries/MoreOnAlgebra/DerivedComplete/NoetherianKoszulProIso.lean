/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedComplete/NoetherianKoszulProIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Preliminaries.Categories.EssentiallyConstant.ProObject
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegreeHom
public import Preliminaries.MoreOnAlgebra.Homotopy
public import Preliminaries.MoreOnAlgebra.DerivedComplete.CompleteKoszulPowers
public import Preliminaries.MoreOnAlgebra.RingTheory.Koszul.Defs
public import Preliminaries.MoreOnAlgebra.Relations

/-!
# Pro-isomorphism between Koszul complexes on powers and their quotients

Let `A` be a commutative ring and `f : Fin r → A` a finite sequence. For every `n` the Koszul
complex `K(f₀^{n+1}, …, f_{r-1}^{n+1})` carries a canonical augmentation onto
`A / (f₀^{n+1}, …, f_{r-1}^{n+1})`, and these augmentations assemble into a natural
transformation of inverse systems in `D(A)`. When `A` is Noetherian this natural transformation
is an isomorphism of pro-objects: at each level it admits an inverse after passing to a
sufficiently late level.

This is the Noetherian input for the description of derived completion with respect to an ideal
`I` as the derived limit of the reductions modulo the powers of `I`.

## Main definitions

* `Koszul.koszulAugmentation`: the canonical augmentation of a Koszul
  complex onto the quotient by its defining sequence.

## Implementation notes

Positive powers are indexed by `n : ℕ` using the exponent `n + 1`. The homological Koszul complex
is extended along `j ↦ -(j : ℤ)` before passing to the cohomological derived category. Since
Mathlib has no category of pro-objects, the isomorphism is expressed by a natural comparison of
inverse systems together with inverses after cofinal refinement. The vanishing of the transition
maps on the negative cohomology of the Koszul system is obtained from the Artin--Rees lemma
applied to the cycles of the Koszul complex, which is where the Noetherian hypothesis enters.

## References

* [Stacks Project, Tag 0921](https://stacks.math.columbia.edu/tag/0921)
-/

@[expose] public section

set_option maxRecDepth 4096

open CategoryTheory Opposite

universe u

namespace NoetherianKoszulProIso

noncomputable instance (A : Type u) [CommRing A] :
    HasDerivedCategory (ModuleCat.{u} A) := HasDerivedCategory.standard _

end NoetherianKoszulProIso

end

@[expose] public section

set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Opposite

universe u

end

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

end
