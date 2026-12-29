/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/DenseSubsiteTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.DenseSubsiteModules
public import Preliminaries.ModulesOnSites.Sheaf.TensorExactness
public import Preliminaries.Tags.StacksAttribute

/-!
# Restriction to a dense subsite commutes with the objectwise tensor product

Let `v : C ⥤ C'` be a functor and `O` a presheaf of commutative rings on `C'`. The tensor
product of sheaves of `O`-modules used in this development
(`DCAG.sheafTensorRight`, Stacks 03ER) is built in two steps: the *objectwise* tensor
product of the underlying presheaves of modules (`DCAG.presheafTensorObj`,
`U ↦ M(U) ⊗_{O(U)} N(U)`), followed by sheafification. This file records that the first step
commutes with restriction along `v` **on the nose**, and nothing weaker: the restriction of
an objectwise tensor product is the objectwise tensor product of the restrictions, by `rfl`,
in both variables and on morphisms as well as objects.

This is the presheaf half of the statement that the tensor product of sheaves of modules
depends only on the ringed topos `(Sh(C'), O)` and not on the site presenting it (Stacks
03DG, method (2)); combined with `DCAG.DenseSubsiteModules.moduleRestrictionEquivalence`
it reduces that statement to the compatibility of module sheafification with restriction to
a dense subsite. **That remaining step is not proved here.**

## Implementation notes

Every statement in this file is `rfl`, which is the point: restriction along `v` is
precomposition with `v.op`, so `(M ⊗ N)(v X)` and `M(v X) ⊗ N(v X)` are the same module over
the same ring, with the same restriction maps. The only friction is associativity of functor
composition — `v.op ⋙ (O ⋙ forget₂ CommRingCat RingCat)` against
`(v.op ⋙ O) ⋙ forget₂ CommRingCat RingCat` — which Lean's unifier will not perform while
solving for `?O` in `DCAG.ringPresheaf ?O`; `ringPresheaf_restrict` is stated so that the
spelling on the subsite is fixed before the tensor product is formed.

## References

* [Stacks Project, Tag 03DG](https://stacks.math.columbia.edu/tag/03DG), method (2)
* [Stacks Project, Tag 03ER](https://stacks.math.columbia.edu/tag/03ER)
-/

@[expose] public section

open CategoryTheory Functor Opposite

universe w u₁ v₁ u₂ v₂

namespace DCAG.DenseSubsiteModules

variable {C : Type u₁} [Category.{v₁} C] {C' : Type u₂} [Category.{v₂} C']
  (v : C ⥤ C') (O : C'ᵒᵖ ⥤ CommRingCat.{w})

/-- Restriction of presheaves of modules along `v`, with the ring presheaf on the source site
spelled as a `DCAG.ringPresheaf`. -/
noncomputable abbrev presheafRestrict :
    PresheafOfModules.{w} (DCAG.ringPresheaf O) ⥤
      PresheafOfModules.{w} (DCAG.ringPresheaf (v.op ⋙ O)) :=
  PresheafOfModules.pushforward₀ v (DCAG.ringPresheaf O)

end DCAG.DenseSubsiteModules
