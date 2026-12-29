/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedAlgebraEpiDegree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedAlgebraBridge
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorSheafificationComparison

/-!
# Epimorphy of a graded comparison in a sum of degrees

Let `A` and `B` be sheaves of graded algebras over the structure sheaf of a ringed site and let
`φ : A ⟶ B` be a unital homomorphism. If `φ` is an isomorphism in the degrees `i` and `j`, and if
the multiplication of `B` in those two degrees is locally surjective, then `φ` is an epimorphism
in the degree `i + j`: a local section of `B` in degree `i + j` is locally a sum of products of
homogeneous sections of degrees `i` and `j`, and each factor of such a product is already in the
image of `φ`.

The argument is a single commuting square of presheaves of modules. A bilinear map of presheaves
of modules is the same thing as a morphism out of the objectwise tensor product, and the
preservation of products by `φ` says exactly that the square

```
  A_i ⊗ A_j ⟶ A_{i + j}
      |            |
  A_i ⊗ A_j ⟶ B_{i + j}
```

commutes, the left vertical arrow being the tensor product of the two comparisons. That arrow is
an isomorphism, so the lower composite is locally surjective as soon as the multiplication of `B`
is; local surjectivity therefore passes to the right vertical arrow, and a locally surjective
morphism of sheaves of modules is an epimorphism.

No cover and no section-by-section argument appear: the one place where sheaf theory enters is
the local surjectivity of the multiplication of `B`, which is supplied as a hypothesis.

## Main results

* `DCAG.SheafOfModules.isLocallySurjective_comp`, `isLocallySurjective_of_isIso` and
  `isIso_tensorHom`: the stability properties the argument uses.

## Implementation notes

Mathlib's monoidal structure on presheaves of modules is indexed by a presheaf of rings written
syntactically as `O ⋙ forget₂ CommRingCat RingCat`. The structure sheaf of a ringed site is a
structure literal over that composite, so the two descriptions agree definitionally, but instance
search does not invert the projection; `DCAG.SheafOfModules.monoidalCategoryPresheafOfModules`
records the monoidal structure at the second spelling, and activating it locally is what makes
`⊗ₘ` available in the proofs below.

For the same reason `DCAG.SheafOfModules.isLocallySurjective_toSheafify` has to apply
`PresheafOfModules.isLocallySurjective_sheafificationAdjunction_unit_app` by hand: the sheaf of
rings that instance is indexed by occurs in its statement only under a projection, applied to the
identity, so nothing determines it for instance search.

The hypotheses `IsIso (φ.app i)` and `IsIso (φ.app j)`, and the isomorphy hypotheses of
`isIso_tensorHom` and `isLocallySurjective_of_isIso`, are explicit rather than instance
arguments. They are produced as theorems at the use sites, and the tensor product of two
morphisms carries a monoidal structure whose underlying category instance is a second spelling of
the one on the morphisms themselves, so an instance argument would not be matched against a
hypothesis of that shape.

## References

* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
* [Stacks Project, Tag 01AH](https://stacks.math.columbia.edu/tag/01AH)
* [Stacks Project, Tag 0GMW](https://stacks.math.columbia.edu/tag/0GMW)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

open scoped TensorProduct

universe v u w t

namespace DCAG.SheafOfModules

section Presheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Cᵒᵖ ⥤ RingCat.{t}}

/-- A composite of two locally surjective morphisms of presheaves of modules is locally
surjective. -/
theorem isLocallySurjective_comp {M N P : PresheafOfModules.{w} R} {f : M ⟶ N} {g : N ⟶ P}
    (hf : PresheafOfModules.IsLocallySurjective J f)
    (hg : PresheafOfModules.IsLocallySurjective J g) :
    PresheafOfModules.IsLocallySurjective J (f ≫ g) := by
  change Presheaf.IsLocallySurjective J ((PresheafOfModules.toPresheaf R).map (f ≫ g))
  rw [Functor.map_comp]
  infer_instance

/-- An isomorphism of presheaves of modules is locally surjective, being surjective on the
sections over every object of the site. -/
theorem isLocallySurjective_of_isIso {M N : PresheafOfModules.{w} R} (f : M ⟶ N)
    (hf : IsIso f) : PresheafOfModules.IsLocallySurjective J f := by
  have : IsIso ((PresheafOfModules.toPresheaf R).map f) := inferInstance
  infer_instance

end Presheaf

end DCAG.SheafOfModules

end
