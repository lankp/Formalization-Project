/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/TricomplexRotation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.MapTotalComplex
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplex

/-!
# Rotating the indices of a tricomplex

A tricomplex `HomologicalComplex₃ C c₁ c₂ c₃` is a complex of bicomplexes, so its three indices
are not interchangeable as data even though the three differentials play symmetric roles. This
file provides the cyclic rotation which moves the *third* index of a tricomplex to the front,

```
HomologicalComplex₃ C c₂ c₃ c₁ ⥤ HomologicalComplex₃ C c₁ c₂ c₃,
```

obtained by flipping the inner bicomplexes and then flipping the outer two directions. No signs
are involved: `HomologicalComplex₂.flip` exchanges two directions of a bicomplex without any,
all sign conventions being carried by the total complex shapes instead.

The rotation is what makes the following construction available. Let `G : C ⥤ HomologicalComplex
D c₁` be an additive functor with values in complexes and let `L : HomologicalComplex₂ C c₂ c₃`
be a bicomplex. Applying `G` to each term of `L` produces a tricomplex whose new index comes
*last*; rotating it gives `HomologicalComplex₃.ofComplexValuedFunctor G L`, the tricomplex

```
(i₁, i₂, i₃) ↦ (G (L^{i₂, i₃}))_{i₁}
```

with the new index first. Its slices and its columns are identified with the bicomplexes one
expects, by definitional equalities: the slice at `i₃` is `G` applied to the row `i₃` of `L` and
flipped, and the column at `i₁` is the bicomplex obtained by applying the ordinary functor
`G ⋙ HomologicalComplex.eval D c₁ i₁` to `L`.

## Implementation notes

The two flips happen at different nesting levels: the first is `HomologicalComplex₂.flipFunctor`
applied degreewise through `Functor.mapHomologicalComplex`, and the second is
`HomologicalComplex₂.flipFunctor` for the category `HomologicalComplex D c₃` of complexes. The
identifications of the columns and the slices are therefore `rfl`, and are stated as equalities
rather than as isomorphisms so that no transport is needed downstream.
-/

@[expose] public section

open CategoryTheory Category Limits

namespace HomologicalComplex₂

variable (C : Type*) [Category* C] [Preadditive C] {I₁ I₂ : Type*}
  (c₁ : ComplexShape I₁) (c₂ : ComplexShape I₂)

/-- Exchanging the two directions of a bicomplex is an additive functor. -/
instance flipFunctor_additive : (flipFunctor C c₁ c₂).Additive where
  map_add := by intros; ext; rfl

end HomologicalComplex₂

end
