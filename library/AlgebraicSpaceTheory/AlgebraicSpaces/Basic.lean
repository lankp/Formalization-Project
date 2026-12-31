/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedCategory

/-!
# Algebraic spaces: the base imports

This file only collects the imports on which the modules on algebraic spaces build: the category
`AlgebraicGeometry.AlgebraicSpaces` of algebraic spaces over a fixed base scheme and the
quasi-coherent derived category of an algebraic space.  Of the notions that the later parts use,

* `library/DerivedCategoriesInGeometry/AlgebraicSpace/DerivedCategoriesOfSpaces/` has the derived
  category with its subcategories and functors;
* `library/TopicsForDerivedCategoriesInGeometry/RelativelyPerfect/Defs.lean` has relatively perfect
  complexes;
* `library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/IntegralTransform/Defs.lean` has
  integral transforms.

## References

* [GL26, §2.2]
-/

public section
