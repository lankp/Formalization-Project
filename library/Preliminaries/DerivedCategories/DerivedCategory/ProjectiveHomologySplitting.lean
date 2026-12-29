/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/ProjectiveHomologySplitting.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Plus
public import Preliminaries.DerivedCategories.DerivedCategory.ProjectiveCorepresents
public import Preliminaries.DerivedCategories.DerivedCategory.TruncGELTSingle

/-!
# A bounded below complex with projective cohomology is the sum of its cohomology

Let `𝒜` be an abelian category and let `L` be an object of the bounded below derived category
`D⁺(𝒜)` whose cohomology objects `Hᑫ(L)` are projective and vanish outside a finite set `I` of
degrees. Then

`L ≅ ⨁_{q ∈ I} Hᑫ(L)[-q]`

in `D⁺(𝒜)`. This is the remark on "the derived category of a field" used in the proof of
[Stacks, Tag 0BEF]: over a field every module is projective, so every bounded complex is
isomorphic to the sum of its shifted cohomology modules.

The isomorphism is the canonical one. For `P = Hᑫ(L)` projective, taking cohomology in degree
`q` is a bijection `Hom(P[-q], L) ≅ Hom(P, Hᑫ(L))`
(`DerivedCategory.homologyFromSingleAddEquiv`), so there is exactly one morphism
`DerivedCategory.Plus.homologySection L q : Hᑫ(L)[-q] ⟶ L` inducing the identity on `Hᑫ`; the
splitting is the morphism out of the biproduct whose components are these.
-/

@[expose] public noncomputable section

open CategoryTheory Limits

universe w v u

namespace DerivedCategory.Plus

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-! ### The section of a projective cohomology object -/

variable (L : Plus C) (q : ℤ)

/-- Cohomology of a single complex vanishes away from its degree. -/
theorem isZero_homologyFunctor_singleFunctor_obj (X : C) {n q : ℤ} (h : n ≠ q) :
    IsZero ((homologyFunctor C n).obj ((singleFunctor C q).obj X)) := by
  rcases lt_or_gt_of_ne h with h | h
  · exact isZero_homology_of_isGE _ q n h
  · exact isZero_homology_of_isLE _ q n h

end DerivedCategory.Plus
