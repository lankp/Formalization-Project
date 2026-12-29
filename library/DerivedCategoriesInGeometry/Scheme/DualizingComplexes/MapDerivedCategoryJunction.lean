/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/MapDerivedCategoryJunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.Dualizing.MapDerivedCategory

/-!
# The comparison of composite derived functors, read at the class of a complex

`Preliminaries.DerivedCategories.Dualizing.MapDerivedCategory` turns an isomorphism `e : F ⋙ G ≅ H`
of
exact functors between abelian categories into an isomorphism
`F.mapDerivedCategory ⋙ G.mapDerivedCategory ≅ H.mapDerivedCategory`, by lifting a comparison of
functors out of cochain complexes through the localisation functor. The lift is opaque: nothing
in its construction says what its component at a given object of `DerivedCategory C` is.

This file says what that component is at the class `Q(A)` of a cochain complex `A`, which is the
only place a lifted natural transformation can be computed and the form every consumer needs.
The two lemmas below are what lets an equation written through
`CategoryTheory.Functor.mapDerivedCategoryFactors` of one functor be rewritten into one written
through the `mapDerivedCategoryFactors` of another.

## Main results

* `Dualizing.mapDerivedCategoryCompNatIso_hom_app_Q`: the component of
  `Dualizing.mapDerivedCategoryCompNatIso` at `Q(A)`, as the chain-level comparison conjugated by
  the three `mapDerivedCategoryFactors` involved.

## Implementation notes

Both proofs are the same step: `Dualizing.mapDerivedCategoryCompNatIso` is
`CategoryTheory.Localization.liftNatIso`, whose two directions are
`CategoryTheory.Localization.liftNatTrans` of the two directions of the isomorphism it lifts, and
`CategoryTheory.Localization.liftNatTrans_app` evaluates that at the image of an object of the
source. The two `CategoryTheory.Localization.Lifting` instances are the canonical ones at
`Q ⋙ F.mapDerivedCategory`, whose isomorphisms are identities, so nothing is left of them.

`DCAG.DerivedGlueing.mapDerivedCategoryComp_factors` in
`StacksFrontier.Topology.Sheaves.Cohomology.DerivedCategory.LocallyGivenOfGlobalObject` is the same
computation for `DCAG.DerivedGlueing.mapDerivedCategoryComp`, which is a *different*
construction of the same comparison in the opposite direction, built from its own lifted
comparison of complex-level functors. Neither lemma is about the other's definition, and the two
definitions are not known to the library to be equal, so neither can be used in place of the
other; this file is the one about the `Dualizing` construction, which is what the slicing squares
of `StacksFrontier.CategoryTheory.Sites.Modules.ConstantRingModulesDerivedCompatibility` are built
from.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

-- `comp_preservesFiniteLimits` and `comp_preservesFiniteColimits` are lemmas rather than
-- instances, and exactness of `F ⋙ G` is needed to state the lemmas below.
attribute [local instance] CategoryTheory.Limits.comp_preservesFiniteLimits
  CategoryTheory.Limits.comp_preservesFiniteColimits

namespace Dualizing

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasDerivedCategory.{w₁} C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [HasDerivedCategory.{w₂} D]
  {E : Type u₃} [Category.{v₃} E] [Abelian E] [HasDerivedCategory.{w₃} E]
  (F : C ⥤ D) (G : D ⥤ E) (H : C ⥤ E)
  [F.Additive] [G.Additive] [H.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]

/-- **The component of `Dualizing.mapDerivedCategoryCompNatIso` at the class of a complex.** The
two routes from `Q(A)` to `Q(H(A))` — the comparison of the induced functors followed by the
factorisation of `H`, and the two factorisations of `F` and `G` followed by `e` read degreewise —
agree. -/
theorem mapDerivedCategoryCompNatIso_hom_app_Q (e : F ⋙ G ≅ H) (A : CochainComplex C ℤ) :
    (mapDerivedCategoryCompNatIso F G H e).hom.app (DerivedCategory.Q.obj A) =
      G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app A) ≫
        G.mapDerivedCategoryFactors.hom.app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj A) ≫
        DerivedCategory.Q.map
          ((Functor.mapHomologicalComplexCompIso e (ComplexShape.up ℤ)).hom.app A) ≫
        H.mapDerivedCategoryFactors.inv.app A := by
  simp [mapDerivedCategoryCompNatIso, Localization.liftNatIso, Localization.liftNatTrans_app]

end Dualizing

end
