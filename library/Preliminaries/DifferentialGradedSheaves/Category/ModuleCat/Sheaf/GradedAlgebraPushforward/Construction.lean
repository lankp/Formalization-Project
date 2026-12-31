/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedAlgebraPushforward/Construction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedDegreeColimits
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraPushforward.BilinearMultiplication
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraPushforward.Specification
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.CommRingModuleData
public import Preliminaries.ModulesOnSites.ToposThickening.PushforwardComparison.Basic

/-!
# Pushforward of a graded algebra

A morphism of ringed topoi sends a graded algebra to a graded algebra on the target.
Its homogeneous pieces are the direct images of the original homogeneous pieces,
and its multiplication and unit are induced by those of the original algebra.

## References

* [Stacks Project, Tag 0FQX](https://stacks.math.columbia.edu/tag/0FQX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

open AlgebraicGeometry DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward

namespace DCAG.Sheaves.GradedAlgebraPushforward

universe u u' v v' w w' x x'

/-- Over equal indices, two elements of a family of types are heterogeneously equal if their
images under a family of equivalences are. -/
lemma heq_of_equiv_heq {Index : Sort v}
    {Source : Index → Type w} {Target : Index → Type w'}
    (equiv : ∀ index, Source index ≃ Target index) {first second : Index}
    (index_eq : first = second) {left : Source first} {right : Source second}
    (value_eq : HEq (equiv first left) (equiv second right)) : HEq left right := by
  subst second
  exact heq_of_eq ((equiv first).injective (eq_of_heq value_eq))

/-- Morphisms of sheaves of sets into equal targets are heterogeneously equal when they are so
on every section. -/
lemma sheaf_hom_heq_of_pointwise
    {C : Type u} [Category.{v, u} C] {J : GrothendieckTopology C}
    {Source Left Right : Sheaf J (Type w)} (object_eq : Left = Right)
    (left : Source ⟶ Left) (right : Source ⟶ Right)
    (value_eq : ∀ (object : Cᵒᵖ) (element : Source.obj.obj object),
      HEq (left.hom.app object element) (right.hom.app object element)) :
    HEq left right := by
  subst Right
  apply heq_of_eq
  ext object element
  exact eq_of_heq (value_eq object element)

end DCAG.Sheaves.GradedAlgebraPushforward
