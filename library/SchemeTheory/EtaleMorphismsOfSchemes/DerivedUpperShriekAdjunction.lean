/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Etale/DerivedUpperShriekAdjunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Preliminaries.DerivedCategories.Duality.RightAdjointLemmas.DerivedAdjunction
public import Preliminaries.SitesAndSheaves.SheafComposeColimits
public import Mathlib.Algebra.Category.Grp.Subobject
public import Mathlib.CategoryTheory.Abelian.Subobject
public import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
public import Mathlib.CategoryTheory.Generator.Sheaf
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Limits
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.DescentFullyFaithful
public import SchemeTheory.EtaleCohomology.Etale.SupportSections
public import SchemeTheory.EtaleMorphismsOfSchemes.UnramifiedTopological.Sections
public import SchemeTheory.EtaleCohomology.ClosedImmersionsPushforward.LiftingMorphisms
public import SchemeTheory.TopologiesOnSchemes.Etale.Limits
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.Topology.LocallyClosed
public import SchemeTheory.TopologiesOnSchemes.Etale.SmallEtaleBaseChange
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import Mathlib.Algebra.Category.Grp.LargeColimits
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.CategoryTheory.Filtered.FinallySmall
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.RingHom.PurelyInseparable
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.RingTheory.KrullDimension.Zero
public import Mathlib.RingTheory.Unramified.Field
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MoreOnMorphisms.QuasiFiniteEtaleLocalisation
public import Preliminaries.SetTheory.FiniteType
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.CategoryTheory.Sites.Point.Conservative
public import SchemeTheory.EtaleCohomology.StalkIsomorphismCriterion
public import SchemeTheory.TopologiesOnSchemes.Etale.BoundedCovering


/-!
# Derived upper shriek for locally quasi-finite morphisms

Let `f : X ⟶ Y` be a locally quasi-finite morphism of schemes. The direct image with compact
support `f_!` of Stacks 0F6R is exact, so it needs no deriving and induces a functor
`f_! : D(X_étale) ⥤ D(Y_étale)` on unbounded derived categories of abelian étale sheaves.
Its right adjoint `f^!` of Stacks 0F59 is only left exact, and abelian étale sheaves form a
Grothendieck abelian category, so every complex admits a K-injective resolution and `f^!` has a
total right derived functor `Rf^! : D(Y_étale) ⥤ D(X_étale)`. These two are adjoint, which is
Stacks 0F5N.

The same conclusion is proved for sheaves of `Λ`-modules for a ring `Λ`, from a `Λ`-linear lift
of `f_!`; see the implementation notes.

## Implementation notes

The right derived functor is not fixed to a model: `Rf^!` enters the adjunction as an arbitrary
functor on derived categories together with a comparison map making it a total right derived
functor of `f^!` at the quasi-isomorphisms, which pins it down up to canonical isomorphism by
its universal property. Likewise the derived categories are taken with respect to arbitrary
`CategoryTheory.HasDerivedCategory.{w}` instances in a common universe `w` rather than the
standard construction. The concrete choice
`AlgebraicGeometry.SmallEtale.rUpperShriekFunctor` is provided as well, so the statement is not
vacuous.

For a general coefficient ring `Λ` the direct image with compact support is taken as data: the
`Λ`-linear lift of `f_!` is a functor on sheaves of `Λ`-modules together with an isomorphism
identifying it with `f_!` on underlying abelian sheaves. Nothing else about the lift is
assumed. That it has a right adjoint is proved here, in
`AlgebraicGeometry.SmallEtale.isLeftAdjoint_of_forgetModuleSheafIso`, by the special adjoint
functor theorem: forgetting the module structure commutes with sheafification, hence preserves
all colimits, and it reflects them, so the lift inherits the commutation of `f_!` with
colimits. Exactness of the lift follows from exactness of `f_!` and conservativity of
forgetting the module structure, and sheaves of `Λ`-modules on the small étale site are again
Grothendieck abelian, which supplies the K-injective resolutions computing `Rf^!`.

The coefficient universe is the cutoff `max (u + 1) v` at which `f_!` is defined, `u` being the
universe of the schemes; this is what makes the small étale site essentially small in the
coefficient universe, hence supplies sheafification and the Grothendieck abelian structure.

Being locally quasi-finite includes being locally of finite type, and the two are carried as
separate hypotheses `LocallyQuasiFinite` and `LocallyOfFiniteType` here, as they are by `f_!`
itself.

## References

* [Stacks Project, Tag 0F5N](https://stacks.math.columbia.edu/tag/0F5N)
* [Stacks Project, Tag 0F6R](https://stacks.math.columbia.edu/tag/0F6R)
* [Stacks Project, Tag 0F59](https://stacks.math.columbia.edu/tag/0F59)
* [Stacks Project, Tag 0F5F](https://stacks.math.columbia.edu/tag/0F5F)
* [Stacks Project, Tag 09T5](https://stacks.math.columbia.edu/tag/09T5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w r

namespace AlgebraicGeometry.SmallEtale

section Module

/-- The forgetful functor from `Λ`-modules to types preserves filtered colimits of any size,
being the composite of two functors that do. -/
private theorem preservesFilteredColimits_forgetModuleCat (Λ : Type r) [Ring Λ] :
    PreservesFilteredColimits (CategoryTheory.forget (ModuleCat.{w} Λ)) := by
  have : PreservesColimitsOfSize.{w, w} (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w}) :=
    ModuleCat.forget₂PreservesColimitsOfSize.{w, r, w, w} Λ
  exact comp_preservesFilteredColimits
    (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w}) (CategoryTheory.forget AddCommGrpCat.{w})

variable (B : BigEtaleSite.{u}) (S : B.Scheme) (Λ : Type r) [Ring Λ]

/-- Sheafification is available for presheaves of `Λ`-modules on the small étale site, the site
being essentially small in the coefficient universe and the coefficient category having the
required colimits. -/
public instance hasSheafify_moduleSheaf :
    HasSheafify (SmallEtale.topology B S.obj S.property) (ModuleCat.{max (u + 1) v r} Λ) := by
  have := preservesFilteredColimits_forgetModuleCat.{max (u + 1) v r} Λ
  have : EssentiallySmall.{max (u + 1) v r} (SmallEtale B S.obj S.property) := inferInstance
  exact hasSheafifyEssentiallySmallSite.{_, _, _, _, max (u + 1) v r} _ _

end Module

end AlgebraicGeometry.SmallEtale

end
