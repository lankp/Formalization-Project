/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedFunctors/ForgetfulInclusionCohomologyPresheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Limits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Preliminaries.CohomologyOfSheaves.Locality.CohomologyVanishesLocally
import Preliminaries.Tags.StacksAttribute

/-!
# Derived functors of the inclusion of sheaves of modules into presheaves of modules

Let `O` be a sheaf of rings on a topological space `X`. The inclusion
`Mod(O) ⟶ PMod(O)` of sheaves of modules into presheaves of modules is left exact, so it has
right derived functors, and Tag 01ER identifies their values: the presheaf
`R^p ι (F)` evaluated at an open `U` is `H^p(U, F)`, compatibly with restriction between
opens.

The identification is an instance of a general fact: for a left exact `F : A ⥤ B` and an
*exact* `G : B ⥤ C`, one has `F.rightDerived p ⋙ G ≅ (F ⋙ G).rightDerived p`, because both
sides are computed from the same injective resolution and `G` commutes with taking homology.
Here `G` is evaluation at `U`, which is exact on presheaves of modules, resp. evaluation at
`U` after forgetting to abelian groups. Compatibility with restriction is then naturality of
that comparison in `G`.

## Main definitions

No new definitions are introduced.

## Implementation notes

Left exactness of the inclusion is Mathlib's instance
`SheafOfModules.Finite.forgetPreservesFiniteLimits`, recorded here with the tag.

The comparison is stated as an isomorphism of *functors* in the coefficient sheaf rather than
objectwise, which is what makes the naturality statement expressible. The standard
Grothendieck-category instances supply sheafification and enough injectives for sheaves of
modules on a space, so these are not extra hypotheses on `X`.

## References

* [Stacks Project, Tag 01ER](https://stacks.math.columbia.edu/tag/01ER)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u u₁ u₂ u₃ v₁ v₂ v₃

namespace DCAG.Cohomology.DerivedForget

add_to_stacks 01ER "left exact" SheafOfModules.Finite.forgetPreservesFiniteLimits

variable {X : Type u} [TopologicalSpace X]
variable (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

/-- For a left exact functor `F` and an exact functor `G`, the `p`-th right derived functor of
`F` followed by `G` is the `p`-th right derived functor of `F ⋙ G`: both are computed from the
same injective resolution, and `G` commutes with taking homology. -/
noncomputable def rightDerivedCompIso
    {A : Type u₁} {B : Type u₂} {C : Type u₃}
    [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C]
    [Abelian A] [HasInjectiveResolutions A] [Abelian B] [Abelian C]
    (F : A ⥤ B) [F.Additive] (G : B ⥤ C) [G.Additive]
    [G.PreservesHomology] [(F ⋙ G).Additive] (p : ℕ) :
    F.rightDerived p ⋙ G ≅ (F ⋙ G).rightDerived p := by
  refine NatIso.ofComponents (fun X => ?_) ?_
  · unfold Functor.rightDerived Functor.rightDerivedToHomotopyCategory
      HomotopyCategory.homologyFunctor
    exact (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj
      ((injectiveResolutions A).obj X).as).sc p).mapHomologyIso G |>.symm
  · intro X Y f
    obtain ⟨g, hg⟩ := (HomotopyCategory.quotient A (ComplexShape.up ℕ)).map_surjective
      ((injectiveResolutions A).map f)
    unfold Functor.rightDerived Functor.rightDerivedToHomotopyCategory
    simp only [Functor.comp_map]
    rw [← hg]
    unfold HomotopyCategory.homologyFunctor
    dsimp [Functor.comp_map, Functor.mapHomotopyCategory,
      HomologicalComplex.homologyFunctor]
    exact ShortComplex.mapHomologyIso_inv_naturality
      ((HomologicalComplex.shortComplexFunctor B (ComplexShape.up ℕ) p).map
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map g)) G

/-- Evaluation of sheaves of modules on an open subset is additive. -/
instance evaluation_additive (U : Opens X) :
    (SheafOfModules.evaluation O (op U)).Additive := by
  dsimp [SheafOfModules.evaluation]
  infer_instance

end DCAG.Cohomology.DerivedForget
