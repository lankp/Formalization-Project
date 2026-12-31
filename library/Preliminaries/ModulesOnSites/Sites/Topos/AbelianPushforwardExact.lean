/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Topos/AbelianPushforwardExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Mono
public import Mathlib.CategoryTheory.Limits.Shapes.RegularMono
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.RegularEpi
public import Preliminaries.ModulesOnSites.InverseImage.AbelianSheaf
public import Preliminaries.SitesAndSheaves.Topos.AbelianInverseImageExact
public import Preliminaries.Tags.StacksAttribute

/-!
# The direct image of abelian sheaves along a morphism of topoi

## References

* [Stacks Project, Tag 04DB](https://stacks.math.columbia.edu/tag/04DB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.Topos.AbelianPushforward

open DCAG.Topos.AbelianInverseImage

universe v u v' u' w w'

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  {D : Type u'} [Category.{v'} D] {K : GrothendieckTopology D}
  (f : MorphismOfTopoi (Sheaf J (Type w)) (Sheaf K (Type w')))

/-- The direct image of abelian sheaves along a morphism of topoi. -/
noncomputable def abelianPushforward :
    Sheaf J AddCommGrpCat.{w} ⥤ Sheaf K AddCommGrpCat.{w'} :=
  Sites.AbelianSheaf.internalSheaf J ⋙ commGrpPushforward J f ⋙ Sites.AbelianSheaf.externalSheaf K

/-- The inverse image of abelian sheaves is left adjoint to the direct image. -/
noncomputable def abelianInverseImageAdjPushforward :
    Sites.abelianInverseImage f ⊣ abelianPushforward J f :=
  ((Sites.AbelianSheaf.equivalence K).toAdjunction.comp (commGrpAdjunction J f)).comp
    (Sites.AbelianSheaf.equivalence J).symm.toAdjunction

/-- The direct image of abelian sheaves preserves limits. -/
@[sga "4 IV 3.1.2" "special case"]
theorem preservesLimitsOfSize_abelianPushforward :
    PreservesLimitsOfSize.{0, 0} (abelianPushforward J f) :=
  (abelianInverseImageAdjPushforward J f).rightAdjoint_preservesLimits

/-- The direct image of abelian sheaves preserves finite limits. -/
noncomputable instance abelianPushforward_preservesFiniteLimits :
    PreservesFiniteLimits (abelianPushforward J f) :=
  have := preservesLimitsOfSize_abelianPushforward J f
  inferInstance

/-- The direct image of abelian sheaves is additive. -/
instance abelianPushforward_additive [HasSheafify J AddCommGrpCat.{w}]
    [HasSheafify K AddCommGrpCat.{w'}] : (abelianPushforward J f).Additive :=
  leftExactFunctor_le_additiveFunctor _ _ (abelianPushforward J f)
    (by rw [leftExactFunctor_iff]; infer_instance)

end DCAG.Topos.AbelianPushforward
