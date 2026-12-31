/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposInverseImageExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModules

/-!
# The inverse image of sheaves of modules is exact

Let `f` be a morphism of topoi.

## Main results

* `DCAG.Sheaves.RingedToposModules.shortExact_map_inverseImageModules`: the inverse image of a short
  exact sequence of sheaves of modules is short exact.

## References

* [Stacks Project, Lemma 18.31.2 (Tag 04JC)](https://stacks.math.columbia.edu/tag/04JC)
* [Stacks Project, Section 7.44 (Tag 00YR)](https://stacks.math.columbia.edu/tag/00YR)
* [Stacks Project, Tag 03D2](https://stacks.math.columbia.edu/tag/03D2)
* [Stacks Project, Tag 03D3](https://stacks.math.columbia.edu/tag/03D3)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward

universe w w' v u v' u'

namespace CategoryTheory.Sheaf

variable {D : Type u'} [Category.{v'} D] {K : GrothendieckTopology D}

/-- `sheafCompose J (forget AddCommGrpCat)` preserves finite limits. -/
theorem sheafComposeForgetAb_preservesFiniteLimits
    [K.HasSheafCompose (forget AddCommGrpCat.{w'})] :
    PreservesFiniteLimits (sheafCompose K (forget AddCommGrpCat.{w'})) := by
  have : PreservesFiniteLimits
      (sheafCompose K (forget AddCommGrpCat.{w'}) ⋙ sheafToPresheaf K (Type w')) := by
    change PreservesFiniteLimits
      (sheafToPresheaf K AddCommGrpCat.{w'} ⋙
        (Functor.whiskeringRight _ _ _).obj (forget AddCommGrpCat.{w'}))
    exact comp_preservesFiniteLimits _ _
  exact preservesFiniteLimits_of_reflects_of_preserves
    (sheafCompose K (forget AddCommGrpCat.{w'})) (sheafToPresheaf K (Type w'))

variable [K.HasSheafCompose (forget RingCat.{w'})]
  [K.HasSheafCompose (forget AddCommGrpCat.{w'})]

omit [K.HasSheafCompose (forget RingCat.{w'})] in
/-- The underlying sheaf of sets of a sheaf of modules preserves finite limits. -/
theorem moduleSheafFunctor_preservesFiniteLimits (O : Sheaf K RingCat.{w'}) :
    PreservesFiniteLimits (Sheaf.moduleSheafFunctor O) := by
  have := sheafComposeForgetAb_preservesFiniteLimits (K := K)
  exact comp_preservesFiniteLimits _ _

end CategoryTheory.Sheaf

namespace DCAG.Sheaves.RingedToposModules

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{w})] [K.HasSheafCompose (forget RingCat.{w'})]
  [J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [K.HasSheafCompose (forget AddCommGrpCat.{w'})]
  (f : MorphismOfTopoi (Sheaf J (Type w)) (Sheaf K (Type w')))
  (O : Sheaf K RingCat.{w'})

omit [J.HasSheafCompose (forget RingCat.{w})] in
omit [J.HasSheafCompose (forget RingCat.{w})] in
/-- The inverse image of sheaves of modules along a morphism of topoi preserves finite limits. -/
@[sga "4 IV 13.7" "partial"]
instance inverseImageModules_preservesFiniteLimits :
    PreservesFiniteLimits (inverseImageModules f O) := by
  have hA : PreservesFiniteLimits (Sheaf.moduleSheafFunctor (inverseImageRingSheaf f O)) :=
    Sheaf.moduleSheafFunctor_preservesFiniteLimits (inverseImageRingSheaf f O)
  have : PreservesFiniteLimits (Sheaf.moduleSheafFunctor O) :=
    Sheaf.moduleSheafFunctor_preservesFiniteLimits O
  have : PreservesFiniteLimits f.inverseImage := f.preservesFiniteLimits
  have : PreservesFiniteLimits (Sheaf.moduleSheafFunctor O ⋙ f.inverseImage) :=
    comp_preservesFiniteLimits _ _
  have : PreservesFiniteLimits
      (inverseImageModules f O ⋙ Sheaf.moduleSheafFunctor (inverseImageRingSheaf f O)) :=
    preservesFiniteLimits_of_natIso (inverseImageModuleSheafIso f O).symm
  exact preservesFiniteLimits_of_reflects_of_preserves (inverseImageModules f O)
    (Sheaf.moduleSheafFunctor (inverseImageRingSheaf f O))

/-- The inverse image of sheaves of modules along a morphism of topoi preserves finite colimits. -/
instance inverseImageModules_preservesFiniteColimits :
    PreservesFiniteColimits (inverseImageModules f O) := by
  have : PreservesColimitsOfSize.{0, 0} (inverseImageModules f O) :=
    (inverseImageAdjDirectImageModules f O).leftAdjoint_preservesColimits
  exact PreservesColimitsOfSize.preservesFiniteColimits _

/-- The inverse image of sheaves of modules is a left adjoint. -/
noncomputable instance inverseImageModules_isLeftAdjoint :
    (inverseImageModules f O).IsLeftAdjoint :=
  (inverseImageAdjDirectImageModules f O).isLeftAdjoint

/-- The inverse image of a short exact sequence of sheaves of modules is short exact. -/
theorem shortExact_map_inverseImageModules
    (S : CategoryTheory.ShortComplex (SheafOfModules.{w'} O)) (hS : S.ShortExact) :
    (S.map (inverseImageModules f O)).ShortExact :=
  hS.map_of_exact (inverseImageModules f O)

end DCAG.Sheaves.RingedToposModules

end
