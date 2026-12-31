/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleModuleExtensionByZeroExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAbelianExtensionByZeroExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleShriekForgetStalk

/-!
# Extension by zero of modules along an étale morphism is exact

Let `f : X ⟶ Y` be an étale morphism of algebraic spaces over `S`. The extension by zero
`f_! : Mod(𝒪_X) ⥤ Mod(𝒪_Y)` is exact, since that of abelian sheaves is ([Stacks, Tag 03DJ]).

## Main results

* `AlgebraicGeometry.Space.preservesFiniteLimits_etaleModuleLowerShriek`: extension by zero of
  modules is left exact.

## References

* [Stacks Project, Tag 03DJ](https://stacks.math.columbia.edu/tag/03DJ)
* [Stacks Project, Tag 0798](https://stacks.math.columbia.edu/tag/0798)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-- A functor `F` is left exact if a functor `G` reflecting finite limits makes `F ⋙ G` isomorphic
to a left exact functor. -/
private theorem preservesFiniteLimits_of_iso_comp {C D E : Type*} [Category* C] [Category* D]
    [Category* E] {F : C ⥤ D} {G : D ⥤ E} {H : C ⥤ E} (e : H ≅ F ⋙ G)
    (hH : PreservesFiniteLimits H) (hG : ReflectsFiniteLimits G) : PreservesFiniteLimits F :=
  have := preservesFiniteLimits_of_natIso e
  preservesFiniteLimits_of_reflects_of_preserves F G

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)

/-- Extension by zero of modules along an étale morphism of algebraic spaces is left exact. -/
@[stacks 03DJ "left exactness for modules along an étale morphism of algebraic spaces",
  sga "4 IV 11.3.1" "partial"]
instance preservesFiniteLimits_etaleModuleLowerShriek :
    PreservesFiniteLimits (etaleModuleLowerShriek B S hS f hf) :=
  preservesFiniteLimits_of_iso_comp (etaleModuleShriekForgetIso B S hS f hf)
    (comp_preservesFiniteLimits (SheafOfModules.toSheaf (structureRingSheaf B S hS X))
      (abelianEtaleExtensionByZero B S hS f hf))
    (inferInstanceAs (ReflectsFiniteLimits (SheafOfModules.toSheaf (structureRingSheaf B S hS Y))))

end AlgebraicGeometry.Space

end
