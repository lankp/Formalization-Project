/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/LowerShriekForget.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.CategoryTheory.Sites.Pullback
import Preliminaries.Tags.StacksAttribute
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.CategoryTheory.Functor.Flat
public import Mathlib.CategoryTheory.Limits.HasLimits
public import Preliminaries.ModulesOnSites.Sheaf.ExtensionByZeroUnit
public import Preliminaries.ModulesOnSites.Sheaf.LowerShriek
public import Preliminaries.CohomologyOnSites.LowerShriek.DerivedExistence
public import Preliminaries.ModulesOnSites.Colimits

/-!
# Comparing lower shriek on modules with lower shriek on abelian sheaves

Let `F : C ⥤ D` be a continuous functor of sites and let `φ : S ⟶ f_* R` be a morphism of
sheaves of rings making the situation a morphism of ringed sites. Both sheaves of `S`-modules
and abelian sheaves on `C` admit a lower-shriek functor, namely the left adjoint of the
corresponding direct image. Forgetting the module structure does not commute with lower shriek,
but there is a canonical comparison transformation between the two composites. It is not an
isomorphism in general, and it is one if and only if it is one at every extension by zero
`j_{U!} O_U` of the structure sheaf.

## Main definitions

* `DCAG.SheafOfModules.lowerShriekForgetComparison`: the canonical natural transformation
  from lower shriek of the underlying abelian sheaf to the underlying abelian sheaf of lower
  shriek on modules.

## Main results

* `DCAG.SheafOfModules.lowerShriekForgetComparison_homEquiv`: the adjoint transpose of the
  comparison under the adjunction for abelian sheaves is the unit of the module lower-shriek
  adjunction, after forgetting the module structure.
* `DCAG.SheafOfModules.isIso_lowerShriekForgetComparison_iff_of_isos`: the same criterion at
  any family of sheaves of modules isomorphic, object by object, to the `j_{U!} O_U`.

## References

* [Stacks Project, Tag 0798](https://stacks.math.columbia.edu/tag/0798)
* [Stacks Project, Tag 07AE](https://stacks.math.columbia.edu/tag/07AE)
* [Stacks Project, Tag 0G1V](https://stacks.math.columbia.edu/tag/0G1V)
* [Stacks Project, Tag 03DB](https://stacks.math.columbia.edu/tag/03DB)
* [Stacks Project, Tag 08PC](https://stacks.math.columbia.edu/tag/08PC)
-/

@[expose] public section

open CategoryTheory

universe u w u₁ u₂ v₁ v₂

namespace DCAG.SheafOfModules

variable {C : Type u₁} [Category.{v₁} C]
  {D : Type u₂} [Category.{v₂} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  (F : Functor C D) [F.IsContinuous J K]
  {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}
  (phi : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R)
  [(_root_.SheafOfModules.pushforward.{w} phi).IsRightAdjoint]
  [(F.sheafPushforwardContinuous AddCommGrpCat.{w} J K).IsRightAdjoint]

/-- The canonical natural transformation from lower shriek applied to the underlying abelian
sheaf to the underlying abelian sheaf of lower shriek on modules. -/
@[stacks 0798 "comparison_transformation"]
noncomputable def lowerShriekForgetComparison :
    _root_.SheafOfModules.toSheaf.{w} S ⋙
        F.sheafPullback AddCommGrpCat.{w} J K ⟶
      _root_.SheafOfModules.pullback.{w} phi ⋙ _root_.SheafOfModules.toSheaf.{w} R := by
  let adj := F.sheafAdjunctionContinuous AddCommGrpCat.{w} J K
  let moduleAdj := _root_.SheafOfModules.pullbackPushforwardAdjunction.{w} phi
  exact
    { app := fun M =>
        (adj.homEquiv ((_root_.SheafOfModules.toSheaf.{w} S).obj M)
          ((_root_.SheafOfModules.toSheaf.{w} R).obj
            ((_root_.SheafOfModules.pullback.{w} phi).obj M))).symm
          ((_root_.SheafOfModules.toSheaf.{w} S).map (moduleAdj.unit.app M))
      naturality := by
        intro M N f
        simp only [Functor.comp_map]
        let XM := (_root_.SheafOfModules.toSheaf.{w} S).obj M
        let YM := (_root_.SheafOfModules.toSheaf.{w} R).obj
          ((_root_.SheafOfModules.pullback.{w} phi).obj M)
        let YN := (_root_.SheafOfModules.toSheaf.{w} R).obj
          ((_root_.SheafOfModules.pullback.{w} phi).obj N)
        calc
          _ = (adj.homEquiv XM YN).symm
              ((_root_.SheafOfModules.toSheaf.{w} S).map f ≫
                (_root_.SheafOfModules.toSheaf.{w} S).map (moduleAdj.unit.app N)) := by
                  symm
                  exact adj.homEquiv_naturality_left_symm
                    (Y := YN)
                    ((_root_.SheafOfModules.toSheaf.{w} S).map f)
                    ((_root_.SheafOfModules.toSheaf.{w} S).map (moduleAdj.unit.app N))
          _ = (adj.homEquiv XM YN).symm
                  ((_root_.SheafOfModules.toSheaf.{w} S).map (moduleAdj.unit.app M) ≫
                (F.sheafPushforwardContinuous AddCommGrpCat.{w} J K).map
                  ((_root_.SheafOfModules.toSheaf.{w} R).map
                    ((_root_.SheafOfModules.pullback.{w} phi).map f))) := by
                  congr 1
                  change (_root_.SheafOfModules.toSheaf.{w} S).map f ≫
                      (_root_.SheafOfModules.toSheaf.{w} S).map (moduleAdj.unit.app N) =
                    (_root_.SheafOfModules.toSheaf.{w} S).map (moduleAdj.unit.app M) ≫
                      (_root_.SheafOfModules.toSheaf.{w} S).map
                        ((_root_.SheafOfModules.pullback.{w} phi ⋙
                          _root_.SheafOfModules.pushforward.{w} phi).map f)
                  exact congrArg (_root_.SheafOfModules.toSheaf.{w} S).map
                    (moduleAdj.unit.naturality f)
          _ = _ := adj.homEquiv_naturality_right_symm
            (X := XM) (Y := YM) (Y' := YN)
            ((_root_.SheafOfModules.toSheaf.{w} S).map (moduleAdj.unit.app M))
            ((_root_.SheafOfModules.toSheaf.{w} R).map
              ((_root_.SheafOfModules.pullback.{w} phi).map f)) }

/-- The comparison map is adjoint to the forgotten unit of the module lower-shriek
adjunction. -/
@[stacks 0798 "comparison_transformation"]
theorem lowerShriekForgetComparison_homEquiv (M : _root_.SheafOfModules.{w} S) :
    (F.sheafAdjunctionContinuous AddCommGrpCat.{w} J K).homEquiv
        ((_root_.SheafOfModules.toSheaf.{w} S).obj M)
        ((_root_.SheafOfModules.toSheaf.{w} R).obj
          ((_root_.SheafOfModules.pullback.{w} phi).obj M))
        ((lowerShriekForgetComparison F phi).app M) =
      (_root_.SheafOfModules.toSheaf.{w} S).map
        ((_root_.SheafOfModules.pullbackPushforwardAdjunction.{w} phi).unit.app M) := by
  change (F.sheafAdjunctionContinuous AddCommGrpCat.{w} J K).homEquiv
      ((_root_.SheafOfModules.toSheaf.{w} S).obj M)
      ((_root_.SheafOfModules.toSheaf.{w} R).obj
        ((_root_.SheafOfModules.pullback.{w} phi).obj M))
      (((F.sheafAdjunctionContinuous AddCommGrpCat.{w} J K).homEquiv
        ((_root_.SheafOfModules.toSheaf.{w} S).obj M)
        ((_root_.SheafOfModules.toSheaf.{w} R).obj
          ((_root_.SheafOfModules.pullback.{w} phi).obj M))).symm
        ((_root_.SheafOfModules.toSheaf.{w} S).map
          ((_root_.SheafOfModules.pullbackPushforwardAdjunction.{w} phi).unit.app M))) =
    (_root_.SheafOfModules.toSheaf.{w} S).map
      ((_root_.SheafOfModules.pullbackPushforwardAdjunction.{w} phi).unit.app M)
  exact Equiv.apply_symm_apply _ _

end DCAG.SheafOfModules

end

/-!
### Lower shriek does not commute with forgetting the module structure

The target site is `Bool` as a poset with the trivial topology, carrying the sheaf of rings with
value `ZMod 2 × ZMod 2` at `false`, `ZMod 2` at `true` and the diagonal as the restriction map;
the source site is a one-object poset mapping to `true`, and the sheaf of rings on it is the
direct image. At `false`, the abelian lower shriek of the structure sheaf of the source has two
elements, since the left Kan extension is computed by a terminal index object, while its module
lower shriek has four.
-/

@[expose] public section

/-!
### The criterion for the two lower shrieks to agree

The comparison transformation is an isomorphism if and only if it is one at every extension by
zero `j_{U!} O_U` of the structure sheaf. Since `g_! j_{U!} O_U = j_{u(U)!} O_{u(U)}`, this says
that `g_!^{Ab} j_{U!} O_U ⟶ j_{u(U)!} O_{u(U)}` is an isomorphism for every object `U` of the
source site.
-/
