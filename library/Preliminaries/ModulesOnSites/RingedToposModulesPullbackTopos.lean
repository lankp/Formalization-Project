/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/RingedToposModulesPullbackTopos.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullback.ModuleTransport

/-!
# The transported module structure on the sections of a sheaf of modules

Let `G` be a sheaf of modules on a site and `P` a functor from sheaves of sets to sets that
preserves finite products. Then `P(G)` has an addition and a scalar multiplication. A natural
transformation from `P` to the sections over `W` is compatible with them.

## Main results

* `CategoryTheory.Sheaf.app_moduleAddObj`, `CategoryTheory.Sheaf.app_moduleSMulObj`: this statement.

## References

* [Stacks Project, Tag 03AD](https://stacks.math.columbia.edu/tag/03AD)
* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
* [Stacks Project, Tag 03D7](https://stacks.math.columbia.edu/tag/03D7)
-/

@[expose] public noncomputable section

open CategoryTheory

universe w v u

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget RingCat.{w})] [J.HasSheafCompose (forget AddCommGrpCat.{w})]
  (R : Sheaf J RingCat.{w}) (G : SheafOfModules.{w} R)
  {P : Sheaf J (Type w) ⥤ Type w} [Limits.PreservesFiniteProducts P] {W : Cᵒᵖ}
  (θ : P ⟶ Sheaf.sectionsFunctor J W)

omit [J.HasSheafCompose (forget RingCat.{w})] in
/-- A natural transformation from `P` to the sections over `W` is compatible with addition. -/
theorem app_moduleAddObj (x y : P.obj (Sheaf.moduleSheaf R G)) :
    θ.app _ (Sheaf.moduleAddObj R G P x y) = θ.app _ x + θ.app _ y :=
  (Sheaf.moduleAddObj_naturality R G θ x y).trans
    (Sheaf.sectionsFunctor_map_moduleAddHom R G W _ _)

/-- A natural transformation from `P` to the sections over `W` is compatible with scalar
multiplication. -/
theorem app_moduleSMulObj (r : P.obj (Sheaf.ringSheaf R))
    (x : P.obj (Sheaf.moduleSheaf R G)) :
    θ.app _ (Sheaf.moduleSMulObj R G P r x) = θ.app _ r • θ.app _ x :=
  (Sheaf.moduleSMulObj_naturality R G θ r x).trans
    (Sheaf.sectionsFunctor_map_moduleSMulHom R G W _ _)

end CategoryTheory.Sheaf

end
