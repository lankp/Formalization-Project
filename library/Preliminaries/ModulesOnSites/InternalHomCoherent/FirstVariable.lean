/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/InternalHomCoherent/FirstVariable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.ModulesOnSites.Presheaf.InternalHomVariance
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHom
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
import Preliminaries.ModulesOnSites.InternalHomSiteVariance.FirstVariable
import Preliminaries.Tags.StacksAttribute

/-!
# Colimits in the first variable of the internal Hom

## References

* [Stacks Project, Tag 03EM](https://stacks.math.columbia.edu/tag/03EM)
* [Stacks Project, Tag 03EN](https://stacks.math.columbia.edu/tag/03EN)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace DCAG.SheafOfModules.InternalHom

universe w w' u

section Sheaf

variable (X : RingedSite.{u, u, u})

/-- The internal Hom of two sheaves of modules on a ringed site. -/
noncomputable abbrev sheafInternalHom
    (F G : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :
    SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) where
  val := internalHom X.O.obj F.val G.val
  isSheaf := internalHom_isSheaf X.O.obj F.val G.val G.isSheaf

/-- The morphism `Hom(F', G) ⟶ Hom(F, G)` of `f : F ⟶ F'`. -/
noncomputable def internalHomMapLeft
    {F F' : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)}
    (G : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) (f : F ⟶ F') :
    sheafInternalHom X F' G ⟶ sheafInternalHom X F G :=
  ⟨DCAG.PresheafOfModules.InternalHom.internalHomMapLeft X.O.obj f.val⟩

/-- The functor `F ↦ Hom(F, G)` to the opposite category. -/
noncomputable def internalHomFirstFunctor
    (G : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :
    SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) ⥤
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))ᵒᵖ where
  obj F := op (sheafInternalHom X F G)
  map f := (internalHomMapLeft X G f).op
  map_id _ := Quiver.Hom.unop_inj (by ext; rfl)
  map_comp _ _ := Quiver.Hom.unop_inj (by ext; rfl)

/-- `internalHomFirstFunctor X G` takes `F` to `Hom(F, G)`. -/
@[simp]
lemma internalHomFirstFunctor_obj
    (G F : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :
    (internalHomFirstFunctor X G).obj F = op (sheafInternalHom X F G) :=
  rfl

/-- The functor `F ↦ Hom(F, G)` takes colimits to limits. -/
@[sga "4 IV 12.2" "partial, special case"]
noncomputable instance internalHomFirstFunctor_preservesColimitsOfSize
    (G : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :
    PreservesColimitsOfSize.{w, w'} (internalHomFirstFunctor X G) :=
  ⟨inferInstanceAs (PreservesColimitsOfShape _ (sheafInternalHomFunctor X.J X.O G))⟩

end Sheaf

end DCAG.SheafOfModules.InternalHom
