/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingedToposPushforwardIsoSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackTensorComp

/-!
# The two direct images of sheaves of modules on sections
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry.RingedToposHom

universe v u w v' u' w'

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget RingCat.{w})]
  [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]

/-- The isomorphism of the two direct images is the identity on the sheaves of sets. -/
lemma moduleSheafFunctor_map_toModulesPushforwardIso_hom_app_eq_id (f : RingedToposHom X Y)
    (F : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :
    (Sheaf.moduleSheafFunctor (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).map
        (f.toModulesPushforwardIso.hom.app F) =
      𝟙 (f.toToposHom.pushforward.obj
        (Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O) F)) := by
  rw [moduleSheafFunctor_map_toModulesPushforwardIso_hom_app]
  rfl

end AlgebraicGeometry.RingedToposHom
