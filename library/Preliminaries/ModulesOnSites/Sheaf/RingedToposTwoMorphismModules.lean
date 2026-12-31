/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingedToposTwoMorphismModules.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.RingedToposTwoMorphismModulesMap

/-!
# Modules along 2-isomorphic morphisms of ringed topoi

## References

* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.Sheaves.RingedToposModules DCAG.Sheaves.ToposPullback
  DCAG.Sheaves.ToposPushforward

namespace AlgebraicGeometry.RingedToposHom.TwoIso

universe v u w v' u' w'

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget RingCat.{w})]
  [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  {f g : RingedToposHom X Y} (t : TwoIso f g)
  (F : SheafOfModules.{w} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O))

/-- The isomorphism `f_* F ≅ g_* F` of a 2-isomorphism. -/
def pushforwardModulesIsoApp :
    (pushforwardModules f).obj F ≅ (pushforwardModules g).obj F where
  hom := t.toTwoMorphism.pushforwardModulesMapApp F
  inv := t.symm.toTwoMorphism.pushforwardModulesMapApp F
  hom_inv_id := hom_ext_moduleSheafFunctor (t.e.hom_inv_id_app _)
  inv_hom_id := hom_ext_moduleSheafFunctor (t.e.inv_hom_id_app _)

/-- The isomorphism `f_* ≅ g_*` of a 2-isomorphism, on sheaves of modules. -/
def pushforwardModulesIso : pushforwardModules f ≅ pushforwardModules g :=
  NatIso.ofComponents (fun F ↦ t.pushforwardModulesIsoApp F) fun {_ _} φ ↦
    t.toTwoMorphism.pushforwardModulesMap.naturality φ

/-- `pushforwardModulesIso` is the 2-isomorphism on the sheaves of sets. -/
@[simp]
theorem moduleSheafFunctor_map_pushforwardModulesIso_hom_app :
    (Sheaf.moduleSheafFunctor ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J) Y.O))).map
        (t.pushforwardModulesIso.hom.app F) =
      t.e.hom.app (Sheaf.moduleSheaf ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J) X.O)) F) :=
  rfl

variable [HasWeakSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The isomorphism `f^* ≅ g^*` of a 2-isomorphism, on sheaves of modules. -/
def pullbackModulesIso : f.toModulesHom.pullbackModules ≅ g.toModulesHom.pullbackModules :=
  Adjunction.leftAdjointUniq
    ((pullbackAdjPushforwardModules f).ofNatIsoRight t.pushforwardModulesIso)
    (pullbackAdjPushforwardModules g)

end AlgebraicGeometry.RingedToposHom.TwoIso
