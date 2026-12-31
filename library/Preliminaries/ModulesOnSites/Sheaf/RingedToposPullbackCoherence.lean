/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingedToposPullbackCoherence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackAssociativity
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackMonoidal
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackRightUnitality

/-!
# The pullback of modules along a morphism of ringed topoi is monoidal

## References

* [Stacks Project, Tag 03EL](https://stacks.math.columbia.edu/tag/03EL)
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry CategoryTheory.Sheaf
open AlgebraicGeometry.SheafOfModules DCAG.Sheaves.RingedToposModules

universe w w' v u v' u'

attribute [local instance] DCAG.SheafOfModules.Strict.monoidalUnderlyingRingSheaf

namespace DCAG.SheafOfModules.RingedToposPullback

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]
  (f : DCAG.Sheaves.RingedToposModules.RingedToposHom X Y)

/-- The data of a monoidal functor on `f^*`. -/
noncomputable def coreMonoidal : f.pullbackModules.CoreMonoidal :=
  Functor.CoreMonoidal.mk'
    (εIso := (pullbackUnitComparison f).symm)
    (μIso := fun F G ↦ (pullbackTensorComparisonIso f F G).symm)
    (μIso_inv_natural_left := fun v G ↦ pullbackTensorComparison_naturality_left f v G)
    (μIso_inv_natural_right := fun F u ↦ pullbackTensorComparison_naturality_right f F u)
    (oplax_associativity := fun F G H ↦ (associativity f F G H).symm)
    (oplax_left_unitality := fun F ↦ by
      rw [← cancel_mono (λ_ (f.pullbackModules.obj F)).hom, Iso.inv_hom_id, Category.assoc,
        Category.assoc]
      simp only [Iso.symm_inv, pullbackTensorComparisonIso_hom]
      rw [← leftUnitality f, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
        CategoryTheory.Functor.map_id])
    (oplax_right_unitality := fun F ↦ by
      rw [← cancel_mono (ρ_ (f.pullbackModules.obj F)).hom, Iso.inv_hom_id, Category.assoc,
        Category.assoc]
      simp only [Iso.symm_inv, pullbackTensorComparisonIso_hom]
      rw [← rightUnitality f, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
        CategoryTheory.Functor.map_id])

/-- The functor `f^*` is monoidal: the isomorphisms `f^*(F ⊗ G) ≅ f^* F ⊗ f^* G` and
`f^* O_D ≅ O_C` respect the associators and unitors. -/
@[stacks 03EL "the three coherences", instance_reducible]
noncomputable def pullbackMonoidal : f.pullbackModules.Monoidal :=
  (coreMonoidal f).toMonoidal

/-- The structure morphism of the monoidal functor `f^*` is `pullbackTensorComparison`. -/
theorem delta_pullbackMonoidal
    (F G : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)) :
    Functor.OplaxMonoidal.δ (self := (pullbackMonoidal f).toOplaxMonoidal) f.pullbackModules F G =
      pullbackTensorComparison f F G :=
  rfl

/-- The functor `f_*` is lax monoidal. -/
@[instance_reducible]
noncomputable instance pushforwardModulesLaxMonoidal : (pushforwardModules f).LaxMonoidal :=
  letI := pullbackMonoidal f
  (pullbackAdjPushforwardModules f).rightAdjointLaxMonoidal

end DCAG.SheafOfModules.RingedToposPullback
