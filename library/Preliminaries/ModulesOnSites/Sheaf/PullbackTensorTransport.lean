/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/PullbackTensorIsoTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; docstrings.
-/
module

public import Preliminaries.Categories.Adjunction.ProjectionFormulaOfClosed
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorNaturality

/-!
# The pull-back of a tensor product along equal morphisms

Let `g₁ = g₂` be equal morphisms of ringed topoi. The identification `g₂^* ≅ g₁^*` carries the
isomorphism `g₁^*(A ⊗ B) ≅ g₁^*A ⊗ g₁^*B` to that of `g₂`. A statement on one description of a
morphism of ringed topoi can so be read on another one.

## Main results

* `DCAG.SheafOfModules.tensorIsoOfNatIsoRight_eqToIso_pullbackTensorIso`

## References

* [Stacks Project, Tag 03EL](https://stacks.math.columbia.edu/tag/03EL)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open DCAG.Sheaves.RingedToposModules
open DCAG.SheafOfModules.Tensor (ringSheaf sheafTensor)

universe w w' v u v' u'

namespace DCAG.SheafOfModules

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]

/-- The isomorphism `f^*(A ⊗ B) ≅ f^*A ⊗ f^*B` is natural in the pair `(A, B)`. -/
theorem pullbackTensorIso_hom_naturality_uncurry (f : RingedToposHom X Y)
    {AB AB' : SheafOfModules.{w'} (ringSheaf Y.O) × SheafOfModules.{w'} (ringSheaf Y.O)}
    (ab : AB ⟶ AB') :
    (Functor.uncurry.obj (sheafTensor Y.O) ⋙ RingedToposHom.pullbackModules f).map ab ≫
        ((pullbackTensorIso f).app AB').hom =
      ((pullbackTensorIso f).app AB).hom ≫
        ((RingedToposHom.pullbackModules f).prod (RingedToposHom.pullbackModules f) ⋙
          Functor.uncurry.obj (sheafTensor X.O)).map ab :=
  pullbackTensorIso_hom_naturality_map f ab.1 ab.2

/-- For equal morphisms `g₁ = g₂`, the isomorphism `g₁^*(A ⊗ B) ≅ g₁^*A ⊗ g₁^*B` is carried to that
of `g₂` by the identification `g₂^* ≅ g₁^*`. -/
theorem tensorIsoOfNatIsoRight_eqToIso_pullbackTensorIso {g₁ g₂ : RingedToposHom X Y}
    (hg : g₁ = g₂) :
    PullbackInternalHom.tensorIsoOfNatIsoRight (sheafTensor Y.O) (sheafTensor X.O)
        (eqToIso (congrArg (fun g : RingedToposHom X Y ↦ RingedToposHom.pullbackModules g) hg)).symm
        (NatIso.ofComponents
          (F := Functor.uncurry.obj (sheafTensor Y.O) ⋙ RingedToposHom.pullbackModules g₁)
          (G := (RingedToposHom.pullbackModules g₁).prod (RingedToposHom.pullbackModules g₁) ⋙
            Functor.uncurry.obj (sheafTensor X.O))
          (fun AB ↦ (pullbackTensorIso g₁).app AB)
          (pullbackTensorIso_hom_naturality_uncurry g₁)) =
      NatIso.ofComponents
          (F := Functor.uncurry.obj (sheafTensor Y.O) ⋙ RingedToposHom.pullbackModules g₂)
          (G := (RingedToposHom.pullbackModules g₂).prod (RingedToposHom.pullbackModules g₂) ⋙
            Functor.uncurry.obj (sheafTensor X.O))
          (fun AB ↦ (pullbackTensorIso g₂).app AB)
          (pullbackTensorIso_hom_naturality_uncurry g₂) := by
  subst hg
  exact PullbackInternalHom.tensorIsoOfNatIsoRight_refl _ _ _

end DCAG.SheafOfModules

end
