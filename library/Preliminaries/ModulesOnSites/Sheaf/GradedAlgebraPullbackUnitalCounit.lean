/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedAlgebraPullbackUnitalCounit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedAlgebraCounitEssentiallySmall

/-!
# The counit of pullback and direct image of sheaves of graded algebras is unital
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf

open AlgebraicGeometry TensorProduct DCAG.PresheafOfModules.ChangeOfRings
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward
open DCAG.Sheaves.RingedToposModules
open DCAG.Sheaves.GradedAlgebraExtendScalars
open DCAG.Sheaves.GradedAlgebraInverseImage
open DCAG.Sheaves.GradedAlgebraPullback
open DCAG.Sites.SheafSection
open scoped DCAG.Sites.SheafSection.OfEssentiallySmall

namespace DCAG.Sheaves.GradedAlgebraEssentiallySmall

universe v u₁ w

variable {X Y : RingedTopos.{v, u₁, w}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [EssentiallySmall.{w} Y.C]
  (f : AlgebraicGeometry.RingedToposHom X Y)

/-- The unit of `f_* A` is the adjoint of that of `A`. -/
theorem pushforward_oneSheafHom_eq
    (A : SheafOfModules.GradedAlgebra.{w, w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :
    oneSheafHom (pushforwardGradedAlgebra f A) =
      f.toToposHom.adj.unit.app _ ≫
        f.toToposHom.pushforward.map (terminal.from _ ≫ oneSheafHom A) := by
  obtain ⟨h, -, sU, tU, tI, hs, ht, hc⟩ := isPushforwardGradedAlgebra_pushforwardGradedAlgebra f A
  have hsU : sU = oneSheafHom A := by
    ext U z
    exact (hs U z).trans (sections_oneSheafHom A U z).symm
  have htU : tU = oneSheafHom (pushforwardGradedAlgebra f A) := by
    ext U z
    exact (ht U z).trans (sections_oneSheafHom (pushforwardGradedAlgebra f A) U z).symm
  have hpc : (pieceComparison f A (pushforwardGradedAlgebra f A) h 0).hom = 𝟙 _ := by
    have he : eqToHom (h 0) = 𝟙 ((pushforwardGradedAlgebra f A).piece 0) := eqToHom_refl _ (h 0)
    rw [pieceComparison]
    exact (congrArg (fun φ ↦ (Sheaf.moduleSheafFunctor
      (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).map φ ≫
        (f.pushforwardModulesUnderlyingIso.app (A.piece 0)).hom) he).trans
      ((congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _))
  have hterm : f.toToposHom.adj.unit.app _ ≫ f.toToposHom.pushforward.map (terminal.from _) =
      tI.inv := by
    rw [← cancel_mono tI.hom, Iso.inv_hom_id]
    exact terminal.hom_ext _ _
  rw [hpc] at hc
  have hc' : tU = tI.inv ≫ f.toToposHom.pushforward.map sU :=
    (Category.comp_id tU).symm.trans hc
  rw [← htU, hc', hsU, Functor.map_comp, ← Category.assoc, hterm]

/-- The counit takes the inverse image of the unit of `f_* A` to the unit of `A`. -/
theorem inverseImage_oneSheafHom_comp_counit
    (A : SheafOfModules.GradedAlgebra.{w, w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :
    f.toToposHom.inverseImage.map (oneSheafHom (pushforwardGradedAlgebra f A)) ≫
        f.toToposHom.adj.counit.app (DCAG.underlyingModuleSheaf X.J (A.piece 0)) =
      terminal.from _ ≫ oneSheafHom A := by
  refine (f.toToposHom.adj.homEquiv_counit _ _ _).symm.trans ?_
  refine Eq.trans (congrArg (f.toToposHom.adj.homEquiv _ _).symm
    ((pushforward_oneSheafHom_eq f A).trans
      (f.toToposHom.adj.homEquiv_unit _ _ _).symm)) ?_
  exact Equiv.symm_apply_apply _ _

/-- The counit `f^* f_* A ⟶ A` is unital. -/
theorem counitApp_map_one
    (A : SheafOfModules.GradedAlgebra.{w, w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    (V : X.Cᵒᵖ) :
    ((counitApp f A).app 0).val.app V
        (((pullFunctor f).obj ((pushFunctor f).obj A)).one.eval V) = A.one.eval V := by
  have h1 := (pullbackScalarUnit_app f (f.pushforwardModules.obj (A.piece 0)) V
    ((inverseImageGradedAlgebra f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)
      (pushforwardGradedAlgebra f A)).one.eval V)).symm
  refine (congrArg (fun t ↦ ((counitApp f A).app 0).val.app V t) h1).trans ?_
  refine (counit_scalarUnit_app f (A.piece 0) V _).trans ?_
  let : PreservesFiniteLimits f.toToposHom.inverseImage := f.toToposHom.preservesFiniteLimits
  change (f.toToposHom.adj.counit.app (DCAG.underlyingModuleSheaf X.J (A.piece 0))).hom.app V
      ((transportSections X.J f.toToposHom.inverseImage V).map
        (oneSheafHom (pushforwardGradedAlgebra f A)) default) = _
  generalize (default : (transportSections X.J f.toToposHom.inverseImage V).obj
    (⊤_ (Sheaf Y.J (Type w)))) = p
  exact (congrArg (fun k ↦ k.hom.app V p) (inverseImage_oneSheafHom_comp_counit f A)).trans
    (sections_oneSheafHom A V ((terminal.from (f.toToposHom.inverseImage.obj
      (⊤_ (Sheaf Y.J (Type w))))).hom.app V p))

end DCAG.Sheaves.GradedAlgebraEssentiallySmall
