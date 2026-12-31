/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedAlgebraAdjunctionEssentiallySmall.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedAlgebraPullback
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraPushforwardEssentiallySmall.GradedAlgebra

/-!
# Pullback and direct image of sheaves of graded algebras
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf
open AlgebraicGeometry
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward
open DCAG.Sheaves.RingedToposModules
open DCAG.Sheaves.GradedAlgebraPullback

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

/-- The direct image of a homomorphism of sheaves of graded algebras. -/
noncomputable def pushforwardGradedAlgebraHom
    (f : AlgebraicGeometry.RingedToposHom X Y)
    {A A' : SheafOfModules.GradedAlgebra.{w, w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)}
    (g : A ⟶ A') :
    pushforwardGradedAlgebra f A ⟶ pushforwardGradedAlgebra f A' where
  app n := f.pushforwardModules.map (g.app n)
  map_mul i j U left right := by
    apply (pushedSectionEquiv f (A'.piece (i + j)) U).injective
    refine Eq.trans (pushedSectionEquiv_map f (g.app (i + j)) U
      (transposedMultiplicationAt f A i j U left right)) ?_
    ext V element
    exact ((congrArg ((g.app (i + j)).val.app V)
        (transposedMultiplicationAt_apply f A i j U left right V element)).trans
      ((g.map_mul i j V _ _).trans
        ((congrArg₂ (fun a b ↦ ((A'.mul i j).app V a) b)
          (congrArg (fun k ↦ k.hom.app V element)
            (pushedSectionEquiv_map f (g.app i) U left)).symm
          (congrArg (fun k ↦ k.hom.app V element)
            (pushedSectionEquiv_map f (g.app j) U right)).symm).trans
          (transposedMultiplicationAt_apply f A' i j U _ _ V element).symm)))

/-- The direct image of sheaves of graded algebras, as a functor. -/
noncomputable def pushforwardGradedAlgebraFunctor
    (f : AlgebraicGeometry.RingedToposHom X Y) :
    SheafOfModules.GradedAlgebra.{w, w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) ⥤
      SheafOfModules.GradedAlgebra.{w, w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) where
  obj A := pushforwardGradedAlgebra f A
  map g := pushforwardGradedAlgebraHom f g
  map_id A := by
    refine SheafOfModules.GradedAlgebra.Hom.ext fun n ↦ ?_
    exact f.pushforwardModules.map_id (A.piece n)
  map_comp g h := by
    refine SheafOfModules.GradedAlgebra.Hom.ext fun n ↦ ?_
    exact f.pushforwardModules.map_comp (g.app n) (h.app n)

section Adjunction

variable (f : AlgebraicGeometry.RingedToposHom X Y)

/-- The pullback functor `f^*` of sheaves of graded algebras. -/
noncomputable abbrev pullFunctor :
    SheafOfModules.GradedAlgebra.{w, w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) ⥤
      SheafOfModules.GradedAlgebra.{w, w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) :=
  toposPullbackGradedAlgebraFunctor f.toRingedToposModulesHom

/-- The direct image functor `f_*` of sheaves of graded algebras. -/
noncomputable abbrev pushFunctor :
    SheafOfModules.GradedAlgebra.{w, w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) ⥤
      SheafOfModules.GradedAlgebra.{w, w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) :=
  pushforwardGradedAlgebraFunctor f

/-- The adjunction `f^* ⊣ f_*` of sheaves of graded algebras, if the units and counits for modules
are homomorphisms of graded algebras. -/
noncomputable def adjunctionOfGradedUnitCounit
    (gradedUnit : ∀ B : SheafOfModules.GradedAlgebra.{w, w}
        (DCAG.SheafOfModules.Tensor.ringSheaf Y.O),
      B ⟶ (pushFunctor f).obj ((pullFunctor f).obj B))
    (gradedCounit : ∀ A : SheafOfModules.GradedAlgebra.{w, w}
        (DCAG.SheafOfModules.Tensor.ringSheaf X.O),
      (pullFunctor f).obj ((pushFunctor f).obj A) ⟶ A)
    (gradedUnit_app : ∀ B n, (gradedUnit B).app n =
      f.pullbackAdjPushforwardModulesViaComparison.unit.app (B.piece n))
    (gradedCounit_app : ∀ A n, (gradedCounit A).app n =
      f.pullbackAdjPushforwardModulesViaComparison.counit.app (A.piece n)) :
    Σ G : SheafOfModules.GradedAlgebra.{w, w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) ⥤
        SheafOfModules.GradedAlgebra.{w, w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O),
      { _adj : (gradedAlgebraPullbackSpecification f.toRingedToposModulesHom).1 ⊣ G //
        ∀ A, G.obj A = pushforwardGradedAlgebra f A } :=
  ⟨pushFunctor f,
    { unit :=
        { app := gradedUnit
          naturality := fun B B' g ↦ by
            refine SheafOfModules.GradedAlgebra.Hom.ext fun n ↦ ?_
            refine Eq.trans (congrArg (fun k ↦ g.app n ≫ k) (gradedUnit_app B' n)) ?_
            refine Eq.trans ?_ (congrArg (fun k ↦ k ≫
              f.pushforwardModules.map ((f.toRingedToposModulesHom.pullbackModules).map (g.app n)))
              (gradedUnit_app B n)).symm
            exact f.pullbackAdjPushforwardModulesViaComparison.unit.naturality (g.app n) }
      counit :=
        { app := gradedCounit
          naturality := fun A A' g ↦ by
            refine SheafOfModules.GradedAlgebra.Hom.ext fun n ↦ ?_
            refine Eq.trans (congrArg (fun k ↦ (f.toRingedToposModulesHom.pullbackModules).map
                (f.pushforwardModules.map (g.app n)) ≫ k)
              (gradedCounit_app A' n)) ?_
            refine Eq.trans ?_
              (congrArg (fun k ↦ k ≫ g.app n) (gradedCounit_app A n)).symm
            exact f.pullbackAdjPushforwardModulesViaComparison.counit.naturality (g.app n) }
      left_triangle_components := fun B ↦ by
        refine SheafOfModules.GradedAlgebra.Hom.ext fun n ↦ ?_
        refine Eq.trans
          (congrArg₂ (fun a b ↦ (f.toRingedToposModulesHom.pullbackModules).map a ≫ b)
          (gradedUnit_app B n)
          (gradedCounit_app ((pullFunctor f).obj B) n)) ?_
        exact f.pullbackAdjPushforwardModulesViaComparison.left_triangle_components (B.piece n)
      right_triangle_components := fun A ↦ by
        refine SheafOfModules.GradedAlgebra.Hom.ext fun n ↦ ?_
        refine Eq.trans (congrArg₂ (fun a b ↦ a ≫ f.pushforwardModules.map b)
          (gradedUnit_app ((pushFunctor f).obj A) n) (gradedCounit_app A n)) ?_
        exact f.pullbackAdjPushforwardModulesViaComparison.right_triangle_components (A.piece n) },
    fun _ ↦ rfl⟩

end Adjunction

end DCAG.Sheaves.GradedAlgebraEssentiallySmall
