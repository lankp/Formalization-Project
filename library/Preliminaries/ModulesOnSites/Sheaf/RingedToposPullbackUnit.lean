/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingedToposPullbackUnit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModules
public import Preliminaries.ModulesOnSites.Sheaf.ToposTerminalSections

/-!
# The pullback of the structure sheaf

Let `f : (Sh(C), O_C) ⟶ (Sh(D), O_D)` be a morphism of ringed topoi.

## Main definitions

* `DCAG.Sheaves.RingedToposModules.pullbackModulesObjUnitIso`: the isomorphism `f^*O_D ≅ O_C`.
-/

@[expose] public section

open CategoryTheory Limits Opposite CategoryTheory.Sheaf AlgebraicGeometry

universe w w' v u v' u'

namespace CategoryTheory.Functor.CorepresentableBy

/-- The comparison morphism of two corepresenting objects, characterised. -/
@[ega "0 8.1.11" "partial"]
theorem uniqueUpToIso_hom_comp {C : Type u} [Category.{v} C] {F : C ⥤ Type v} {Y Y' : C}
    (e : F.CorepresentableBy Y) (e' : F.CorepresentableBy Y') {Z : C} (q : Y' ⟶ Z) :
    (e.uniqueUpToIso e').hom ≫ q = e.homEquiv.symm (e'.homEquiv q) := by
  rw [Functor.CorepresentableBy.uniqueUpToIso_hom]
  exact congrArg
    (fun α : coyoneda.obj (op Y') ⟶ coyoneda.obj (op Y) =>
      ConcreteCategory.hom (α.app Z) q)
    (Coyoneda.fullyFaithful.map_preimage _)

end CategoryTheory.Functor.CorepresentableBy

namespace DCAG.Sheaves.RingedToposModules

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]

omit [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- The morphisms `O_D ⟶ f_*N` are the global sections of `N`. -/
noncomputable def pushforwardModulesUnitHomEquiv (f : RingedToposHom X Y)
    (N : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :
    (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) ⟶
        (pushforwardModules f).obj N) ≃
      (⊤_ (Sheaf X.J (Type w)) ⟶
        moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O) N) :=
  (unitTerminalHomEquiv (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)
      ((pushforwardModules f).obj N)).trans
    (f.toToposHom.pushforwardTerminalHomEquiv
      (moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O) N))

omit [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- `pushforwardModulesUnitHomEquiv` is natural in the sheaf of modules. -/
lemma pushforwardModulesUnitHomEquiv_comp (f : RingedToposHom X Y)
    {N N' : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)} (q : N ⟶ N')
    (b : SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) ⟶
      (pushforwardModules f).obj N) :
    pushforwardModulesUnitHomEquiv f N' (b ≫ (pushforwardModules f).map q) =
      pushforwardModulesUnitHomEquiv f N b ≫
        (moduleSheafFunctor (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).map q :=
  (congrArg (f.toToposHom.pushforwardTerminalHomEquiv
        (moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O) N'))
      (unitTerminalHomEquiv_comp (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) b
        ((pushforwardModules f).map q))).trans
    (MorphismOfTopoi.pushforwardTerminalHomEquiv_comp f.toToposHom
      ((moduleSheafFunctor (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).map q)
      (unitTerminalHomEquiv (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)
        ((pushforwardModules f).obj N) b))

/-- The pullback of the structure sheaf of the target corepresents the global sections functor. -/
noncomputable def pullbackModulesObjUnitCorepresentableBy (f : RingedToposHom X Y) :
    (coyoneda.obj
        (op (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))).CorepresentableBy
      ((f.pullbackModules).obj
        (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))) where
  homEquiv {N} := ((pullbackAdjPushforwardModules f).homEquiv _ N).trans
    ((pushforwardModulesUnitHomEquiv f N).trans
      (unitTerminalHomEquiv (DCAG.SheafOfModules.Tensor.ringSheaf X.O) N).symm)
  homEquiv_comp {N N'} q h :=
    (congrArg (fun t ↦ (unitTerminalHomEquiv (DCAG.SheafOfModules.Tensor.ringSheaf X.O) N').symm
        (pushforwardModulesUnitHomEquiv f N' t))
      ((pullbackAdjPushforwardModules f).homEquiv_naturality_right h q)).trans
      ((congrArg (unitTerminalHomEquiv (DCAG.SheafOfModules.Tensor.ringSheaf X.O) N').symm
          (pushforwardModulesUnitHomEquiv_comp f q
            ((pullbackAdjPushforwardModules f).homEquiv _ N h))).trans
        (unitTerminalHomEquiv_symm_comp (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
          (pushforwardModulesUnitHomEquiv f N
            ((pullbackAdjPushforwardModules f).homEquiv _ N h)) q))

/-- The pullback of the structure sheaf is the structure sheaf: `f^*O_D ≅ O_C`. -/
noncomputable def pullbackModulesObjUnitIso (f : RingedToposHom X Y) :
    SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O) ≅
      (f.pullbackModules).obj (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) :=
  Functor.CorepresentableBy.uniqueUpToIso
    (Functor.CorepresentableBy.coyoneda
      (op (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O))))
    (pullbackModulesObjUnitCorepresentableBy f)

/-- The composition of `O_C ⟶ f^*O_D` with a morphism out of `f^*O_D` is the morphism of the same
global section. -/
theorem pullbackModulesObjUnitIso_hom_comp (f : RingedToposHom X Y)
    (N : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    (q : f.pullbackModules.obj
        (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) ⟶ N) :
    (pullbackModulesObjUnitIso f).hom ≫ q
      = (pullbackModulesObjUnitCorepresentableBy f).homEquiv q :=
  Functor.CorepresentableBy.uniqueUpToIso_hom_comp _ _ q

end DCAG.Sheaves.RingedToposModules

end
