/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/StalkFiniteType/FinitePresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Preliminaries.CommutativeAlgebra.Flat.FlatStalkFinitePresentation
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationPullback
public import Preliminaries.SheavesOnSpaces.Category.ModuleCat.Sheaf.PullbackStalkColimit
public import Preliminaries.SheavesOnSpaces.RingedSpace.StalkFinitePresentation
public import SchemeTheory.PropertiesOfSchemes.Stalk

/-!
# The stalks of a sheaf of modules of finite presentation on a scheme

## Main results

* `DCAG.StalkFiniteType.isFinitePresentation_pullback`: the pullback of a sheaf of modules of
  finite presentation is of finite presentation.
* `DCAG.StalkFiniteType.finitePresentation_stalk`: its stalks are finitely presented modules.
* `DCAG.StalkFiniteType.finitePresentation_stalk_of_flat`: if `g : X ⟶ Y` is flat and `(g^*F)_x`
  is finitely presented, then so is `F_{g(x)}`.

## References

* [Stacks Project, Tag 0098](https://stacks.math.columbia.edu/tag/0098)
* [Stacks Project, Tag 01BQ](https://stacks.math.columbia.edu/tag/01BQ)
* [Stacks Project, Tag 03C4](https://stacks.math.columbia.edu/tag/03C4)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry DCAG.ModuleSkyscraper

universe u

namespace DCAG.StalkFiniteType

/-- The pullback of a sheaf of modules of finite presentation along a morphism of schemes is of
finite presentation. -/
theorem isFinitePresentation_pullback {X Y : Scheme.{u}} (g : X ⟶ Y) (F : Y.Modules)
    [F.IsFinitePresentation] : ((Scheme.Modules.pullback g).obj F).IsFinitePresentation :=
  @DCAG.SheafOfModules.modulePullback_isFinitePresentation.{u} X.toRingedSpace Y.toRingedSpace
    g.toLRSHom.toShHom F ‹F.IsFinitePresentation›

section Descent

variable {X Y : Scheme.{u}} (g : X ⟶ Y) [Flat g] (F : Y.Modules) (x : X)

/-- For a flat morphism of schemes `g : X ⟶ Y`, the map `𝒪_{Y,g(x)} → 𝒪_{X,x}` is flat and local,
and `(g^*F)_x ≅ 𝒪_{X,x} ⊗ F_{g(x)}`. -/
private theorem flat_isLocalHom_nonempty_equiv_stalkMap :
    letI : Algebra (ToType (Y.presheaf.stalk (g x))) (ToType (X.presheaf.stalk x)) :=
      (g.stalkMap x).hom.toAlgebra
    Module.Flat (ToType (Y.presheaf.stalk (g x))) (ToType (X.presheaf.stalk x)) ∧
    IsLocalHom (algebraMap (ToType (Y.presheaf.stalk (g x))) (ToType (X.presheaf.stalk x))) ∧
    Nonempty (TensorProduct (ToType (Y.presheaf.stalk (g x))) (ToType (X.presheaf.stalk x))
        (ToType (TopCat.Presheaf.stalk F.val.presheaf (g x)))
      ≃ₗ[ToType (X.presheaf.stalk x)]
        ToType (TopCat.Presheaf.stalk ((Scheme.Modules.pullback g).obj F).val.presheaf x)) :=
  let _ : Algebra (ToType (Y.presheaf.stalk (g x))) (ToType (X.presheaf.stalk x)) :=
    (g.stalkMap x).hom.toAlgebra
  ⟨RingHom.flat_algebraMap_iff.mp (Flat.stalkMap g x), g.toLRSHom.prop x,
    ⟨pullbackStalkLinearEquiv g x F⟩⟩

/-- Let `g : X ⟶ Y` be a flat morphism of schemes. If `(g^*F)_x` is a finitely presented
`𝒪_{X,x}`-module, then `F_{g(x)}` is a finitely presented `𝒪_{Y,g(x)}`-module. -/
theorem finitePresentation_stalk_of_flat
    (h : Module.FinitePresentation (ToType (X.presheaf.stalk x))
      (ToType (TopCat.Presheaf.stalk ((Scheme.Modules.pullback g).obj F).val.presheaf x))) :
    Module.FinitePresentation (ToType (Y.presheaf.stalk (g x)))
      (ToType (TopCat.Presheaf.stalk F.val.presheaf (g x))) := by
  let _ : Algebra (ToType (Y.presheaf.stalk (g x))) (ToType (X.presheaf.stalk x)) :=
    (g.stalkMap x).hom.toAlgebra
  obtain ⟨_, _, ⟨e⟩⟩ := flat_isLocalHom_nonempty_equiv_stalkMap g F x
  have := Module.FinitePresentation.of_equiv e.symm
  exact Module.FinitePresentation.of_tensorProduct_of_flat_of_isLocalHom
    (T := ToType (X.presheaf.stalk x))

end Descent

/-- If a sheaf of modules `M` on a scheme is of finite presentation, then `M_x` is a finitely
presented `𝒪_{X,x}`-module. -/
theorem finitePresentation_stalk {X : Scheme.{u}} (M : X.Modules) [M.IsFinitePresentation]
    (x : X) :
    Module.FinitePresentation (ToType (X.presheaf.stalk x))
      (ToType (TopCat.Presheaf.stalk M.val.presheaf x)) :=
  have : SheafOfModules.IsFinitePresentation (R := structureSheafRing X.toRingedSpace) M := ‹_›
  DCAG.SheafOfModules.finitePresentation_stalk (Y := X.toRingedSpace) M x

end DCAG.StalkFiniteType
