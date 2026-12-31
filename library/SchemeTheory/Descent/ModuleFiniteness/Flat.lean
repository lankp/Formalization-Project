/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/ModuleFiniteness/Flat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.ReduceModChar
public import Preliminaries.Categories.Abelian.Projective.ResolutionLift
public import Preliminaries.SheavesOfModules.TensorExactness
public import Preliminaries.SheavesOnSpaces.Functors.Module.SemilinearStalk
public import Preliminaries.SheavesOnSpaces.Sheafify.ModuleStalkTensor
public import Preliminaries.SheavesOnSpaces.Skyscraper.Modules
public import Std.Tactic.BVDecide.Normalize.Prop
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Preliminaries.SheavesOfModules.Flat.Stalk
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackStalkAdjunction

/-!
# Flatness of modules descends along fpqc coverings

`AlgebraicGeometry.isFlat_of_pullback_fpqc`: a quasi-coherent module is flat if its pullbacks to the
members of an fpqc covering are flat.

## Implementation notes

The pullback is `RingedSpaceModuleAdjunction.modulePullback`, for modules on ringed spaces; flatness
is `AlgebraicGeometry.SheafOfModules.IsFlat`, exactness of the tensor product.

## References

* [Stacks Project, Tag 05B1](https://stacks.math.columbia.edu/tag/05B1)
-/

@[expose] public section

noncomputable section

open CategoryTheory RingedSpaceModuleAdjunction

universe u v

namespace AlgebraicGeometry

/-- The maps on stalks of a flat morphism of schemes are faithfully flat. -/
@[ega "0 6.7.8" "partial"]
private lemma faithfullyFlat_stalkMap {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] (x : X) :
    letI : Algebra (Y.presheaf.stalk (f.base x)) (X.presheaf.stalk x) :=
      (f.stalkMap x).hom.toAlgebra
    Module.FaithfullyFlat (Y.presheaf.stalk (f.base x)) (X.presheaf.stalk x) := by
  let : Algebra (Y.presheaf.stalk (f.base x)) (X.presheaf.stalk x) :=
    (f.stalkMap x).hom.toAlgebra
  have : Module.Flat (Y.presheaf.stalk (f.base x)) (X.presheaf.stalk x) :=
    Flat.stalkMap f x
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (f.base x)) (X.presheaf.stalk x)) := by
    rw [RingHom.algebraMap_toAlgebra]
    infer_instance
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom

/-- If the pullback of a sheaf of modules `F` along a flat morphism `f` is flat, then the
stalks of `F` at the points of the image of `f` are flat. -/
private lemma flat_stalk_of_isFlat_modulePullback {X S : Scheme.{u}} (f : X ⟶ S) [Flat f]
    (F : SheafOfModules.{u} (structureSheafRing S.toRingedSpace))
    (hF : SheafOfModules.IsFlat.{u, u, u, u} (O := X.toRingedSpace.sheaf)
      ((modulePullback f.toLRSHom.toShHom).obj F)) (y : X) :
    let A := TopCat.Presheaf.stalk (C := CommRingCat.{u}) S.toRingedSpace.sheaf.obj (f.base y)
    let M := TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) F.val.presheaf (f.base y)
    let : Module A M := inferInstanceAs (Module A
      (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (X := S.toRingedSpace.carrier)
        ((id F.val : PresheafOfModules.{u}
          (S.toRingedSpace.sheaf.obj ⋙ forget₂ CommRingCat.{u} RingCat.{u})).presheaf) (f.base y)))
    Module.Flat A M := by
  intro A M _
  let α := f.stalkMap y
  let : Algebra A (TopCat.Presheaf.stalk (C := CommRingCat.{u})
    X.toRingedSpace.sheaf.obj y) := α.hom.toAlgebra
  let B := TopCat.Presheaf.stalk (C := CommRingCat.{u}) X.toRingedSpace.sheaf.obj y
  let N := TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
    ((modulePullback f.toLRSHom.toShHom).obj F).val.presheaf y
  let F' := (modulePullback f.toLRSHom.toShHom).obj F
  let : Module B N := inferInstanceAs (Module B
    (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (X := X.toRingedSpace.carrier)
      ((id F'.val : PresheafOfModules.{u}
        (X.toRingedSpace.sheaf.obj ⋙ forget₂ CommRingCat.{u} RingCat.{u})).presheaf) y))
  have : Module.FaithfullyFlat A B := faithfullyFlat_stalkMap f y
  have : Module.Flat B N :=
    (SheafOfModules.isFlat_iff_stalk_flat (X := X.toRingedSpace.carrier)
      (O := X.toRingedSpace.sheaf) F').mp hF y
  obtain ⟨e₀, _⟩ := exists_modulePullbackStalkLinearEquiv f.toLRSHom.toShHom F y
  -- Typed over `B` so that the structure sheaf is not unfolded below.
  let e : N ≃ₗ[B] TensorProduct A B M := e₀
  have : Module.Flat B (TensorProduct A B M) := Module.Flat.of_linearEquiv e.symm
  exact Module.Flat.of_flat_tensorProduct (R := A) (M := M) (S := B)

/-- A sheaf of modules is flat if its pullbacks to the members of an fpqc covering are flat. -/
@[stacks 05B1]
lemma isFlat_of_pullback_fpqc {S : Scheme.{u}} {I : Type v}
    {X : I → Scheme.{u}} (f : ∀ i, X i ⟶ S)
    (hfpqc : Presieve.ofArrows X f ∈ Scheme.fpqcPrecoverage S)
    (F : SheafOfModules.{u} (structureSheafRing S.toRingedSpace))
    (hF : ∀ i, SheafOfModules.IsFlat.{u, u, u, u} (O := (X i).toRingedSpace.sheaf)
      ((modulePullback (f i).toLRSHom.toShHom).obj F)) :
      SheafOfModules.IsFlat.{u, u, u, u} (O := S.toRingedSpace.sheaf) F := by
  apply (SheafOfModules.isFlat_iff_stalk_flat (X := S.toRingedSpace.carrier)
    (O := S.toRingedSpace.sheaf) F).2
  intro x
  have hflatcov' :=
    (Scheme.ofArrows_mem_precoverage_iff (P := (@Flat : MorphismProperty Scheme.{u}))).mp
      (show Presieve.ofArrows X f ∈
          Scheme.precoverage (@Flat : MorphismProperty Scheme.{u}) S from by
        change Presieve.ofArrows X f ∈
          Scheme.propQCPrecoverage (@Flat : MorphismProperty Scheme.{u}) S at hfpqc
        exact hfpqc.2)
  obtain ⟨i, y, hy⟩ := hflatcov'.1 x
  have hy' : (f i) y = x := by simpa only [Scheme.forget_map'] using hy
  subst x
  have : Flat (f i) := hflatcov'.2 i
  exact flat_stalk_of_isFlat_modulePullback (f i) F (hF i) y

end AlgebraicGeometry
