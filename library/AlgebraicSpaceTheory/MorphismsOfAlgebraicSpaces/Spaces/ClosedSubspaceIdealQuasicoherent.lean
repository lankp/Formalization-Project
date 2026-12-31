/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ClosedSubspaceIdealQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRingedToposHom
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.Topology.Sheaves.Abelian
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.IdealSheafDataFromCartesian
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealCartesian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CartesianRelations

/-!
# The ideal sheaf of a closed subspace is quasi-coherent

## Main results

* `AlgebraicGeometry.Space.isCartesianOnAffineCharts_submodule_unit_of_surjective`: an ideal sheaf
  of `𝒪_X` is cartesian on affine charts if its sections over an affine chart generate those over a
  smaller one.
* `AlgebraicGeometry.Space.isQuasicoherentOnSite_definingIdealSheaf`: the ideal sheaf of a closed
  subspace is quasi-coherent.
* `AlgebraicGeometry.Space.exists_definingIdealSheaf_eq_of_isCartesianOnAffineCharts`: an ideal
  sheaf of `𝒪_X` which is cartesian on affine charts is the ideal sheaf of a closed subspace.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03MB](https://stacks.math.columbia.edu/tag/03MB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u m

namespace AlgebraicGeometry.Space

section Submodule

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : IsAlgebraicSpace B S hS F}

/-- Let `G ⟶ G'` be injective on the sections over `U` and `V ⟶ U` a morphism of charts along which
`𝒪_F(U) → 𝒪_F(V)` is flat. If `𝒪_F(V) ⊗ G'(U) ⟶ G'(V)` is bijective, then `𝒪_F(V) ⊗ G(U) ⟶ G(V)` is
injective. -/
theorem injective_sectionsBaseChange_of_injective_app
    {G G' : Modules.{u, m} B S hS F hF} (φ : G ⟶ G')
    {U V : SmallEtale B S hS F} (f : V ⟶ U)
    (hflat : RingHom.Flat (chartRestrict (hF := hF) f))
    (hφ : Function.Injective (φ.val.app (op U)))
    (hG' : Function.Bijective (sectionsBaseChange G' f)) :
    Function.Injective (sectionsBaseChange G f) := by
  let _ := chartAlgebra (hF := hF) f
  have _ : Module.Flat (chartRing B S hS F hF U) (chartRing B S hS F hF V) := hflat
  intro z w h
  have h1 : LinearMap.lTensor (chartRing B S hS F hF V) (φ.val.app (op U)).hom z =
      LinearMap.lTensor (chartRing B S hS F hF V) (φ.val.app (op U)).hom w :=
    hG'.1 (by rw [← app_sectionsBaseChange φ f z, ← app_sectionsBaseChange φ f w, h])
  exact Module.Flat.lTensor_preserves_injective_linearMap _ hφ h1

end Submodule

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `I` be an ideal sheaf of `𝒪_X` and `V ⟶ U` a morphism of affine étale charts. The map
`𝒪_X(V) ⊗ I(U) ⟶ I(V)` is injective. -/
theorem injective_sectionsBaseChange_submodule_unit (X : AlgebraicSpaces B S hS)
    (I : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)
    {U V : SmallEtale B S hS X.1} (f : V ⟶ U)
    (hU : IsAffine ((SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS).obj U))
    (hV : IsAffine ((SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS).obj V)) :
    Function.Injective (sectionsBaseChange I.toSheafOfModules f) :=
  injective_sectionsBaseChange_of_injective_app I.ι f
    (flat_chartRestrict_of_isAffine f hU hV)
    (fun _ _ hab ↦ Subtype.val_injective hab)
    (bijective_sectionsBaseChange_unit (hF := X.2) f)

/-- An ideal sheaf `I` of `𝒪_X` is cartesian on affine charts if `𝒪_X(V) ⊗ I(U) ⟶ I(V)` is
surjective for every morphism `V ⟶ U` of affine étale charts. -/
theorem isCartesianOnAffineCharts_submodule_unit_of_surjective (X : AlgebraicSpaces B S hS)
    (I : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)
    (hsurj : ∀ U V : SmallEtale B S hS X.1,
      IsAffine ((SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS).obj U) →
        IsAffine ((SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS).obj V) →
          ∀ f : V ⟶ U, Function.Surjective (sectionsBaseChange I.toSheafOfModules f)) :
    IsCartesianOnAffineCharts I.toSheafOfModules := fun U V hU hV f ↦
  ⟨injective_sectionsBaseChange_submodule_unit B S hS X I f hU hV, hsurj U V hU hV f⟩

/-- **Stacks 03MB.** The ideal sheaf of a closed subspace is quasi-coherent. -/
theorem isQuasicoherentOnSite_definingIdealSheaf (X : AlgebraicSpaces B S hS)
    (Z : ClosedSubspaces B S hS X.1) :
    (definingIdealSheaf B S hS X Z).toSheafOfModules.IsQuasicoherentOnSite :=
  isQuasicoherentOnSite_of_isCartesianOnAffineCharts _
    (definingIdealSheaf_isCartesianOnAffineCharts B S hS X Z)

/-- **Stacks 03MB**, surjectivity. An ideal sheaf of `𝒪_X` which is cartesian on affine charts is
the ideal sheaf of a closed subspace. -/
theorem exists_definingIdealSheaf_eq_of_isCartesianOnAffineCharts (X : AlgebraicSpaces B S hS)
    (I : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)
    (hI : IsCartesianOnAffineCharts I.toSheafOfModules) :
    ∃ Z : ClosedSubspaces B S hS X.1, definingIdealSheaf B S hS X Z = I := by
  obtain ⟨U, φ, hs, he⟩ := X.2.exists_atlas
  obtain ⟨J, hinv, hmatch⟩ :=
    exists_idealSheafData_of_isCartesianOnAffineCharts B S hS X hs he I hI
  exact exists_definingIdealSheaf_eq_of_isInvariantSubscheme B S hS X hs he J hinv I hmatch

end AlgebraicGeometry.Space

end
