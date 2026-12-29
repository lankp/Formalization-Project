/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Properness/ProperMorphismSupport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.Deformations.DerivedExistenceHypotheses
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Perfect.ProperModuleSupport
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperClosedImmersion
public import Preliminaries.Tags.StacksAttribute

/-!
# Supports along a proper morphism of algebraic spaces

Let `f : X ⟶ Y` be a proper morphism of algebraic spaces over a scheme `S`. Every closed
subspace `Z ⊆ X` is then proper over `Y`, and every closed subset of `|X|` is proper over `Y` in
the sense of Stacks 0CZD. Hence every finite type `𝒪_X`-module has support proper over `Y`, and
the scheme-theoretic support of a finite type quasi-coherent `𝒪_X`-module (Stacks 07U0, 07U1) is
proper over `Y`.

## Main results

* `AlgebraicGeometry.Space.hasProperSupport_of_isProper`: an abelian sheaf on the small étale
  site of `X` with closed support has support proper over `Y` when `f` is proper.
* `AlgebraicGeometry.Space.hasProperSupport_toSheaf_of_isProper`: a finite type `𝒪_X`-module
  has support proper over `Y` when `f` is proper.

## References

* [Stacks Project, Tag 07TZ](https://stacks.math.columbia.edu/tag/07TZ)
* [Stacks Project, Tag 07U0](https://stacks.math.columbia.edu/tag/07U0)
* [Stacks Project, Tag 0CZD](https://stacks.math.columbia.edu/tag/0CZD)
* [Stacks Project, Tag 0CZI](https://stacks.math.columbia.edu/tag/0CZI)
* [Stacks Project, Tag 04XZ](https://stacks.math.columbia.edu/tag/04XZ)
* [Stacks Project, Tag 04XY](https://stacks.math.columbia.edu/tag/04XY)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u v m

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section Presheaves

variable {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- If `f : X ⟶ Y` is proper, then an abelian sheaf on the small étale site of `X` with closed
support has support proper over `Y`. -/
theorem hasProperSupport_of_isProper (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) (hf : IsLocallyOfFiniteType B S hS f)
    (hproper : IsProper B S hS f)
    (F : Sheaf (SmallEtale.topology B S hS X) AddCommGrpCat.{v})
    (hF : IsClosed (supportOfSheaf B S hS X F)) :
    HasProperSupport B S hS hX hY f hf F :=
  ⟨hF, isProperOver_of_isProper B S hS hX hY f hf hproper _ hF⟩

/-- If `f : X ⟶ Y` is proper, then a finite type `𝒪_X`-module has support proper over `Y`. -/
theorem hasProperSupport_toSheaf_of_isProper (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) (hf : IsLocallyOfFiniteType B S hS f)
    (hproper : IsProper B S hS f) (F : Modules.{u, m} B S hS X hX)
    [SheafOfModules.IsFiniteTypeOnSite F] :
    HasProperSupport B S hS hX hY f hf ((SheafOfModules.toSheaf _).obj F) :=
  hasProperSupport_of_isProper B S hS hX hY f hf hproper _
    (isClosed_supportOfSheaf_of_isFiniteTypeOnSite B S hS X hX F)

end Presheaves

end AlgebraicGeometry.Space

end
