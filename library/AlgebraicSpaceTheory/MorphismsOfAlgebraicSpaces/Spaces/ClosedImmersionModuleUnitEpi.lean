/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ClosedImmersionModuleUnitEpi.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, statements and docstrings
revised.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.EpiImageSubsheaf
public import Preliminaries.SheavesOfModules.ClosedImmersion.Defs
public import Preliminaries.SheavesOfModules.ClosedPushforward.Basic
public import Preliminaries.SheavesOnSpaces.Functors.Module.PullbackComp
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModuleFunctors
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionModulePushforward
public import Preliminaries.SheavesOnSpaces.RingedSpace.Thickening

/-!
# The unit of pullback and direct image along a closed immersion is surjective

Let $i \colon Z \to X$ be a closed immersion of algebraic spaces with ideal `I`.

## Main results

* `AlgebraicGeometry.Space.annihilatedByKerIdeal_of_mono`: a submodule of a module annihilated by
  `I` is annihilated by `I`.
* `AlgebraicGeometry.Space.epi_modulePullbackAdjunction_unit_of_essImage_of_annihilated`: if every
  module annihilated by `I` is a direct image along `i`, then the unit from `G` to $i_*i^*G$ is an
  epimorphism for every module `G`.

## References

* [Stacks Project, Tag 04CJ](https://stacks.math.columbia.edu/tag/04CJ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {Z X : AlgebraicSpaces B S hS}

/-- If a module is annihilated by the kernel of the structure map of `i`, then so is every module
with a monomorphism to it. -/
theorem annihilatedByKerIdeal_of_mono (i : Z ⟶ X)
    {M N : Modules.{u, u} B S hS X.1 X.2} (φ : M ⟶ N) [Mono φ]
    (hN : AnnihilatedByKerIdeal B S hS i N) : AnnihilatedByKerIdeal B S hS i M := by
  intro U a ha m
  have hinj : Function.Injective (φ.val.app U) :=
    PresheafOfModules.injective_of_mono ((SheafOfModules.forget _).map φ) U
  exact hinj (((φ.val.app U).hom.map_smul a m).trans
    ((hN U a ha (φ.val.app U m)).trans (map_zero _).symm))

/-- For a closed immersion `i`, the unit at a module is an epimorphism if its image is a direct
image along `i`. -/
theorem epi_modulePullbackAdjunction_unit_of_essImage_image (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) (G : Modules.{u, u} B S hS X.1 X.2)
    (h : (modulePushforward B S hS i).essImage
      (Abelian.image ((modulePullbackAdjunction B S hS i).unit.app G))) :
    Epi ((modulePullbackAdjunction B S hS i).unit.app G) :=
  have := (fullyFaithfulModulePushforward B S hS i hi).full
  have := (fullyFaithfulModulePushforward B S hS i hi).faithful
  RingedSpaceThickening.epi_unit_app_of_isIso_unit_app_image (modulePullbackAdjunction B S hS i) G
    ((modulePullbackAdjunction B S hS i).isIso_unit_app_iff_mem_essImage.2 h)

/-- For a closed immersion `i` with ideal `I`, if every module annihilated by `I` is a direct image
along `i`, then the unit is an epimorphism at every module. -/
theorem epi_modulePullbackAdjunction_unit_of_essImage_of_annihilated (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom)
    (hess : ∀ M : Modules.{u, u} B S hS X.1 X.2, AnnihilatedByKerIdeal B S hS i M →
      (modulePushforward B S hS i).essImage M)
    (G : Modules.{u, u} B S hS X.1 X.2) :
    Epi ((modulePullbackAdjunction B S hS i).unit.app G) :=
  epi_modulePullbackAdjunction_unit_of_essImage_image B S hS i hi G
    (hess _ (annihilatedByKerIdeal_of_mono B S hS i
      (Abelian.image.ι ((modulePullbackAdjunction B S hS i).unit.app G))
      (annihilatedByKerIdeal_modulePushforward B S hS i
        ((modulePullback B S hS i).obj G))))

end AlgebraicGeometry.Space

end
