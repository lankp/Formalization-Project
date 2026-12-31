/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasicoherentCokernelsUnconditional.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Preliminaries.Categories.Functor.Bifunctor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsOnSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAffinePresentationSurjectivity
public import Preliminaries.ModulesOnSites.Sheaf.CokernelFinitePresentation
public import SchemeTheory.Descent.SectionUniverseLiftColimits

/-!
# Cokernels of quasi-coherent modules

## Main results

* `AlgebraicGeometry.Space.hasGlobalPresentation_cokernel_over_of_isAffineChart`: the cokernel of `M
  ⟶ N` has a global presentation on an affine chart where `M` and `N` have.
* `AlgebraicGeometry.Space.isQuasicoherentOnSite_cokernel`: the cokernel of a morphism of
  quasi-coherent modules on an algebraic space is quasi-coherent.
* `AlgebraicGeometry.Space.isClosedUnderCokernels_quasicoherentSheaves`: the quasi-coherent modules
  on an algebraic space are closed under cokernels.

## References

* [Stacks Project, Tag 03M1](https://stacks.math.columbia.edu/tag/03M1)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- If `g ≫ h = 0`, then `G.map g ≫ G.map h = 0`. -/
private theorem map_comp_eq_zero {C D : Type*} [Category C] [Category D] [HasZeroMorphisms C]
    [HasZeroMorphisms D] (G : C ⥤ D) [G.PreservesZeroMorphisms] {X Y Z : C} {g : X ⟶ Y}
    {h : Y ⟶ Z} (w : g ≫ h = 0) : G.map g ≫ G.map h = 0 := by
  rw [← G.map_comp, w, G.map_zero]

/-- The restriction to a chart of a cokernel, with the universe raised, is a cokernel. -/
private theorem exists_isColimit_uliftForPresentation_over_cokernel
    {M N : Modules.{u, u} B S hS F hF} (f : M ⟶ N) (V : (smallEtaleRingedSite B S hS F hF).C) :
    let R := DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O
    let E := SheafOfModules.overFunctor.{u} R V
    let L := SheafOfModules.uliftForPresentationFunctor.{u + 1, u, u, u, u + 1} (R := R.over V)
    ∃ h : L.map (E.map f) ≫ L.map (E.map (cokernel.π f)) = 0,
      Nonempty (IsColimit (CokernelCofork.ofπ (L.map (E.map (cokernel.π f))) h)) := by
  intro R E L
  have : E.PreservesZeroMorphisms := ⟨fun _ _ ↦ rfl⟩
  have : ∀ U : (smallEtaleRingedSite B S hS F hF).C,
      HasSheafify ((smallEtaleRingedSite B S hS F hF).J.over U) AddCommGrpCat.{u} := by
    change ∀ U : SmallEtale B S hS F,
      HasSheafify ((SmallEtale.topology B S hS F).over U) AddCommGrpCat.{u}
    infer_instance
  have := GrothendieckTopology.hasSheafify_addCommGrpCat.{u + 1, u, u + 1}
    ((smallEtaleRingedSite B S hS F hF).J.over V)
  have := SheafOfModules.wEqualsLocallyBijective_addCommGrpCat.{u + 1, u + 1, u}
    ((smallEtaleRingedSite B S hS F hF).J.over V)
  have : PreservesFiniteColimits E :=
    DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteColimits V
  have : PreservesFiniteColimits L :=
    SheafOfModules.preservesFiniteColimits_uliftForPresentationFunctor.{u + 1, u, u, u, u + 1}
  have hE := map_comp_eq_zero E (cokernel.condition f)
  exact ⟨map_comp_eq_zero L hE, ⟨isColimitCoforkMapOfIsColimit' L hE
    (isColimitCoforkMapOfIsColimit' E (cokernel.condition f) (cokernelIsCokernel f))⟩⟩

/-- The cokernel of `M ⟶ N` has a global presentation on an affine chart where `M` and `N` have. -/
theorem hasGlobalPresentation_cokernel_over_of_isAffineChart
    {M N : Modules.{u, u} B S hS F hF} (f : M ⟶ N)
    (V : (smallEtaleRingedSite B S hS F hF).C) (hV : IsAffineChart B S hS F V)
    (hM : (M.over V).HasGlobalPresentation) (hN : (N.over V).HasGlobalPresentation) :
    ((cokernel f).over V).HasGlobalPresentation := by
  classical
  obtain ⟨I, K, P, Q, ι, κ, ⟨hP⟩, ⟨hQ⟩, a, b, hab, ⟨hb⟩⟩ := hN
  obtain ⟨I', F', ν, ⟨hF'⟩, p, hp⟩ := hM.exists_epi_of_isColimit_cofan
  have hsheaf : HasSheafify ((smallEtaleRingedSite B S hS F hF).J.over V)
      AddCommGrpCat.{u + 1} :=
    GrothendieckTopology.hasSheafify_addCommGrpCat.{u + 1, u, u + 1}
      ((smallEtaleRingedSite B S hS F hF).J.over V)
  have hwloc : ((smallEtaleRingedSite B S hS F hF).J.over V).WEqualsLocallyBijective
      AddCommGrpCat.{u + 1} :=
    AlgebraicGeometry.SheafOfModules.wEqualsLocallyBijective_addCommGrpCat.{u + 1, u + 1, u}
      ((smallEtaleRingedSite B S hS F hF).J.over V)
  have hab' : a.val ≫ b.val = 0 := by
    rw [show a.val ≫ b.val = (a ≫ b).val from rfl, hab]; rfl
  have hbepi : Epi b := Cofork.IsColimit.epi hb
  have hsurj := SmallEtale.surjective_val_app_of_isColimit_of_isAffineOver
    B S hS F hF κ ι hQ hP a b hab' hab hb (Over.mk (𝟙 V)) hV
  obtain ⟨h, ⟨hc⟩⟩ := exists_isColimit_uliftForPresentation_over_cokernel B S hS F hF f V
  exact SheafOfModules.HasGlobalPresentation.of_isColimit_cokernelCofork_of_surjective_val_app
    hP hQ hF' hab hb Over.mkIdTerminal hsurj (p := p) h hc

/-- The cokernel of a morphism of quasi-coherent modules on an algebraic space is quasi-coherent. -/
theorem isQuasicoherentOnSite_cokernel {M N : Modules.{u, u} B S hS F hF}
    [M.IsQuasicoherentOnSite] [N.IsQuasicoherentOnSite] (f : M ⟶ N) :
    (cokernel f).IsQuasicoherentOnSite :=
  SheafOfModules.IsQuasicoherentOnSite.of_hasGlobalPresentation_pair_of_coverDense
    (AffineEtale.inclusion B S hS F) (coverByImage_affineEtaleInclusion_mem B S hS F hF)
    ‹M.IsQuasicoherentOnSite› ‹N.IsQuasicoherentOnSite›
    fun W ↦ hasGlobalPresentation_cokernel_over_of_isAffineChart B S hS F hF f _ W.property

/-- The quasi-coherent modules on an algebraic space are closed under cokernels. -/
theorem isClosedUnderCokernels_quasicoherentSheaves :
    (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS F hF).O))).IsClosedUnderCokernels where
  cokernels_le := by
    rintro T ⟨f, k, hk, hf⟩
    have hM : (_ : Modules.{u, u} B S hS F hF).IsQuasicoherentOnSite := hf.1
    have hN : (_ : Modules.{u, u} B S hS F hF).IsQuasicoherentOnSite := hf.2
    exact SheafOfModules.IsQuasicoherentOnSite.of_iso
      (IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel f) hk)
      (isQuasicoherentOnSite_cokernel B S hS F hF f)

end AlgebraicGeometry.Space

end
