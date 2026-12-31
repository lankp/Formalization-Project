/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/PseudoCoherentCohomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.QuasicoherentStructureSheaf
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSectionsKernel
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedCategory
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentFiniteProducts
public import Preliminaries.CohomologyOnSites.PseudoCoherent.PseudoCoherentObjects
public import Preliminaries.CohomologyOnSites.Slice.QuasiIsomorphismLocality
public import Preliminaries.ModulesOnSites.Sheaf.SiteFiniteTypeBridge

/-!
# Cohomology of a pseudo-coherent complex when quasi-coherence is closed under kernels and cokernels

On a ringed site where the quasi-coherent modules are closed under kernels and cokernels, a strictly
perfect complex has quasi-coherent cohomology.  If this holds on all slices of the small étale site
of an algebraic space `F`, then an `n`-pseudo-coherent object of `D(𝒪_F)` has quasi-coherent
cohomology in degrees above `n`.

## Main results

* `SheafOfModules.IsQuasicoherentOnSite.of_isDirectSummandOfFiniteFree`
* `SheafOfModules.IsQuasicoherentOnSite.homology`
* `SheafOfModules.IsQuasicoherentOnSite.homology_isStrictlyPerfect`
* `AlgebraicGeometry.Space.isQuasicoherentOnSite_homology_of_isPseudoCoherentFrom_of_isClosedUnder`

## References

* [Stacks Project, Tag 08JL](https://stacks.math.columbia.edu/tag/08JL)
* [Stacks Project, Tag 03M1](https://stacks.math.columbia.edu/tag/03M1)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace SheafOfModules

universe u v₁ u₁

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- A finite free module is quasi-coherent. -/
theorem IsQuasicoherentOnSite.free (n : ℕ) :
    (SheafOfModules.free (R := R) (ULift.{u} (Fin n))).IsQuasicoherentOnSite := by
  have : HasFiniteBiproducts (SheafOfModules.{u} R) := Abelian.hasFiniteBiproducts
  have hprod : (isQuasicoherentOnSite.{u₁, v₁, u, u} R)
      (∏ᶜ fun _ : ULift.{u} (Fin n) ↦ SheafOfModules.unit R) :=
    (isQuasicoherentOnSite.{u₁, v₁, u, u} R).prop_product
      fun _ ↦ isQuasicoherentOnSite_unit R
  exact (isQuasicoherentOnSite.{u₁, v₁, u, u} R).prop_of_iso
    ((biproduct.isoProduct fun _ : ULift.{u} (Fin n) ↦ SheafOfModules.unit R).symm ≪≫
      biproduct.isoCoproduct _) hprod

/-- If quasi-coherence is closed under cokernels, a direct summand of a finite free module is
quasi-coherent. -/
theorem IsQuasicoherentOnSite.of_isDirectSummandOfFiniteFree
    [(isQuasicoherentOnSite.{u₁, v₁, u, u} R).IsClosedUnderCokernels]
    {M : SheafOfModules.{u} R} (hM : IsDirectSummandOfFiniteFree R M) :
    M.IsQuasicoherentOnSite := by
  obtain ⟨n, i, r, hir⟩ := (isDirectSummandOfFiniteFree_iff_free R M).1 hM
  have hzero : (𝟙 (SheafOfModules.free (R := R) (ULift.{u} (Fin n))) - r ≫ i) ≫ r = 0 := by
    simp [Preadditive.sub_comp, hir]
  have : IsSplitEpi r := ⟨⟨i, hir⟩⟩
  have hcolim : IsColimit (CokernelCofork.ofπ r hzero) := by
    refine Cofork.IsColimit.mk _ (fun s ↦ i ≫ s.π) (fun s ↦ ?_) (fun s t ht ↦ ?_)
    · have hs : (𝟙 (SheafOfModules.free (R := R) (ULift.{u} (Fin n))) - r ≫ i) ≫ s.π = 0 := by
        simp only [CokernelCofork.condition]
      rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, sub_eq_zero] at hs
      exact hs.symm
    · have ht' : r ≫ t = s.π := ht
      calc t = (i ≫ r) ≫ t := by rw [hir, Category.id_comp]
        _ = i ≫ s.π := by rw [Category.assoc, ht']
  exact (isQuasicoherentOnSite.{u₁, v₁, u, u} R).prop_of_isColimit_cokernelCofork hcolim
    (IsQuasicoherentOnSite.free n) (IsQuasicoherentOnSite.free n)

/-- If quasi-coherence is closed under kernels and cokernels, a complex of quasi-coherent modules
has quasi-coherent cohomology. -/
theorem IsQuasicoherentOnSite.homology
    [(isQuasicoherentOnSite.{u₁, v₁, u, u} R).IsClosedUnderKernels]
    [(isQuasicoherentOnSite.{u₁, v₁, u, u} R).IsClosedUnderCokernels]
    (P : CochainComplex (SheafOfModules.{u} R) ℤ)
    (hP : ∀ j : ℤ, (P.X j).IsQuasicoherentOnSite) (i : ℤ) :
    (P.homology i).IsQuasicoherentOnSite := by
  set Q := isQuasicoherentOnSite.{u₁, v₁, u, u} R with hQ
  have hcycles : Q (P.cycles i) :=
    Q.prop_of_isLimit_kernelFork (P.cyclesIsKernel (i := i) (j := i + 1) (by simp))
      (hP i) (hP (i + 1))
  exact Q.prop_of_isColimit_cokernelCofork (P.homologyIsCokernel (i := i - 1) (j := i) (by simp))
    (hP (i - 1)) hcycles

/-- If quasi-coherence is closed under kernels and cokernels, a strictly perfect complex has
quasi-coherent cohomology. -/
theorem IsQuasicoherentOnSite.homology_isStrictlyPerfect
    [(isQuasicoherentOnSite.{u₁, v₁, u, u} R).IsClosedUnderKernels]
    [(isQuasicoherentOnSite.{u₁, v₁, u, u} R).IsClosedUnderCokernels]
    (P : CochainComplex (SheafOfModules.{u} R) ℤ) (hP : IsStrictlyPerfect R P) (i : ℤ) :
    (P.homology i).IsQuasicoherentOnSite :=
  IsQuasicoherentOnSite.homology P
    (fun j ↦ IsQuasicoherentOnSite.of_isDirectSummandOfFiniteFree
      (hP.termDirectSummand j)) i

end SheafOfModules

namespace AlgebraicGeometry.Space

universe u

attribute [local instance] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)
    [∀ V : (smallEtaleRingedSite B S hS F hF).C,
      HasSheafify ((smallEtaleRingedSite B S hS F hF).J.over V) AddCommGrpCat.{u}]
    [∀ V : (smallEtaleRingedSite B S hS F hF).C,
      (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
        (((DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS F hF).O)).over V)).IsClosedUnderKernels]
    [∀ V : (smallEtaleRingedSite B S hS F hF).C,
      (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
        (((DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS F hF).O)).over V)).IsClosedUnderCokernels]

/-- Let `E` be an `n`-pseudo-coherent object of `D(𝒪_F)`.  If quasi-coherence is closed under
kernels and cokernels on the slices of the small étale site, then `Hⁱ(E)` is quasi-coherent for `i >
n`. -/
theorem isQuasicoherentOnSite_homology_of_isPseudoCoherentFrom_of_isClosedUnder
    (E : DerivedCategory (Modules.{u, u} B S hS F hF)) (n i : ℤ)
    (hE : (smallEtaleRingedSite B S hS F hF).IsPseudoCoherentFrom E n) (hi : n < i) :
    ((DerivedCategory.homologyFunctor
      (Modules.{u, u} B S hS F hF) i).obj E).IsQuasicoherentOnSite := by
  classical
  set Y := smallEtaleRingedSite B S hS F hF with hY
  obtain ⟨K, hK, ⟨e⟩⟩ := hE
  choose T hT happrox using hK
  -- The arrows of all the coverings, as a family of objects of the site.
  set A := Σ U : Y.C, Σ V : Y.C, {f : V ⟶ U // T U f} with hA
  set Z : A → Y.C := fun a ↦ a.2.1 with hZ
  have hcover : Y.J.CoversTop Z := by
    intro W
    refine Y.J.superset_covering ?_ (hT W)
    rintro P g ⟨V, h, f, hf, rfl⟩
    exact ⟨⟨W, V, f, hf⟩, ⟨h⟩⟩
  have hqc : (K.homology i).IsQuasicoherentOnSite := by
    rw [DCAG.SheafOfModules.isQuasicoherentOnSite_iff_exists_cover_isQuasicoherentOnSite
      (K.homology i)]
    refine ⟨A, Z, hcover, fun a ↦ ?_⟩
    obtain ⟨P, hP, α, hα, _⟩ := happrox a.1 a.2.2.1 a.2.2.2
    have hiso := hα i hi
    have := DCAG.SheafOfModules.preservesHomology_overFunctor
      (R := DCAG.SheafOfModules.Tensor.ringSheaf Y.O) (Z a)
    exact SheafOfModules.IsQuasicoherentOnSite.of_iso
      (asIso (HomologicalComplex.homologyMap α i) ≪≫
        (K.sc i).mapHomologyIso (SheafOfModules.overFunctor
          ((DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) (Z a)))
      (SheafOfModules.IsQuasicoherentOnSite.homology_isStrictlyPerfect P hP i)
  exact SheafOfModules.IsQuasicoherentOnSite.of_iso
    ((DerivedCategory.homologyFunctorFactors _ i).symm.app K ≪≫
      (DerivedCategory.homologyFunctor _ i).mapIso e) hqc

end AlgebraicGeometry.Space
