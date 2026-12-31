/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/PerfectApproximation/AffineScheme.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Approximation.OpenSubscheme
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkwiseIsomorphism
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.Affine
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedPullback
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.AlongAnIsomorphism
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.ExtensionByZeroBaseChange
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.DerivedAdjunction
public import Preliminaries.CohomologyOfSheaves.MayerVietoris.RestrictionCoverShortExact
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.CanonicalTruncation
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.ClosedSupportPerfect
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.PerfectDerivedPullback
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.DerivedPullback
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatCokernel
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.Triangles
public import Preliminaries.CohomologyOfSheaves.TransportAlongAnIsomorphism
public import Preliminaries.DerivedCategories.HomotopyCategory.AdjunctionComparison
public import Preliminaries.DerivedCategories.MappingConeDegreewiseIso
public import Preliminaries.ModulesOnSites.Sheaf.FlatTwoOutOfThree
public import Preliminaries.MoreOnAlgebra.HomotopyCategoryFiveLemma
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Module
public import Preliminaries.SheavesOfModules.ExtensionByZero.Flat
public import Preliminaries.SheavesOfModules.TensorExactness
public import SchemeTheory.LimitsOfSchemes.AffineTilde
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.PseudoCoherentTfae

/-!
# Approximation by perfect complexes on an affine scheme

## Main results

* `AlgebraicGeometry.PerfectApproximation.hasPerfectApproximation_derivedPullback`: approximation
  for `(T, E, m)` is preserved by the pullback along an isomorphism of schemes.
* `AlgebraicGeometry.PerfectApproximation.hasApproximationByPerfectComplexes_of_iso`: approximation
  by perfect complexes holds on a scheme if it holds on an isomorphic one.
* `AlgebraicGeometry.PerfectApproximation.hasApproximationByPerfectComplexes_of_isAffine`:
  approximation by perfect complexes holds on an affine scheme.

## References

* [Stacks, Tag 08EQ](https://stacks.math.columbia.edu/tag/08EQ)
* [Stacks, Tag 08DW](https://stacks.math.columbia.edu/tag/08DW)
* [Stacks, Tag 0098](https://stacks.math.columbia.edu/tag/0098)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)
open DCAG.Cohomology.TransportAlongIso (ringedSpaceIsoOfSchemeIso)

namespace AlgebraicGeometry.PerfectApproximation

universe u

attribute [local instance 10000] HasDerivedCategory.standard

section Transport

variable {X Y : RingedSpace.{u, u}} (g : X ⟶ Y)
  [PreservesFiniteLimits (modulePullback g)]

/-- If the pullback of modules along `g` is exact, then `Hⁱ(Lg^* E) ≅ g^* Hⁱ(E)`. -/
def homologyDerivedPullbackIsoOfExact
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y))) (i : ℤ) :
    (DerivedCategory.homologyFunctor (SheafOfModules.{u} (structureSheafRing X)) i).obj
        ((derivedPullback g).obj E) ≅
      (modulePullback g).obj
        ((DerivedCategory.homologyFunctor (SheafOfModules.{u} (structureSheafRing Y)) i).obj E) :=
  letI := preservesFiniteColimits_modulePullback g
  (DerivedCategory.homologyFunctor (SheafOfModules.{u} (structureSheafRing X)) i).mapIso
      ((AlgebraicGeometry.SpecField.derivedPullbackMapDerivedIso g).app E) ≪≫
    ((modulePullback g).mapDerivedCategoryHomologyIso i).app E

/-- Suppose that the pullback of modules along `g` is exact. If the stalk of `Hⁱ(E)` at `g x` is
zero, then so is the stalk of `Hⁱ(Lg^* E)` at `x`. -/
theorem isZero_stalk_homology_derivedPullback
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y))) (i : ℤ) (x : X.carrier)
    (hE : IsZero (TopCat.Presheaf.stalk
      (((DerivedCategory.homologyFunctor (SheafOfModules.{u} (structureSheafRing Y)) i).obj
        E).val.presheaf) (g.hom.base x))) :
    IsZero (TopCat.Presheaf.stalk
      (((DerivedCategory.homologyFunctor (SheafOfModules.{u} (structureSheafRing X)) i).obj
        ((derivedPullback g).obj E)).val.presheaf) x) := by
  have h₁ : IsZero ((SheafOfModules.stalkFunctor (structureSheafRing X) x).obj
      ((modulePullback g).obj
        ((DerivedCategory.homologyFunctor (SheafOfModules.{u} (structureSheafRing Y)) i).obj E))) :=
    (AlgebraicGeometry.SheafOfModules.isZero_stalkFunctor_obj_iff (structureSheafRing X) x _).2
      (DCAG.Cohomology.ExtensionByZeroBaseChange.isZero_stalk_modulePullback_obj g _ x hE)
  exact (AlgebraicGeometry.SheafOfModules.isZero_stalkFunctor_obj_iff (structureSheafRing X) x _).1
    (h₁.of_iso ((SheafOfModules.stalkFunctor (structureSheafRing X) x).mapIso
      (homologyDerivedPullbackIsoOfExact g E i)))

/-- If the pullback of modules along `g` is exact, then `Lg^*` on morphisms is the pullback of
complexes, up to the isomorphism of the two functors. -/
private theorem map_derivedPullback_eq
    {P E : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y))} (α : P ⟶ E) :
    letI := preservesFiniteColimits_modulePullback g
    (derivedPullback g).map α =
      (AlgebraicGeometry.SpecField.derivedPullbackMapDerivedIso g).hom.app P ≫
        (modulePullback g).mapDerivedCategory.map α ≫
          (AlgebraicGeometry.SpecField.derivedPullbackMapDerivedIso g).inv.app E := by
  let := preservesFiniteColimits_modulePullback g
  rw [← Category.assoc,
    ← (AlgebraicGeometry.SpecField.derivedPullbackMapDerivedIso g).hom.naturality α, Category.assoc,
    Iso.hom_inv_id_app, Category.comp_id]

/-- Suppose that the pullback of modules along `g` is exact. If `α` is an isomorphism on `Hⁱ`, then
so is `Lg^* α`. -/
theorem isIso_homology_map_derivedPullback
    {P E : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y))} (α : P ⟶ E) (i : ℤ)
    (h : IsIso
      ((DerivedCategory.homologyFunctor (SheafOfModules.{u} (structureSheafRing Y)) i).map α)) :
    IsIso ((DerivedCategory.homologyFunctor (SheafOfModules.{u} (structureSheafRing X)) i).map
      ((derivedPullback g).map α)) := by
  let := preservesFiniteColimits_modulePullback g
  rw [map_derivedPullback_eq g α, Functor.map_comp, Functor.map_comp]
  have := Functor.isIso_homologyFunctor_map_mapDerivedCategory_map (modulePullback g) α i h
  infer_instance

/-- Suppose that the pullback of modules along `g` is exact. If `α` is an epimorphism on `Hⁱ`, then
so is `Lg^* α`. -/
theorem epi_homology_map_derivedPullback
    {P E : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y))} (α : P ⟶ E) (i : ℤ)
    (h : Epi
      ((DerivedCategory.homologyFunctor (SheafOfModules.{u} (structureSheafRing Y)) i).map α)) :
    Epi ((DerivedCategory.homologyFunctor (SheafOfModules.{u} (structureSheafRing X)) i).map
      ((derivedPullback g).map α)) := by
  let := preservesFiniteColimits_modulePullback g
  rw [map_derivedPullback_eq g α, Functor.map_comp, Functor.map_comp]
  have := Functor.epi_homologyFunctor_map_mapDerivedCategory_map (modulePullback g) α i h
  infer_instance

end Transport

/-- The pullback of modules along an isomorphism of schemes is left exact. -/
theorem preservesFiniteLimits_modulePullback_of_isIso {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsIso f] : PreservesFiniteLimits (modulePullback f.toLRSHom.toShHom) :=
  inferInstanceAs (PreservesFiniteLimits (Scheme.Modules.pullback f))

/-- If approximation holds for `(T, E, m)` and `E ≅ E'`, then it holds for `(T, E', m)`. -/
theorem hasPerfectApproximation_of_iso {X : Scheme.{u}} {T : Set X}
    {E E' : DerivedCategory.{u + 1} X.Modules} {m : ℤ}
    (h : HasPerfectApproximation X T E m) (θ : E ≅ E') : HasPerfectApproximation X T E' m := by
  obtain ⟨P, hP, hsupp, α, hiso, hepi⟩ := h
  refine ⟨P, hP, hsupp, α ≫ θ.hom, fun i hi ↦ ?_, ?_⟩
  · rw [Functor.map_comp]
    have := hiso i hi
    infer_instance
  · rw [Functor.map_comp]
    have := hepi
    infer_instance

/-- Let `f : X ⟶ Y` be an isomorphism of schemes. If approximation holds for `(T, E, m)` on `Y`,
then it holds for `(f⁻¹(T), Lf^* E, m)` on `X`. -/
theorem hasPerfectApproximation_derivedPullback {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f]
    (T : Set Y) (E : DerivedCategory.{u + 1} Y.Modules) (m : ℤ)
    (h : HasPerfectApproximation Y T E m) :
    HasPerfectApproximation X (f.base ⁻¹' T) ((derivedPullback f.toLRSHom.toShHom).obj E) m := by
  let := preservesFiniteLimits_modulePullback_of_isIso f
  obtain ⟨P, hP, hsupp, α, hiso, hepi⟩ := h
  refine ⟨(derivedPullback f.toLRSHom.toShHom).obj P, ?_, ?_,
    (derivedPullback f.toLRSHom.toShHom).map α, fun i hi ↦ ?_, ?_⟩
  · exact (DCAG.Cohomology.TransportAlongIso.isPerfect_derivedPullback_scheme_iff
      (asIso f) P).2 hP
  · exact fun i x hx ↦
      isZero_stalk_homology_derivedPullback f.toLRSHom.toShHom P i x (hsupp i _ hx)
  · exact isIso_homology_map_derivedPullback f.toLRSHom.toShHom α i (hiso i hi)
  · exact epi_homology_map_derivedPullback f.toLRSHom.toShHom α m hepi

/-- Let `e : X ≅ Y` be an isomorphism of schemes and `Z ⊆ Y`. If approximation holds for
`(Z, L(e⁻¹)^* E, m)` on `Y`, then it holds for `(e⁻¹(Z), E, m)` on `X`. -/
private theorem hasPerfectApproximation_of_iso_derivedPullback {X Y : Scheme.{u}} (e : X ≅ Y)
    {T : Set X} {Z : Set Y} (hZ : e.hom.base ⁻¹' Z = T)
    {E : DerivedCategory.{u + 1} X.Modules} {m : ℤ}
    (h : HasPerfectApproximation Y Z ((derivedPullback e.inv.toLRSHom.toShHom).obj E) m) :
    HasPerfectApproximation X T E m := by
  let := preservesFiniteLimits_modulePullback_of_isIso e.inv
  rw [← hZ]
  exact hasPerfectApproximation_of_iso (hasPerfectApproximation_derivedPullback e.hom Z _ m h)
    ((DCAG.Cohomology.DerivedPullbackAlongIso.derivedPullbackInvHomIso
      (ringedSpaceIsoOfSchemeIso e)).app E)

/-- If approximation by perfect complexes holds on `Y` and `X ≅ Y`, then it holds on `X`. -/
theorem hasApproximationByPerfectComplexes_of_iso {X Y : Scheme.{u}} (e : X ≅ Y)
    (h : HasApproximationByPerfectComplexes Y) : HasApproximationByPerfectComplexes X := by
  intro T hT hTc
  have hclosed : IsClosed (e.inv.base ⁻¹' T) :=
    hT.preimage (Scheme.homeoOfIso e).symm.continuous
  have hretro : IsRetrocompact ((e.inv.base ⁻¹' T)ᶜ : Set Y) := by
    rw [← Set.preimage_compl]
    exact IsRetrocompact.preimage_of_isOpenEmbedding
      (Scheme.homeoOfIso e).symm.isOpenEmbedding hTc
  obtain ⟨r, hr⟩ := h (e.inv.base ⁻¹' T) hclosed hretro
  let := preservesFiniteLimits_modulePullback_of_isIso e.inv
  refine ⟨r, fun E m hqc hpc hsupp ↦ ?_⟩
  set E' := (derivedPullback e.inv.toLRSHom.toShHom).obj E with hE'
  have hbase : ∀ x : X, e.inv.base (e.hom.base x) = x := fun x ↦ by
    simp
  have happ : HasPerfectApproximation Y (e.inv.base ⁻¹' T) E' m := by
    refine hr E' m (fun i ↦ ?_) ?_ (fun i y hi hy ↦ ?_)
    · exact DCAG.Duality.isQuasicoherent_homology_derivedPullback_anyModel e.inv E hqc i
    · exact AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.isPseudoCoherentFrom_derivedPullback
        e.inv.toLRSHom.toShHom E (m - r) hpc
    · exact isZero_stalk_homology_derivedPullback e.inv.toLRSHom.toShHom E i y
        (hsupp i _ hi hy)
  refine hasPerfectApproximation_of_iso_derivedPullback e ?_ happ
  ext x
  simp [Set.mem_preimage, hbase x]

/-- Approximation by perfect complexes holds on an affine scheme. -/
@[stacks 08EQ "second assertion: approximation by perfect complexes on an affine scheme"]
theorem hasApproximationByPerfectComplexes_of_isAffine (X : Scheme.{u}) [IsAffine X] :
    HasApproximationByPerfectComplexes X :=
  hasApproximationByPerfectComplexes_of_iso X.isoSpec
    (hasApproximationByPerfectComplexes_spec Γ(X, ⊤))

end AlgebraicGeometry.PerfectApproximation
