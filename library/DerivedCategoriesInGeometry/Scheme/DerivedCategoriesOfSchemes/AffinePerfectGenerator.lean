/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/CompactGeneration/AffinePerfectGenerator.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.OneStep
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SupportedQuasiCoherent
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.KoszulOrthogonality.AffineSituation
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.RestrictionToComplement
public import Preliminaries.MoreOnAlgebra.DerivedCategory.MapHomologyIso

/-!
# A generator of `D_{QCoh,T}(𝒪_X)` on an affine scheme

Let `X = Spec A` and let `T ⊆ X` be a closed subset with quasi-compact complement.  Then `T` is the
zero locus of a finite sequence `f₁, …, f_r` in `A`, and the sheafified Koszul complex of the
sequence is supported on `T` and generates `D_{QCoh,T}(𝒪_X)`.  This is the affine case of
[Stacks, Tag 0A9A].  The derived categories are the locally small models.

## Main results

* `DCAG.Duality.Supported.isZero_derivedRestrict_of_derivedSupported`,
  `DCAG.Duality.Supported.derivedSupported_of_isZero_derivedRestrict`: an object of `D(𝒪_X)` is
  supported on `T` if and only if it restricts to zero on the complement of `T`.
* `DCAG.Duality.Supported.exists_coe_openComplement_eq_compl`: a closed subset of `Spec A` with
  quasi-compact complement is the zero locus of a finite sequence.
* `DCAG.Duality.Supported.derivedSupported_koszulObject`: the Koszul object is supported on the zero
  locus of the sequence.
* `DCAG.Duality.Supported.isZero_of_quasiCoherentSupported_of_forall_hom_koszulObject_eq_zero`: it
  generates.

## References

* [Stacks Project, Tag 0A9A](https://stacks.math.columbia.edu/tag/0A9A)
-/

-- The locally small models of `D(R)` for sheaves of modules on a small site and of `D(𝒪_X)`, which
-- are not global instances.
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.Pretriangulated TopologicalSpace
open DCAG.Duality.OpenImmersion

universe u

namespace DCAG.Duality.Supported

/-! ### Support and vanishing on an open contained in the complement -/

section Bridge

variable {Z : Scheme.{u}} (U : Z.Opens) (T : Set Z)

/-- A sheaf of modules whose stalks vanish on an open `U` restricts to zero on `U`. -/
theorem isZero_restrictFunctor_obj_of_forall_isZero_stalk (M : Z.Modules)
    (hM : ∀ y : U.toScheme, IsZero ((SheafOfModules.stalkAddCommGroupFunctor Z.ringCatSheaf
      (U.ι y)).obj M)) :
    IsZero ((Scheme.Modules.restrictFunctor U.ι).obj M) :=
  SheafOfModules.isZero_of_isZero_stalk
    U.toScheme.ringCatSheaf _
    fun y ↦ IsZero.of_iso (hM y) ((Scheme.Modules.restrictStalkNatIso U.ι y).app M)

/-- An object of `D(𝒪_Z)` restricts to zero on `U` if and only if all its cohomology sheaves do. -/
private theorem isZero_derivedRestrict_iff (E : DerivedCategory Z.Modules) :
    IsZero ((derivedRestrict U.ι).obj E) ↔ ∀ n, IsZero ((Scheme.Modules.restrictFunctor U.ι).obj
      ((DerivedCategory.homologyFunctor Z.Modules n).obj E)) :=
  (DerivedCategory.isZero_iff_forall_isZero_homology _).trans <| forall_congr' fun n ↦
    ((DCAG.DerivedCategoryHomology.mapDerivedCategoryHomologyIso
      (Scheme.Modules.restrictFunctor U.ι) n).app E).isZero_iff

/-- An object of `D_T(𝒪_Z)` restricts to zero on an open contained in the complement of `T`. -/
theorem isZero_derivedRestrict_of_derivedSupported (hUT : (U : Set Z) ⊆ Tᶜ)
    (E : DerivedCategory Z.Modules) (hE : derivedSupported Z.ringCatSheaf T E) :
    IsZero ((derivedRestrict U.ι).obj E) :=
  (isZero_derivedRestrict_iff U E).2 fun n ↦
    isZero_restrictFunctor_obj_of_forall_isZero_stalk U _ fun y ↦ hE n (U.ι y) (hUT y.2)

/-- An object that restricts to zero on an open containing the complement of `T` lies in
`D_T(𝒪_Z)`. -/
theorem derivedSupported_of_isZero_derivedRestrict (hTU : Tᶜ ⊆ (U : Set Z))
    (E : DerivedCategory Z.Modules) (h : IsZero ((derivedRestrict U.ι).obj E)) :
    derivedSupported Z.ringCatSheaf T E := fun n x hx ↦
  have h₁ := (isZero_derivedRestrict_iff U E).1 h n
  have _hpz := AlgebraicGeometry.SheafOfModules.stalkAddCommGroupFunctor_preservesZeroMorphisms
    U.toScheme.ringCatSheaf (⟨x, hTU hx⟩ : U.toScheme)
  IsZero.of_iso
    (Functor.map_isZero (SheafOfModules.stalkAddCommGroupFunctor U.toScheme.ringCatSheaf
      (⟨x, hTU hx⟩ : U.toScheme)) h₁)
    ((Scheme.Modules.restrictStalkNatIso U.ι (⟨x, hTU hx⟩ : U.toScheme)).app
      ((DerivedCategory.homologyFunctor Z.Modules n).obj E)).symm

end Bridge

/-! ### The generator on an affine scheme -/

section Affine

open DCAG.Koszul.Truncation

variable {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A)

/-- A point of `Spec A` lies in the open subscheme `⋃ᵢ D(f_i)` exactly when one of the `f_i` is
outside its prime ideal. -/
private theorem mem_openComplement_iff (x : Spec (CommRingCat.of A)) :
    x ∈ (openComplement f : (Spec (CommRingCat.of A)).Opens) ↔ ∃ i, f i ∉ x.asIdeal := by
  refine TopologicalSpace.Opens.mem_iSup.trans (exists_congr fun i ↦ ?_)
  refine Iff.trans (iff_of_eq (congrArg
    (fun U : (Spec (CommRingCat.of A)).Opens ↦ x ∈ U)
    (AlgebraicGeometry.basicOpen_eq_of_affine (R := CommRingCat.of A) (f i)))) ?_
  exact PrimeSpectrum.mem_basicOpen (f i) x

/-- **A closed subset of `Spec A` with quasi-compact complement is the zero locus of a finite
sequence** `f₁, …, f_r`: its complement is `⋃ᵢ D(f_i)`. -/
theorem exists_coe_openComplement_eq_compl (T : Set (Spec (CommRingCat.of A)))
    (hT : IsClosed T) (hTc : IsCompact Tᶜ) :
    ∃ (r : ℕ) (f : Fin r → A),
      ((openComplement f : (Spec (CommRingCat.of A)).Opens) :
        Set (Spec (CommRingCat.of A))) = Tᶜ := by
  classical
  obtain ⟨t, ht⟩ := PrimeSpectrum.isCompact_isOpen_iff.1 ⟨hTc, hT.isOpen_compl⟩
  refine ⟨t.card, fun i ↦ ((t.equivFin.symm i : {x // x ∈ t}) : A), ?_⟩
  have hr : Set.range (fun i ↦ ((t.equivFin.symm i : {x // x ∈ t}) : A)) = (t : Set A) := by
    rw [show (fun i ↦ ((t.equivFin.symm i : {x // x ∈ t}) : A)) =
        (Subtype.val ∘ t.equivFin.symm) from rfl, Set.range_comp, Equiv.range_eq_univ,
      Set.image_univ, Subtype.range_coe]
  have ht' : ∀ y : Spec (CommRingCat.of A),
      y ∉ PrimeSpectrum.zeroLocus (t : Set A) ↔ y ∉ T := fun y ↦ Set.ext_iff.1 ht y
  refine Set.ext fun x ↦ ?_
  refine (mem_openComplement_iff _ x).trans (Iff.trans ?_ (ht' x))
  have hx : x ∈ PrimeSpectrum.zeroLocus (t : Set A) ↔
      ∀ i, ((t.equivFin.symm i : {x // x ∈ t}) : A) ∈ x.asIdeal :=
    (PrimeSpectrum.mem_zeroLocus x (t : Set A)).trans <| by
      rw [← hr]
      exact Set.range_subset_iff
  exact not_forall.symm.trans hx.not.symm

/-- **The sheafified Koszul object is supported on the zero locus of the sequence.** -/
theorem derivedSupported_koszulObject :
    derivedSupported (Spec (CommRingCat.of A)).ringCatSheaf
      (((openComplement f : (Spec (CommRingCat.of A)).Opens) :
        Set (Spec (CommRingCat.of A)))ᶜ) (koszulObject f) :=
  derivedSupported_of_isZero_derivedRestrict (openComplement f) _ (compl_compl _).subset _
    (DCAG.Koszul.OpenComplement.isZero_derivedRestrict_koszulObject f)

/-- **The sheafified Koszul object generates `D_{QCoh,T}(𝒪_{Spec A})`** for `T` the zero locus of
the sequence: an object that receives only zero maps from the shifts of the Koszul object is zero.
See also [Stacks, Tag 0A9A]. -/
theorem isZero_of_quasiCoherentSupported_of_forall_hom_koszulObject_eq_zero
    (E : DerivedCategory (Spec (CommRingCat.of A)).Modules)
    (hE : quasiCoherentSupported (Spec (CommRingCat.of A))
      (((openComplement f : (Spec (CommRingCat.of A)).Opens) :
        Set (Spec (CommRingCat.of A)))ᶜ) E)
    (h : ∀ (n : ℤ) (g : (koszulObject f)⟦n⟧ ⟶ E), g = 0) :
    IsZero E :=
  have _hiso := isIso_unit_of_hom_koszulObject_eq_zero f E hE.1 h
  have hres : IsZero ((derivedRestrict (openComplement f).ι).obj E) :=
    isZero_derivedRestrict_of_derivedSupported (openComplement f) _
      (compl_compl _).symm.subset E hE.2
  have := Functor.preservesZeroMorphisms_of_isRightAdjoint
    (DCAG.Duality.derivedPushforward (openComplement f).ι)
  IsZero.of_iso (Functor.map_isZero _ hres)
    (asIso ((derivedRestrictPushforwardAdjunction (openComplement f).ι).unit.app E))

end Affine

end DCAG.Duality.Supported

end
