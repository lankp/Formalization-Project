/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedAffineMorphism/PushforwardTExactness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOfSheaves.ToRingedSite
public import Preliminaries.CohomologyOnSites.DerivedSections.SheafificationOfTheCohomologyPresheaf
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.DerivedCategories.ComponentIso
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.DerivedCategories.QuasiCoherent.Coherator.AffinePushforwardLeray
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Rlim
public import Preliminaries.SitesAndSheaves.GlobalSections
public import SchemeTheory.CohomologyOfSchemes.CoherentDevissage.Ideals
public import SchemeTheory.LimitsOfSchemes.VanishingLocal
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Openness
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.Basic
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint

/-!
# Derived direct images along affine morphisms

Let `f : W ⟶ Y` be an affine morphism of schemes and `E` a complex of `𝒪_W`-modules with
quasi-coherent cohomology.  Then `Hⁱ(Rf_* E) ≅ f_* Hⁱ(E)` for all `i`.  A quasi-coherent module `M`
with `f_* M = 0` is zero, so `Hⁱ(Rf_* E) = 0` if and only if `Hⁱ(E) = 0`.

## Main definitions

* `DCAG.AlgebraicGeometry.AffinePushforwardTExactness.derivedPushforwardSingleIso`: `f_* M ≅ Rf_*
  M` for `M` quasi-coherent.
* `DCAG.AlgebraicGeometry.AffinePushforwardTExactness.homologyDerivedPushforwardIso`: `Hⁱ(Rf_* E) ≅
  f_* Hⁱ(E)`.

## Main results

* `DCAG.AlgebraicGeometry.AffinePushforwardTExactness.isZero_of_isZero_pushforward_of_isAffineHom`:
  `f_* M = 0` implies `M = 0`.
* `DCAG.AlgebraicGeometry.AffinePushforwardTExactness.isZero_homology_derivedPushforward_iff`:
  `Hⁱ(Rf_* E) = 0` if and only if `Hⁱ(E) = 0`.

## References

* [Stacks Project, Tag 01XC](https://stacks.math.columbia.edu/tag/01XC)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open TopologicalSpace AlgebraicGeometry RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPushforward derivedPushforwardUnit)

universe u

namespace DCAG.AlgebraicGeometry.AffinePushforwardTExactness

attribute [local instance 10000] HasDerivedCategory.standard

variable {W Y : Scheme.{u}}

/-! ### Modules -/

/-- Let `f : W ⟶ Y` be affine and `M` a quasi-coherent `𝒪_W`-module.  If `f_* M = 0`, then `M = 0`.
-/
theorem isZero_of_isZero_pushforward_of_isAffineHom (f : W ⟶ Y) [IsAffineHom f] (M : W.Modules)
    (hM : M.IsQuasicoherent) (h : IsZero ((Scheme.Modules.pushforward f).obj M)) : IsZero M := by
  classical
  choose U hUaff hUmem _hUsub using fun w : W ↦
    AlgebraicGeometry.exists_isAffineOpen_mem_and_subset (X := Y) (x := f.base w) (U := ⊤) trivial
  have hcover : ⨆ w : W, f ⁻¹ᵁ U w = ⊤ :=
    eq_top_iff.2 fun w _ ↦ Opens.mem_iSup.2 ⟨w, hUmem w⟩
  refine TopDegreeBaseChange.isZero_of_isZero_restrict_cover
    (fun w : W ↦ f ⁻¹ᵁ U w) hcover M fun w ↦ ?_
  have : IsAffine (f ⁻¹ᵁ U w : Scheme) := (hUaff w).preimage f
  have hsec : IsZero ((_root_.SheafOfModules.evaluation Y.ringCatSheaf (op (U w))).obj
      ((Scheme.Modules.pushforward f).obj M)) := Functor.map_isZero _ h
  have himg : ((f ⁻¹ᵁ U w).ι ''ᵁ (⊤ : (f ⁻¹ᵁ U w : Scheme).Opens)) = f ⁻¹ᵁ U w := by
    rw [Scheme.Hom.image_top_eq_opensRange, Scheme.Opens.opensRange_ι]
  refine TopDegreeBaseChange.isZero_of_isZero_sections_of_isAffine _
    (ModuleCat.isZero_iff_subsingleton.mpr ?_)
  change Subsingleton (M.val.obj (op ((f ⁻¹ᵁ U w).ι ''ᵁ (⊤ : (f ⁻¹ᵁ U w : Scheme).Opens))))
  rw [himg]
  exact (ModuleCat.isZero_iff_subsingleton.mp hsec :)

/-- The statement `isZero_of_isZero_pushforward_of_isAffineHom` for sheaves of modules on ringed
spaces. -/
theorem isZero_of_isZero_modulePushforward_of_isAffineHom (f : W ⟶ Y) [IsAffineHom f]
    (M : SheafOfModules.{u} (structureSheafRing W.toRingedSpace)) (hM : M.IsQuasicoherent)
    (h : IsZero ((modulePushforward f.toLRSHom.toShHom).obj M)) : IsZero M :=
  isZero_of_isZero_pushforward_of_isAffineHom f (M : W.Modules) hM h

/-! ### A quasi-coherent sheaf in one degree -/

/-- The terms of the complex with the quasi-coherent sheaf `M` in degree `n` are quasi-coherent. -/
theorem isQuasicoherent_singleFunctor_obj_X (n : ℤ)
    (M : SheafOfModules.{u} (structureSheafRing W.toRingedSpace)) (hM : M.IsQuasicoherent) (k : ℤ) :
    (((CochainComplex.singleFunctor
      (SheafOfModules.{u} (structureSheafRing W.toRingedSpace)) n).obj M).X k).IsQuasicoherent := by
  have hP : (SheafOfModules.isQuasicoherent (structureSheafRing W.toRingedSpace)).ContainsZero :=
    containsZero_isQuasicoherent W
  by_cases hk : k = n
  · subst hk
    exact (SheafOfModules.isQuasicoherent (structureSheafRing W.toRingedSpace)).prop_of_iso
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) k M).symm hM
  · exact (SheafOfModules.isQuasicoherent (structureSheafRing W.toRingedSpace)).prop_of_iso
      (HomologicalComplex.isZero_single_obj_X
        (ComplexShape.up ℤ) n M k hk).isoZero.symm (ObjectProperty.prop_zero _)

/-- For `f` affine and `M` quasi-coherent, `(f_* M)[-n] ≅ Rf_*(M[-n])`.  See [Stacks, Tag 01XC]. -/
def derivedPushforwardSingleIso (f : W ⟶ Y) [IsAffineHom f] (n : ℤ)
    (M : SheafOfModules.{u} (structureSheafRing W.toRingedSpace)) (hM : M.IsQuasicoherent) :
    (DerivedCategory.singleFunctor
        (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)) n).obj
        ((modulePushforward f.toLRSHom.toShHom).obj M) ≅
      (derivedPushforward f.toLRSHom.toShHom).obj
        ((DerivedCategory.singleFunctor
          (SheafOfModules.{u} (structureSheafRing W.toRingedSpace)) n).obj M) :=
  let P := modulePushforward f.toLRSHom.toShHom
  let K : CochainComplex (SheafOfModules.{u} (structureSheafRing W.toRingedSpace)) ℤ :=
    (CochainComplex.singleFunctor (SheafOfModules.{u} (structureSheafRing W.toRingedSpace)) n).obj M
  have := AlgebraicGeometry.isIso_derivedPushforwardUnit_app_of_isAffineHom f K
    (isQuasicoherent_singleFunctor_obj_X n M hM)
  (DerivedCategory.singleFunctorIsoCompQ
      (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)) n).app (P.obj M) ≪≫
    (DerivedCategory.Q.mapIso
      ((HomologicalComplex.singleMapHomologicalComplex P (ComplexShape.up ℤ) n).app M)).symm ≪≫
    ((DerivedCategory.quotientCompQhIso
      (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace))).app
        ((P.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)).symm ≪≫
    (DerivedCategory.Qh.mapIso
      ((P.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).app K)).symm ≪≫
    asIso ((derivedPushforwardUnit f.toLRSHom.toShHom).app
      ((HomotopyCategory.quotient (SheafOfModules.{u} (structureSheafRing W.toRingedSpace))
        (ComplexShape.up ℤ)).obj K)) ≪≫
    (derivedPushforward f.toLRSHom.toShHom).mapIso
      ((DerivedCategory.quotientCompQhIso
        (SheafOfModules.{u} (structureSheafRing W.toRingedSpace))).app K ≪≫
        ((DerivedCategory.singleFunctorIsoCompQ
          (SheafOfModules.{u} (structureSheafRing W.toRingedSpace)) n).app M).symm)

/-- For `f` affine and `M` quasi-coherent, `Hⁿ(Rf_*(M[-n])) ≅ f_* M`. -/
def homologyDerivedPushforwardSingleIso (f : W ⟶ Y) [IsAffineHom f] (n : ℤ)
    (M : SheafOfModules.{u} (structureSheafRing W.toRingedSpace)) (hM : M.IsQuasicoherent) :
    (DerivedCategory.homologyFunctor
        (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)) n).obj
        ((derivedPushforward f.toLRSHom.toShHom).obj
          ((DerivedCategory.singleFunctor
            (SheafOfModules.{u} (structureSheafRing W.toRingedSpace)) n).obj M)) ≅
      (modulePushforward f.toLRSHom.toShHom).obj M :=
  ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)) n).mapIso
      (derivedPushforwardSingleIso f n M hM)).symm ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso
      (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)) n).app
      ((modulePushforward f.toLRSHom.toShHom).obj M)

/-! ### Complexes -/

/-- If the cohomology of `E` is quasi-coherent, then so is that of `τ_{≤ i} τ_{≥ i} E`. -/
theorem isQuasicoherent_homology_truncLE_truncGE
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing W.toRingedSpace)))
    (hcoh : ∀ i : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing W.toRingedSpace)) i).obj E).IsQuasicoherent)
    (i j : ℤ) :
    ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing W.toRingedSpace)) j).obj
      ((DerivedCategory.TStructure.t.truncLE i).obj
        ((DerivedCategory.TStructure.t.truncGE i).obj E))).IsQuasicoherent := by
  let P := SheafOfModules.isQuasicoherent (structureSheafRing W.toRingedSpace)
  have : P.ContainsZero := containsZero_isQuasicoherent W
  exact DCAG.SmallDerivedCategory.prop_homologyFunctor_truncLE_obj P _
    (fun j ↦ DCAG.SmallDerivedCategory.prop_homologyFunctor_truncGE_obj P E hcoh i j) i j

/-- The complex `τ_{≤ i} τ_{≥ i} E` is a sheaf in degree `i`. -/
theorem exists_iso_singleFunctor_truncLE_truncGE
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing W.toRingedSpace))) (i : ℤ) :
    ∃ M, Nonempty ((DerivedCategory.TStructure.t.truncLE i).obj
      ((DerivedCategory.TStructure.t.truncGE i).obj E) ≅
        (DerivedCategory.singleFunctor
          (SheafOfModules.{u} (structureSheafRing W.toRingedSpace)) i).obj M) := by
  let E₂ := (DerivedCategory.TStructure.t.truncLE i).obj
    ((DerivedCategory.TStructure.t.truncGE i).obj E)
  have : E₂.IsGE i := inferInstanceAs
    (((DerivedCategory.TStructure.t.truncLE i).obj
      ((DerivedCategory.TStructure.t.truncGE i).obj E)).IsGE i)
  have : E₂.IsLE i := inferInstanceAs
    (((DerivedCategory.TStructure.t.truncLE i).obj
      ((DerivedCategory.TStructure.t.truncGE i).obj E)).IsLE i)
  exact E₂.exists_iso_singleFunctor_obj_of_isGE_of_isLE i

/-- For `f` affine and `E` with quasi-coherent cohomology, `Hⁱ(Rf_* E) ≅ f_* Hⁱ(E)`. -/
def homologyDerivedPushforwardIso (f : W ⟶ Y) [IsAffineHom f]
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing W.toRingedSpace)))
    (hcoh : ∀ i : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing W.toRingedSpace)) i).obj E).IsQuasicoherent) (i : ℤ) :
    (DerivedCategory.homologyFunctor
        (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)) i).obj
        ((derivedPushforward f.toLRSHom.toShHom).obj E) ≅
      (modulePushforward f.toLRSHom.toShHom).obj
        ((DerivedCategory.homologyFunctor
          (SheafOfModules.{u} (structureSheafRing W.toRingedSpace)) i).obj E) := by
  let HA :=
    DerivedCategory.homologyFunctor (SheafOfModules.{u} (structureSheafRing W.toRingedSpace)) i
  let HB :=
    DerivedCategory.homologyFunctor (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)) i
  let E₁ := (DerivedCategory.TStructure.t.truncGE i).obj E
  let E₂ := (DerivedCategory.TStructure.t.truncLE i).obj E₁
  let M := (exists_iso_singleFunctor_truncLE_truncGE E i).choose
  let e : E₂ ≅ (DerivedCategory.singleFunctor
      (SheafOfModules.{u} (structureSheafRing W.toRingedSpace)) i).obj M :=
    (exists_iso_singleFunctor_truncLE_truncGE E i).choose_spec.some
  let eM : HA.obj E₂ ≅ M := HA.mapIso e ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso
      (SheafOfModules.{u} (structureSheafRing W.toRingedSpace)) i).app M
  have hM : M.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent (structureSheafRing W.toRingedSpace)).prop_of_iso eM
      (isQuasicoherent_homology_truncLE_truncGE E hcoh i i)
  have hπ := AlgebraicGeometry.isIso_homologyFunctor_map_derivedPushforward_truncGEπ
    f E hcoh i i le_rfl
  have hι := AlgebraicGeometry.isIso_homologyFunctor_map_derivedPushforward_truncLEι
    f E₁ i i le_rfl
  have hgπ := DerivedCategory.isIso_homologyMap_truncGEπ_app i i le_rfl E
  have hgι := DerivedCategory.isIso_homologyMap_truncLEι_app i i le_rfl E₁
  let eE : HA.obj E ≅ M :=
    asIso (HA.map ((DerivedCategory.TStructure.t.truncGEπ i).app E)) ≪≫
      (asIso (HA.map ((DerivedCategory.TStructure.t.truncLEι i).app E₁))).symm ≪≫ eM
  let R := derivedPushforward f.toLRSHom.toShHom
  exact asIso (HB.map (R.map ((DerivedCategory.TStructure.t.truncGEπ i).app E))) ≪≫
    (asIso (HB.map (R.map ((DerivedCategory.TStructure.t.truncLEι i).app E₁)))).symm ≪≫
    HB.mapIso (R.mapIso e) ≪≫ homologyDerivedPushforwardSingleIso f i M hM ≪≫
    ((modulePushforward f.toLRSHom.toShHom).mapIso eE).symm

/-! ### Vanishing of cohomology -/

/-- Let `f` be affine and `E` have quasi-coherent cohomology.  If `Hⁱ(E) = 0`, then `Hⁱ(Rf_* E) =
0`. -/
theorem isZero_homology_derivedPushforward_of_isZero_homology (f : W ⟶ Y) [IsAffineHom f]
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing W.toRingedSpace)))
    (hcoh : ∀ i : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing W.toRingedSpace)) i).obj E).IsQuasicoherent) {i : ℤ}
    (h : IsZero ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing W.toRingedSpace)) i).obj E)) :
    IsZero ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)) i).obj
      ((derivedPushforward f.toLRSHom.toShHom).obj E)) :=
  (Functor.map_isZero (modulePushforward f.toLRSHom.toShHom) h).of_iso
    (homologyDerivedPushforwardIso f E hcoh i)

/-- Let `f` be affine and `E` have quasi-coherent cohomology.  If `Hⁱ(Rf_* E) = 0`, then `Hⁱ(E) =
0`. -/
theorem isZero_homology_of_isZero_homology_derivedPushforward (f : W ⟶ Y) [IsAffineHom f]
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing W.toRingedSpace)))
    (hcoh : ∀ i : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing W.toRingedSpace)) i).obj E).IsQuasicoherent) {i : ℤ}
    (h : IsZero ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)) i).obj
      ((derivedPushforward f.toLRSHom.toShHom).obj E))) :
    IsZero ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing W.toRingedSpace)) i).obj E) :=
  isZero_of_isZero_modulePushforward_of_isAffineHom f _ (hcoh i)
    (h.of_iso (homologyDerivedPushforwardIso f E hcoh i).symm)

/-- Let `f` be affine and `E` have quasi-coherent cohomology.  Then `Hⁱ(Rf_* E) = 0` if and only if
`Hⁱ(E) = 0`. -/
theorem isZero_homology_derivedPushforward_iff (f : W ⟶ Y) [IsAffineHom f]
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing W.toRingedSpace)))
    (hcoh : ∀ i : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing W.toRingedSpace)) i).obj E).IsQuasicoherent) (i : ℤ) :
    IsZero ((DerivedCategory.homologyFunctor
        (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)) i).obj
        ((derivedPushforward f.toLRSHom.toShHom).obj E)) ↔
      IsZero ((DerivedCategory.homologyFunctor
        (SheafOfModules.{u} (structureSheafRing W.toRingedSpace)) i).obj E) :=
  ⟨fun h ↦ isZero_homology_of_isZero_homology_derivedPushforward f E hcoh h,
    fun h ↦ isZero_homology_derivedPushforward_of_isZero_homology f E hcoh h⟩

end DCAG.AlgebraicGeometry.AffinePushforwardTExactness

end
