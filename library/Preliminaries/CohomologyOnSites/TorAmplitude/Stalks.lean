/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/TorAmplitude/Stalks.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; shorter proofs through the flat
truncation; docstrings.
-/
module

public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.CorrespondingOpens
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.RestrictionToComplement
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import Preliminaries.CohomologyOnSites.TorAmplitude.FlatRepresentatives
public import Preliminaries.ModulesOnSites.Sheaf.FlatCriterion
public import Preliminaries.ModulesOnSites.Sheaf.FlatStalk
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
public import Preliminaries.ModulesOnSites.Sheaf.SitePointStalkAcyclic
public import Preliminaries.ModulesOnSites.Sheaf.StalkTensorComparison
public import Preliminaries.MoreOnAlgebra.TorAmplitude.CanonicalCertificate
public import Preliminaries.MoreOnAlgebra.TorAmplitude.DerivedComparison
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ProjectiveResolutionModel
public import Preliminaries.SitesAndSheaves.Point.ConservativeFamily
public import Preliminaries.SitesAndSheaves.Point.ModuleStalkDerived
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Tor-amplitude and stalks

Let `(C, O)` be a ringed site and `E` an object of `D(O)`. If `E` has tor-amplitude in `[a, b]`,
then so has the stalk `E_Φ` over `O_Φ` for every point `Φ`. The converse holds if the condition is
satisfied at the points of a conservative family.

For the converse, represent `E` by a complex `P` of flat modules with terms in the degrees `≤ b`.
The stalks of `P^a / d(P^{a-1})` are flat, so it is flat, and the terms of `τ_{≥a} P` are flat.

## Main results

* `DCAG.SheafOfModules.DerivedTensorProduct.hasTorAmplitudeCanonical_derivedModuleFiber`
* `DCAG.SheafOfModules.DerivedTensorProduct.hasTorAmplitude_of_forall_derivedModuleFiber_family`,
  `DCAG.SheafOfModules.DerivedTensorProduct.hasTorAmplitude_of_forall_derivedModuleFiber`

## Implementation notes

The stalk functor is defined on the modules over `DCAG.commRingSheafToRingSheaf O`, and `D(O)` is
defined with `DCAG.SheafOfModules.Tensor.ringSheaf O`. The two sheaves of rings are equal by
definition, but the search for instances does not see it. So the statements name the derived
category.

## References

* [Stacks Project, Tag 0DJJ](https://stacks.math.columbia.edu/tag/0DJJ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.SheafOfModules.Tensor (sheafTensor)

universe u v w d

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.SheafOfModules.DerivedTensorProduct

attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat

/-- An object of `D(R)` with tor-amplitude in `[a, b]` has no cohomology outside `[a, b]`. -/
theorem _root_.DCAG.TorAmplitude.HasTorAmplitudeCanonical.isZero_homology {R : Type u} [CommRing R]
    {K : DerivedCategory (ModuleCat.{u} R)} {a b i : ℤ}
    (hK : TorAmplitude.HasTorAmplitudeCanonical R K a b) (hi : i ∉ Set.Icc a b) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj K) := by
  obtain ⟨L, -, hGE, hLE, ⟨e⟩⟩ :=
    (TorAmplitude.hasTorAmplitudeCanonical_iff_hasFlatRepresentative R K a b).1 hK
  have hLi : IsZero (L.X i) := by
    obtain h | h := lt_or_ge i a
    · exact L.isZero_of_isStrictlyGE a i h
    · exact L.isZero_of_isStrictlyLE b i (not_le.1 fun h' ↦ hi ⟨h, h'⟩)
  exact (ShortComplex.isZero_homology_of_isZero_X₂ (L.sc i) hLi).of_iso
    ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).mapIso e ≪≫
      (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) i).app L)

variable {X : RingedSite.{u, v, w}} [LocallySmall.{w} X.C]
  [HasSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [hd : HasDerivedCategory.{d} (RingedSite.Modules.{u, v, w} X)]
  [(sheafTensor.{u, v, w, w, w} X.O).Additive]
  [∀ M, ((sheafTensor.{u, v, w, w, w} X.O).obj M).Additive]
  [∀ (K L : CochainComplex (RingedSite.Modules.{u, v, w} X) ℤ),
    HomologicalComplex.HasMapBifunctor K L (sheafTensor X.O) (ComplexShape.up ℤ)]

/-- **Tag 0DJJ, part (1).** If `E` has tor-amplitude in `[a, b]`, then so has the stalk `E_Φ` at
every point `Φ`. -/
@[stacks 0DJJ "(1)", sga "6 I 5.6.2" "special case"]
theorem hasTorAmplitudeCanonical_derivedModuleFiber (T : DerivedTensorProduct.{u, v, w, d} X)
    (E : RingedSite.DerivedModules.{u, v, w, d} X) (a b : ℤ) (hamp : HasTorAmplitude T E a b)
    (Φ : X.J.Point.{w}) :
    letI : HasDerivedCategory.{d} (SheafOfModules.{w} (commRingSheafToRingSheaf.{v, u, w} X.O)) :=
        hd
    TorAmplitude.HasTorAmplitudeCanonical ((Φ.presheafFiber (A := CommRingCat.{w})).obj X.O.obj)
      ((derivedModuleFiber Φ X.O).obj E) a b := by
  let : HasDerivedCategory.{d} (SheafOfModules.{w} (commRingSheafToRingSheaf.{v, u, w} X.O)) := hd
  let F := sheafModuleFiberOfCommRing Φ X.O
  obtain ⟨K, hflat, hzero, ⟨e⟩⟩ := exists_flatRepresentative_of_hasTorAmplitude T E a b hamp
  exact (TorAmplitude.hasTorAmplitudeCanonical_iff_hasFlatRepresentative _ _ a b).2
    ⟨(F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K,
      fun i ↦ isFlatModuleStalk_of_isFlat_freeUniverse X.O (K.X i) Φ (hflat i),
      (CochainComplex.isStrictlyGE_iff _ _).2 fun i hi ↦
        F.map_isZero (hzero i (Set.notMem_Icc_of_lt hi)),
      (CochainComplex.isStrictlyLE_iff _ _).2 fun i hi ↦
        F.map_isZero (hzero i (Set.notMem_Icc_of_gt hi)),
      ⟨F.mapDerivedCategory.mapIso e.symm ≪≫ F.mapDerivedCategoryFactors.app K⟩⟩

omit [(sheafTensor.{u, v, w, w, w} X.O).Additive]
  [∀ M, ((sheafTensor.{u, v, w, w, w} X.O).obj M).Additive]
  [∀ (K L : CochainComplex (RingedSite.Modules.{u, v, w} X) ℤ),
    HomologicalComplex.HasMapBifunctor K L (sheafTensor X.O) (ComplexShape.up ℤ)] in
/-- If the stalks of `E` at the points of a conservative family have tor-amplitude in `[a, b]`, then
`E` has no cohomology outside `[a, b]`. -/
theorem isZero_homology_of_forall_derivedModuleFiber
    (E : RingedSite.DerivedModules.{u, v, w, d} X) (a b : ℤ) {t : Type*} (p : t → X.J.Point.{w})
    (hp : (ObjectProperty.ofObj p).IsConservativeFamilyOfPoints)
    (hE : ∀ k : t,
      letI : HasDerivedCategory.{d} (SheafOfModules.{w} (commRingSheafToRingSheaf.{v, u, w} X.O)) :=
          hd
      TorAmplitude.HasTorAmplitudeCanonical (((p k).presheafFiber (A := CommRingCat.{w})).obj
          X.O.obj)
        ((derivedModuleFiber (p k) X.O).obj E) a b)
    (i : ℤ) (hi : i ∉ Set.Icc a b) :
    IsZero ((DerivedCategory.homologyFunctor (RingedSite.Modules.{u, v, w} X) i).obj E) := by
  let : HasDerivedCategory.{d} (SheafOfModules.{w} (commRingSheafToRingSheaf.{v, u, w} X.O)) := hd
  refine isZero_of_forall_isZero_sheafModuleFiber _ hp fun ⟨Ψ, hΨ⟩ ↦ ?_
  obtain ⟨k, rfl⟩ := (ObjectProperty.ofObj_iff p Ψ).1 hΨ
  have h := ((hE k).isZero_homology hi).of_iso
    (((sheafModuleFiberOfCommRing (p k) X.O).mapDerivedCategoryHomologyIso i).app E).symm
  rw [ModuleCat.isZero_iff_subsingleton] at h ⊢
  exact h

omit [(sheafTensor.{u, v, w, w, w} X.O).Additive]
  [∀ M, ((sheafTensor.{u, v, w, w, w} X.O).obj M).Additive]
  [∀ (K L : CochainComplex (RingedSite.Modules.{u, v, w} X) ℤ),
    HomologicalComplex.HasMapBifunctor K L (sheafTensor X.O) (ComplexShape.up ℤ)] in
/-- Let `P` be a bounded above complex of flat modules whose stalk at `Φ` has tor-amplitude in
`[a, b]`. Then the stalk of `P^a / d(P^{a-1})` at `Φ` is flat. -/
theorem isFlatModuleStalk_cokernel (E : RingedSite.DerivedModules.{u, v, w, d} X) (a b : ℤ)
    (Φ : X.J.Point.{w})
    (hE :
      letI : HasDerivedCategory.{d} (SheafOfModules.{w} (commRingSheafToRingSheaf.{v, u, w} X.O)) :=
          hd
      TorAmplitude.HasTorAmplitudeCanonical ((Φ.presheafFiber (A := CommRingCat.{w})).obj X.O.obj)
        ((derivedModuleFiber Φ X.O).obj E) a b)
    (P : CochainComplex (RingedSite.Modules.{u, v, w} X) ℤ) [P.IsStrictlyLE b]
    (hP : ∀ i : ℤ, AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := X.O) (P.X i))
    (e : DerivedCategory.Q.obj P ≅ E) :
    IsFlatModuleStalk Φ X.O (cokernel (P.d (a - 1) a) : RingedSite.Modules.{u, v, w} X) := by
  let : HasDerivedCategory.{d} (SheafOfModules.{w} (commRingSheafToRingSheaf.{v, u, w} X.O)) := hd
  let R := (Φ.presheafFiber (A := CommRingCat.{w})).obj X.O.obj
  let F := sheafModuleFiberOfCommRing Φ X.O
  let P' := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P
  have hrep : TorAmplitude.HasFlatRepresentative (DerivedCategory.Q.obj P') a b :=
    TorAmplitude.hasFlatRepresentative_of_iso
      (F.mapDerivedCategory.mapIso e.symm ≪≫ F.mapDerivedCategoryFactors.app P)
      ((TorAmplitude.hasTorAmplitudeCanonical_iff_hasFlatRepresentative R _ a b).1 hE)
  have : Module.Flat R (cokernel (F.map (P.d (a - 1) a)) : ModuleCat.{w} R) :=
    TorAmplitude.cokernel_flat_of_torAmplitude P' a b
      ⟨b, fun n hn ↦ F.map_isZero (P.isZero_of_isStrictlyLE b n hn)⟩
      (fun n ↦ isFlatModuleStalk_of_isFlat_freeUniverse X.O (P.X n) Φ (hP n))
      ((TorAmplitude.hasTorAmplitude_iff_hasFlatRepresentative
        (TorAmplitude.canonicalTensorComparison R) (TorAmplitude.canonicalTensorIsLeftDerived R)
          _ a b).2 hrep)
  exact Module.Flat.of_linearEquiv (PreservesCokernel.iso F (P.d (a - 1) a)).toLinearEquiv

/-- **Tag 0DJJ, part (2), for a conservative family of points.** If the stalks of `E` at the points
of a conservative family have tor-amplitude in `[a, b]`, then so has `E`. -/
@[sga "4 XVII 4.2.8" "Clause (iii)", sga "6 I 5.6.2" "partial"]
theorem hasTorAmplitude_of_forall_derivedModuleFiber_family
    (T : DerivedTensorProduct.{u, v, w, d} X)
    (E : RingedSite.DerivedModules.{u, v, w, d} X) (a b : ℤ) {t : Type*} (p : t → X.J.Point.{w})
    (hp : (ObjectProperty.ofObj p).IsConservativeFamilyOfPoints)
    (hE : ∀ k : t,
      letI : HasDerivedCategory.{d} (SheafOfModules.{w} (commRingSheafToRingSheaf.{v, u, w} X.O)) :=
          hd
      TorAmplitude.HasTorAmplitudeCanonical (((p k).presheafFiber (A := CommRingCat.{w})).obj
          X.O.obj)
        ((derivedModuleFiber (p k) X.O).obj E) a b) :
    HasTorAmplitude T E a b := by
  have h0 := isZero_homology_of_forall_derivedModuleFiber E a b p hp hE
  have : E.IsLE b := (DerivedCategory.isLE_iff _ _).2 fun i hi ↦ h0 i (Set.notMem_Icc_of_gt hi)
  have : E.IsGE a := (DerivedCategory.isGE_iff _ _).2 fun i hi ↦ h0 i (Set.notMem_Icc_of_lt hi)
  obtain ⟨P, hP, _, ⟨e⟩⟩ := exists_flat_isStrictlyLE E b
  have : P.IsGE a :=
    (DerivedCategory.isGE_Q_obj_iff P a).1 (DerivedCategory.TStructure.t.isGE_of_iso e.symm a)
  have hc : AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := X.O)
      (cokernel (P.d (a - 1) a)) :=
    isFlat_of_forall_isFlatModuleStalk X.O _ p hp fun k ↦
      isFlatModuleStalk_cokernel E a b (p k) (hE k) P hP e
  exact hasTorAmplitude_of_hasTorAmplitudeGE T E a b ((hasTorAmplitudeGE_of_isFlat_cokernel hP hc T
    (kFlat_of_boundedAbove_of_flat X.O P ⟨b, inferInstance⟩ hP)).of_iso e.symm)

/-- **Tag 0DJJ, part (2).** Let `C` have a conservative family of points. If the stalks of `E` at
all points have tor-amplitude in `[a, b]`, then so has `E`. -/
@[stacks 0DJJ "(2)", sga "6 I 5.6.2" "partial", sga "6 III 3.3" "(ii) ⇒ (i)"]
theorem hasTorAmplitude_of_forall_derivedModuleFiber (T : DerivedTensorProduct.{u, v, w, d} X)
    (E : RingedSite.DerivedModules.{u, v, w, d} X) (a b : ℤ) (hX : X.J.HasConservativeFamily.{w})
    (hE : ∀ Φ : X.J.Point.{w},
      letI : HasDerivedCategory.{d} (SheafOfModules.{w} (commRingSheafToRingSheaf.{v, u, w} X.O)) :=
          hd
      TorAmplitude.HasTorAmplitudeCanonical ((Φ.presheafFiber (A := CommRingCat.{w})).obj X.O.obj)
        ((derivedModuleFiber Φ X.O).obj E) a b) :
    HasTorAmplitude T E a b := by
  obtain ⟨S, hS⟩ := hX
  exact hasTorAmplitude_of_forall_derivedModuleFiber_family T E a b id
    ((GrothendieckTopology.isConservativeFamily_iff_ofObj _).1 fun φ hφ ↦ hS φ fun q ↦ hφ q.1) hE

end DCAG.SheafOfModules.DerivedTensorProduct

end
