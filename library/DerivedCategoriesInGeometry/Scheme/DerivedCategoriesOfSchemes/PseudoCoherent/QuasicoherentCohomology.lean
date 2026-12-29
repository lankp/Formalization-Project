/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/QuasicoherentCohomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentLocal
public import Preliminaries.CohomologyOfSheaves.SheafLevel
public import SchemeTheory.Schemes.AffineQcohPushforward.Colimits
public import SchemeTheory.Schemes.QcohLimits.Basic
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.MoreOnAlgebra.PseudoCoherentRelative.TildeOpenImmersion
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.NestedRestriction
public import SchemeTheory.Schemes.QcohLimits.ClosedUnderKernels
public import SchemeTheory.Schemes.QcohLimits.ClosedUnderCokernels

/-!
# Quasi-coherence of the cohomology of a pseudo-coherent complex

Let `X` be a scheme and let `E` be an `m`-pseudo-coherent object of `D(𝒪_X)`. Then `H^i(E)` is a
quasi-coherent `𝒪_X`-module for every `i > m`, and every point of `X` has a neighbourhood on
which `H^m(E)` is a quotient of a quasi-coherent module. Consequently a pseudo-coherent object
of `D(𝒪_X)` has quasi-coherent cohomology in every degree, that is, lies in `D_QCoh(𝒪_X)`.

## Main results

* `AlgebraicGeometry.isQuasicoherent_homology_of_isStrictlyPerfect`: the cohomology of a strictly
  perfect complex on a scheme is quasi-coherent.
* `AlgebraicGeometry.isQuasicoherent_homology_of_isPseudoCoherentFrom`: `H^i(E)` is
  quasi-coherent for `i > m`.
* `AlgebraicGeometry.isQuasicoherentDerived_of_isPseudoCoherent`: a pseudo-coherent object lies
  in the full subcategory of `D(𝒪_X)` cut out by quasi-coherence of all cohomology sheaves.

## References

* [The Stacks Project, Lemma 36.10.1 (08E5)](https://stacks.math.columbia.edu/tag/08E5)
* [The Stacks Project, Definition 20.46.4 (08CB)](https://stacks.math.columbia.edu/tag/08CB)
* [The Stacks Project, Definition 20.46.1 (08C4)](https://stacks.math.columbia.edu/tag/08C4)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry

universe u d

/-- A retract `E` of `F` is the kernel of `𝟙 F - r ≫ i`, the complementary idempotent of the
retraction. -/
private def retractIsoKernel {C : Type*} [Category C] [Preadditive C] [HasKernels C] {E F : C}
    (r : Retract E F) : E ≅ kernel (𝟙 F - r.r ≫ r.i) where
  hom := kernel.lift (𝟙 F - r.r ≫ r.i) r.i (by
    rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, r.retract,
      Category.id_comp, sub_self])
  inv := kernel.ι (𝟙 F - r.r ≫ r.i) ≫ r.r
  hom_inv_id := by simp [r.retract]
  inv_hom_id := by
    apply (cancel_mono (kernel.ι (𝟙 F - r.r ≫ r.i))).1
    have hk := kernel.condition (𝟙 F - r.r ≫ r.i)
    rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero] at hk
    simpa only [Category.assoc, kernel.lift_ι, Category.id_comp] using hk.symm

/-- A finite free `𝒪_X`-module on a scheme is quasi-coherent. -/
private lemma isQuasicoherent_finiteFree (X : Scheme.{u}) (n : ℕ) :
    (StrictlyPerfect.finiteFree X.toRingedSpace n).IsQuasicoherent := by
  let e : StrictlyPerfect.finiteFree X.toRingedSpace n ≅
      SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin n)) :=
    biproduct.isoCoproduct _ ≪≫ (Sigma.reindex Equiv.ulift
      (fun _ : Fin n ↦ SheafOfModules.unit X.ringCatSheaf)).symm
  exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso e.symm inferInstance

/-- A direct summand of a finite free `𝒪_X`-module on a scheme is quasi-coherent. -/
private lemma isQuasicoherent_of_isDirectSummandOfFiniteFree (X : Scheme.{u})
    {M : StrictlyPerfect.OXMod.{u, u, u} X.toRingedSpace}
    (hM : StrictlyPerfect.IsDirectSummandOfFiniteFree M) : M.IsQuasicoherent := by
  let P := SheafOfModules.isQuasicoherent X.ringCatSheaf
  obtain ⟨n, ⟨r⟩⟩ := (StrictlyPerfect.isDirectSummandOfFiniteFree_iff_retract M).1 hM
  have hF : P (StrictlyPerfect.finiteFree X.toRingedSpace n) := isQuasicoherent_finiteFree X n
  exact P.prop_of_iso (retractIsoKernel r).symm (P.prop_kernel _ hF hF)

/-- The cohomology of a strictly perfect complex on a scheme is quasi-coherent. -/
public lemma isQuasicoherent_homology_of_isStrictlyPerfect (X : Scheme.{u})
    (K : CochainComplex (StrictlyPerfect.OXMod.{u, u, u} X.toRingedSpace) ℤ)
    (hK : StrictlyPerfect.IsStrictlyPerfect K) (i : ℤ) : (K.homology i).IsQuasicoherent := by
  let P := SheafOfModules.isQuasicoherent X.ringCatSheaf
  have hcycles : P (K.cycles i) :=
    P.prop_of_iso
      (IsLimit.conePointUniqueUpToIso (kernelIsKernel (K.d i (i + 1)))
        (K.cyclesIsKernel i (i + 1) (by simp)))
      (P.prop_kernel _ (isQuasicoherent_of_isDirectSummandOfFiniteFree X (hK.directSummand i))
        (isQuasicoherent_of_isDirectSummandOfFiniteFree X (hK.directSummand (i + 1))))
  exact P.prop_of_isColimit_cokernelCofork (K.homologyIsCokernel (i - 1) i (by simp))
    (isQuasicoherent_of_isDirectSummandOfFiniteFree X (hK.directSummand (i - 1))) hcycles

/-- The `i`-th cohomology of the restriction of a complex to an open subspace is the restriction
of its `i`-th cohomology. -/
private def restrictComplexHomologyIso (X : RingedSpace.{u, u}) (U : Opens X.carrier)
    (K : CochainComplex (StrictlyPerfect.OXMod.{u, u, u} X) ℤ) (i : ℤ)
    [HomologicalComplex.HasHomology K i]
    [HomologicalComplex.HasHomology (RingedSpace.restrictComplex K U) i] :
    (RingedSpace.restrictComplex K U).homology i ≅
      (RingedSpace.restrictModules X U).obj (K.homology i) :=
  letI : (RingedSpace.restrictModules.{u, u} X U).PreservesHomology :=
    RingedSpace.restrictModules_preservesHomology X U
  (K.sc i).mapHomologyIso (RingedSpace.restrictModules X U)

/-- The `i`-th cohomology of the restriction of a complex to an open subscheme is the restriction
of its `i`-th cohomology, as a module on the open subscheme. -/
private def restrictComplexHomologyIsoRestrictFunctor (X : Scheme.{u}) (U : X.Opens)
    (K : CochainComplex (StrictlyPerfect.OXMod.{u, u, u} X.toRingedSpace) ℤ) (i : ℤ) :
    (RingedSpace.restrictComplex K U).homology i ≅
      (Scheme.Modules.restrictFunctor U.ι).obj (K.homology i) :=
  restrictComplexHomologyIso X.toRingedSpace U K i ≪≫
    (RingedSpace.restrictModulesIsoRestrictFunctor X U).app (K.homology i)

/-- The cohomology of a complex is the cohomology of the object of the derived category it
represents. -/
private def homologyIsoOfIso (X : Scheme.{u})
    [HasDerivedCategory.{d} (StrictlyPerfect.OXMod.{u, u, u} X.toRingedSpace)]
    (K : CochainComplex (StrictlyPerfect.OXMod.{u, u, u} X.toRingedSpace) ℤ)
    (E : DerivedCategory (StrictlyPerfect.OXMod.{u, u, u} X.toRingedSpace))
    (e : (DerivedCategory.Q).obj K ≅ E) (i : ℤ) :
    K.homology i ≅ ((DerivedCategory.homologyFunctor
      (StrictlyPerfect.OXMod.{u, u, u} X.toRingedSpace) i).obj E) :=
  ((DerivedCategory.homologyFunctorFactors
    (StrictlyPerfect.OXMod.{u, u, u} X.toRingedSpace) i).app K).symm ≪≫
    (DerivedCategory.homologyFunctor _ i).mapIso e

/-- Let `X` be a scheme and let `E` be an `m`-pseudo-coherent object of `D(𝒪_X)`. Then the
cohomology sheaf `H^i(E)` is a quasi-coherent `𝒪_X`-module for every `i > m`. -/
public theorem isQuasicoherent_homology_of_isPseudoCoherentFrom (X : Scheme.{u})
    [HasDerivedCategory.{d} (StrictlyPerfect.OXMod.{u, u, u} X.toRingedSpace)]
    (E : DerivedCategory (StrictlyPerfect.OXMod.{u, u, u} X.toRingedSpace)) (m i : ℤ)
    (hE : RingedSpace.IsPseudoCoherentFrom (X := X.toRingedSpace) E m) (hi : m < i) :
    ((DerivedCategory.homologyFunctor
      (StrictlyPerfect.OXMod.{u, u, u} X.toRingedSpace) i).obj E).IsQuasicoherent := by
  obtain ⟨K, hK, ⟨e⟩⟩ := hE
  choose U hxU P hP α hα _ using hK
  let W : X → X.Opens := fun x ↦ U x
  have hcover : ⨆ x : X, W x = ⊤ := by
    refine SetLike.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    simpa only [Opens.mem_iSup] using ⟨x, hxU x⟩
  have hKq : (K.homology i).IsQuasicoherent := by
    refine DCAG.Modules.isQuasicoherent_of_restrict (K.homology i) W hcover fun x ↦ ?_
    have hlocal : ((RingedSpace.restrictComplex K (U x)).homology i).IsQuasicoherent :=
      (SheafOfModules.isQuasicoherent
        (StrictlyPerfect.structureSheafOfRings
          (X.toRingedSpace.restrict (U x).isOpenEmbedding))).prop_of_iso
        (@asIso _ _ _ _ (HomologicalComplex.homologyMap (α x) i) (hα x i hi))
        (isQuasicoherent_homology_of_isStrictlyPerfect (W x).toScheme (P x) (hP x) i)
    exact (SheafOfModules.isQuasicoherent ((W x).sheafRestrict.obj X.ringCatSheaf)).prop_of_iso
      (restrictComplexHomologyIsoRestrictFunctor X (U x) K i) hlocal
  exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    (homologyIsoOfIso X K E e i) hKq

/-- A pseudo-coherent object of `D(𝒪_X)` on a scheme has quasi-coherent cohomology in every
degree, that is, it belongs to `D_QCoh(𝒪_X)`. -/
public theorem isQuasicoherentDerived_of_isPseudoCoherent (X : Scheme.{u})
    [HasDerivedCategory.{d} (StrictlyPerfect.OXMod.{u, u, u} X.toRingedSpace)]
    (E : DerivedCategory (StrictlyPerfect.OXMod.{u, u, u} X.toRingedSpace))
    (hE : RingedSpace.IsPseudoCoherent (X := X.toRingedSpace) E) :
    DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherent
        (StrictlyPerfect.structureSheafOfRings X.toRingedSpace)) E := by
  obtain ⟨K, hK, ⟨e⟩⟩ := hE
  change ∀ i : ℤ, ((DerivedCategory.homologyFunctor
    (StrictlyPerfect.OXMod.{u, u, u} X.toRingedSpace) i).obj E).IsQuasicoherent
  exact fun i ↦ isQuasicoherent_homology_of_isPseudoCoherentFrom X E (i - 1) i
    ⟨K, hK (i - 1), ⟨e⟩⟩ (by lia)

end AlgebraicGeometry

end
