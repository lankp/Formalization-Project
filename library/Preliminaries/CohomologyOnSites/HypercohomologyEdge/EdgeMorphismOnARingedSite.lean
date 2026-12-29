/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/HypercohomologyEdge/EdgeMorphismOnARingedSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Preliminaries.DerivedCategories.DerivedCategory.Basic
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.Injectives.KInjective.FunctorialResolution
public import Preliminaries.Tags.StacksAttribute

/-!
# The hypercohomology edge morphism on a ringed site

Let `K ∈ D(O)` be a complex of sheaves of modules on a ringed site and `U` an object of the site.
This file constructs the natural edge morphism `H^q(U, K) ⟶ H^0(U, H^q(K))` out of unbounded
derived sections, the morphism in terms of which Stacks 0BKZ is stated, together with the general
comparison machinery it is assembled from.

The construction is in three layers, each stated for an arbitrary left exact additive functor
`F : A ⥤ B` of abelian categories and only specialised to sections at the end.

* On complexes: `F` being left exact, `F` commutes with cycles, so there is a canonical
  comparison `H^q(F K) ⟶ F(H^q K)` (`homologyComparison`), natural in `K`.
* On the homotopy category: that comparison inverts homotopy equivalences, hence descends
  (`homologyComparisonOnHomotopy`).
* On the derived category: if every complex of `A` admits a quasi-isomorphism to a K-injective
  complex, then `RF ⋙ H^q` is again a right derived functor
  (`homologyPostcompose_isRightDerivedFunctor`), so its universal property produces a unique
  natural transformation `RF ⋙ H^q ⟶ H^q ⋙ F` extending the comparison
  (`derivedHomologyComparison`).

## Main definitions

* `DCAG.Cohomology.HypercohomologyEdge.HomologyComparison.homologyComparison`: the comparison
  `H^q(F K) ⟶ F(H^q K)` on complexes.
* `DCAG.Cohomology.HypercohomologyEdge.HomologyComparison.derivedHomologyComparison`: the edge
  morphism `RF ⋙ H^q ⟶ H^q ⋙ F` of an
  unbounded right derived functor.
* `DCAG.Cohomology.HypercohomologyEdge.HomologyComparison.homotopySections` and
  `DCAG.Cohomology.HypercohomologyEdge.HomologyComparison.derivedSections`: the functor whose
  unbounded right derived functor is `RΓ(U, -)`, and that derived functor.

## Main results

* `DCAG.Cohomology.HypercohomologyEdge.HomologyComparison.isIso_cyclesComparison`: the comparison
  on cycles is invertible.
* `DCAG.Cohomology.HypercohomologyEdge.HomologyComparison.derivedHomologyComparison_fac_app`: the
  factorisation that characterises the
  edge morphism.

## Implementation notes

Sections are taken as `SheafOfModules.evaluation`, whose additivity is established here by
unfolding it to the composite of the forgetful functor with evaluation of a presheaf of modules; it
does not synthesise through the name.

The site, morphism, ring-sheaf and module universes are independent, and so is the universe of the
Grothendieck abelian structure. `IsGrothendieckAbelian` is an explicit hypothesis, used only to
produce K-injective resolutions through `DCAG.Injectives.kInjectiveResolutionFunctor`.

Unlike the source, the existence of K-injective resolutions is carried as an explicit
hypothesis `hA` on the general lemmas rather than decided by cases inside the definition of the
edge morphism: the definition is then the canonical comparison unconditionally, instead of
agreeing with it only where resolutions happen to exist.

## References

* [Stacks Project, Tag 0BKZ](https://stacks.math.columbia.edu/tag/0BKZ)
* [Stacks Project, Tag 015J](https://stacks.math.columbia.edu/tag/015J)
* [Stacks Project, Tag 079P](https://stacks.math.columbia.edu/tag/079P)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe vA uA vB uB

namespace DCAG.Cohomology.HypercohomologyEdge.HomologyComparison

variable {A : Type uA} [Category.{vA} A] [Abelian A]
  {B : Type uB} [Category.{vB} B] [Abelian B]
  (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]

section Complexes

/-- The comparison `Z^q(F K) ⟶ F(Z^q K)` on cycles. -/
public noncomputable def cyclesComparison (K : CochainComplex A ℤ) (q : ℤ) :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).cycles q ⟶
      F.obj (K.cycles q) :=
  (KernelFork.isLimitMapConeEquiv
      (KernelFork.ofι (K.iCycles q) (K.iCycles_d q (q + 1))) F
      (isLimitOfPreserves F (K.cyclesIsKernel q (q + 1) (by simp)))).lift
    (KernelFork.ofι (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).iCycles q)
      (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).iCycles_d q (q + 1)))

/-- `F` applied to the inclusion of cycles is a monomorphism. -/
public lemma mono_map_iCycles (K : CochainComplex A ℤ) (q : ℤ) :
    Mono (F.map (K.iCycles q)) :=
  Fork.IsLimit.mono
    (KernelFork.isLimitMapConeEquiv
      (KernelFork.ofι (K.iCycles q) (K.iCycles_d q (q + 1))) F
      (isLimitOfPreserves F (K.cyclesIsKernel q (q + 1) (by simp))))

/-- The cycles comparison followed by `F` applied to the inclusion of cycles is the inclusion of
the cycles of `F K`. -/
@[reassoc]
public lemma cyclesComparison_comp_map_iCycles (K : CochainComplex A ℤ) (q : ℤ) :
    cyclesComparison F K q ≫ F.map (K.iCycles q) =
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).iCycles q :=
  (KernelFork.isLimitMapConeEquiv
      (KernelFork.ofι (K.iCycles q) (K.iCycles_d q (q + 1))) F
      (isLimitOfPreserves F (K.cyclesIsKernel q (q + 1) (by simp)))).fac
    (KernelFork.ofι (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).iCycles q)
      (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).iCycles_d q (q + 1)))
    WalkingParallelPair.zero

/-- The map `F(Z^q K) ⟶ Z^q(F K)` which an additive functor supplies with no exactness
hypothesis; it is inverse to `cyclesComparison`. -/
public noncomputable def cyclesComparisonInv (K : CochainComplex A ℤ) (q : ℤ) :
    F.obj (K.cycles q) ⟶ ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).cycles q :=
  ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).liftCycles
    (F.map (K.iCycles q)) (q + 1) (by simp)
    (by rw [show ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).d q (q + 1) =
        F.map (K.d q (q + 1)) from rfl, ← F.map_comp, K.iCycles_d, F.map_zero])

/-- The cycles comparison is an isomorphism, `F` being left exact. -/
public instance isIso_cyclesComparison (K : CochainComplex A ℤ) (q : ℤ) :
    IsIso (cyclesComparison F K q) := by
  have := mono_map_iCycles F K q
  refine ⟨cyclesComparisonInv F K q, ?_, ?_⟩
  · apply (cancel_mono
      (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).iCycles q)).1
    rw [Category.assoc, cyclesComparisonInv, HomologicalComplex.liftCycles_i,
      cyclesComparison_comp_map_iCycles, Category.id_comp]
  · apply (cancel_mono (F.map (K.iCycles q))).1
    rw [Category.assoc, cyclesComparison_comp_map_iCycles, cyclesComparisonInv,
      HomologicalComplex.liftCycles_i, Category.id_comp]

/-- The cycles comparison is natural. -/
@[reassoc]
public lemma cyclesComparison_naturality {K L : CochainComplex A ℤ} (f : K ⟶ L) (q : ℤ) :
    HomologicalComplex.cyclesMap ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f) q ≫
        cyclesComparison F L q =
      cyclesComparison F K q ≫ F.map (HomologicalComplex.cyclesMap f q) := by
  have := mono_map_iCycles F L q
  apply (cancel_mono (F.map (L.iCycles q))).1
  rw [Category.assoc, cyclesComparison_comp_map_iCycles, HomologicalComplex.cyclesMap_i,
    Category.assoc, ← F.map_comp, HomologicalComplex.cyclesMap_i, F.map_comp,
    cyclesComparison_comp_map_iCycles_assoc]
  rfl

/-- The comparison `H^q(F K) ⟶ F(H^q K)`, together with its defining factorisation through
the projection from cycles. -/
public noncomputable def homologyComparisonData (K : CochainComplex A ℤ) (q : ℤ) :
    { e : ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homology q ⟶
        F.obj (K.homology q) //
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homologyπ q ≫ e =
        cyclesComparison F K q ≫ F.map (K.homologyπ q) } := by
  have := mono_map_iCycles F K q
  have he : ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).toCycles (q - 1) q ≫
      cyclesComparison F K q = F.map (K.toCycles (q - 1) q) := by
    apply (cancel_mono (F.map (K.iCycles q))).1
    rw [Category.assoc, cyclesComparison_comp_map_iCycles, ← F.map_comp, K.toCycles_i]
    exact ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).toCycles_i (q - 1) q
  refine CokernelCofork.IsColimit.desc'
    (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homologyIsCokernel (q - 1) q (by simp))
    (cyclesComparison F K q ≫ F.map (K.homologyπ q)) ?_
  rw [← Category.assoc, he, ← F.map_comp, K.toCycles_comp_homologyπ, F.map_zero]

/-- The comparison `H^q(F K) ⟶ F(H^q K)` for a left exact additive functor `F`. -/
public noncomputable def homologyComparison (K : CochainComplex A ℤ) (q : ℤ) :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homology q ⟶
      F.obj (K.homology q) :=
  (homologyComparisonData F K q).1

/-- The projection from cycles followed by the homology comparison equals the cycles comparison
followed by `F` applied to the projection from cycles. -/
@[reassoc]
public lemma homologyπ_comp_homologyComparison (K : CochainComplex A ℤ) (q : ℤ) :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homologyπ q ≫
        homologyComparison F K q =
      cyclesComparison F K q ≫ F.map (K.homologyπ q) :=
  (homologyComparisonData F K q).2

/-- The homology comparison is natural. -/
@[reassoc]
public lemma homologyComparison_naturality {K L : CochainComplex A ℤ} (f : K ⟶ L) (q : ℤ) :
    HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f) q ≫
        homologyComparison F L q =
      homologyComparison F K q ≫ F.map (HomologicalComplex.homologyMap f q) := by
  apply (cancel_epi (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homologyπ q)).1
  rw [← Category.assoc, HomologicalComplex.homologyπ_naturality, Category.assoc,
    homologyπ_comp_homologyComparison, ← Category.assoc, cyclesComparison_naturality,
    Category.assoc, ← F.map_comp, ← HomologicalComplex.homologyπ_naturality, F.map_comp,
    homologyπ_comp_homologyComparison_assoc]

/-! ### Naturality in the functor

`cyclesComparison_naturality` and `homologyComparison_naturality` are naturality in the
**complex**, with the functor fixed. The lemmas below are naturality in the **functor**, along a
natural transformation `α : F ⟶ G` of two left exact additive functors, with the complex fixed. -/

/-- The homology comparison as a natural transformation of functors on cochain complexes. -/
public noncomputable def homologyComparisonNatTrans (q : ℤ) :
    F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        HomologicalComplex.homologyFunctor B (ComplexShape.up ℤ) q ⟶
      HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) q ⋙ F where
  app K := homologyComparison F K q
  naturality _ _ f := homologyComparison_naturality F f q

end Complexes

section Homotopy

/-- The homology comparison descends to the homotopy category. -/
public noncomputable def homologyComparisonOnHomotopy (q : ℤ) :
    F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        HomotopyCategory.homologyFunctor B (ComplexShape.up ℤ) q ⟶
      HomotopyCategory.homologyFunctor A (ComplexShape.up ℤ) q ⋙ F := by
  let c := ComplexShape.up ℤ
  let QA := HomotopyCategory.quotient A c
  let QB := HomotopyCategory.quotient B c
  let hB := HomotopyCategory.homologyFunctor B c q
  let Fcomp := F.mapHomologicalComplex c
  let Fhom := F.mapHomotopyCategory c
  let eL : QA ⋙ HomotopyCategory.homologyFunctor A c q ⋙ F ≅
      HomologicalComplex.homologyFunctor A c q ⋙ F :=
    Functor.isoWhiskerRight (HomotopyCategory.homologyFunctorFactors A c q) F
  let eR : QA ⋙ Fhom ⋙ hB ≅ Fcomp ⋙ HomologicalComplex.homologyFunctor B c q :=
    (Functor.associator QA Fhom hB).symm ≪≫
      Functor.isoWhiskerRight (Functor.mapHomotopyCategoryFactors F c) hB ≪≫
      Functor.associator Fcomp QB hB ≪≫
      Functor.isoWhiskerLeft Fcomp (HomotopyCategory.homologyFunctorFactors B c q)
  exact Localization.liftNatTrans QA (HomologicalComplex.homotopyEquivalences A c)
    (QA ⋙ Fhom ⋙ hB) (QA ⋙ HomotopyCategory.homologyFunctor A c q ⋙ F)
    (Fhom ⋙ hB) (HomotopyCategory.homologyFunctor A c q ⋙ F)
    (eR.hom ≫ homologyComparisonNatTrans F q ≫ eL.inv)

/-- The descended comparison is invertible at (the image of) a cochain complex whose homology
comparison is invertible. -/
public lemma isIso_homologyComparisonOnHomotopy_app (K : CochainComplex A ℤ) (q : ℤ)
    [IsIso (homologyComparison F K q)] :
    IsIso ((homologyComparisonOnHomotopy F q).app
      ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K)) := by
  have : IsIso ((homologyComparisonNatTrans F q).app K) :=
    inferInstanceAs (IsIso (homologyComparison F K q))
  rw [homologyComparisonOnHomotopy, Localization.liftNatTrans_app]
  simp only [NatTrans.comp_app]
  infer_instance

end Homotopy

section Derived

variable [HasDerivedCategory A] [HasDerivedCategory B]

/-- Postcomposing a right derived functor with a homology functor again gives a right derived
functor, provided every complex admits a quasi-isomorphism to a K-injective complex. -/
public theorem homologyPostcompose_isRightDerivedFunctor
    (G : HomotopyCategory A (ComplexShape.up ℤ) ⥤ DerivedCategory B)
    (R : DerivedCategory A ⥤ DerivedCategory B) (α : G ⟶ DerivedCategory.Qh ⋙ R)
    [R.IsRightDerivedFunctor α (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
    (hA : ∀ K : CochainComplex A ℤ, ∃ (I : CochainComplex A ℤ) (f : K ⟶ I),
      I.IsKInjective ∧ QuasiIso f) (q : ℤ) :
    (R ⋙ DerivedCategory.homologyFunctor B q).IsRightDerivedFunctor
      (Functor.whiskerRight α (DerivedCategory.homologyFunctor B q) ≫
        (Functor.associator _ _ _).hom)
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) := by
  let c := ComplexShape.up ℤ
  let QA : HomotopyCategory A c ⥤ DerivedCategory A := DerivedCategory.Qh
  let Q := HomotopyCategory.quotient A c
  let W := HomotopyCategory.quasiIso A c
  let H := DerivedCategory.homologyFunctor B q
  let G' := G ⋙ H
  have hpt :=
    Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective G' hA
  have : G'.HasPointwiseRightDerivedFunctor W := hpt.1
  have : G'.HasRightDerivedFunctor W := inferInstance
  let R' := G'.totalRightDerived QA W
  let β := G'.totalRightDerivedUnit QA W
  let α' := Functor.whiskerRight α H ≫ (Functor.associator _ _ _).hom
  let τ := R'.rightDerivedDesc β W (R ⋙ H) α'
  have hτ : ∀ X, IsIso (τ.app X) := by
    intro X
    rw [← NatTrans.isIso_app_iff_of_iso τ (QA.objObjPreimageIso X)]
    obtain ⟨K, hK⟩ := HomotopyCategory.quotient_obj_surjective (QA.objPreimage X)
    rw [← hK]
    obtain ⟨I, f, hI, hf⟩ := hA K
    have hinv : IsIso (QA.map (Q.map f)) :=
      Localization.inverts QA W _
        ((HomotopyCategory.quotient_map_mem_quasiIso_iff f).2 hf)
    rw [NatTrans.isIso_app_iff_of_iso τ (asIso (QA.map (Q.map f)))]
    have hβ : IsIso (β.app (Q.obj I)) :=
      hpt.2 (D := DerivedCategory A) (L := QA) R' β I hI
    have hα : IsIso (α.app (Q.obj I)) :=
      (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective
        G hA).2 (D := DerivedCategory A) (L := QA) R α I hI
    have hα' : IsIso (α'.app (Q.obj I)) := by
      dsimp [α']
      infer_instance
    have hfac : β.app (Q.obj I) ≫ τ.app (QA.obj (Q.obj I)) = α'.app (Q.obj I) := by
      simpa [τ] using R'.rightDerived_fac_app β W (R ⋙ H) α' (Q.obj I)
    exact IsIso.of_isIso_fac_left hfac
  exact (Functor.isRightDerivedFunctor_iff_isIso_rightDerivedDesc
    (RF := R') (α := β) (W := W) (G := R ⋙ H) (β := α')).2 (NatIso.isIso_of_isIso_app τ)

/-- The homology comparison, transported to the source of the universal property of the
unbounded right derived functor. -/
public noncomputable def homotopyHomologyComparisonToDerived (q : ℤ) :
    (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) ⋙
        DerivedCategory.homologyFunctor B q ⟶
      DerivedCategory.Qh ⋙ DerivedCategory.homologyFunctor A q ⋙ F := by
  let c := ComplexShape.up ℤ
  let Fh := F.mapHomotopyCategory c
  let HA := DerivedCategory.homologyFunctor A q
  let HB := DerivedCategory.homologyFunctor B q
  let QA : HomotopyCategory A c ⥤ DerivedCategory A := DerivedCategory.Qh
  let QB : HomotopyCategory B c ⥤ DerivedCategory B := DerivedCategory.Qh
  let eSource : (Fh ⋙ QB) ⋙ HB ≅ Fh ⋙ HomotopyCategory.homologyFunctor B c q :=
    Functor.associator Fh QB HB ≪≫
      Functor.isoWhiskerLeft Fh (DerivedCategory.homologyFunctorFactorsh B q)
  let eTarget : (QA ⋙ HA) ⋙ F ≅ HomotopyCategory.homologyFunctor A c q ⋙ F :=
    Functor.isoWhiskerRight (DerivedCategory.homologyFunctorFactorsh A q) F
  exact eSource.hom ≫ homologyComparisonOnHomotopy F q ≫ eTarget.inv ≫
    (Functor.associator QA HA F).hom

/-- **The hypercohomology edge morphism** `H^q(RF K) ⟶ F(H^q K)` of an unbounded right derived
functor: the unique natural transformation out of `RF ⋙ H^q`, as a right derived functor of
`K ↦ H^q(F K)`, extending the homology comparison on the homotopy category. -/
public noncomputable def derivedHomologyComparison
    (R : DerivedCategory A ⥤ DerivedCategory B)
    (α : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ R)
    [R.IsRightDerivedFunctor α (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
    (hA : ∀ K : CochainComplex A ℤ, ∃ (I : CochainComplex A ℤ) (f : K ⟶ I),
      I.IsKInjective ∧ QuasiIso f) (q : ℤ) :
    R ⋙ DerivedCategory.homologyFunctor B q ⟶ DerivedCategory.homologyFunctor A q ⋙ F :=
  have := homologyPostcompose_isRightDerivedFunctor _ R α hA q
  (R ⋙ DerivedCategory.homologyFunctor B q).rightDerivedDesc
    (Functor.whiskerRight α (DerivedCategory.homologyFunctor B q) ≫
      (Functor.associator _ _ _).hom)
    (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))
    (DerivedCategory.homologyFunctor A q ⋙ F) (homotopyHomologyComparisonToDerived F q)

/-- The defining factorisation of `derivedHomologyComparison`. -/
public lemma derivedHomologyComparison_fac_app
    (R : DerivedCategory A ⥤ DerivedCategory B)
    (α : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ R)
    [R.IsRightDerivedFunctor α (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
    (hA : ∀ K : CochainComplex A ℤ, ∃ (I : CochainComplex A ℤ) (f : K ⟶ I),
      I.IsKInjective ∧ QuasiIso f) (q : ℤ)
    (K : HomotopyCategory A (ComplexShape.up ℤ)) :
    (DerivedCategory.homologyFunctor B q).map (α.app K) ≫
        (derivedHomologyComparison F R α hA q).app (DerivedCategory.Qh.obj K) =
      (homotopyHomologyComparisonToDerived F q).app K := by
  have := homologyPostcompose_isRightDerivedFunctor _ R α hA q
  simpa [derivedHomologyComparison] using
    (R ⋙ DerivedCategory.homologyFunctor B q).rightDerived_fac_app
      (Functor.whiskerRight α (DerivedCategory.homologyFunctor B q) ≫
        (Functor.associator _ _ _).hom)
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))
      (DerivedCategory.homologyFunctor A q ⋙ F) (homotopyHomologyComparisonToDerived F q) K

/-! ### Naturality of the edge morphism in the functor

The lemmas below are naturality in the **functor**, along a natural transformation `α : F ⟶ G` of
two left exact additive functors, of `homotopyHomologyComparisonToDerived` and of the edge morphism
`derivedHomologyComparison`. -/

/-- The comparison transported to the derived level is invertible at (the image of) a complex
whose own homology comparison is invertible. -/
public lemma isIso_homotopyHomologyComparisonToDerived_app (K : CochainComplex A ℤ) (q : ℤ)
    [IsIso (homologyComparison F K q)] :
    IsIso ((homotopyHomologyComparisonToDerived F q).app
      ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K)) := by
  have := isIso_homologyComparisonOnHomotopy_app F K q
  rw [homotopyHomologyComparisonToDerived]
  simp only [NatTrans.comp_app]
  infer_instance

/-- **The edge morphism is invertible at a K-injective complex whose homology comparison is
invertible.** -/
public lemma isIso_derivedHomologyComparison_app_of_isKInjective
    (R : DerivedCategory A ⥤ DerivedCategory B)
    (α : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ R)
    [R.IsRightDerivedFunctor α (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
    (hA : ∀ K : CochainComplex A ℤ, ∃ (I : CochainComplex A ℤ) (f : K ⟶ I),
      I.IsKInjective ∧ QuasiIso f) (q : ℤ)
    (I : CochainComplex A ℤ) (hI : I.IsKInjective) [IsIso (homologyComparison F I q)] :
    IsIso ((derivedHomologyComparison F R α hA q).app
      (DerivedCategory.Qh.obj ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I))) := by
  have hα : IsIso (α.app ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I)) :=
    (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective
      (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) hA).2
      (D := DerivedCategory A) (L := DerivedCategory.Qh) R α I hI
  have htarget := isIso_homotopyHomologyComparisonToDerived_app F I q
  have hfac := derivedHomologyComparison_fac_app F R α hA q
    ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I)
  exact IsIso.of_isIso_fac_left hfac

end Derived

section SiteSections

open Opposite

universe u v wRing wModule g

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

attribute [local instance] HasDerivedCategory.standard

/-- Evaluation of a sheaf of modules at an object of the site is additive. -/
public instance evaluation_additive (O : Sheaf J RingCat.{wRing}) (X : Cᵒᵖ) :
    (SheafOfModules.evaluation.{wModule} O X).Additive := by
  dsimp [SheafOfModules.evaluation]
  infer_instance

/-- Every complex of sheaves of modules over a Grothendieck abelian category of modules admits
a quasi-isomorphism to a K-injective complex. -/
public lemma exists_quasiIso_isKInjective_sheafOfModules (O : Sheaf J RingCat.{wRing})
    [HasSheafify J AddCommGrpCat.{wModule}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{wModule}]
    [IsGrothendieckAbelian.{g} (SheafOfModules.{wModule} O)]
    (K : CochainComplex (SheafOfModules.{wModule} O) ℤ) :
    ∃ (I : CochainComplex (SheafOfModules.{wModule} O) ℤ) (f : K ⟶ I),
      I.IsKInjective ∧ QuasiIso f :=
  ⟨(DCAG.Injectives.kInjectiveResolutionFunctor (SheafOfModules.{wModule} O)).obj K,
    (DCAG.Injectives.kInjectiveResolutionInclusion (SheafOfModules.{wModule} O)).app K,
    inferInstance, inferInstance⟩

/-- The homotopy-category functor whose unbounded right derived functor is derived sections
over an object of the site. -/
public noncomputable abbrev homotopySections (O : Sheaf J RingCat.{wRing}) (U : C)
    [HasSheafify J AddCommGrpCat.{wModule}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{wModule}] :
    HomotopyCategory (SheafOfModules.{wModule} O) (ComplexShape.up ℤ) ⥤
      DerivedCategory (ModuleCat.{wModule} (O.obj.obj (op U))) :=
  (SheafOfModules.evaluation O (op U)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh

/-- **Unbounded derived sections over an object of a ringed site**, `RΓ(U, -)`. -/
public noncomputable abbrev derivedSections (O : Sheaf J RingCat.{wRing}) (U : C)
    [HasSheafify J AddCommGrpCat.{wModule}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{wModule}]
    [(homotopySections O U).HasRightDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{wModule} O) (ComplexShape.up ℤ))] :
    DerivedCategory (SheafOfModules.{wModule} O) ⥤
      DerivedCategory (ModuleCat.{wModule} (O.obj.obj (op U))) :=
  (homotopySections O U).totalRightDerived DerivedCategory.Qh
    (HomotopyCategory.quasiIso (SheafOfModules.{wModule} O) (ComplexShape.up ℤ))

end SiteSections

end DCAG.Cohomology.HypercohomologyEdge.HomologyComparison

end
