/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/CompleteIntersection/RegularSequenceQuotient.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Preliminaries.DerivedCategories.Embedding.ExtendMap
public import Preliminaries.MoreOnAlgebra.Tor.InDegree
public import Preliminaries.MoreOnAlgebra.KFlat.ProjectiveResolution
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleTensor
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorLargeUniverse
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Comparison
public import Preliminaries.MoreOnAlgebra.TorAmplitude.FlatRepresentative

/-!
# Vanishing of `Tor` and flat representatives

If the groups $\mathrm{Tor}_p(M, N)$ vanish for $p > n$ and $F$ is a bounded above complex of flat
modules that represents $M$, then $F \otimes N$ has cohomology in degrees $[-n, 0]$ only.

## Main results

* `DCAG.CompleteIntersection.isZero_tensorComplex_of_eventualTor`: this vanishing.

## References

* [Stacks Project, Tag 09PX](https://stacks.math.columbia.edu/tag/09PX)
-/

@[expose] public section

namespace DCAG.CompleteIntersection

open CategoryTheory CategoryTheory.Limits
open CochainComplex.Tor
attribute [local instance] HasDerivedCategory.standard

universe u v

open CategoryTheory.MonoidalCategory HomologicalComplex
open TotalTensorComplex.SingleTensor

private noncomputable def tensorResolutionHomologyIso
    {R : Type u} [CommRing R]
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (hK : K.KFlat)
    (Z : ModuleCat.{u} R) {P : CochainComplex (ModuleCat.{u} R) ℤ}
    (ε : P ⟶ (single _ (ComplexShape.up ℤ) 0).obj Z) [QuasiIso ε] (n : ℤ) :
    (HomologicalComplex.mapBifunctor K P (moduleTensorBifunctor R)
      (ComplexShape.up ℤ)).homology n ≅
      (((tensorLeft Z).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homology n := by
  have hε := CochainComplex.DerivedTensor.quasiIso_tright_map K hK ε
  have : QuasiIsoAt ((CochainComplex.trightCochain K).map ε) n := hε.quasiIsoAt n
  exact homologyMapIso (CochainComplex.DerivedTensor.tensorFlipIso K P) n ≪≫
    isoOfQuasiIsoAt ((CochainComplex.trightCochain K).map ε) n ≪≫
      homologyMapIso (singleTensorIso Z K) n

private theorem isZero_torInDegree_of_neg {R : Type u} [CommRing R] {n : ℤ}
    (hn : n < 0) (X Y : ModuleCat.{u} R) :
    IsZero (CochainComplex.Tor.TorInDegree R n X Y) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  unfold CochainComplex.Tor.TorInDegree
  simp only [dite_eq_right (show ¬ 0 ≤ n by lia)]
  infer_instance

/-- Tensoring a complex with a module on the left preserves vanishing of homology where the
complex vanishes. -/
private theorem isZero_homology_tensorLeft_of_isZero_X {R : Type u} [CommRing R]
    (N : ModuleCat.{u} R) (K : CochainComplex (ModuleCat.{u} R) ℤ) {i : ℤ} (h : IsZero (K.X i)) :
    IsZero ((((tensorLeft N).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homology i) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _ ((tensorLeft N).map_isZero h)

/-- `Tor` as the homology of a tensor product with a projective resolution, in all degrees. -/
private noncomputable def homologyIsoTorInDegree {R : Type u} [CommRing R] (M : ModuleCat.{u} R)
    {X : ModuleCat.{u} R} (Q : ProjectiveResolution X) (n : ℤ) :
    (((tensorLeft M).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      Q.cochainComplex).homology (-n) ≅ CochainComplex.Tor.TorInDegree R n M X := by
  by_cases hn : 0 ≤ n
  · let F := (CochainComplex.Tor.moduleTensorBifunctor R).obj M
    let C := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj Q.complex
    have he : ComplexShape.embeddingDownNat.f n.toNat = -n :=
      congrArg Neg.neg (Int.toNat_of_nonneg hn)
    have e : (((tensorLeft M).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        Q.cochainComplex).homology (-n) ≅ (F.leftDerived n.toNat).obj X :=
      homologyMapIso (HomologicalComplex.mapHomologicalComplexExtendIso (tensorLeft M)
        Q.complex ComplexShape.embeddingDownNat).symm (-n) ≪≫
        HomologicalComplex.extendHomologyIso C ComplexShape.embeddingDownNat he ≪≫
        (Q.isoLeftDerivedObj F n.toNat).symm
    simpa only [CochainComplex.Tor.TorInDegree, dite_eq_left hn] using e
  · exact (isZero_homology_tensorLeft_of_isZero_X M _
      (CochainComplex.isZero_of_isStrictlyLE Q.cochainComplex 0 (-n) (by lia))).iso
      (isZero_torInDegree_of_neg (by lia) M X)

/-- `Tor` as the homology of a tensor product with a K-flat complex that represents the first
argument. -/
private noncomputable def homologyIsoTorInDegreeOfKFlat {R : Type u} [CommRing R]
    {M : ModuleCat.{u} R} {P : CochainComplex (ModuleCat.{u} R) ℤ}
    (ε : P ⟶ (single _ (ComplexShape.up ℤ) 0).obj M) [QuasiIso ε]
    (hP : P.KFlat) (X : ModuleCat.{u} R) (n : ℤ) :
    (((tensorLeft X).mapHomologicalComplex (ComplexShape.up ℤ)).obj P).homology (-n) ≅
      CochainComplex.Tor.TorInDegree R n M X :=
  let Q := ProjectiveResolution.of X
  (tensorResolutionHomologyIso P hP X Q.π' (-n)).symm ≪≫
    homologyMapIso (CochainComplex.DerivedTensor.tensorFlipIso P Q.cochainComplex) (-n) ≪≫
    tensorResolutionHomologyIso Q.cochainComplex
      (_root_.CochainComplex.KFlat.kFlat_projectiveResolution Q) M ε (-n) ≪≫
    homologyIsoTorInDegree M Q n

private theorem kFlat_of_boundedAbove {R : Type u} [CommRing R]
    (F : CochainComplex (ModuleCat.{u} R) ℤ)
    (hFbd : DCAG.TorAmplitude.BoundedAbove F)
    (hFflat : DCAG.TorAmplitude.IsComplexOfFlats F) : F.KFlat := by
  obtain ⟨b, hb⟩ := hFbd
  have : F.IsStrictlyLE b := by
    rw [CochainComplex.isStrictlyLE_iff]
    exact hb
  have : ∀ i : ℤ, Module.Flat R (F.X i) := hFflat
  exact CochainComplex.KFlat.kFlat_of_flat F b

private theorem isZero_derivedTensor_homology_iff {R : Type u} [CommRing R]
    (E : CochainComplex (ModuleCat.{u} R) ℤ) (hE : E.KFlat)
    (M : ModuleCat.{u} R) (i : ℤ) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj
      (((CochainComplex.DerivedTensor.canonicalDerivedTensorProduct R).tensor.obj
        (DerivedCategory.Q.obj E)).obj
        ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj M))) ↔
      IsZero ((DCAG.TorAmplitude.tensorComplex E M).homology i) := by
  let T := CochainComplex.DerivedTensor.canonicalDerivedTensorProduct R
  obtain ⟨P, m, π, hPLE, hPproj, hπ⟩ :=
    DCAG.TorAmplitude.exists_projective_resolution
      ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj M) 0
  have hPKF : P.KFlat := DCAG.TorAmplitude.kFlat_of_isStrictlyLE_projective
    P m hPproj
  have hq : QuasiIso ((tensorLeft E).map π) :=
    DCAG.TorAmplitude.quasiIso_tensorLeft_map E hE π
  have : QuasiIsoAt ((tensorLeft E).map π) i := hq.quasiIsoAt i
  let eM : (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj M ≅
      DerivedCategory.Q.obj ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj M) :=
    (DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} R) 0).app M
  let eP : DerivedCategory.Q.obj P ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj M :=
    asIso (DerivedCategory.Q.map π) ≪≫ eM.symm
  let iso := (DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).mapIso
      (((T.tensor.obj (DerivedCategory.Q.obj E)).mapIso eP).symm ≪≫
        T.comparison E P hE hPKF) ≪≫
    (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) i).app ((tensorLeft E).obj P) ≪≫
    isoOfQuasiIsoAt ((tensorLeft E).map π) i ≪≫
    ((HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) i).mapIso
      ((DCAG.TorAmplitude.termwiseTensorSingleIso M).app E)).symm
  exact ⟨fun h ↦ h.of_iso iso.symm, fun h ↦ h.of_iso iso⟩

private noncomputable def tensorRightIsoMixed {R : Type u} [CommRing R]
    (N : ModuleCat.{u} R) :
    tensorRight N ≅ DCAG.TorAmplitude.tensorRightMixed N :=
  NatIso.ofComponents (fun X ↦ Iso.refl ((tensorRight N).obj X)) fun _ ↦
    ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)

private noncomputable def tensorLeftIsoTensorComplex {R : Type u} [CommRing R]
    (N : ModuleCat.{u} R) (E : CochainComplex (ModuleCat.{u} R) ℤ) :
    ((tensorLeft N).mapHomologicalComplex (ComplexShape.up ℤ)).obj E ≅
      DCAG.TorAmplitude.tensorComplex E N :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i ↦ (BraidedCategory.tensorLeftIsoTensorRight N ≪≫
      tensorRightIsoMixed N).app (E.X i))
    (fun i j _ ↦
      ((BraidedCategory.tensorLeftIsoTensorRight N ≪≫
        tensorRightIsoMixed N).hom.naturality (E.d i j)).symm)

private theorem isZero_torInDegree_of_forall_lt {R : Type u} [CommRing R]
    {M N : ModuleCat.{u} R} {n : ℕ}
    (hTor : ∀ p : ℕ, n < p → IsZero (((Tor (ModuleCat.{u} R) p).obj M).obj N))
    {i : ℤ} (hi : (n : ℤ) < i ∨ i < 0) : IsZero (CochainComplex.Tor.TorInDegree R i M N) := by
  rcases hi with hi | hi
  · unfold CochainComplex.Tor.TorInDegree
    rw [dite_eq_left (show 0 ≤ i by lia)]
    exact hTor i.toNat (by lia)
  · exact isZero_torInDegree_of_neg hi M N

/-- If `Tor` of `M` and `N` vanishes above degree `n` and `F` is a bounded above complex of flat
modules that represents `M`, then `F ⊗ N` has no cohomology below degree `-n` and above degree
`0`. -/
theorem isZero_tensorComplex_of_eventualTor {R : Type u} [CommRing R]
    (M N : ModuleCat.{u} R) (n : ℕ)
    (hTor : ∀ p : ℕ, n < p → IsZero (((Tor (ModuleCat.{u} R) p).obj M).obj N))
    (F : CochainComplex (ModuleCat.{u} R) ℤ)
    (hFbd : DCAG.TorAmplitude.BoundedAbove F)
    (hFflat : DCAG.TorAmplitude.IsComplexOfFlats F)
    (eF : DerivedCategory.Q.obj F ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj M)
    (i : ℤ) (hi : i < -(n : ℤ) ∨ 0 < i) :
    IsZero ((DCAG.TorAmplitude.tensorComplex F N).homology i) := by
  obtain ⟨P, m, π, hPLE, hPproj, hπ⟩ :=
    DCAG.TorAmplitude.exists_projective_resolution
      ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj M) 0
  have hPKF : P.KFlat :=
    DCAG.TorAmplitude.kFlat_of_isStrictlyLE_projective P m hPproj
  have : QuasiIso π := hπ
  let eP : DerivedCategory.Q.obj P ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj M :=
    asIso (DerivedCategory.Q.map π) ≪≫
      ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} R) 0).app M).symm
  have hP : IsZero ((DCAG.TorAmplitude.tensorComplex P N).homology i) := by
    refine IsZero.of_iso ?_ ((HomologicalComplex.homologyFunctor
      (ModuleCat.{u} R) (ComplexShape.up ℤ) i).mapIso (tensorLeftIsoTensorComplex N P)).symm
    simpa using (isZero_torInDegree_of_forall_lt hTor (i := -i) (by lia)).of_iso
      (homologyIsoTorInDegreeOfKFlat π hPKF N (-i))
  refine (isZero_derivedTensor_homology_iff F
    (kFlat_of_boundedAbove F hFbd hFflat) N i).mp ?_
  exact ((isZero_derivedTensor_homology_iff P hPKF N i).2 hP).of_iso
    ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).mapIso
      (((CochainComplex.DerivedTensor.canonicalDerivedTensorProduct R).tensor.mapIso
        (eF ≪≫ eP.symm)).app ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj N)))

end DCAG.CompleteIntersection
