/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.CohenMacaulay.Defs
import FourierMukai.AlgebraicSpace.Defs
import FourierMukai.AlgebraicSpace.DerivedCategory.Defs
import FourierMukai.AlgebraicSpace.DerivedCategory.Triangulated.Defs
import FourierMukai.AlgebraicSpace.Dimension.Defs
import FourierMukai.AlgebraicSpace.DqcFunctors.Defs
import FourierMukai.AlgebraicSpace.Points.Defs
import FourierMukai.CategoricalPreliminaries.Defs
import FourierMukai.Examples.PoincareBundle.Defs
import FourierMukai.ForMathlib.Algebra.Homology.DerivedCategory.Sup.Defs
import FourierMukai.ForMathlib.CategoryTheory.Triangulated.OrthogonalDecomposition.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.GroupScheme.PoincareSheaf.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Spaces.ModulesLinearOver.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Spaces.RepresentedModuleSingle.Defs
import FourierMukai.IntegralTransform.Defs
import FourierMukai.IntegralTransform.Kernels.Defs
import FourierMukai.Invariance.Defs
import FourierMukai.RelativelyPerfect.Defs
import StacksFrontier.AlgebraicGeometry.Duality.ExtensionZeroCoherent.BoundedCoherentTriangulated
import StacksFrontier.AlgebraicGeometry.Duality.ExtensionZeroCoherent.DeligneSystemHom
import StacksFrontier.AlgebraicGeometry.Spaces.ClosedSubspaceChartEq
import StacksFrontier.AlgebraicGeometry.Spaces.CoherentModules
import StacksFrontier.AlgebraicGeometry.Spaces.Dimension
import StacksFrontier.AlgebraicGeometry.Spaces.Finite
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.Fibres.ConnectedNeighborhoods
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.RelativeDimension
import StacksFrontier.AlgebraicGeometry.Spaces.PointsAndCoverings.EtaleLocalProperty
import StacksFrontier.AlgebraicGeometry.Spaces.Thickenings.InfinitesimalNeighbourhoodImmersion
import StacksFrontier.AlgebraicGeometry.Variety.EulerChar.CohomologyLinear
import StacksFrontier.Homology.Tor.Products
import FourierMukai.AlgebraicSpace.Coherent.FiniteSupport
import FourierMukai.AlgebraicSpace.ConnectedComponents.Correspondence
import FourierMukai.AlgebraicSpace.ConnectedComponents.TransformRestriction
import FourierMukai.AlgebraicSpace.Points.PerfectAtPoint
import FourierMukai.AlgebraicSpace.Points.PerfectTest
import FourierMukai.Duality.RightAdjoint
import FourierMukai.Examples.PoincareBundle.Points
import FourierMukai.ForStacks.Homology.Tor.DerivedTensorSup
import FourierMukai.Invariance.Fibres
import FourierMukai.Invariance.PointTensorComparison
import FourierMukai.Invariance.ProjectiveSchemes
import FourierMukai.Invariance.ProperFlat
import FourierMukai.Invariance.ProperSpaces

/-!
# The solution of the third-tier comparator for [Lan26k]

Each statement of `Preprints/Full/Lan26k.lean`, proved by the library's tagged theorem or by the
form of it that the docstring names: the solution module of `comparator/Full/Lan26k.json`.
-/

namespace Lan26k

section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Space hiding yonedaSpace
open FourierMukai.AlgebraicSpace FourierMukai.Invariance FourierMukai.RelativelyPerfect
open FourierMukai.CategoricalPreliminaries
open FourierMukai.IntegralTransform
open FourierMukai.Duality

universe u

-- The abelian structure on the modules of a ringed site and the choice of derived categories are
-- those of the library
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

-- AxiomMath has several proofs of these properties; one is chosen here, so that the statements are
-- the same terms in the challenge and in its solution, whatever they import
attribute [local instance 10000] AlgebraicGeometry.Space.SmallEtale.instHasSheafify
  AlgebraicGeometry.Space.SmallEtale.instWEqualsLocallyBijective
  DerivedCategory.instAdditiveShiftFunctorInt
  CategoryTheory.ObjectProperty.instAdditiveFullSubcategoryShiftFunctor

-- The derived direct image commutes with shifts as a total right derived functor; the instance
-- that repeats this for `push` is switched off, since the challenge does not import it
attribute [-instance] FourierMukai.AlgebraicSpace.instCommShiftPush

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Section 2: Serre duality -/

variable {k : Type u} [Field k] {hk : B.Contains (Spec (.of k))} {σ : Spec (.of k) ⟶ S}
  {Y₁ Y₂ : AlgebraicSpaces B S hS} {f₁ : Y₁ ⟶ FourierMukai.AlgebraicSpace.fieldSpace hS hk σ}
  {f₂ : Y₂ ⟶ FourierMukai.AlgebraicSpace.fieldSpace hS hk σ}

/-- **Lemma 2.5**, by
`FourierMukai.Duality.exists_linearEquiv_dual_cohomologyZero_of_adjunction`. -/
theorem lem_serre_duality {X : AlgebraicSpaces B S hS}
    {f : X ⟶ FourierMukai.AlgebraicSpace.fieldSpace hS hk σ}
    (hf : IsProperHom f)
    {R : (Dqc (FourierMukai.AlgebraicSpace.fieldSpace hS hk σ)).FullSubcategory ⥤
      (Dqc X).FullSubcategory}
    (adj : pushQc f hf.2.1.2 (Space.isQuasiSeparated_of_isSeparated B S hS hf.1) ⊣ R) :
    let ω := (R.obj (structureQcObj (FourierMukai.AlgebraicSpace.fieldSpace hS hk σ))).obj
    let H := cohomologyZero k (P := FourierMukai.AlgebraicSpace.fieldObject hS hk σ) (𝟙 _) f
    letI := modulesLinearOver (X := X) k (P := FourierMukai.AlgebraicSpace.fieldObject hS hk σ)
      (𝟙 _) f
    ∃ e : ∀ K : (Dqc X).FullSubcategory, (K.obj ⟶ ω) ≃ₗ[k] Module.Dual k (H.obj K.obj),
      ∀ {K K' : (Dqc X).FullSubcategory} (a : K' ⟶ K) (g : K.obj ⟶ ω) (x : H.obj K'.obj),
        e K' (a.hom ≫ g) x = e K g ((H.map a.hom).hom x) :=
  exists_linearEquiv_dual_cohomologyZero_of_adjunction hf adj

/-- **Lemma 2.7**, by `FourierMukai.Duality.supp_eq_univ_of_adjunction`. -/
theorem lem_dualizing_support {X : AlgebraicSpaces B S hS}
    {f : X ⟶ FourierMukai.AlgebraicSpace.fieldSpace hS hk σ}
    (hf : IsProperHom f)
    {R : (Dqc (FourierMukai.AlgebraicSpace.fieldSpace hS hk σ)).FullSubcategory ⥤
      (Dqc X).FullSubcategory}
    (adj : pushQc f hf.2.1.2 (Space.isQuasiSeparated_of_isSeparated B S hS hf.1) ⊣ R) :
    supp X (R.obj (structureQcObj (FourierMukai.AlgebraicSpace.fieldSpace hS hk σ))).obj =
      Set.univ :=
  supp_eq_univ_of_adjunction hf adj

/-- **Lemma 2.8**, by
`FourierMukai.Duality.exists_nonempty_lift_tensor_comp_iso_of_adjunction`. -/
theorem lem_transport_duality (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂)
    {R₁ : (Dqc (FourierMukai.AlgebraicSpace.fieldSpace hS hk σ)).FullSubcategory ⥤
      (Dqc Y₁).FullSubcategory}
    {R₂ : (Dqc (FourierMukai.AlgebraicSpace.fieldSpace hS hk σ)).FullSubcategory ⥤
      (Dqc Y₂).FullSubcategory}
    (adj₁ : pushQc f₁ hf₁.2.1.2 (Space.isQuasiSeparated_of_isSeparated B S hS hf₁.1) ⊣ R₁)
    (adj₂ : pushQc f₂ hf₂.2.1.2 (Space.isQuasiSeparated_of_isSeparated B S hS hf₂.1) ⊣ R₂)
    (F : (DbCoh Y₁).FullSubcategory ⥤ (DbCoh Y₂).FullSubcategory) [F.IsEquivalence] [F.Additive]
    (hF :
      letI := modulesLinearOver (X := Y₁) k (P := FourierMukai.AlgebraicSpace.fieldObject hS hk σ)
        (𝟙 _) f₁
      letI := modulesLinearOver (X := Y₂) k (P := FourierMukai.AlgebraicSpace.fieldObject hS hk σ)
        (𝟙 _) f₂
      F.Linear k)
    (hperf : ∀ P : (DbCoh Y₁).FullSubcategory, Perf Y₁ P.obj → Perf Y₂ (F.obj P).obj) :
    let ω₁ := (R₁.obj (structureQcObj (FourierMukai.AlgebraicSpace.fieldSpace hS hk σ))).obj
    let ω₂ := (R₂.obj (structureQcObj (FourierMukai.AlgebraicSpace.fieldSpace hS hk σ))).obj
    let perf₁ := (Perf Y₁).inverseImage (DbCoh Y₁).ι
    let perf₂ := (Perf Y₂).inverseImage (DbCoh Y₂).ι
    ∃ (h₁ : ∀ P : perf₁.FullSubcategory, DbCoh Y₁ (tensorObj P.obj.obj ω₁))
      (h₂ : ∀ P : perf₂.FullSubcategory, DbCoh Y₂ (tensorObj P.obj.obj ω₂)),
      Nonempty
        ((DbCoh Y₁).lift (perf₁.ι ⋙ (DbCoh Y₁).ι ⋙ (FourierMukai.AlgebraicSpace.tensor Y₁).flip.obj
          ω₁) h₁ ⋙ F ≅
        perf₂.lift (perf₁.ι ⋙ F) (fun P ↦ hperf _ P.property) ⋙
          (DbCoh Y₂).lift (perf₂.ι ⋙ (DbCoh Y₂).ι ⋙ (FourierMukai.AlgebraicSpace.tensor Y₂).flip.obj
            ω₂) h₂) :=
  exists_nonempty_lift_tensor_comp_iso_of_adjunction hf₁ hf₂ adj₁ adj₂ F hF hperf

/-! ### Section 3: suprema -/

/-- **Lemma 3.2**, by `CochainComplex.DerivedTensor.sup_derivedTensor`. -/
theorem lem_top_tensor {R : Type u} [CommRing R] [IsLocalRing R]
    {A B : CochainComplex.DerivedTensor.DObj R} (hA : ¬ IsZero A)
    (hA' : DerivedCategory.TStructure.t.minus A) (hB : ¬ IsZero B)
    (hB' : DerivedCategory.TStructure.t.minus B)
    [Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) A.sup).obj A)]
    [Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) B.sup).obj B)] :
    IsIso (RingTheory.TorProducts.cohomologyTensorProduct A B A.sup B.sup).map ∧
      ¬ IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) A.sup).obj A ⊗
        (DerivedCategory.homologyFunctor (ModuleCat.{u} R) B.sup).obj B) ∧
      (((CochainComplex.DerivedTensor.canonicalDerivedTensorProductFunctor R).obj A).obj B).sup =
        A.sup + B.sup :=
  CochainComplex.DerivedTensor.sup_derivedTensor hA hA' hB hB'

/-- **Lemma 3.5**, by `FourierMukai.AlgebraicSpace.isZero_cohomologyStalk_pull_iff_of_isFlat`. -/
theorem lem_local_sup_space {X X' : AlgebraicSpaces B S hS} {g : X' ⟶ X}
    (hg : IsFlatHom g) {x : Pts X} {x' : Pts X'} (hx : ptsMap g x' = x) {U U' : BigFppfOver B S hS}
    {a : yonedaSpace B S hS U ⟶ X} (ha : Space.IsEtale B S hS a.hom)
    {u : (BigFppfOver.toScheme B S hS).obj U} (hu : ChartPoint B S hS U a.hom u x)
    {a' : yonedaSpace B S hS U' ⟶ X'} (ha' : Space.IsEtale B S hS a'.hom)
    {u' : (BigFppfOver.toScheme B S hS).obj U'} (hu' : ChartPoint B S hS U' a'.hom u' x')
    {K : D B S hS X} (hK : Dqc X K) (i : ℤ) :
    IsZero (cohomologyStalk ((pull a).obj K) i u) ↔
      IsZero (cohomologyStalk ((pull a').obj ((pull g).obj K)) i u') :=
  isZero_cohomologyStalk_pull_iff_of_isFlat hg hx ha hu ha' hu' hK i

variable {X : AlgebraicSpaces B S hS}

/-- **Remark/Definition 3.6**, by `FourierMukai.AlgebraicSpace.mem_cohomologyDegrees_iff`. -/
theorem def_pointwise_sup {x : Pts X} {U : BigFppfOver B S hS}
    {a : yonedaSpace B S hS U ⟶ X} (ha : Space.IsEtale B S hS a.hom)
    {u : (BigFppfOver.toScheme B S hS).obj U} (hu : ChartPoint B S hS U a.hom u x)
    {K : D B S hS X} (hK : Dqc X K) (i : ℤ) :
    i ∈ cohomologyDegrees K x ↔ ¬ IsZero (cohomologyStalk ((pull a).obj K) i u) :=
  mem_cohomologyDegrees_iff ha hu hK i

/-- **Remark/Definition 3.6**, by `FourierMukai.AlgebraicSpace.isGreatest_supAt`. -/
theorem def_pointwise_sup_maximum {K : D B S hS X} (hK : DerivedCategory.TStructure.t.minus K)
    (x : Pts X) :
    ((cohomologyDegrees K x).Nonempty ↔ x ∈ supp X K) ∧
      (x ∈ supp X K → BddAbove (cohomologyDegrees K x) ∧
        IsGreatest (cohomologyDegrees K x) (supAt K x)) :=
  ⟨(mem_supp_iff_nonempty_cohomologyDegrees K x).symm, fun hx ↦
    ⟨⟨_, (isGreatest_supAt hK hx).2⟩, isGreatest_supAt hK hx⟩⟩

/-- **Corollary 3.7**, by `FourierMukai.AlgebraicSpace.supAt_pull_of_isFlat`. -/
theorem cor_flat_pullback_sup_flat_pullback
    {X' : AlgebraicSpaces B S hS} {g : X' ⟶ X} (hg : IsFlatHom g)
    {K : D B S hS X} (hK : Dqc X K) {x : Pts X} {x' : Pts X'} (hx : ptsMap g x' = x) :
    (x' ∈ supp X' ((pull g).obj K) ↔ x ∈ supp X K) ∧ supAt ((pull g).obj K) x' = supAt K x :=
  supAt_pull_of_isFlat hg hK hx

/-- **Corollary 3.7**, by `FourierMukai.AlgebraicSpace.isGreatest_sup`. -/
theorem cor_flat_pullback_sup_last_claim {K : D B S hS X} (hK : ¬ IsZero K)
    (hK' : DerivedCategory.TStructure.t.minus K) :
    IsGreatest (supAt K '' supp X K) (DerivedCategory.sup K) :=
  isGreatest_sup hK hK'

/-- **Lemma 3.8**, by `FourierMukai.AlgebraicSpace.supp_tensorObj_and_supAt_tensorObj`. -/
theorem lem_pointwise_tensor
    (hX : HasEtaleLocalProperty B S hS X.1 (fun T : Scheme.{u} ↦ IsLocallyNoetherian T))
    {K L : D B S hS X} (hK : DminusCoh X K) (hL : DminusCoh X L) :
    DminusCoh X (tensorObj K L) ∧ supp X (tensorObj K L) = supp X K ∩ supp X L ∧
      ∀ x ∈ supp X K ∩ supp X L, supAt (tensorObj K L) x = supAt K x + supAt L x :=
  supp_tensorObj_and_supAt_tensorObj hX hK hL

/-! ### Section 4: closed points and perfect complexes -/

/-- **Lemma 4.1**, by `FourierMukai.AlgebraicSpace.exists_perf_supp_eq_singleton`. -/
theorem lem_point_perfect1 (hX : IsNoetherianSpace X) {x : Pts X} (hx : IsClosedPt x) :
    ∃ P : D B S hS X, Perf X P ∧ supp X P = {x} :=
  exists_perf_supp_eq_singleton hX hx

/-- **Lemma 4.1**, by `FourierMukai.AlgebraicSpace.mem_supp_iff_exists_hom_shift_ne_zero`. -/
theorem lem_point_perfect2 (hX : IsNoetherianSpace X) {x : Pts X}
    (hx : IsClosedPt x) {P : D B S hS X} (hP : Perf X P) (hPx : supp X P = {x})
    {Q : D B S hS X} (hQ : DbCoh X Q) :
    x ∈ supp X Q ↔ ∃ (i : ℤ) (f : P ⟶ Q⟦i⟧), f ≠ 0 :=
  mem_supp_iff_exists_hom_shift_ne_zero hX hx hP hPx hQ

/-- **Lemma 4.1**, by `FourierMukai.AlgebraicSpace.exists_isClosedPt_and_hom_shift_ne_zero`. -/
theorem lem_point_perfect3 (hX : IsNoetherianSpace X)
    (P : Pts X → D B S hS X)
    (hP : ∀ x, IsClosedPt x → Perf X (P x)) (hPx : ∀ x, IsClosedPt x → supp X (P x) = {x})
    {Q : D B S hS X} (hQ : DbCoh X Q) (hQ0 : ¬ IsZero Q) :
    ∃ x, IsClosedPt x ∧ ∃ (i : ℤ) (f : P x ⟶ Q⟦i⟧), f ≠ 0 :=
  exists_isClosedPt_and_hom_shift_ne_zero hX P hP hPx hQ hQ0

/-- **Lemma 4.2**, by `FourierMukai.AlgebraicSpace.exists_iso_push_nthOrderNeighbourhood`. -/
theorem lem_rouquier_thickening_spaces (hX : IsNoetherianSpace X)
    {Z : AlgebraicSpaces B S hS} (i : Z ⟶ X) (hi : IsClosedImmersion B S hS i.hom)
    {C : D B S hS X} (hC : DbCohSupported X (Set.range (ptsMap i)) C) :
    ∃ (n : ℕ) (Cn : D B S hS (closedSubspaceSpace B S hS X
        (nthOrderNeighbourhood B S hS X (closedSubspaceOfIsClosedImmersion B S hS i hi) n))),
      DbCoh _ Cn ∧ Nonempty (C ≅ (push (nthOrderNeighbourhoodInclusion B S hS X
        (closedSubspaceOfIsClosedImmersion B S hS i hi) n)).obj Cn) :=
  exists_iso_push_nthOrderNeighbourhood hX i hi hC

variable {V T W : AlgebraicSpaces B S hS} {q : V ⟶ T} {p : W ⟶ V}

/-- **Lemma 4.3**, by `FourierMukai.AlgebraicSpace.nonempty_homology_push_iso_of_isFinite`. -/
theorem lem_finite_support_exact_cohomology_sheaves
    (hT : IsNoetherianSpace T) (hq : IsProperHom q)
    (hp : IsClosedImmersion B S hS p.hom) (hqp : IsFinite B S hS (p ≫ q).hom)
    {C : D B S hS V}
    (hC : DbCohSupported V (Set.range (ptsMap p)) C) (j : ℤ) :
    Nonempty ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS T.1 T.2) j).obj
        ((push q).obj C) ≅
      (modulePushforward B S hS q).obj
        ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS V.1 V.2) j).obj C)) :=
  nonempty_homology_push_iso_of_isFinite q p hT hq hp hqp hC j

/-- **Lemma 4.3**, by `FourierMukai.AlgebraicSpace.isZero_modulePushforward_obj_iff_of_isFinite`. -/
theorem lem_finite_support_exact_vanishing (hT : IsNoetherianSpace T) (hq : IsProperHom q)
    (hp : IsClosedImmersion B S hS p.hom) (hqp : IsFinite B S hS (p ≫ q).hom)
    {M : Space.Modules.{u, u} B S hS V.1 V.2}
    (hM : IsCoherent B S hS V.1 V.2 M)
    (hMp : supportOfSheaf B S hS V.1 ((SheafOfModules.toSheaf _).obj M) ⊆ Set.range (ptsMap p)) :
    IsZero ((modulePushforward B S hS q).obj M) ↔ IsZero M :=
  isZero_modulePushforward_obj_iff_of_isFinite q p hT hq hp hqp hM hMp

/-- **Lemma 4.3**, by `FourierMukai.AlgebraicSpace.sup_push_of_isFinite`. -/
theorem lem_finite_support_exact_supremum (hT : IsNoetherianSpace T) (hq : IsProperHom q)
    (hp : IsClosedImmersion B S hS p.hom) (hqp : IsFinite B S hS (p ≫ q).hom)
    {C : D B S hS V}
    (hC : DbCohSupported V (Set.range (ptsMap p)) C) : ((push q).obj C).sup = C.sup :=
  sup_push_of_isFinite q p hT hq hp hqp hC

/-! ### Section 5: depth at closed points -/

/-- **Lemma 5.1**, by `FourierMukai.Invariance.supAt_transformOver_tensor_of_adjunction`. -/
theorem lem_point_tensor_comparison (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂)
    {R : (Dqc (FourierMukai.AlgebraicSpace.fieldSpace hS hk σ)).FullSubcategory ⥤
      (Dqc Y₁).FullSubcategory}
    (adj : pushQc f₁ hf₁.2.1.2 (Space.isQuasiSeparated_of_isSeparated B S hS hf₁.1) ⊣ R)
    {E : D B S hS (pullback f₁ f₂)} (hE : DbCoh _ E)
    (hE₁ : IsRelPerfOverFst f₁ f₂ E) {x : Pts Y₁} (hx : IsClosedPt x) {y : Pts Y₂}
    {P : D B S hS Y₁} (hP : Perf Y₁ P) (hPx : supp Y₁ P = {x})
    (hy : y ∈ supp Y₂ ((transformOver f₁ f₂ E).obj P)) :
    let ω := (R.obj (structureQcObj (FourierMukai.AlgebraicSpace.fieldSpace hS hk σ))).obj
    y ∈ supp Y₂ ((transformOver f₁ f₂ E).obj (tensorObj P ω)) ∧
      supAt ((transformOver f₁ f₂ E).obj (tensorObj P ω)) y =
        supAt ((transformOver f₁ f₂ E).obj P) y + supAt ω x :=
  supAt_transformOver_tensor_of_adjunction hf₁ hf₂ hE hE₁ adj hx hP hPx hy

/-- **Theorem 5.2**, by `FourierMukai.Invariance.localRingDepth_eq_of_isEquivalenceOn`. -/
theorem thm_depth_correspondence_depth_at_a_point_of_the_support (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) {E : D B S hS (pullback f₁ f₂)}
    (hE : FourierMukai.Invariance.IsFourierMukaiKernel f₁ f₂ E)
    {x : Pts Y₁}
    (hx : IsClosedPt x) {P : D B S hS Y₁} (hP : Perf Y₁ P) (hPx : supp Y₁ P = {x}) {y : Pts Y₂}
    (hy : y ∈ supp Y₂ ((transformOver f₁ f₂ E).obj P)) (hyc : IsClosedPt y) :
    AlgebraicGeometry.Space.localRingDepth B S hS x = AlgebraicGeometry.Space.localRingDepth B S hS
      y :=
  localRingDepth_eq_of_isEquivalenceOn hf₁ hf₂ hE.1 hE.2 hx hP hPx hy hyc

/-- **Theorem 5.2**, by `FourierMukai.Invariance.exists_isClosedPt_mem_supp_transformOver`. -/
theorem thm_depth_correspondence_a_closed_point_in_the_support (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) {E : D B S hS (pullback f₁ f₂)}
    (hE : FourierMukai.Invariance.IsFourierMukaiKernel f₁ f₂ E)
    {x : Pts Y₁}
    {P : D B S hS Y₁} (hP : Perf Y₁ P) (hPx : supp Y₁ P = {x}) :
    ∃ y ∈ supp Y₂ ((transformOver f₁ f₂ E).obj P), IsClosedPt y :=
  exists_isClosedPt_mem_supp_transformOver hf₁ hf₂ hE.2 hP hPx

/-- **Theorem 5.2**, by
`FourierMukai.Invariance.exists_isClosedPt_forall_mem_supp_transformOver`. -/
theorem thm_depth_correspondence_every_closed_point_is_reached (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) {E : D B S hS (pullback f₁ f₂)}
    (hE : FourierMukai.Invariance.IsFourierMukaiKernel f₁ f₂ E)
    (P : Pts Y₁ → D B S hS Y₁) (hP : ∀ x, IsClosedPt x → Perf Y₁ (P x))
    (hPx : ∀ x, IsClosedPt x → supp Y₁ (P x) = {x}) {y : Pts Y₂} (hy : IsClosedPt y) :
    ∃ x, IsClosedPt x ∧ y ∈ supp Y₂ ((transformOver f₁ f₂ E).obj (P x)) :=
  exists_isClosedPt_forall_mem_supp_transformOver hf₁ hf₂ hE.1 hE.2 P hP hPx hy

/-- **Theorem 5.2**, by `FourierMukai.Invariance.setOf_localRingDepth_eq_of_isEquivalenceOn`. -/
theorem thm_depth_correspondence_the_sets_of_depths (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) {E : D B S hS (pullback f₁ f₂)}
    (hE : FourierMukai.Invariance.IsFourierMukaiKernel f₁ f₂ E) :
    {d | ∃ x : Pts Y₁, IsClosedPt x ∧ AlgebraicGeometry.Space.localRingDepth B S hS x = d} =
      {d | ∃ y : Pts Y₂, IsClosedPt y ∧ AlgebraicGeometry.Space.localRingDepth B S hS y = d} :=
  setOf_localRingDepth_eq_of_isEquivalenceOn hf₁ hf₂ hE.1 hE.2

section Poincare

open CartesianMonoidalCategory FourierMukai.Examples
open scoped CategoryTheory.MonObj

variable (hS) (hk) (σ) (A : Over (Spec (.of k))) [GrpObj A]
  [AlgebraicGeometry.IsAbelianVariety k A]

theorem exm_poincare_bundle (hA : topologicalKrullDim A.left = 1) :
    Stacks.SheafOfModules.IsInvertible (A ⊗ A).left.presheaf (A ⊗ A).left.ringCatIsSheaf
        (Stacks.Groupoids.poincareSheaf A) ∧
      Stacks.SheafOfModules.IsTrivial A.left.presheaf A.left.ringCatIsSheaf
        (Stacks.Groupoids.pullbackOver (lift (1 : A ⟶ A) (𝟙 A))
          (Stacks.Groupoids.poincareSheaf A)) ∧
      Stacks.SheafOfModules.IsTrivial A.left.presheaf A.left.ringCatIsSheaf
        (Stacks.Groupoids.pullbackOver (lift (𝟙 A) (1 : A ⟶ A))
          (Stacks.Groupoids.poincareSheaf A)) ∧
      ∀ a : 𝟙_ (Over (Spec (.of k))) ⟶ A,
        Nonempty (Stacks.Groupoids.pullbackOver (lift (toUnit A ≫ a) (𝟙 A))
            (Stacks.Groupoids.poincareSheaf A) ≅
          Stacks.SheafOfModules.schemeTensor A.left
            (Stacks.Groupoids.pullbackOver (Stacks.Groupoids.translate a)
              (Stacks.Divisors.invertibleSheaf' (Stacks.Groupoids.unitIdeal A)))
            (Stacks.Divisors.negativeTwist' (Stacks.Groupoids.unitIdeal A))) :=
  isInvertible_and_isTrivial_poincareSheaf A hA

theorem exm_poincare_equivalence [IsAlgClosed k] (hA : topologicalKrullDim A.left = 1) :
    IsEquivalenceOn (DbCoh (schemeSpace (overObject hS hk σ A)))
      (DbCoh (schemeSpace (overObject hS hk σ A)))
      (transformOver (schemeSpaceMap (overHom hS hk σ A)) (schemeSpaceMap (overHom hS hk σ A))
        (poincareKernel hS hk σ A)) :=
  isEquivalenceOn_transformOver_poincareKernel hS hk σ A hA

theorem exm_poincare_regularity : IsRegularSpace (schemeSpace (overObject hS hk σ A)) :=
  isRegularSpace_of_isAbelianVariety hS hk σ A

theorem exm_poincare_closed_points [IsAlgClosed k]
    (p : Pts (schemeSpace (overObject hS hk σ A))) :
    IsClosedPt p ↔ ∃ a : 𝟙_ (Over (Spec (.of k))) ⟶ A, spacePoint hS hk σ a = p :=
  ⟨exists_spacePoint_eq hS hk σ, fun ⟨a, h⟩ ↦ h ▸ isClosedPt_spacePoint hS hk σ a⟩

variable {A} (a : 𝟙_ (Over (Spec (.of k))) ⟶ A)

theorem exm_poincare_sheaf_of_a_point :
    Perf _ (pointSheaf hS hk σ a) ∧ supp _ (pointSheaf hS hk σ a) = {spacePoint hS hk σ a} :=
  perf_pointSheaf_and_supp_eq hS hk σ a

theorem exm_poincare_transform_of_a_point [IsAlgClosed k] (hA : topologicalKrullDim A.left = 1) :
    Nonempty (((transformOver (schemeSpaceMap (overHom hS hk σ A))
      (schemeSpaceMap (overHom hS hk σ A)) (poincareKernel hS hk σ A)).obj
        (pointSheaf hS hk σ a)) ≅
      representedModuleSingle (overObject hS hk σ A)
        (Stacks.Groupoids.pullbackOver (lift (toUnit A ≫ a) (𝟙 A))
          (Stacks.Groupoids.poincareSheaf A))) ∧
    Stacks.SheafOfModules.IsInvertible A.left.presheaf A.left.ringCatIsSheaf
      (Stacks.Groupoids.pullbackOver (lift (toUnit A ≫ a) (𝟙 A))
        (Stacks.Groupoids.poincareSheaf A)) :=
  nonempty_transformOver_pointSheaf_iso hS hk σ hA a

theorem exm_poincare_support [IsAlgClosed k] (hA : topologicalKrullDim A.left = 1) :
    supp _ ((transformOver (schemeSpaceMap (overHom hS hk σ A))
      (schemeSpaceMap (overHom hS hk σ A)) (poincareKernel hS hk σ A)).obj
        (pointSheaf hS hk σ a)) = Set.univ :=
  supp_transformOver_pointSheaf hS hk σ hA a

theorem exm_poincare_depth (hA : topologicalKrullDim A.left = 1)
    {p : Pts (schemeSpace (overObject hS hk σ A))} (hp : IsClosedPt p) :
    AlgebraicGeometry.Space.localRingDepth B S hS p = 1 :=
  localRingDepth_eq_one hS hk σ hA hp

theorem exm_poincare_infinite_support [IsAlgClosed k] (hA : topologicalKrullDim A.left = 1) :
    {p | IsClosedPt p ∧ p ∈ supp _ ((transformOver (schemeSpaceMap (overHom hS hk σ A))
      (schemeSpaceMap (overHom hS hk σ A)) (poincareKernel hS hk σ A)).obj
        (pointSheaf hS hk σ a))}.Infinite :=
  infinite_supp_transformOver_pointSheaf hS hk σ hA a

end Poincare

/-! ### Section 6: dimension, components and Cohen–Macaulayness -/

/-- **Corollary 6.5**, by `FourierMukai.Invariance.dimension_eq_of_isEquivalenceOn`. -/
theorem cor_dimension_invariance (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) {E : D B S hS (pullback f₁ f₂)}
    (hE : FourierMukai.Invariance.IsFourierMukaiKernel f₁ f₂ E) :
    dimension B S hS Y₁.1 Y₁.2 = dimension B S hS Y₂.1 Y₂.2 :=
  FourierMukai.Invariance.dimension_eq_of_isEquivalenceOn hf₁ hf₂ hE.1 hE.2

/-- **Lemma 6.9**, by `FourierMukai.AlgebraicSpace.finite_and_isClopen_connectedComponent`. -/
theorem lem_connected_components1 (hX : IsNoetherianSpace X) :
    Finite (ConnectedComponents (Pts X)) ∧ ∀ x : Pts X, IsClopen (connectedComponent x) :=
  finite_and_isClopen_connectedComponent hX

variable {X' : AlgebraicSpaces B S hS} {j : X' ⟶ X}

/-- **Lemma 6.9**, by
`FourierMukai.AlgebraicSpace.isNoetherianSpace_of_isOpenImmersion_of_isClosed_range`. -/
theorem lem_connected_components2_noetherian (hX : IsNoetherianSpace X)
    (hj : IsOpenImmersion B S hS j.hom) (hc : IsClosed (Set.range (ptsMap j))) :
    IsNoetherianSpace X' :=
  isNoetherianSpace_of_isOpenImmersion_of_isClosed_range j hX hj hc

/-- **Lemma 6.9**, by `FourierMukai.AlgebraicSpace.isIso_counit_app_of_isOpenImmersion`. -/
theorem lem_connected_components2_counit (hj : IsOpenImmersion B S hS j.hom)
    (hc : IsClosed (Set.range (ptsMap j))) (A : D B S hS X') :
    IsIso ((pullPushAdj j).counit.app A) :=
  isIso_counit_app_of_isOpenImmersion j hj hc A

/-- **Lemma 6.9**, by `FourierMukai.AlgebraicSpace.pushDbCoh_full_faithful_isTriangulated`. -/
theorem lem_connected_components2_full_faithfulness (hj : IsOpenImmersion B S hS j.hom)
    (hc : IsClosed (Set.range (ptsMap j))) :
    ∃ h : ∀ A : (DbCoh X').FullSubcategory, DbCoh X ((push j).obj A.obj),
      ((DbCoh X).lift ((DbCoh X').ι ⋙ push j) h).Full ∧
        ((DbCoh X).lift ((DbCoh X').ι ⋙ push j) h).Faithful ∧
        ((DbCoh X).lift ((DbCoh X').ι ⋙ push j) h).IsTriangulated :=
  ⟨fun A ↦ dbCoh_push j hj hc A.property, pushDbCoh_full_faithful_isTriangulated j hj hc⟩

/-- **Lemma 6.9**, by `FourierMukai.AlgebraicSpace.isOrthogonalDecomposition_of_isOpenImmersion`. -/
theorem lem_connected_components3 (hX : IsNoetherianSpace X)
    {C : ConnectedComponents (Pts X) → AlgebraicSpaces B S hS} (j : ∀ c, C c ⟶ X)
    (hj : ∀ c, IsOpenImmersion B S hS (j c).hom)
    (hr : ∀ c, Set.range (ptsMap (j c)) = ConnectedComponents.mk ⁻¹' {c}) :
    ∃ _ : Finite (ConnectedComponents (Pts X)),
      ObjectProperty.IsOrthogonalDecomposition fun c (E : (DbCoh X).FullSubcategory) ↦
        ∃ A, DbCoh (C c) A ∧ Nonempty (E.obj ≅ (push (j c)).obj A) :=
  isOrthogonalDecomposition_of_isOpenImmersion hX j hj hr

/-- **Lemma 6.9**, by `FourierMukai.AlgebraicSpace.isIndecomposable_dbCoh`. -/
theorem lem_connected_components4 (hX : IsNoetherianSpace X)
    (hc : ConnectedPoints B S hS X.1) : IsIndecomposable (DbCoh X).FullSubcategory :=
  isIndecomposable_dbCoh hX hc

/-- **Lemma 6.10**, by
`FourierMukai.AlgebraicSpace.isProperHom_and_nonempty_restrict_transformOver_iso`. -/
theorem lem_transform_restriction (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂)
    {C D' : AlgebraicSpaces B S hS} {j₁ : C ⟶ Y₁} {j₂ : D' ⟶ Y₂}
    (hj₁ : IsOpenImmersion B S hS j₁.hom) (hj₂ : IsOpenImmersion B S hS j₂.hom)
    (hc₁ : IsClosed (Set.range (ptsMap j₁))) (hc₂ : IsClosed (Set.range (ptsMap j₂))) :
    let j := pullback.map (j₁ ≫ f₁) (j₂ ≫ f₂) f₁ f₂ j₁ j₂ (𝟙 _)
      (Category.comp_id _) (Category.comp_id _)
    IsProperHom (j₁ ≫ f₁) ∧ IsProperHom (j₂ ≫ f₂) ∧ ∀ E : D B S hS (pullback f₁ f₂), Dqc _ E →
      Dqc _ ((pull j).obj E) ∧
      Nonempty ((Dqc C).ι ⋙ push j₁ ⋙ transformOver f₁ f₂ E ⋙ pull j₂ ≅
        (Dqc C).ι ⋙ transformOver (j₁ ≫ f₁) (j₂ ≫ f₂) ((pull j).obj E)) :=
  isProperHom_and_nonempty_restrict_transformOver_iso hf₁ hf₂ hj₁ hj₂ hc₁ hc₂

/-- **Corollary 6.11**, by `FourierMukai.AlgebraicSpace.existsUnique_equiv_of_isOpenImmersion`. -/
theorem cor_components_categorical {X₁ X₂ : AlgebraicSpaces B S hS}
    (hX₁ : IsNoetherianSpace X₁) (hX₂ : IsNoetherianSpace X₂)
    {C₁ : ConnectedComponents (Pts X₁) → AlgebraicSpaces B S hS} (j₁ : ∀ c, C₁ c ⟶ X₁)
    (hj₁ : ∀ c, IsOpenImmersion B S hS (j₁ c).hom)
    (hr₁ : ∀ c, Set.range (ptsMap (j₁ c)) = ConnectedComponents.mk ⁻¹' {c})
    {C₂ : ConnectedComponents (Pts X₂) → AlgebraicSpaces B S hS} (j₂ : ∀ c, C₂ c ⟶ X₂)
    (hj₂ : ∀ c, IsOpenImmersion B S hS (j₂ c).hom)
    (hr₂ : ∀ c, Set.range (ptsMap (j₂ c)) = ConnectedComponents.mk ⁻¹' {c})
    (F : (DbCoh X₁).FullSubcategory ⥤ (DbCoh X₂).FullSubcategory) [F.CommShift ℤ]
    [F.IsTriangulated] [F.IsEquivalence] :
    ∃! e : ConnectedComponents (Pts X₁) ≃ ConnectedComponents (Pts X₂),
      ∀ c, IsEquivalenceOn
        (fun E ↦ ∃ A, DbCoh (C₁ c) A ∧ Nonempty (E.obj ≅ (push (j₁ c)).obj A))
        (fun E ↦ ∃ A, DbCoh (C₂ (e c)) A ∧ Nonempty (E.obj ≅ (push (j₂ (e c))).obj A)) F :=
  existsUnique_equiv_of_isOpenImmersion hX₁ hX₂ j₁ hj₁ hr₁ j₂ hj₂ hr₂ F

/-- **Proposition 6.12**, by
`FourierMukai.Invariance.exists_equiv_connectedComponents_of_isEquivalenceOn`. -/
theorem prop_connected_components (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) {E : D B S hS (pullback f₁ f₂)}
    (hE : FourierMukai.Invariance.IsFourierMukaiKernel f₁ f₂ E) :
    ∃ e : ConnectedComponents (Pts Y₁) ≃ ConnectedComponents (Pts Y₂),
      ∀ (c : ConnectedComponents (Pts Y₁)) {C D' : AlgebraicSpaces B S hS} (j₁ : C ⟶ Y₁)
        (j₂ : D' ⟶ Y₂), IsOpenImmersion B S hS j₁.hom → IsOpenImmersion B S hS j₂.hom →
        Set.range (ptsMap j₁) = ConnectedComponents.mk ⁻¹' {c} →
        Set.range (ptsMap j₂) = ConnectedComponents.mk ⁻¹' {e c} →
          IsProperHom (j₁ ≫ f₁) ∧ IsProperHom (j₂ ≫ f₂) ∧
          FourierMukai.Invariance.IsFourierMukaiKernel (j₁ ≫ f₁) (j₂ ≫ f₂)
            ((pull (pullback.map (j₁ ≫ f₁) (j₂ ≫ f₂) f₁ f₂ j₁ j₂ (𝟙 _)
              (Category.comp_id _) (Category.comp_id _))).obj E) ∧
          dimension B S hS C.1 C.2 = dimension B S hS D'.1 D'.2 ∧
          {d | ∃ x : Pts C, IsClosedPt x ∧ AlgebraicGeometry.Space.localRingDepth B S hS x = d} =
            {d | ∃ x : Pts D', IsClosedPt x ∧ AlgebraicGeometry.Space.localRingDepth B S hS x =
              d} := by
  obtain ⟨e, he⟩ :=
    FourierMukai.Invariance.exists_equiv_connectedComponents_of_isEquivalenceOn hf₁ hf₂ hE.1 hE.2
  refine ⟨e, fun c _ _ j₁ j₂ hj₁ hj₂ h₁ h₂ ↦ ?_⟩
  obtain ⟨hp₁, hp₂, hd, heq, h⟩ := he c j₁ j₂ hj₁ hj₂ h₁ h₂
  exact ⟨hp₁, hp₂, ⟨hd, heq⟩, h⟩

/-- **Proposition 6.15**, by `FourierMukai.Invariance.isCohenMacaulay_iff_of_isEquivalenceOn`. -/
theorem prop_cm_invariance_cohen_macaulay (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) {E : D B S hS (pullback f₁ f₂)}
    (hE : FourierMukai.Invariance.IsFourierMukaiKernel f₁ f₂ E) :
    FourierMukai.AlgebraicSpace.IsCohenMacaulay Y₁ ↔ FourierMukai.AlgebraicSpace.IsCohenMacaulay
      Y₂ :=
  FourierMukai.Invariance.isCohenMacaulay_iff_of_isEquivalenceOn hf₁ hf₂ hE.1 hE.2

/-- **Proposition 6.15**, by
`FourierMukai.Invariance.isCohenMacaulay_and_isEquidimensional_iff_of_isEquivalenceOn`. -/
theorem prop_cm_invariance_equidimensional (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) {E : D B S hS (pullback f₁ f₂)}
    (hE : FourierMukai.Invariance.IsFourierMukaiKernel f₁ f₂ E) :
    (FourierMukai.AlgebraicSpace.IsCohenMacaulay Y₁ ∧ IsEquidimensional Y₁) ↔
      (FourierMukai.AlgebraicSpace.IsCohenMacaulay Y₂ ∧ IsEquidimensional Y₂) :=
  FourierMukai.Invariance.isCohenMacaulay_and_isEquidimensional_iff_of_isEquivalenceOn hf₁ hf₂
    hE.1 hE.2

/-! ### Section 1: the main theorem and the relative case -/

/-- **Theorem 1.2**, by
`FourierMukai.Invariance.dimension_eq_and_connectedComponents_and_isCohenMacaulay_iff`. -/
theorem introthm_main (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) {E : D B S hS (pullback f₁ f₂)} (hE : IsFourierMukaiKernel f₁ f₂ E) :
    dimension B S hS Y₁.1 Y₁.2 = dimension B S hS Y₂.1 Y₂.2 ∧
    (∃ e : ConnectedComponents (Pts Y₁) ≃ ConnectedComponents (Pts Y₂),
      ∀ (c : ConnectedComponents (Pts Y₁)) {C₁ C₂ : AlgebraicSpaces B S hS} (j₁ : C₁ ⟶ Y₁)
        (j₂ : C₂ ⟶ Y₂), IsOpenImmersion B S hS j₁.hom → IsOpenImmersion B S hS j₂.hom →
        Set.range (ptsMap j₁) = ConnectedComponents.mk ⁻¹' {c} →
        Set.range (ptsMap j₂) = ConnectedComponents.mk ⁻¹' {e c} →
        (∃ F, IsFourierMukaiKernel (j₁ ≫ f₁) (j₂ ≫ f₂) F) ∧
        dimension B S hS C₁.1 C₁.2 = dimension B S hS C₂.1 C₂.2 ∧
        {d | ∃ x : Pts C₁, IsClosedPt x ∧ AlgebraicGeometry.Space.localRingDepth B S hS x = d} =
          {d | ∃ x : Pts C₂, IsClosedPt x ∧ AlgebraicGeometry.Space.localRingDepth B S hS x = d}) ∧
    (FourierMukai.AlgebraicSpace.IsCohenMacaulay Y₁ ↔ FourierMukai.AlgebraicSpace.IsCohenMacaulay
      Y₂) ∧
    ((FourierMukai.AlgebraicSpace.IsCohenMacaulay Y₁ ∧ IsEquidimensional Y₁) ↔
      (FourierMukai.AlgebraicSpace.IsCohenMacaulay Y₂ ∧ IsEquidimensional Y₂)) := by
  obtain ⟨hd, ⟨e, he⟩, h⟩ :=
    FourierMukai.Invariance.dimension_eq_and_connectedComponents_and_isCohenMacaulay_iff hf₁ hf₂
      hE.1 hE.2
  refine ⟨hd, ⟨e, fun c _ _ j₁ j₂ hj₁ hj₂ h₁ h₂ ↦ ?_⟩, h⟩
  obtain ⟨⟨F, hF, heq⟩, h'⟩ := he c j₁ j₂ hj₁ hj₂ h₁ h₂
  exact ⟨⟨F, hF, heq⟩, h'⟩

/-- **Corollary 1.3**, by the tagged theorem of `FourierMukai.Invariance`,
`dimension_eq_and_connectedComponents_and_isCohenMacaulay_iff_of_isProjective`. -/
theorem cor_intro_projective {X₁ X₂ : BigFppfOver B S hS}
    (p₁ : X₁ ⟶ FourierMukai.AlgebraicSpace.fieldObject hS hk σ)
    (p₂ : X₂ ⟶ FourierMukai.AlgebraicSpace.fieldObject hS hk σ)
    (hp₁ : IsProjective ((BigFppfOver.toScheme B S hS).map p₁))
    (hp₂ : IsProjective ((BigFppfOver.toScheme B S hS).map p₂))
    (Φ : BoundedCoherentDerived ((BigFppfOver.toScheme B S hS).obj X₁) ⥤
      BoundedCoherentDerived ((BigFppfOver.toScheme B S hS).obj X₂))
    [Φ.CommShift ℤ] [Φ.IsTriangulated] [Φ.IsEquivalence]
    (hΦ : letI := modulesLinearOverField k ((BigFppfOver.toScheme B S hS).map p₁)
      letI := modulesLinearOverField k ((BigFppfOver.toScheme B S hS).map p₂)
      Φ.Linear k) :
    dimension B S hS (schemeSpace X₁).1 (schemeSpace X₁).2 =
      dimension B S hS (schemeSpace X₂).1 (schemeSpace X₂).2 ∧
    (∃ e : ConnectedComponents (Pts (schemeSpace X₁)) ≃ ConnectedComponents (Pts (schemeSpace X₂)),
      ∀ (c : ConnectedComponents (Pts (schemeSpace X₁))) {C₁ C₂ : AlgebraicSpaces B S hS}
        (j₁ : C₁ ⟶ schemeSpace X₁) (j₂ : C₂ ⟶ schemeSpace X₂),
        IsOpenImmersion B S hS j₁.hom → IsOpenImmersion B S hS j₂.hom →
        Set.range (ptsMap j₁) = ConnectedComponents.mk ⁻¹' {c} →
        Set.range (ptsMap j₂) = ConnectedComponents.mk ⁻¹' {e c} →
        (∃ F, IsFourierMukaiKernel (j₁ ≫ schemeSpaceMap p₁) (j₂ ≫ schemeSpaceMap p₂) F) ∧
        dimension B S hS C₁.1 C₁.2 = dimension B S hS C₂.1 C₂.2 ∧
        {d | ∃ x : Pts C₁, IsClosedPt x ∧ AlgebraicGeometry.Space.localRingDepth B S hS x = d} =
          {d | ∃ x : Pts C₂, IsClosedPt x ∧ AlgebraicGeometry.Space.localRingDepth B S hS x = d}) ∧
    (FourierMukai.AlgebraicSpace.IsCohenMacaulay (schemeSpace X₁) ↔
      FourierMukai.AlgebraicSpace.IsCohenMacaulay (schemeSpace X₂)) ∧
    ((FourierMukai.AlgebraicSpace.IsCohenMacaulay (schemeSpace X₁) ∧ IsEquidimensional
      (schemeSpace X₁)) ↔
      (FourierMukai.AlgebraicSpace.IsCohenMacaulay (schemeSpace X₂) ∧ IsEquidimensional
        (schemeSpace X₂))) := by
  obtain ⟨hd, ⟨e, he⟩, h⟩ :=
    dimension_eq_and_connectedComponents_and_isCohenMacaulay_iff_of_isProjective
      p₁ p₂ hp₁ hp₂ Φ hΦ
  refine ⟨hd, ⟨e, fun c C₁ C₂ j₁ j₂ hj₁ hj₂ h₁ h₂ ↦ ?_⟩, h⟩
  obtain ⟨⟨F, hF, hF'⟩, h'⟩ := he c j₁ j₂ hj₁ hj₂ h₁ h₂
  exact ⟨⟨F, hF, hF'⟩, h'⟩

variable {S' Z₁ Z₂ : AlgebraicSpaces B S hS} {g₁ : Z₁ ⟶ S'} {g₂ : Z₂ ⟶ S'}

/-- **Corollary 1.4**, by `FourierMukai.Invariance.dimension_fibre_eq`. -/
theorem cor_intro_relative1 (hS' : IsNoetherianSpace S') (hg₁ : IsProperHom g₁)
    (hg₁' : IsFlatHom g₁) (hg₂ : IsProperHom g₂) (hg₂' : IsFlatHom g₂)
    {E : D B S hS (pullback g₁ g₂)} (hE : FourierMukai.Invariance.IsFourierMukaiKernel g₁ g₂ E)
    (s : Representative S') :
    dimension B S hS (pullback g₁ s.hom).1 (pullback g₁ s.hom).2 =
      dimension B S hS (pullback g₂ s.hom).1 (pullback g₂ s.hom).2 :=
  FourierMukai.Invariance.dimension_fibre_eq hS' hg₁ hg₁' hg₂ hg₂' hE.1 hE.2 s

/-- **Corollary 1.4**, by `FourierMukai.Invariance.isCohenMacaulay_fibre_iff`. -/
theorem cor_intro_relative2 (hS' : IsNoetherianSpace S') (hg₁ : IsProperHom g₁)
    (hg₁' : IsFlatHom g₁) (hg₂ : IsProperHom g₂) (hg₂' : IsFlatHom g₂)
    {E : D B S hS (pullback g₁ g₂)} (hE : FourierMukai.Invariance.IsFourierMukaiKernel g₁ g₂ E)
    (s : Representative S') :
    (FourierMukai.AlgebraicSpace.IsCohenMacaulay (pullback g₁ s.hom) ↔
      FourierMukai.AlgebraicSpace.IsCohenMacaulay (pullback g₂ s.hom)) ∧
      ((FourierMukai.AlgebraicSpace.IsCohenMacaulay (pullback g₁ s.hom) ∧ IsEquidimensional
        (pullback g₁ s.hom)) ↔
        (FourierMukai.AlgebraicSpace.IsCohenMacaulay (pullback g₂ s.hom) ∧ IsEquidimensional
          (pullback g₂ s.hom))) :=
  FourierMukai.Invariance.isCohenMacaulay_fibre_iff hS' hg₁ hg₁' hg₂ hg₂' hE.1 hE.2 s

/-- **Corollary 1.4**, by `FourierMukai.Invariance.hasRelativeDimensionLE_iff`. -/
theorem cor_intro_relative3 (hS' : IsNoetherianSpace S') (hg₁ : IsProperHom g₁)
    (hg₁' : IsFlatHom g₁) (hg₂ : IsProperHom g₂) (hg₂' : IsFlatHom g₂)
    {E : D B S hS (pullback g₁ g₂)} (hE : FourierMukai.Invariance.IsFourierMukaiKernel g₁ g₂ E)
    (d : ℕ) :
    HasRelativeDimensionLE d B S hS g₁.hom ↔ HasRelativeDimensionLE d B S hS g₂.hom :=
  FourierMukai.Invariance.hasRelativeDimensionLE_iff hS' hg₁ hg₁' hg₂ hg₂' hE.1 hE.2 d

/-- **Corollary 1.4**, by `FourierMukai.Invariance.dimension_eq_of_isProperHom_of_isFlatHom`. -/
theorem cor_intro_relative4 (hS' : IsNoetherianSpace S') (hg₁ : IsProperHom g₁)
    (hg₁' : IsFlatHom g₁) (hg₂ : IsProperHom g₂) (hg₂' : IsFlatHom g₂)
    {E : D B S hS (pullback g₁ g₂)} (hE : FourierMukai.Invariance.IsFourierMukaiKernel g₁ g₂ E) :
    dimension B S hS Z₁.1 Z₁.2 = dimension B S hS Z₂.1 Z₂.2 :=
  FourierMukai.Invariance.dimension_eq_of_isProperHom_of_isFlatHom
    hS' hg₁ hg₁' hg₂ hg₂' hE.1 hE.2

/-- **Corollary 1.4**, by
`FourierMukai.Invariance.isCohenMacaulay_iff_of_isProperHom_of_isFlatHom`. -/
theorem cor_intro_relative5 (hS' : IsNoetherianSpace S') (hg₁ : IsProperHom g₁)
    (hg₁' : IsFlatHom g₁) (hg₂ : IsProperHom g₂) (hg₂' : IsFlatHom g₂)
    {E : D B S hS (pullback g₁ g₂)} (hE : FourierMukai.Invariance.IsFourierMukaiKernel g₁ g₂ E) :
    FourierMukai.AlgebraicSpace.IsCohenMacaulay Z₁ ↔ FourierMukai.AlgebraicSpace.IsCohenMacaulay
      Z₂ :=
  FourierMukai.Invariance.isCohenMacaulay_iff_of_isProperHom_of_isFlatHom
    hS' hg₁ hg₁' hg₂ hg₂' hE.1 hE.2

end

end Lan26k
