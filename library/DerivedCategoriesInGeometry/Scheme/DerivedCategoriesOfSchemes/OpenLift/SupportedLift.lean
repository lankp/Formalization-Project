/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/OpenLift/SupportedLift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.OpenLift.KoszulLift
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.OpenLift.PartialIdentityCone
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.OpenLift.PerfectSheafHomQuasicoherent
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.OpenLift.RestrictionMonoidal
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PowerTorsionAffineOpen
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PowerTorsionRestrict
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SupportedDerivedModules
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaClosedEmbeddingUnconditional
public import Preliminaries.CohomologyOfSheaves.HomComplexAndStrictPerfection.PresheafTensorAdditive
public import Preliminaries.CohomologyOfSheaves.InternalHom.PerfectDualAtTheSpaceHypothesis
public import Preliminaries.CohomologyOfSheaves.InternalHom.PerfectDualLeftDual
public import Preliminaries.CohomologyOfSheaves.MayerVietoris.PowerTorsionRestriction
public import Preliminaries.CohomologyOfSheaves.Perfect.SupportedCohomology
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.DerivedTensorDatumBridge
public import Preliminaries.CohomologyOnSites.Perfect.StructureSheafPerfect
public import Preliminaries.DerivedCategories.ConeOfScalar
public import Preliminaries.DerivedCategories.ConeOfZero
public import Preliminaries.SheavesOfModules.LeftDualOnSpace
public import Preliminaries.SheavesOfModules.OnSpace
public import SchemeTheory.CohomologyOfSchemes.ProjectionFormula.Basic
public import SchemeTheory.LimitsOfSchemes.PullbackSectionCalculus
public import SchemeTheory.LimitsOfSchemes.RestrictSections

/-!
# Support of objects that are annihilated by scalars

## Main results

* `DCAG.SheafOfModules.cohomologySupportedOn_derivedTensor_left`: the derived tensor product of an
  object supported on `T` with any object is supported on `T`.
* `DCAG.DerivedQCoh.cohomologySupportedOn_compl_basicOpen_of_pow_smul_id`: an object annihilated by
  a power of a global function `r` is supported on the complement of `X_r`.
* `CategoryTheory.Pretriangulated.exists_coneTower_restrict_iso_biprod`: iterated cones of the
  multiplications by scalars `s₁, …, s_r` give an object annihilated by powers of them, and a
  triangulated functor under which these scalars act by zero maps it to an object with the original
  image as a summand.

## References

* [Stacks, Tag 08EK](https://stacks.math.columbia.edu/tag/08EK)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open TopologicalSpace

universe u

namespace AlgebraicGeometry

attribute [local instance 10000] HasDerivedCategory.standard

/-- If the cohomology of `E` is supported on `T`, then so is that of `E[n]`. -/
theorem CohomologySupportedOn.shift {X : TopCat.{u}}
    {O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {T : Set X}
    {E : DerivedCategory (SheafOfModules.{u} O)} (h : CohomologySupportedOn O T E) (n : ℤ) :
    CohomologySupportedOn O T (E⟦n⟧) := fun i x hx ↦ by
  rw [← SheafOfModules.isZero_stalkFunctor_obj_iff O x]
  refine IsZero.of_iso ?_ ((SheafOfModules.stalkFunctor O x).mapIso
    (((DerivedCategory.homologyFunctor (SheafOfModules.{u} O) 0).shiftIso n i (n + i) rfl).app E))
  exact (SheafOfModules.isZero_stalkFunctor_obj_iff O x _).2 (h (n + i) x hx)

/-- If the cohomology of the first two objects of a distinguished triangle is supported on `T`, then
so is that of the third. -/
theorem cohomologySupportedOn_obj₃_of_distinguished {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (T : Set X)
    (S : Triangle (DerivedCategory (_root_.SheafOfModules.{u} O)))
    (hS : S ∈ distTriang (DerivedCategory (_root_.SheafOfModules.{u} O)))
    (h₁ : CohomologySupportedOn O T S.obj₁) (h₂ : CohomologySupportedOn O T S.obj₂) :
    CohomologySupportedOn O T S.obj₃ :=
  cohomologySupportedOn_obj₂_of_distinguished O T S.rotate (rot_of_distTriang S hS) h₂
    (h₁.shift 1)

end AlgebraicGeometry

namespace DCAG.SheafOfModules

attribute [local instance 10000] HasDerivedCategory.standard

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)

attribute [local instance] DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorAdditive
  DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorObjAdditive
  DCAG.Topology.SheafTensorAdditiveOnOpens.hasMapBifunctorSheafTensor

/-- If the cohomology of `A` is supported on `T`, then so is that of `A ⊗ K` for every `K`. -/
theorem cohomologySupportedOn_derivedTensor_left (T : Set X)
    (A K : DerivedCategory (StructureSheafModules Rc))
    (hA : CohomologySupportedOn (Tensor.ringSheaf.{u, u, u} Rc) T A) :
    CohomologySupportedOn (Tensor.ringSheaf.{u, u, u} Rc) T (((derivedTensor Rc).obj A).obj K) := by
  let T₁ := DCAG.SheafOfModules.DerivedTensorProduct.toRingedSiteDatum (ringedSite Rc)
    (canonicalDerivedTensorProduct (ringedSite Rc))
  let T₂ := DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct Rc
  let e : ((derivedTensor Rc).obj A).obj K ≅ ((T₂.tensor).obj A).obj K :=
    DCAG.DerivedTensor.RingedSite.derivedTensorProductIso Rc T₁
      (kFlat_kFlatModel Rc A) (kFlat_kFlatModel Rc K)
      (kFlatModelIso Rc A) (kFlatModelIso Rc K) ≪≫
    (DCAG.DerivedTensor.RingedSite.derivedTensorProductIso Rc T₂
      (kFlat_kFlatModel Rc A) (kFlat_kFlatModel Rc K)
      (kFlatModelIso Rc A) (kFlatModelIso Rc K)).symm
  exact (DerivedTensorStalk.cohomologySupportedOn_derivedTensor_of_left Rc T A K hA).of_iso e.symm

end DCAG.SheafOfModules

namespace CategoryTheory.Pretriangulated

section Linear

variable {Λ : Type*} [CommRing Λ] {C : Type*} [Category C] [Preadditive C] [Linear Λ C]

/-- A scalar that annihilates `A` and `B` annihilates `A ⊕ B`. -/
theorem smul_id_biprod_eq_zero [HasBinaryBiproducts C] (a : Λ) {A B : C} (hA : a • 𝟙 A = 0)
    (hB : a • 𝟙 B = 0) : a • 𝟙 (A ⊞ B) = 0 := by
  apply biprod.hom_ext
  · simpa using congrArg (biprod.fst ≫ ·) hA
  · simpa using congrArg (biprod.snd ≫ ·) hB

/-- A scalar that annihilates `A` annihilates every object isomorphic to `A`. -/
theorem smul_id_eq_zero_of_iso (a : Λ) {A B : C} (e : A ≅ B) (hA : a • 𝟙 A = 0) :
    a • 𝟙 B = 0 := by
  rw [← DCAG.Koszul.PowerLift.smul_id_conj e a, hA, zero_comp, comp_zero]

end Linear

variable {Λ Λ' : Type*} [CommRing Λ] [CommRing Λ']
  {C : Type*} [Category C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear Λ C]
  [∀ n : ℤ, Functor.Linear Λ (shiftFunctor C n)]
  {D : Type*} [Category D] [HasZeroObject D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [HasBinaryBiproducts D]
  [Linear Λ' D] [∀ n : ℤ, Functor.Linear Λ' (shiftFunctor D n)]

omit [∀ n : ℤ, Functor.Linear Λ (shiftFunctor C n)] in
/-- Let `R : C ⥤ D` be a triangulated functor and `s` a scalar on `C` with `R(s • 𝟙_E) = 0`. If
`g : E ⟶ Z` is a cone of `s • 𝟙_E`, then `R(Z) ≅ R(E) ⊕ R(E)[1]`. -/
private theorem nonempty_iso_map_cone_smul_id (R : C ⥤ D) [R.CommShift ℤ] [R.IsTriangulated]
    (s : Λ) {E Z : C} (hs : R.map (s • 𝟙 E) = 0) {g : E ⟶ Z} {h : Z ⟶ E⟦(1 : ℤ)⟧}
    (hT : Triangle.mk (s • 𝟙 E) g h ∈ distTriang C) :
    Nonempty (R.obj E ⊞ (R.obj E)⟦(1 : ℤ)⟧ ≅ R.obj Z) :=
  nonempty_iso_biprod_shift_of_mor₁_eq_zero _ (R.map_distinguished _ hT) hs

/-- Let `R : C ⥤ D` be a triangulated functor and `s₁, …, s_r` scalars on `C` that `R` maps to
scalars `s'₁, …, s'_r` on `D`. Let `Q` be a property that is stable under cones and `E₀` an object
with this property such that `R(E₀) ≅ G₀ ⊕ F` and every `s'_i` annihilates `R(E₀)`. Then there is an
object `E` with the property `Q` that is annihilated by a power of every `s_i` and satisfies
`R(E) ≅ G ⊕ F` for some `G`. -/
theorem exists_coneTower_restrict_iso_biprod (R : C ⥤ D) [R.CommShift ℤ] [R.IsTriangulated]
    {r : ℕ} (s : Fin r → Λ) (s' : Fin r → Λ')
    (hR : ∀ (i : Fin r) {K L : C} (f : K ⟶ L), R.map (s i • f) = s' i • R.map f)
    (Q : C → Prop) (hQ : ∀ T ∈ distTriang C, Q T.obj₁ → Q T.obj₂ → Q T.obj₃)
    (E₀ : C) (hE₀ : Q E₀) (F G₀ : D) (b₀ : G₀ ⊞ F ≅ R.obj E₀)
    (hs : ∀ i, s' i • 𝟙 (R.obj E₀) = 0) :
    ∃ (E : C) (G : D) (_ : G ⊞ F ≅ R.obj E), Q E ∧ ∀ i, ∃ k : ℕ, s i ^ k • 𝟙 E = 0 := by
  suffices H : ∀ m : ℕ, m ≤ r → ∃ (E : C) (G : D) (_ : G ⊞ F ≅ R.obj E), Q E ∧
      (∀ i, s' i • 𝟙 (R.obj E) = 0) ∧ ∀ i : Fin r, i.val < m → ∃ k : ℕ, s i ^ k • 𝟙 E = 0 by
    obtain ⟨E, G, b, hE, -, hk⟩ := H r le_rfl
    exact ⟨E, G, b, hE, fun i ↦ hk i i.2⟩
  intro m
  induction m with
  | zero => exact fun _ ↦ ⟨E₀, G₀, b₀, hE₀, hs, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | succ m ih =>
    intro hm
    obtain ⟨E, G, b, hE, hRE, hk⟩ := ih (by lia)
    let j : Fin r := ⟨m, by lia⟩
    obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle (s j • 𝟙 E)
    obtain ⟨e⟩ := nonempty_iso_map_cone_smul_id R (s j) (by rw [hR, Functor.map_id, hRE]) hT
    have hRE' (i) : s' i • 𝟙 ((R.obj E)⟦(1 : ℤ)⟧) = 0 := by
      rw [← Functor.map_id, ← Functor.map_smul]
      exact (congrArg (shiftFunctor D (1 : ℤ)).map (hRE i)).trans (Functor.map_zero _ _ _)
    refine ⟨Z, G ⊞ (R.obj E)⟦(1 : ℤ)⟧, biprod.associator G ((R.obj E)⟦(1 : ℤ)⟧) F ≪≫
      biprod.mapIso (Iso.refl G) (biprod.braiding _ _) ≪≫
      (biprod.associator G F ((R.obj E)⟦(1 : ℤ)⟧)).symm ≪≫ biprod.mapIso b (Iso.refl _) ≪≫ e,
      hQ _ hT hE hE, fun i ↦ smul_id_eq_zero_of_iso (s' i) e
        (smul_id_biprod_eq_zero (s' i) (hRE i) (hRE' i)), fun i hi ↦ ?_⟩
    rcases Nat.lt_or_ge i.val m with him | him
    · obtain ⟨k, hk'⟩ := hk i him
      exact exists_pow_smul_id_eq_zero_of_distTriang (s i) _ hT ⟨k, hk'⟩ ⟨k, hk'⟩
    · obtain rfl : i = j := Fin.ext (by simp only [j]; lia)
      exact ⟨2, sq_smul_id_eq_zero_of_cone_smul_id (s _) g h hT⟩

end CategoryTheory.Pretriangulated

namespace DCAG.DerivedQCoh

open DCAG.Cohomology.SiteModules DCAG.ExtensionByZero
open DCAG.Duality.OpenImmersion (derivedRestrict)

attribute [local instance 10000] HasDerivedCategory.standard

/-- A global function `r` of a scheme `X` is a unit on `X_r`, and so are its powers. -/
private theorem isUnit_globalScalar_basicOpen_pow {X : Scheme.{u}} (r : Γ(X, ⊤)) (k : ℕ) :
    IsUnit (globalScalar (X.basicOpen r).toScheme.ringCatSheaf
      ((X.basicOpen r).ι.appTop (r ^ k))) := by
  let V := X.basicOpen r
  have key : IsUnit (X.presheaf.map (homOfLE (le_top : V.ι ''ᵁ ⊤ ≤ ⊤)).op r) := by
    have hunit : IsUnit ((X.presheaf.map
        (homOfLE (show X.basicOpen r ≤ ⊤ from le_top)).op) r) :=
      X.toRingedSpace.isUnit_res_basicOpen r
    have hmap := hunit.map (X.presheaf.map
      (homOfLE (le_of_eq V.ι_image_top : V.ι ''ᵁ ⊤ ≤ X.basicOpen r)).op).hom
    convert hmap using 1
    simp [← X.presheaf.map_comp_apply, ← op_comp, homOfLE_comp]
  have hres : IsUnit (V.ι.appTop r) := by rwa [Scheme.Opens.ι_appTop]
  have e : globalScalar V.toScheme.ringCatSheaf (V.ι.appTop (r ^ k)) =
      globalScalarHom V.toScheme.ringCatSheaf (V.ι.appTop r) ^ k :=
    (congrArg (globalScalarHom V.toScheme.ringCatSheaf)
      (map_pow (ConcreteCategory.hom V.ι.appTop) r k)).trans (map_pow _ _ k)
  rw [e]
  exact (hres.map (globalScalarHom V.toScheme.ringCatSheaf)).pow k

/-- If a power of a global function `r` on `X` annihilates `E`, then the cohomology of `E` is
supported on the complement of `X_r`. -/
theorem cohomologySupportedOn_compl_basicOpen_of_pow_smul_id {X : Scheme.{u}} (r : Γ(X, ⊤))
    (E : DerivedCategory X.Modules) (k : ℕ)
    (h : globalScalar X.ringCatSheaf r ^ k • 𝟙 E = 0) :
    CohomologySupportedOn X.ringCatSheaf ((X.basicOpen r : Set X)ᶜ) E := by
  let V := X.basicOpen r
  have h0 : globalScalar X.ringCatSheaf (r ^ k) • 𝟙 E = 0 :=
    (congrArg (fun s ↦ s • 𝟙 E) (globalScalar_pow X.ringCatSheaf r k)).trans h
  have h1 : globalScalar V.toScheme.ringCatSheaf (V.ι.appTop (r ^ k)) •
      𝟙 ((derivedRestrict V.ι).obj E) = 0 :=
    (derivedRestrict_map_globalScalar_smul_id V.ι (r ^ k) E).symm.trans
      ((congrArg (derivedRestrict V.ι).map h0).trans (Functor.map_zero _ _ _))
  obtain ⟨u, hu⟩ := isUnit_globalScalar_basicOpen_pow r k
  have hid : 𝟙 ((derivedRestrict V.ι).obj E) = 0 := by
    calc 𝟙 ((derivedRestrict V.ι).obj E)
        = (↑u⁻¹ * ↑u : GlobalSectionRing V.toScheme.ringCatSheaf) • 𝟙 _ := by
          rw [Units.inv_mul, one_smul]
      _ = 0 := by rw [mul_smul, hu, h1, smul_zero]
  exact cohomologySupportedOn_compl_opens_of_isZero_derivedRestrict V E
    ((IsZero.iff_id_eq_zero _).2 hid)

end DCAG.DerivedQCoh

namespace DCAG.DerivedQCoh.OpenLift

open DCAG.Cohomology.SiteModules DCAG.ExtensionByZero DCAG.Cohomology.PerfectComplexes
open _root_.DCAG.StrictlyPerfect DCAG.DerivedQCoh

attribute [local instance 10000] HasDerivedCategory.standard

/-- If the first two objects of a distinguished triangle of `D(𝒪_Y)` are perfect, then so is the
third. -/
theorem isPerfect_obj₃_of_distinguished_modules (Y : Scheme.{u})
    (T : Triangle (DerivedCategory Y.Modules)) (hT : T ∈ distTriang (DerivedCategory Y.Modules))
    (h₁ : IsPerfect (X := Y.toRingedSpace) T.obj₁) (h₂ : IsPerfect (X := Y.toRingedSpace) T.obj₂) :
    IsPerfect (X := Y.toRingedSpace) T.obj₃ :=
  DCAG.Cohomology.PerfectComplexTriangles.isPerfect_obj₃_of_distinguished
    (X := Y.toRingedSpace) T hT h₁ h₂

end DCAG.DerivedQCoh.OpenLift
