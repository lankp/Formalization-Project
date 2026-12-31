/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/PerfectApproximation/Glueing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.LocallySmall
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.PerfectLift
public import SchemeTheory.Descent.FlatBaseChange

/-!
# Extending a perfect complex across an affine open

Let `X = W ∪ V` with `V` affine and `V ∩ W` quasi-compact, and let `E` be an object of `D(𝒪_X)` with
quasi-coherent cohomology.

## Main results

* `AlgebraicGeometry.PerfectApproximation.exists_isPerfect_glueing`: for a morphism `a : A ⟶ E|_W`
  from a perfect object there are a perfect object `R` of `D(𝒪_X)` with `R|_W ≅ A ⊕ A[1]` and a
  morphism `R ⟶ E` that restricts to `a` on `A` and to zero on `A[1]`.

## References

* [Stacks, Tag 08ER](https://stacks.math.columbia.edu/tag/08ER)
-/

-- The locally small models of the derived categories.
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace ZeroObject
open DCAG.Duality.QcqsGeneration DCAG.Duality.SupportedGeneration

universe w u

namespace AlgebraicGeometry.PerfectApproximation

open DCAG.Duality.OpenImmersion (derivedRestrict derivedRestrictPushforwardAdjunction)

attribute [local instance] preservesBinaryBiproducts_of_preservesBiproducts

/-- If `O ∩ V` is quasi-compact, then so is the preimage of `O` in the scheme `V`. -/
private theorem isCompact_preimage_ι {X : Scheme.{u}} (V : X.Opens) (O : X.Opens)
    (h : IsCompact ((O : Set X) ∩ V)) : IsCompact ((V.ι ⁻¹ᵁ O : V.toScheme.Opens) :
      Set V.toScheme) := by
  rw [V.ι.isOpenEmbedding.isInducing.isCompact_iff]
  have : V.ι.base '' ((V.ι ⁻¹ᵁ O : V.toScheme.Opens) : Set V.toScheme) = (O : Set X) ∩ V := by
    rw [TopologicalSpace.Opens.map_coe, Set.image_preimage_eq_inter_range, Scheme.Opens.range_ι]
  rwa [this]

/-- If the stalks at `x` of all cohomology sheaves of `K` and `L` vanish, then so do those of
`K ⊕ L[1]`. -/
theorem isZero_stalk_homology_biprod_shift {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    [HasDerivedCategory.{w} (_root_.SheafOfModules.{u} O)]
    (K L : DerivedCategory (_root_.SheafOfModules.{u} O)) (x : X)
    (hK : ∀ i : ℤ, IsZero (TopCat.Presheaf.stalk (X := X)
      (((DerivedCategory.homologyFunctor _ i).obj K).val.presheaf) x))
    (hL : ∀ i : ℤ, IsZero (TopCat.Presheaf.stalk (X := X)
      (((DerivedCategory.homologyFunctor _ i).obj L).val.presheaf) x)) (i : ℤ) :
    IsZero (TopCat.Presheaf.stalk (X := X)
      (((DerivedCategory.homologyFunctor _ i).obj (K ⊞ L⟦(1 : ℤ)⟧)).val.presheaf) x) := by
  let F := SheafOfModules.stalkFunctor O x
  let S := DerivedCategory.homologyFunctor (_root_.SheafOfModules.{u} O) i ⋙ F
  have : S.Additive := Functor.instAdditiveComp _ _
  rw [← SheafOfModules.isZero_stalkFunctor_obj_iff]
  have hK' : IsZero (S.obj K) := (SheafOfModules.isZero_stalkFunctor_obj_iff _ _ _).2 (hK i)
  have hL' : IsZero (S.obj (L⟦(1 : ℤ)⟧)) :=
    ((SheafOfModules.isZero_stalkFunctor_obj_iff _ _ _).2 (hL (i + 1))).of_iso
      (F.mapIso ((DerivedCategory.homologyShiftIso
        (C := _root_.SheafOfModules.{u} O) i).app L))
  exact IsZero.of_iso ((biprod_isZero_iff _ _).2 ⟨hK', hL'⟩) (S.mapBiprod _ _)

/-- If `V` is affine and `V ∩ W` is quasi-compact, then `V ∩ W` is a quasi-compact and
quasi-separated scheme. -/
private theorem compactSpace_and_quasiSeparatedSpace_preimage {X : Scheme.{u}} {W V : X.Opens}
    (hV : IsAffineOpen V) (hWVc : IsCompact ((W : Set X) ∩ V)) :
    CompactSpace (V.ι ⁻¹ᵁ W).toScheme ∧ QuasiSeparatedSpace (V.ι ⁻¹ᵁ W).toScheme := by
  have : IsAffine V.toScheme := hV
  exact ⟨isCompact_iff_compactSpace.mp (isCompact_preimage_ι V W hWVc),
    (V.ι ⁻¹ᵁ W).ι.isOpenEmbedding.quasiSeparatedSpace⟩

/-- Let `X = W ∪ V`. Every point of `X` comes from `W` or from `V`. -/
theorem exists_ι_eq_or_of_sup_eq_top {X : Scheme.{u}} {W V : X.Opens} (hWV : W ⊔ V = ⊤)
    (y : X) : (∃ x, W.ι x = y) ∨ (∃ x, V.ι x = y) := by
  rcases (hWV ▸ trivial : y ∈ W ⊔ V) with h | h
  exacts [Or.inl ⟨⟨y, h⟩, rfl⟩, Or.inr ⟨⟨y, h⟩, rfl⟩]

/-- Let `V` be affine and `V ∩ W` quasi-compact. For every perfect object `A` of `D(𝒪_W)` there is
an object `R₀` of `D(𝒪_X)` with `R₀|_W ≅ A ⊕ A[1]` and `R₀|_V` perfect. -/
private theorem exists_isPerfect_restrict {X : Scheme.{u}} (W V : X.Opens) (hV : IsAffineOpen V)
    (hWVc : IsCompact ((W : Set X) ∩ V)) (A : DerivedCategory W.toScheme.Modules)
    (hA : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := W.toScheme.toRingedSpace) A) :
    ∃ (R₀ : DerivedCategory X.Modules) (_ : (derivedRestrict W.ι).obj R₀ ≅ A ⊞ A⟦(1 : ℤ)⟧),
      DCAG.Cohomology.PerfectComplexes.IsPerfect (X := V.toScheme.toRingedSpace)
        ((derivedRestrict V.ι).obj R₀) := by
  have : IsAffine V.toScheme := hV
  obtain ⟨_, _⟩ := compactSpace_and_quasiSeparatedSpace_preimage hV hWVc
  let iU : (V.ι ⁻¹ᵁ W).toScheme ⟶ W.toScheme := V.ι ∣_ W
  let iV := (V.ι ⁻¹ᵁ W).ι
  have hsq : IsPullback iU iV W.ι V.ι := isPullback_morphismRestrict V.ι W
  obtain ⟨c, e, -, hc, -⟩ := DCAG.Duality.OpenImmersion.exists_isPerfect_lift iV
    ((derivedRestrict iU).obj A)
    (DCAG.DerivedQCoh.isPerfect_derivedRestrict_of_isOpenImmersion_of_model iU A hA)
    0 (isQuasicoherentDerived_of_isPseudoCoherent V.toScheme 0
      (RingedSpace.isPerfect_of_isZero (isZero_zero _)).isPseudoCoherent) 0
  let φ₀ : (derivedRestrict iU).obj (A ⊞ A⟦(1 : ℤ)⟧) ≅ (derivedRestrict iV).obj c :=
    (derivedRestrict iU).mapBiprod _ _ ≪≫
      biprod.mapIso (Iso.refl _) (((derivedRestrict iU).commShiftIso (1 : ℤ)).app A) ≪≫ e.symm
  obtain ⟨R₀, ⟨fU⟩, ⟨fV⟩⟩ := exists_glue (derivedRestrictPushforwardAdjunction W.ι)
    (derivedRestrictPushforwardAdjunction V.ι) (derivedRestrictPushforwardAdjunction iV)
    (fun A' ↦ baseChangeIso W.ι iU V.ι iV hsq A')
    (fun Q' ↦ baseChangeIso V.ι iV W.ι iU hsq.flip Q') (A ⊞ A⟦(1 : ℤ)⟧) c φ₀
  exact ⟨R₀, fU, DCAG.Cohomology.PerfectComplexTriangles.isPerfect_of_iso fV.symm hc⟩

/-- Let `V` be affine and `V ∩ W` quasi-compact. If `E` has quasi-coherent cohomology and `C` is the
third object of a distinguished triangle on the unit `E ⟶ Rj_*(E|_W)`, then `C|_V` has
quasi-coherent cohomology. -/
private theorem derivedCategoryB_restrict_cone_unit {X : Scheme.{u}} (W V : X.Opens)
    (hV : IsAffineOpen V) (hWVc : IsCompact ((W : Set X) ∩ V)) (E : DerivedCategory X.Modules)
    (hE : ∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj E).IsQuasicoherent)
    {C : DerivedCategory X.Modules} (π : _ ⟶ C) (δ : C ⟶ E⟦(1 : ℤ)⟧)
    (hT : Triangle.mk ((derivedRestrictPushforwardAdjunction W.ι).unit.app E) π δ ∈
      distTriang (DerivedCategory X.Modules)) :
    DerivedCategoryB.derivedCategoryB (A := V.toScheme.Modules)
      (SheafOfModules.isQuasicoherent V.toScheme.ringCatSheaf) ((derivedRestrict V.ι).obj C) := by
  have : IsAffine V.toScheme := hV
  obtain ⟨_, _⟩ := compactSpace_and_quasiSeparatedSpace_preimage hV hWVc
  let iU : (V.ι ⁻¹ᵁ W).toScheme ⟶ W.toScheme := V.ι ∣_ W
  let iV := (V.ι ⁻¹ᵁ W).ι
  have hsq : IsPullback iU iV W.ι V.ι := isPullback_morphismRestrict V.ι W
  have hEW : ∀ i : ℤ, ((DerivedCategory.homologyFunctor (V.ι ⁻¹ᵁ W).toScheme.Modules i).obj
      ((derivedRestrict iU).obj ((derivedRestrict W.ι).obj E))).IsQuasicoherent := fun i ↦
    DCAG.Duality.OpenImmersion.derivedCategoryB_derivedRestrict iU _
      (DCAG.Duality.OpenImmersion.derivedCategoryB_derivedRestrict W.ι E hE) i
  have hM : DerivedCategoryB.derivedCategoryB (A := V.toScheme.Modules)
      (SheafOfModules.isQuasicoherent V.toScheme.ringCatSheaf)
      ((derivedRestrict V.ι).obj ((DCAG.Duality.derivedPushforward W.ι).obj
        ((derivedRestrict W.ι).obj E))) := fun i ↦
    (SheafOfModules.isQuasicoherent V.toScheme.ringCatSheaf).prop_of_iso
      ((DerivedCategory.homologyFunctor _ i).mapIso (baseChangeIso W.ι iU V.ι iV hsq _)).symm
      (DCAG.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs iV ⟨_, hEW⟩ i)
  have hS := DCAG.AlgebraicGeometry.QuasicoherentWeakSerre.isQuasicoherent_isWeakSerre V.toScheme
  exact DerivedCategoryB.derivedCategoryB_mem_obj₂_of_distinguished _ hS _
    (rot_of_distTriang _ ((derivedRestrict V.ι).map_distinguished _ hT)) hM
    (DerivedCategoryB.derivedCategoryB_shift_mem _ hS 1
      (DCAG.Duality.OpenImmersion.derivedCategoryB_derivedRestrict V.ι E hE))

/-- Let `V` be affine and `V ∩ W` quasi-compact, `P` a perfect object of `D(𝒪_V)`, `K` an object of
`D(𝒪_V)` with quasi-coherent cohomology and `K|_{V ∩ W} = 0`, and `o : P ⟶ K` a morphism. Then `o`
factors through a perfect object that vanishes on `V ∩ W`. -/
private theorem exists_factor_of_isZero_restrict {X : Scheme.{u}} {W V : X.Opens}
    (hV : IsAffineOpen V) (hWVc : IsCompact ((W : Set X) ∩ V))
    {P K : DerivedCategory V.toScheme.Modules}
    (hP : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := V.toScheme.toRingedSpace) P)
    (hK : DerivedCategoryB.derivedCategoryB (A := V.toScheme.Modules)
      (SheafOfModules.isQuasicoherent V.toScheme.ringCatSheaf) K)
    (hK₀ : IsZero ((derivedRestrict (V.ι ⁻¹ᵁ W).ι).obj K)) (o : P ⟶ K) :
    ∃ (Z : DerivedCategory V.toScheme.Modules) (v : P ⟶ Z) (o₂ : Z ⟶ K),
      DCAG.Cohomology.PerfectComplexes.IsPerfect (X := V.toScheme.toRingedSpace) Z ∧
        IsZero ((derivedRestrict (V.ι ⁻¹ᵁ W).ι).obj Z) ∧ o = v ≫ o₂ := by
  have : IsAffine V.toScheme := hV
  obtain ⟨_, _⟩ := compactSpace_and_quasiSeparatedSpace_preimage hV hWVc
  let c₀ : DCAG.Duality.quasiCoherentDerivedCategory V.toScheme :=
    ⟨P, isQuasicoherentDerived_of_isPseudoCoherent V.toScheme _
      (show RingedSpace.IsPerfect (X := V.toScheme.toRingedSpace) _ from hP).isPseudoCoherent⟩
  let K₂ : DCAG.Duality.quasiCoherentDerivedCategory V.toScheme := ⟨K, hK⟩
  have : IsCompactObject.{u} c₀ := DCAG.Duality.QcqsPerfect.isCompactObject_of_isPerfect _ c₀ hP
  have hK₂ : IsZero
      ((DCAG.Duality.OpenImmersion.restrictedDerivedRestrict (V.ι ⁻¹ᵁ W).ι).obj K₂) :=
    CategoryTheory.ObjectProperty.isZero_fullSubcategory_of_isZero_obj hK₀
  obtain ⟨I, Z, u₀, v, w₀, hT, hZc, hZ₀, huo⟩ :=
    exists_distTriang_comp_eq_zero (V.ι ⁻¹ᵁ W).ι hK₂
      (ObjectProperty.homMk (P := _) (X := c₀) (Y := K₂) o)
  obtain ⟨o₂, ho₂⟩ := Triangle.yoneda_exact₂ _ hT
    (ObjectProperty.homMk (P := _) (X := c₀) (Y := K₂) o) huo
  exact ⟨Z.obj, v.hom, o₂.hom, DCAG.Duality.isPerfect_of_isCompactObject Z hZc,
    (ObjectProperty.ι _).map_isZero hZ₀, congrArg (fun g ↦ g.hom) ho₂⟩

/-- Let `X = W ∪ V` with `V` affine and `V ∩ W` quasi-compact, let `R₀` be an object of `D(𝒪_X)`
with `R₀|_V` perfect and `o : R₀ ⟶ C` a morphism to an object with `C|_W = 0` whose restriction to
`V` has quasi-coherent cohomology. Then there is a morphism `ρ : R ⟶ R₀` with `ρ ≫ o = 0` such that
`ρ|_W` is an isomorphism and `R|_V` is perfect. -/
private theorem exists_comp_eq_zero_of_isZero_restrict {X : Scheme.{u}} {W V : X.Opens}
    (hWV : W ⊔ V = ⊤) (hV : IsAffineOpen V) (hWVc : IsCompact ((W : Set X) ∩ V))
    {R₀ C : DerivedCategory X.Modules}
    (hR₀ : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := V.toScheme.toRingedSpace)
      ((derivedRestrict V.ι).obj R₀))
    (hC : DerivedCategoryB.derivedCategoryB (A := V.toScheme.Modules)
      (SheafOfModules.isQuasicoherent V.toScheme.ringCatSheaf) ((derivedRestrict V.ι).obj C))
    (hCW : IsZero ((derivedRestrict W.ι).obj C)) (o : R₀ ⟶ C) :
    ∃ (R : DerivedCategory X.Modules) (ρ : R ⟶ R₀), IsIso ((derivedRestrict W.ι).map ρ) ∧
      ρ ≫ o = 0 ∧ DCAG.Cohomology.PerfectComplexes.IsPerfect (X := V.toScheme.toRingedSpace)
        ((derivedRestrict V.ι).obj R) := by
  let iU : (V.ι ⁻¹ᵁ W).toScheme ⟶ W.toScheme := V.ι ∣_ W
  let iV := (V.ι ⁻¹ᵁ W).ι
  have hsq : IsPullback iU iV W.ι V.ι := isPullback_morphismRestrict V.ι W
  let adj := derivedRestrictPushforwardAdjunction V.ι
  have hunit : IsIso (adj.unit.app C) :=
    DCAG.Duality.OpenImmersion.isIso_derivedRestrictPushforwardAdjunction_unit_of_isZero_restrict
      V.ι W.ι iV iU hsq.flip (fun y ↦ (exists_ι_eq_or_of_sup_eq_top hWV y).symm) C hCW
  obtain ⟨Z, v, o₂, hZ, hZ₀, ho⟩ := exists_factor_of_isZero_restrict hV hWVc hR₀ hC
    (isZero_derivedRestrict_comp_of_isZero iV iU V.ι W.ι hsq.w.symm hCW)
    ((derivedRestrict V.ι).map o)
  obtain ⟨R, ρ, ε, hT⟩ := distinguished_cocone_triangle₁ (adj.homEquiv _ _ v)
  have : (DCAG.Duality.derivedPushforward iU).IsRightAdjoint := inferInstance
  refine ⟨R, ρ, (Triangle.isZero₃_iff_isIso₁ _
      ((derivedRestrict W.ι).map_distinguished _ hT)).1 (IsZero.of_iso
        ((DCAG.Duality.derivedPushforward iU).map_isZero hZ₀)
        (baseChangeIso V.ι iV W.ι iU hsq.flip Z)),
    ?_, DCAG.Cohomology.PerfectComplexTriangles.isPerfect_obj₁_of_distinguished _
      ((derivedRestrict V.ι).map_distinguished _ hT) hR₀
      (DCAG.Cohomology.PerfectComplexTriangles.isPerfect_of_iso
        (asIso (adj.counit.app Z)).symm hZ)⟩
  have h₀ : ρ ≫ adj.homEquiv _ _ v = 0 := comp_distTriang_mor_zero₁₂ _ hT
  have h₁ : (derivedRestrict V.ι).map ρ ≫ v = 0 := by
    rw [← Adjunction.homEquiv_naturality_left] at h₀
    exact (adj.homEquiv _ _).injective (h₀.trans (by simp [Adjunction.homEquiv_unit]))
  rw [← cancel_mono (adj.unit.app C), zero_comp]
  exact (adj.unit.naturality (ρ ≫ o)).trans (by simp [ho, reassoc_of% h₁])

/-- Let `X = W ∪ V` with `V` affine and `V ∩ W` quasi-compact, `E` an object of `D(𝒪_X)` with
quasi-coherent cohomology and `a : A ⟶ E|_W` a morphism from a perfect object of `D(𝒪_W)`. Then
there are a perfect object `R` of `D(𝒪_X)`, an isomorphism `R|_W ≅ A ⊕ A[1]` and a morphism `R ⟶ E`
whose restriction to `W` is `a` on the first summand and zero on the second. -/
theorem exists_isPerfect_glueing {X : Scheme.{u}} (W V : X.Opens) (hWV : W ⊔ V = ⊤)
    (hV : IsAffineOpen V) (hWVc : IsCompact ((W : Set X) ∩ V)) (E : DerivedCategory X.Modules)
    (hE : ∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj E).IsQuasicoherent)
    (A : DerivedCategory W.toScheme.Modules)
    (hA : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := W.toScheme.toRingedSpace) A)
    (a : A ⟶ (derivedRestrict W.ι).obj E) :
    ∃ (R : DerivedCategory X.Modules) (f : (derivedRestrict W.ι).obj R ≅ A ⊞ A⟦(1 : ℤ)⟧)
      (φ : R ⟶ E), DCAG.Cohomology.PerfectComplexes.IsPerfect (X := X.toRingedSpace) R ∧
        (derivedRestrict W.ι).map φ = f.hom ≫ biprod.fst ≫ a := by
  have hcov := exists_ι_eq_or_of_sup_eq_top hWV
  let adj := derivedRestrictPushforwardAdjunction W.ι
  obtain ⟨R₀, f, hR₀⟩ := exists_isPerfect_restrict W V hV hWVc A hA
  let x : (derivedRestrict W.ι).obj R₀ ⟶ (derivedRestrict W.ι).obj E := f.hom ≫ biprod.fst ≫ a
  obtain ⟨C, π, δ, hT⟩ := distinguished_cocone_triangle (adj.unit.app E)
  obtain ⟨R, ρ, hρW, hρ, hRV⟩ := exists_comp_eq_zero_of_isZero_restrict hWV hV hWVc hR₀
    (derivedCategoryB_restrict_cone_unit W V hV hWVc E hE π δ hT)
    (Triangle.isZero₃_of_isIso₁ _ ((derivedRestrict W.ι).map_distinguished _ hT)
      (CategoryTheory.ObjectProperty.isIso_map_unit_of_isIso_counit adj E inferInstance))
    (adj.homEquiv _ _ x ≫ π)
  obtain ⟨β, hβ⟩ := Triangle.coyoneda_exact₂ _ hT (ρ ≫ adj.homEquiv _ _ x)
    (by rwa [Category.assoc])
  have hβW : (derivedRestrict W.ι).map β = (derivedRestrict W.ι).map ρ ≫ x := by
    apply (adj.homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_unit]
    exact (adj.unit.naturality β).symm.trans hβ.symm
  let e : (derivedRestrict W.ι).obj R ≅ A ⊞ A⟦(1 : ℤ)⟧ := asIso ((derivedRestrict W.ι).map ρ) ≪≫ f
  refine ⟨R, e, β, DCAG.Duality.OpenImmersion.isPerfect_of_isPerfect_derivedRestrict_two W.ι V.ι
    hcov R ?_ hRV, by rw [hβW]; simp [x, e]⟩
  exact DCAG.Cohomology.PerfectComplexTriangles.isPerfect_of_iso e.symm
    (DCAG.Cohomology.PerfectComplexTriangles.isPerfect_obj₂_of_distinguished _
      (binaryBiproductTriangle_distinguished A (A⟦(1 : ℤ)⟧)) hA
      (DCAG.Cohomology.PerfectComplexTriangles.isPerfect_shift hA 1))

end AlgebraicGeometry.PerfectApproximation
