/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RelativeDualizing/NormalizedStalksOfClosedPoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Cohomology.InjectiveQcoh.SectionExtension
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DerivedStalkModel
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.VanishingAndSupport
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekChartModels
import all DerivedCategoriesInGeometry.Scheme.DualizingComplexes.CohenMacaulayRings
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.NormalizedClosedPoint
import all SchemeTheory.Divisors.ResolutionOfSurfaces.EmbeddedResolution.NormalPosition.LocalDimension
public import SchemeTheory.Divisors.ResolutionOfSurfaces.EmbeddedResolution.NormalPosition.LocalDimension
public import SchemeTheory.PropertiesOfSchemes.DimensionFunctionClosure

/-!
# Dualizing complexes normalized at the closed points

Let `K` be a dualizing complex on a Noetherian scheme `X` whose dimension function is zero at the
closed points.  Then its dimension function at `x` is the dimension of the closure of `x`.  This
gives the degrees and the supports of the cohomology sheaves of `K`, and property `(S₂)` for the
first one.  The last section shows that the condition holds for upper shriek of a normalized
dualizing complex.

## Main definitions

* `DCAG.Duality.stalkLinearEquivSchemeStalk`: two forms of the stalk of a module are isomorphic.
* `DCAG.Duality.natDim`: the dimension of a scheme, a natural number.

## Main results

* `DCAG.Duality.hasNormalizedStalks_of_associatedShiftFunction_eq_zero`: the stalks of `K` are
  normalized dualizing complexes up to the shift by the dimension of the closure.
* `DCAG.Duality.mem_Icc_of_not_isZero_homology_of_associatedShiftFunction_eq_zero`,
  `DCAG.Duality.topologicalKrullDim_supp_homology_le_of_associatedShiftFunction_eq_zero`,
  `DCAG.Duality.homology_natDim_of_associatedShiftFunction_eq_zero`: the assertions of [Stacks, Tag
  0AWN].
* `DCAG.Duality.associatedShiftFunction_eq_of_hasUpperShriekCharts`: upper shriek preserves the
  dimension function at closed points.

## References

* [Stacks Project, Tag 0AWF](https://stacks.math.columbia.edu/tag/0AWF)
* [Stacks Project, Tag 0AWL](https://stacks.math.columbia.edu/tag/0AWL)
* [Stacks Project, Tag 0AWN](https://stacks.math.columbia.edu/tag/0AWN)
* [Stacks Project, Tag 0E9N](https://stacks.math.columbia.edu/tag/0E9N)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe w w' u

namespace DCAG.Duality

attribute [local instance 10000] HasDerivedCategory.standard

/-! ### Stalks of cohomology sheaves -/

/-- The stalk of a sheaf of modules on a scheme over `𝒪_{X,x}`, in the two forms
`moduleStalkAtPoint` and `schemeStalkModuleFunctor`. -/
def stalkLinearEquivSchemeStalk {X : Scheme.{u}} (F : X.Modules) (x : X) :
    moduleStalkAtPoint F x ≃ₗ[X.presheaf.stalk x] (schemeStalkModuleFunctor x).obj F where
  toFun m := m
  invFun m := m
  map_add' _ _ := rfl
  map_smul' r m := by
    obtain ⟨V, hV, a, rfl⟩ := TopCat.Presheaf.exists_germ_eq X.presheaf r
    obtain ⟨W, hW, n, rfl⟩ := TopCat.Presheaf.exists_germ_eq
      (C := AddCommGrpCat.{u}) F.val.presheaf m
    have ea : X.presheaf.germ V x hV a = X.presheaf.germ (V ⊓ W) x ⟨hV, hW⟩
        (X.presheaf.map (homOfLE inf_le_left).op a) :=
      (X.presheaf.germ_res_apply _ _ _ _).symm
    have en : TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) F.val.presheaf W x hW n =
        TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) F.val.presheaf (V ⊓ W) x ⟨hV, hW⟩
          (F.val.presheaf.map (homOfLE inf_le_right).op n) :=
      (TopCat.Presheaf.germ_res_apply _ _ _ _ _).symm
    rw [ea, en, RingHom.id_apply]
    exact (DCAG.SheafOfModules.TensorStalkRingedSpace.stalkModule_germ_smul
      X.toRingedSpace F.val x (V ⊓ W) ⟨hV, hW⟩ (X.presheaf.map (homOfLE inf_le_left).op a)
      (F.val.presheaf.map (homOfLE inf_le_right).op n)).symm.trans
      (schemeStalkModuleFunctor_germ_smul x F (V ⊓ W) ⟨hV, hW⟩
        (X.presheaf.map (homOfLE inf_le_left).op a)
        (F.val.presheaf.map (homOfLE inf_le_right).op n))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The cohomology of the stalk of a complex is the stalk of its cohomology. -/
def standardHomologyDerivedStalkIso {X : Scheme.{u}} (x : X) (E : CochainComplex X.Modules ℤ)
    (i : ℤ) :
    standardHomology (derivedStalkOfComplex x E) i ≅
      (schemeStalkModuleFunctor x).obj (E.homology i) :=
  (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} (X.presheaf.stalk x)) i).app _ ≪≫
    (DCAG.DerivedCategoryHomology.mapHomologicalComplexHomologyIso
      (schemeStalkModuleFunctor x) (ComplexShape.up ℤ) i).app E

/-! ### Normalized stalks -/

section

variable {X : Scheme.{u}} [IsNoetherian X] [HasDerivedCategory.{w} X.Modules]
  {K : DerivedCategory X.Modules}

/-- If the dimension function of the dualizing complex `K` is zero at the closed points, it is a
dimension function on `X` that is zero at the closed points. -/
theorem exists_dimensionFunction_of_associatedShiftFunction_eq_zero (hK : IsDualizingComplex K)
    (h0 : ∀ x : X, IsClosed ({x} : Set X) → associatedShiftFunction K x = 0) :
    ∃ d : TopologicalSpace.DimensionFunction X, (∀ x, d x = associatedShiftFunction K x) ∧
      ∀ x : X, IsClosed ({x} : Set X) → d x = 0 := by
  obtain ⟨-, -, d, hd⟩ := isUniversallyCatenary_and_isDimensionFunction_associatedShiftFunction hK
  exact ⟨d, hd, fun x hx ↦ (hd x).trans (h0 x hx)⟩

/-- Let `X` be a Noetherian scheme of dimension `n` and `K` a dualizing complex whose dimension
function is zero at the closed points.  At every point `x`, the stalk of `K` shifted by `e =
dim(closure {x})` is a normalized dualizing complex over `𝒪_{X,x}`, and `e + dim 𝒪_{X,x} ≤ n`. -/
theorem hasNormalizedStalks_of_associatedShiftFunction_eq_zero (hK : IsDualizingComplex K)
    (h0 : ∀ x : X, IsClosed ({x} : Set X) → associatedShiftFunction K x = 0) (n : ℕ)
    (hn : topologicalKrullDim X = (n : WithBot ℕ∞)) : HasNormalizedStalks K n := by
  obtain ⟨-, hnorm, -⟩ := isUniversallyCatenary_and_isDimensionFunction_associatedShiftFunction hK
  obtain ⟨d, hd, hd0⟩ := exists_dimensionFunction_of_associatedShiftFunction_eq_zero hK h0
  refine ⟨hn, hK, fun x ↦ ?_⟩
  obtain ⟨hδ0, hcl⟩ := AlgebraicGeometry.topologicalKrullDim_closure_eq_of_dimensionFunction d hd0 x
  rw [hd] at hδ0 hcl
  set δ := associatedShiftFunction K x
  let E := DerivedCategory.Q.objPreimage K
  have hE : DerivedCategory.Q.obj E ≅ K := DerivedCategory.Q.objObjPreimageIso K
  -- the dimension of the local ring is the coheight, which is finite
  have hcoh : (Order.coheight x : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) := by
    rw [← hn, DCAG.ResolutionOfSurfaces.topologicalKrullDim_eq_krullDim]
    exact Order.coheight_le_krullDim x
  have hcoh' : Order.coheight x ≤ (n : ℕ∞) := by exact_mod_cast hcoh
  obtain ⟨h, hh⟩ : ∃ h : ℕ, Order.coheight x = h :=
    ⟨(Order.coheight x).toNat, (ENat.natCast_toNat (ne_top_of_le_ne_top (by simp) hcoh')).symm⟩
  have hsum := Order.height_add_coheight_le_krullDim x
  rw [← DCAG.ResolutionOfSurfaces.topologicalKrullDim_eq_krullDim, hn,
    ← AlgebraicGeometry.topologicalKrullDim_closure_singleton_eq_height, hcl, hh] at hsum
  refine ⟨(DerivedCategory.Q.obj (((schemeStalkModuleFunctor x).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj E))⟦-δ⟧, δ.toNat, h, (hnorm x E ⟨hE⟩ δ).mpr rfl, hcl,
    by rw [AlgebraicGeometry.ringKrullDim_stalk_eq_coheight, hh]; rfl,
    by exact_mod_cast hsum, fun i ↦ ⟨?_⟩⟩
  refine stalkLinearEquivSchemeStalk _ x ≪≫ₗ
    ((schemeStalkModuleFunctor x).mapIso
      ((DerivedCategory.homologyFunctor X.Modules i).mapIso hE.symm ≪≫
        (DerivedCategory.homologyFunctorFactors X.Modules i).app E)).toLinearEquiv ≪≫ₗ
    (standardHomologyDerivedStalkIso x E i).symm.toLinearEquiv ≪≫ₗ
    (((@DerivedCategory.homologyFunctor (ModuleCat.{u} (X.presheaf.stalk x)) _ _
      (HasDerivedCategory.standard _) 0).shiftIso (-δ) (i + (δ.toNat : ℤ)) i
        (by lia)).app _).symm.toLinearEquiv

/-- Let `X` be a Noetherian scheme of dimension `n` and `K` a dualizing complex whose dimension
function is zero at the closed points.  The points with `dim(closure {x}) + dim 𝒪_{X,x} = n` are
those on an irreducible component of dimension `n`. -/
theorem dim_add_dim_eq_iff_of_associatedShiftFunction_eq_zero (hK : IsDualizingComplex K)
    (h0 : ∀ x : X, IsClosed ({x} : Set X) → associatedShiftFunction K x = 0) (n : ℕ)
    (hn : topologicalKrullDim X = (n : WithBot ℕ∞)) (x : X) :
    topologicalKrullDim (closure ({x} : Set X)) + ringKrullDim (X.presheaf.stalk x) =
        (n : WithBot ℕ∞) ↔
      x ∈ ⋃₀ {C ∈ irreducibleComponents X | topologicalKrullDim C = (n : WithBot ℕ∞)} := by
  obtain ⟨d, -, hd0⟩ := exists_dimensionFunction_of_associatedShiftFunction_eq_zero hK h0
  exact AlgebraicGeometry.dim_closure_add_dim_stalk_eq_iff_of_dimensionFunction d hd0 n hn x

/-! ### Degrees and supports of the cohomology sheaves -/

/-- The dimension of a scheme as a natural number, `0` for the empty scheme and for infinite
dimension. -/
abbrev natDim (X : Scheme.{u}) : ℕ := ENat.toNat ((topologicalKrullDim X).getD 0)

omit [AlgebraicGeometry.IsNoetherian X] [HasDerivedCategory.{w} X.Modules] in
/-- If the dimension of `X` is a natural number, it is `natDim X`. -/
theorem topologicalKrullDim_eq_natDim {n : ℕ} (hn : topologicalKrullDim X = (n : WithBot ℕ∞)) :
    topologicalKrullDim X = (natDim X : WithBot ℕ∞) := by
  exact hn.trans (congrArg (fun d : WithBot ℕ∞ ↦ ((d.getD 0).toNat : WithBot ℕ∞)) hn).symm

omit [AlgebraicGeometry.IsNoetherian X] [HasDerivedCategory.{w} X.Modules] in
/-- Every sheaf of modules on the empty scheme is zero. -/
theorem isZero_of_isEmpty [IsEmpty X] (F : X.Modules) : IsZero F :=
  DCAG.AlgebraicGeometry.DevissageNoetherian.isZero_of_supp_eq_empty F
    (Set.eq_empty_of_isEmpty _)

/-- A nonempty Noetherian scheme with a dualizing complex `K` whose dimension function is zero at
the closed points has finite dimension, and `K` has normalized stalks. -/
theorem hasNormalizedStalks_natDim (hK : IsDualizingComplex K)
    (h0 : ∀ x : X, IsClosed ({x} : Set X) → associatedShiftFunction K x = 0) [Nonempty X] :
    topologicalKrullDim X = (natDim X : WithBot ℕ∞) ∧ HasNormalizedStalks K (natDim X) := by
  obtain ⟨d, -, hd0⟩ := exists_dimensionFunction_of_associatedShiftFunction_eq_zero hK h0
  obtain ⟨n, hn⟩ := AlgebraicGeometry.exists_topologicalKrullDim_eq_of_dimensionFunction d hd0
  have hn' := topologicalKrullDim_eq_natDim hn
  exact ⟨hn', hasNormalizedStalks_of_associatedShiftFunction_eq_zero hK h0 _ hn'⟩

/-- A dualizing complex on a Noetherian scheme whose dimension function is zero at the closed
points has cohomology only in the degrees from `-dim X` to `0`.  See [Stacks, Tag 0AWN (1)]. -/
theorem mem_Icc_of_not_isZero_homology_of_associatedShiftFunction_eq_zero
    (hK : IsDualizingComplex K)
    (h0 : ∀ x : X, IsClosed ({x} : Set X) → associatedShiftFunction K x = 0) (i : ℤ)
    (hi : ¬ IsZero ((DerivedCategory.homologyFunctor X.Modules i).obj K)) :
    i ∈ Set.Icc (-(natDim X : ℤ)) 0 := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact absurd (isZero_of_isEmpty _) hi
  · exact mem_Icc_of_not_isZero_homology (hasNormalizedStalks_natDim hK h0).2 i hi

/-- For a dualizing complex on a Noetherian scheme whose dimension function is zero at the closed
points, the support of `H^i` has dimension at most `-i`, and it is empty for `i > 0`.  See [Stacks,
Tag 0AWN (2)]. -/
theorem topologicalKrullDim_supp_homology_le_of_associatedShiftFunction_eq_zero
    (hK : IsDualizingComplex K)
    (h0 : ∀ x : X, IsClosed ({x} : Set X) → associatedShiftFunction K x = 0) (i : ℤ) :
    topologicalKrullDim (_root_.SheafOfModules.supp
        ((DerivedCategory.homologyFunctor X.Modules i).obj K)) ≤
      if i ≤ 0 then (((-i).toNat : ℕ) : WithBot ℕ∞) else ⊥ := by
  by_cases hzero : IsZero ((DerivedCategory.homologyFunctor X.Modules i).obj K)
  · have hsupp : _root_.SheafOfModules.supp
        ((DerivedCategory.homologyFunctor X.Modules i).obj K) = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
      have hnt : Nontrivial (moduleStalkAtPoint
          ((DerivedCategory.homologyFunctor X.Modules i).obj K) x) :=
        (_root_.SheafOfModules.mem_supp_iff_nontrivial_stalk _ x).mp hx
      have hsub : Subsingleton (moduleStalkAtPoint
          ((DerivedCategory.homologyFunctor X.Modules i).obj K) x) :=
        (stalkLinearEquivSchemeStalk _ x).toEquiv.subsingleton_congr.mpr
          (ModuleCat.isZero_iff_subsingleton.mp
            ((schemeStalkModuleFunctor x).map_isZero hzero))
      exact (not_nontrivial_iff_subsingleton.mpr hsub) hnt
    rw [hsupp]
    have : IsEmpty (TopologicalSpace.IrreducibleCloseds ((∅ : Set X))) :=
      ⟨fun Z ↦ by obtain ⟨z, -⟩ := Z.isIrreducible.nonempty; exact z.2.elim⟩
    rw [topologicalKrullDim, Order.krullDim_eq_bot]
    exact bot_le
  · have hmem := mem_Icc_of_not_isZero_homology_of_associatedShiftFunction_eq_zero hK h0 i hzero
    have hX : Nonempty X := not_isEmpty_iff.mp fun _ ↦ hzero (isZero_of_isEmpty _)
    rw [ite_eq_left hmem.2]
    exact topologicalKrullDim_supp_homology_le (hasNormalizedStalks_natDim hK h0).2 i

/-- For a dualizing complex on a Noetherian scheme whose dimension function is zero at the closed
points, `H^{-dim X}` is coherent and has property `(S₂)`, and its support is the union of the
irreducible components of dimension `dim X`.  See [Stacks, Tag 0AWN (3), (4)]. -/
theorem homology_natDim_of_associatedShiftFunction_eq_zero (hK : IsDualizingComplex K)
    (h0 : ∀ x : X, IsClosed ({x} : Set X) → associatedShiftFunction K x = 0) :
    ((DerivedCategory.homologyFunctor X.Modules (-(natDim X : ℤ))).obj K).IsCoherent ∧
      SheafHasPropertySk X ((DerivedCategory.homologyFunctor X.Modules (-(natDim X : ℤ))).obj K)
        2 ∧
      _root_.SheafOfModules.supp
          ((DerivedCategory.homologyFunctor X.Modules (-(natDim X : ℤ))).obj K) =
        ⋃₀ {C ∈ irreducibleComponents X | topologicalKrullDim C = topologicalKrullDim X} := by
  refine ⟨isCoherent_homology_of_isDualizingComplex hK _, ?_⟩
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨fun x ↦ isEmptyElim x, Set.ext fun x ↦ isEmptyElim x⟩
  · obtain ⟨hn, hloc⟩ := hasNormalizedStalks_natDim hK h0
    refine ⟨sheafHasPropertySk_two_homology_neg hloc, ?_⟩
    rw [hn]
    exact supp_homology_neg_eq_topDimensionalComponents hloc
      (dim_add_dim_eq_iff_of_associatedShiftFunction_eq_zero hK h0 _ hn)

end

/-! ### Upper shriek -/

/-- A closed point in an affine open is a maximal ideal of the ring of sections. -/
theorem isMaximal_primeIdealOf_of_isClosed {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    {x : X} (hx : x ∈ U) (hcl : IsClosed ({x} : Set X)) :
    (hU.primeIdealOf ⟨x, hx⟩).asIdeal.IsMaximal := by
  rw [← PrimeSpectrum.isClosed_singleton_iff_isMaximal]
  have heq : (hU.fromSpec : Spec Γ(X, U) → X) ⁻¹' {x} = {hU.primeIdealOf ⟨x, hx⟩} := by
    ext q
    change hU.fromSpec q = x ↔ q = hU.primeIdealOf ⟨x, hx⟩
    refine ⟨fun h ↦ hU.fromSpec.isOpenEmbedding.injective
      (by rw [h, hU.fromSpec_primeIdealOf]), ?_⟩
    rintro rfl
    exact hU.fromSpec_primeIdealOf _
  have := hcl.preimage hU.fromSpec.continuous
  rwa [heq] at this

/-- The shift by `-0` preserves and reflects normalized dualizing complexes. -/
theorem isNormalizedDualizingComplex_shift_neg_zero_iff {R : Type u} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (C : DerivedCategory (ModuleCat.{u} R)) :
    Dualizing.IsNormalizedDualizingComplex.{u, u} (C⟦-(0 : ℤ)⟧) ↔
      Dualizing.IsNormalizedDualizingComplex.{u, u} C :=
  Dualizing.isNormalizedDualizingComplex_congr.{u, u}
    ((shiftFunctorZero' (DerivedCategory (ModuleCat.{u} R)) (-(0 : ℤ)) (by simp)).app _)

/-- Let `R` be a Noetherian local ring with normalized dualizing complex `ω`, let `φ : R → Γ(X, U)`
be a ring map with a polynomial presentation, for an affine open `U`, and let `φ^! ω` give `K` on
`U`.  Then the dimension function of `K` is zero at the closed points in `U` over the closed point
of `Spec R` ([Stacks, Tags 0E9N, 0AWF]). -/
theorem associatedShiftFunction_eq_zero_of_isTildeModelOn_upperShriekFunctor {X : Scheme.{u}}
    [IsLocallyNoetherian X] [HasDerivedCategory.{w} X.Modules] {K : DerivedCategory X.Modules}
    {U : X.Opens} (hU : IsAffineOpen U) {R : Type u} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] {φ : R →+* Γ(X, U)} (p : Dualizing.PolynomialPresentation φ)
    (ω : DerivedCategory (ModuleCat.{u} R))
    (hω : Dualizing.IsNormalizedDualizingComplex.{u, u} ω)
    (hmodel : IsTildeModelOnAnyModel K U hU (p.upperShriekFunctor.{u, u}.obj ω)) {x : X}
    (hx : x ∈ U)
    (hcl : IsClosed ({x} : Set X))
    (hlies : (hU.primeIdealOf ⟨x, hx⟩).asIdeal.comap φ = IsLocalRing.maximalIdeal R) :
    associatedShiftFunction K x = 0 := by
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have hdual := Dualizing.PolynomialPresentation.upperShriekFunctor_isDualizingComplex p ω hω.1
  rw [associatedShiftFunction_eq_dualizingDimension hU _ ⟨hdual, hmodel⟩ x hx]
  have := isMaximal_primeIdealOf_of_isClosed hU hx hcl
  have hnorm := p.upperShriekFunctor_localization_isNormalizedDualizingComplex
    (hU.primeIdealOf ⟨x, hx⟩).asIdeal hlies ω hω
  exact ((Dualizing.dualizingDimension_eq_iff.{u, u} _ hdual (hU.primeIdealOf ⟨x, hx⟩) 0).mp
    ((isNormalizedDualizingComplex_shift_neg_zero_iff _).mpr hnorm)).symm

/-- The dimension function of a dualizing complex `K` is zero at `x` if and only if the stalk at
`x` of every complex that represents `K` is a normalized dualizing complex. -/
theorem associatedShiftFunction_eq_zero_iff {X : Scheme.{u}} [IsLocallyNoetherian X]
    [HasDerivedCategory.{w} X.Modules] {K : DerivedCategory X.Modules}
    (hK : IsDualizingComplex K) (x : X) :
    associatedShiftFunction K x = 0 ↔
      ∀ E : CochainComplex X.Modules ℤ, Nonempty (DerivedCategory.Q.obj E ≅ K) →
        Dualizing.IsNormalizedDualizingComplex.{u, u} (derivedStalkOfComplex x E) := by
  obtain ⟨-, hnorm, -⟩ := isUniversallyCatenary_and_isDimensionFunction_associatedShiftFunction hK
  refine ⟨fun h E hE ↦ (isNormalizedDualizingComplex_shift_neg_zero_iff _).mp
    ((hnorm x E hE 0).mpr h.symm), fun h ↦ ?_⟩
  have hE : Nonempty (DerivedCategory.Q.obj (DerivedCategory.Q.objPreimage K) ≅ K) :=
    ⟨DerivedCategory.Q.objObjPreimageIso K⟩
  exact ((hnorm x _ hE 0).mp
    ((isNormalizedDualizingComplex_shift_neg_zero_iff _).mpr (h _ hE))).symm

/-- Let `L` be, on affine opens, the upper shriek of the dualizing complex `K` along `f : X ⟶ Y`.
At a closed point `x`, the dimension function of `L` at `x` is that of `K` at `f(x)`.  See [Stacks,
Tag 0AWL]. -/
theorem associatedShiftFunction_eq_of_hasUpperShriekCharts {X Y : Scheme.{u}}
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y] (f : X ⟶ Y)
    [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} Y.Modules]
    {K : DerivedCategory Y.Modules} {L : DerivedCategory X.Modules}
    (hK : IsDualizingComplex K) (hchart : HasUpperShriekCharts f K L) {x : X}
    (hx : IsClosed ({x} : Set X)) :
    associatedShiftFunction L x = associatedShiftFunction K (f x) := by
  obtain ⟨V, hV, hxV, -⟩ :=
    exists_isAffineOpen_mem_and_subset (X := Y) (x := f.base x) (U := ⊤) (by simp)
  obtain ⟨U, hU, hxU, hUV⟩ :=
    exists_isAffineOpen_mem_and_subset (X := X) (x := x) (U := f ⁻¹ᵁ V) hxV
  have : IsNoetherianRing Γ(Y, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  obtain ⟨ω, hω, hmodel⟩ := exists_isTildeModelOnAnyModel_of_hasDualizingModelOn (hK V hV)
  obtain ⟨p, hp⟩ := hchart U hU V hV hUV ω hmodel
  have hdual := Dualizing.PolynomialPresentation.upperShriekFunctor_isDualizingComplex p ω hω
  rw [associatedShiftFunction_eq_dualizingDimension hU _ ⟨hdual, hp⟩ x hxU,
    associatedShiftFunction_eq_dualizingDimension hV ω ⟨hω, hmodel⟩ (f x) hxV]
  have := isMaximal_primeIdealOf_of_isClosed hU hxU hx
  have hlies := congrArg PrimeSpectrum.asIdeal
    (IsAffineOpen.comap_primeIdealOf_appLE V hV U hU hUV hxU)
  exact p.dualizingDimension_upperShriekFunctor_of_isMaximal _ _ hlies ω hω

end DCAG.Duality
