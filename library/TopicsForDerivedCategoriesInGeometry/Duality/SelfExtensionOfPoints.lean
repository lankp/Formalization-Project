/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Regularity.RegularFibreProduct
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BoundedCoherentScheme
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ZariskiSite.Morphisms
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedPushforwardAffine
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.ClosedPointTransformations
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.GorensteinMorphisms.OverAField
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.GorensteinSchemes.CohenMacaulay
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperOverField.CohenMacaulay
public import SchemeTheory.EtaleCohomology.Trace.PointCountMonotone
public import TopicsForDerivedCategoriesInGeometry.Duality.Gorenstein
public import TopicsForDerivedCategoriesInGeometry.Duality.PerfectSerreDuality
public import TopicsForDerivedCategoriesInGeometry.Perfectness.Points.InvertibleTensor
public import TopicsForDerivedCategoriesInGeometry.Perfectness.Regular
public import TriangulatedCategories.Linear.SerreTraceShift

/-!
# The self-extensions of the points of a curve

Let `X` be a smooth proper curve over a field and `x` a closed point.  The dualizing complex of `X`
lies in degree `-1`, and Serre duality identifies `Hom(𝒪_x, 𝒪_x[1])` with the dual of
`Hom(𝒪_x, 𝒪_x)`.  So `Hom(𝒪_x, 𝒪_x[1])` is not zero, and each of its elements is a multiple of any
nonzero one and the value at `𝒪_x` of a transformation `𝟭 ⟶ [1]` of `D^b_coh(X)` that commutes with
the shifts and is zero at the other indecomposable coherent sheaves
([CS12, proof of Proposition 2.3]).

The shift `[1]` carries the structure `CategoryTheory.shiftFunctorSignedCommShift`, with the sign
`(-1)^(m * n)`, for which it is a triangulated functor.

## Main results

* `DCAG.Duality.isLE_upperShriek_fieldSpace`: the degrees of the dualizing complex.
* `DCAG.Duality.nontrivial_hom_pointObject_shift_one`: `𝒪_x` has a nonzero self-extension.
* `DCAG.Duality.exists_comp_eq_of_ne_zero`: every self-extension of `𝒪_x` is a multiple of any
  nonzero one.
* `DCAG.Duality.exists_natTrans_shift_one_app_eq`: the transformation with a given value at `𝒪_x`.
* `DCAG.Duality.exists_natTrans_shift_one_notMem`: for a finite-dimensional space `V` of
  transformations `𝟭 ⟶ [1]`, there is a transformation that commutes with the shifts and is not in
  `V`.

## References

* [Stacks Project, Tag 0AWT](https://stacks.math.columbia.edu/tag/0AWT)
* [CS12] A. Canonaco, P. Stellari, *Non-uniqueness of Fourier–Mukai kernels*, Proposition 2.3.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
  AlgebraicGeometry.BigFppfOver Module

namespace DCAG.Duality

open DCAG.AlgebraicSpace DCAG.IntegralTransform
open DCAG.SingularityCategory (perfDbCoh)

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance] shiftFunctorSignedCommShift

section Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} (T : BigFppfOver B S hS)

/-- The complex on `h_T` associated with the skyscraper sheaf `𝒪_x` at a closed point `x` of a
scheme `T` is the derived direct image of the structure sheaf of `Spec κ(x)`. -/
theorem nonempty_push_structureObj_iso_schemeAssociated (x : (toScheme B S hS).obj T)
    (hx : IsClosed ({x} : Set ((toScheme B S hS).obj T))) :
    ∃ i : yonedaSpace B S hS (residueFieldObject T x) ⟶ schemeSpace T, IsProperHom i ∧
      Nonempty ((push i).obj (structureObj _) ≅ (schemeAssociated T).obj
        ((DerivedCategory.singleFunctor ((toScheme B S hS).obj T).Modules 0).obj
          (residueFieldSkyscraperSheaf _ x))) := by
  let g : residueFieldObject T x ⟶ T :=
    Over.homMk ⟨((toScheme B S hS).obj T).fromSpecResidueField x⟩ rfl
  have hg : IsClosedImmersion ((toScheme B S hS).map g) :=
    isClosed_singleton_iff_isClosedImmersion.1 hx
  obtain ⟨e⟩ := nonempty_residueFieldSkyscraperSheaf_iso_pushforward_unit _ x hx
  have := isIso_schemeAssociatedPushMap_app g
    (Scheme.Modules.structureSheaf ((toScheme B S hS).obj (residueFieldObject T x)))
    (Scheme.Modules.isQuasicoherent_homology_structureSheaf _)
  refine ⟨schemeSpaceMap g, isProper_yoneda_map B S hS g inferInstance, ⟨?_⟩⟩
  exact (push (schemeSpaceMap g)).mapIso (schemeAssociatedStructureIso _).symm ≪≫
    (asIso ((schemeAssociatedPushMap g).app _)).symm ≪≫ (schemeAssociated T).mapIso
      ((Scheme.Modules.derivedPushforwardModulesSingleIso ((toScheme B S hS).map g)
        (SheafOfModules.unit _)).symm ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso e.symm)

variable {k : Type u} [Field k] {hk : B.Contains (Spec (.of k))} {σ : Spec (.of k) ⟶ S}
  (q : T ⟶ AlgebraicSpace.fieldObject hS hk σ)

/-- A regular scheme of finite type over a field `k` is Gorenstein over `k`, as an algebraic
space. -/
theorem isGorenstein_schemeSpaceMap (h : IsRegular ((toScheme B S hS).obj T))
    [LocallyOfFiniteType ((toScheme B S hS).map q)] :
    Space.IsGorenstein B S hS (schemeSpaceMap (hS := hS) q).hom := by
  let f : (toScheme B S hS).obj T ⟶ Spec (.of k) := (toScheme B S hS).map q
  have := isGorenstein_of_isRegular _ h
  exact (isGorenstein_yoneda_map_iff B S hS T _ q fun y ↦
    LocallyOfFiniteType.isLocallyNoetherian (f.fiberToSpecResidueField y)).2
      ⟨inferInstanceAs (Flat f), (isGorenstein_iff_forall_fiber_of_field k f).2 this⟩

/-- **The degrees of the dualizing complex** ([Stacks, Tag 0AWT]): for a proper Cohen–Macaulay
equidimensional scheme `T` of dimension `d` over a field `k`, the complex
$f^!\mathcal{O}_{\operatorname{Spec}(k)}$ on the algebraic space `h_T` has no cohomology in the
degrees above `-d`. -/
theorem isLE_upperShriek_fieldSpace [_root_.AlgebraicGeometry.IsProper ((toScheme B S hS).map q)]
    (hCM : AlgebraicGeometry.IsCohenMacaulay ((toScheme B S hS).obj T))
    (heq : TopologicalSpace.Equidimensional ((toScheme B S hS).obj T)) {d : ℕ}
    (hd : topologicalKrullDim ((toScheme B S hS).obj T) = d)
    (c : Compactification (schemeSpaceMap (hS := hS) q)) :
    let hk' := isNoetherianSpace_fieldSpace (hS := hS) (hk := hk) (σ := σ)
    ((upperShriek c hk'.1 hk'.2.1).obj (structureQcObj _)).obj.IsLE (-d) := by
  intro hk'
  have hf : IsProperHom (schemeSpaceMap (hS := hS) q) := isProper_yoneda_map B S hS q ‹_›
  have hT := (dbCoh_upperShriek_fieldSpace hf c).1
  have hq : IsQcqsHom (schemeSpaceMap (hS := hS) q) :=
    ⟨hT.1, hT.2.1, hk'.2.1, hf.2.1.2, isQuasiSeparated_of_isSeparated B S hS hf.1⟩
  let e := (Dqc _).ι.mapIso ((upperTimesIsoUpperShriek hq hf c hk'.1).app (structureQcObj _))
  refine (DerivedCategory.isLE_iff _ _).2 fun j hj ↦ IsZero.of_iso ?_
    ((DerivedCategory.homologyFunctor _ j).mapIso e.symm ≪≫
      C1764Prereq.homologyRightAdjointStructureSheafIso q hT.1 hT.2.1 hk'.1
        hk'.2.1 j)
  exact (representedZariskiModulePullback B S hS T).map_isZero
    (isZero_homology_relativeDualizingComplex_of_ne_of_isProper ((toScheme B S hS).map q) hCM heq j
      (neg_toNat_getD_topologicalKrullDim_eq hd ▸ hj.ne'))

/-- **The tensor product of a point and the dualizing complex**: for a regular irreducible proper
scheme `T` of dimension one over a field `k`, a closed point `x` and $\omega = f^!\mathcal{O}$,
$\mathcal{O}_x \otimes^{\mathbf{L}} \omega \cong \mathcal{O}_x[m]$ for some `m ≥ 1`: the complex
`ω` is invertible and has no cohomology in the degrees above `-1`. -/
private theorem exists_shift_iso_tensorObj_upperShriek {x : (toScheme B S hS).obj T}
    (hx : IsClosed ({x} : Set ((toScheme B S hS).obj T)))
    [_root_.AlgebraicGeometry.IsProper ((toScheme B S hS).map q)]
    [IrreducibleSpace ((toScheme B S hS).obj T)] (hreg : IsRegular ((toScheme B S hS).obj T))
    (hd : topologicalKrullDim ((toScheme B S hS).obj T) = 1)
    (c : Compactification (schemeSpaceMap (hS := hS) q)) :
    let hk' := isNoetherianSpace_fieldSpace (hS := hS) (hk := hk) (σ := σ)
    let P := (schemeAssociated T).obj ((DerivedCategory.singleFunctor
      ((toScheme B S hS).obj T).Modules 0).obj (residueFieldSkyscraperSheaf _ x))
    ∃ m : ℤ, 1 ≤ m ∧ Nonempty (P⟦m⟧ ≅ tensorObj P
      ((upperShriek c hk'.1 hk'.2.1).obj (structureQcObj _)).obj) := by
  intro hk' P
  let κ := ((toScheme B S hS).obj T).residueField x
  have hf : IsProperHom (schemeSpaceMap (hS := hS) q) := isProper_yoneda_map B S hS q ‹_›
  have hω := (isGorenstein_iff_isInvertible_upperShriek_structureQcObj hk' hf
    (isFlat_to_field B S hS (schemeSpace T).2 (Iso.refl _) (schemeSpaceMap (hS := hS) q).hom) c).1
      (isGorenstein_schemeSpaceMap T q hreg)
  obtain ⟨i, hi, ⟨a⟩⟩ := nonempty_push_structureObj_iso_schemeAssociated T x hx
  have := isGorenstein_of_isRegular _ hreg
  have : IsAffine ((toScheme B S hS).obj (AlgebraicSpace.residueFieldObject T x)) :=
    inferInstanceAs (IsAffine (Spec κ))
  obtain ⟨m, hm, ⟨e⟩⟩ := exists_tensorObj_push_structureObj_iso_shift
    (AlgebraicSpace.residueFieldObject T x)
    ((Scheme.ΓSpecIso κ).commRingCatIsoToRingEquiv.toMulEquiv.isField (Field.toIsField κ)) i hi hω
      (isLE_upperShriek_fieldSpace T q (isCohenMacaulay_of_isGorenstein _)
        (.of_preirreducibleSpace _) (d := 1) (by exact_mod_cast hd) c)
  exact ⟨m, by simpa using hm, ⟨(shiftFunctor _ m).mapIso a.symm ≪≫ e.symm ≪≫
    ((tensor _).flip.obj _).mapIso a⟩⟩

variable [Smooth ((toScheme B S hS).map q ≫ 𝟙 (Spec (.of k)))]
  [_root_.AlgebraicGeometry.IsProper ((toScheme B S hS).map q ≫ 𝟙 (Spec (.of k)))]
  [IsNoetherian ((toScheme B S hS).obj T)]

/-- **Serre duality for the self-extensions of a point**: for a smooth proper irreducible scheme `T`
of dimension one over a field `k` and a closed point `x` with `Hom(𝒪_x, 𝒪_x[n]) = 0` for `n ≥ 2`,
the spaces `Hom(𝒪_x, 𝒪_x[1])` and `Hom(𝒪_x, 𝒪_x)` have the same dimension. -/
private theorem finrank_hom_pointObject_shift_one_schemeSpace {x : (toScheme B S hS).obj T}
    (hx : IsClosed ({x} : Set ((toScheme B S hS).obj T)))
    [IrreducibleSpace ((toScheme B S hS).obj T)]
    (hd : topologicalKrullDim ((toScheme B S hS).obj T) = 1)
    (hn : ∀ n : ℤ, 2 ≤ n → Subsingleton (pointObject _ x hx ⟶ (pointObject _ x hx)⟦n⟧))
    [Nontrivial (pointObject _ x hx ⟶ pointObject _ x hx)] :
    letI : Linear k ((toScheme B S hS).obj T).Modules := AlgebraicGeometry.modulesLinear k
      (Over.mk ((toScheme B S hS).map q ≫ 𝟙 (Spec (.of k))))
    finrank k (pointObject _ x hx ⟶ (pointObject _ x hx)⟦(1 : ℤ)⟧) =
      finrank k (pointObject _ x hx ⟶ pointObject _ x hx) := by
  let X : Over (Spec (.of k)) := Over.mk ((toScheme B S hS).map q ≫ 𝟙 (Spec (.of k)))
  let _ : Linear k ((toScheme B S hS).obj T).Modules := AlgebraicGeometry.modulesLinear k X
  let f := schemeSpaceMap (hS := hS) q
  let _ := modulesLinearOver k (P := AlgebraicSpace.fieldObject hS hk σ) (𝟙 _) f
  have : Smooth X.hom := ‹_›
  have : _root_.AlgebraicGeometry.IsProper X.hom := ‹_›
  have hq : _root_.AlgebraicGeometry.IsProper ((toScheme B S hS).map q) :=
    (Category.comp_id (Y := Spec (.of k)) ((toScheme B S hS).map q) ▸
      ‹_root_.AlgebraicGeometry.IsProper ((toScheme B S hS).map q ≫ 𝟙 (Spec (.of k)))› :)
  have hreg : IsRegular ((toScheme B S hS).obj T) := isRegular_of_smooth_over_field X.hom
  have hf : IsProperHom f := isProper_yoneda_map B S hS q hq
  let c := Compactification.ofIsProper f hf
  have h := dbCoh_upperShriek_fieldSpace hf c
  obtain ⟨τ, hτ⟩ := exists_isSerreTrace_upperShriek hf c
  obtain ⟨m, hm, ⟨j⟩⟩ := exists_shift_iso_tensorObj_upperShriek T q hx hreg hd c
  let E := boundedCoherentAssociated T
  have : E.Linear k := linear_boundedCoherentAssociated T k
    (P := AlgebraicSpace.fieldObject hS hk σ) (𝟙 _) q
  let Z := pointObject _ x hx
  let P : (perfDbCoh (schemeSpace T)).FullSubcategory :=
    ⟨E.obj Z, Perfectness.dbCoh_le_perf_of_isRegularSpace h.1.1
      ((isRegularSpace_yonedaSpace_iff T).2 hreg) _ (E.obj Z).property⟩
  have : FiniteDimensional k (pointObject ((toScheme B S hS).obj T) x hx ⟶
      pointObject ((toScheme B S hS).obj T) x hx) := finiteDimensional_end_pointObject X hx
  exact hτ.finrank_hom_shift_one E (P := P) hm (Iso.refl _) ((E.commShiftIso m).app Z ≪≫
    (DbCoh _).isoMk (((DbCoh _).ι.commShiftIso m).app (E.obj Z) ≪≫ j)) hn

end Space

section Curve

variable {k : Type u} [Field k] (X : Over (Spec (.of k)))
  [_root_.AlgebraicGeometry.IsProper X.hom] [Smooth X.hom] [IsCurve k X.hom]

/-- **Serre duality for the self-extensions of a closed point of a smooth proper curve**: the spaces
`Hom(𝒪_x, 𝒪_x[1])` and `Hom(𝒪_x, 𝒪_x)` have the same dimension. -/
theorem finrank_hom_pointObject_shift_one {x : X.left} (hx : IsClosed ({x} : Set X.left)) :
    letI : Linear k X.left.Modules := modulesLinear k X
    finrank k (pointObject X.left x hx ⟶ (pointObject X.left x hx)⟦(1 : ℤ)⟧) =
      finrank k (pointObject X.left x hx ⟶ pointObject X.left x hx) := by
  obtain ⟨B, hB⟩ := BigFppfSite.exists_containing ({X.left, Spec (.of k)} : Set Scheme.{u})
  have hk : B.Contains (Spec (.of k)) := hB _ (Set.mem_insert_of_mem _ rfl)
  let T : BigFppfOver B (Spec (.of k)) hk :=
    Over.mk (⟨X.hom⟩ : B.obj (hB X.left (Set.mem_insert _ _)) ⟶ B.obj hk)
  let q : T ⟶ AlgebraicSpace.fieldObject hk hk (𝟙 _) :=
    Over.homMk ⟨X.hom⟩ (InducedCategory.hom_ext (Category.comp_id _))
  have hq : (toScheme B _ hk).map q ≫ 𝟙 (Spec (.of k)) = X.hom := Category.comp_id _
  have : Smooth ((toScheme B _ hk).map q ≫ 𝟙 (Spec (.of k))) := hq ▸ ‹Smooth X.hom›
  have : _root_.AlgebraicGeometry.IsProper ((toScheme B _ hk).map q ≫ 𝟙 (Spec (.of k))) :=
    hq ▸ ‹_root_.AlgebraicGeometry.IsProper X.hom›
  have hd : topologicalKrullDim X.left = 1 :=
    IsCurve.topologicalKrullDim_eq_one (k := k) (f := X.hom)
  have hZ := indecomposableCoherent_pointObject X hx
  have : IsNoetherian ((toScheme B _ hk).obj T) := inferInstanceAs (IsNoetherian X.left)
  have : Nontrivial (pointObject ((toScheme B _ hk).obj T) x hx ⟶
      pointObject ((toScheme B _ hk).obj T) x hx) := nontrivial_end_pointObject (X := X.left) hx
  have h := finrank_hom_pointObject_shift_one_schemeSpace T q hx hd fun n hn ↦
    subsingleton_hom_shift_indecomposableCoherent (isRegular_of_smooth_over_field X.hom) hd hZ hZ n
      (.inr hn)
  rwa [hq] at h

/-- **A closed point of a smooth proper curve has a nonzero self-extension**: by Serre duality
`Hom(𝒪_x, 𝒪_x[1])` has the dimension of `Hom(𝒪_x, 𝒪_x)`, which is not zero. -/
theorem nontrivial_hom_pointObject_shift_one {x : X.left} (hx : IsClosed ({x} : Set X.left)) :
    Nontrivial (pointObject X.left x hx ⟶ (pointObject X.left x hx)⟦(1 : ℤ)⟧) := by
  let _ : Linear k X.left.Modules := modulesLinear k X
  have := finiteDimensional_end_pointObject X hx
  have := nontrivial_end_pointObject hx
  exact nontrivial_of_finrank_pos (R := k) (finrank_hom_pointObject_shift_one X hx ▸ finrank_pos)

/-- **The self-extensions of a closed point of a smooth proper curve.**  For a closed point `x`,
every element of `Hom(𝒪_x, 𝒪_x[1])` is the composition of an endomorphism of `𝒪_x` with a given
nonzero one: by Serre duality this space has the dimension of `Hom(𝒪_x, 𝒪_x)`, in which every
nonzero element is invertible. -/
theorem exists_comp_eq_of_ne_zero {x : X.left} (hx : IsClosed ({x} : Set X.left))
    {e₀ : pointObject X.left x hx ⟶ (pointObject X.left x hx)⟦(1 : ℤ)⟧} (h₀ : e₀ ≠ 0)
    (e : pointObject X.left x hx ⟶ (pointObject X.left x hx)⟦(1 : ℤ)⟧) :
    ∃ a : pointObject X.left x hx ⟶ pointObject X.left x hx, a ≫ e₀ = e := by
  let _ : Linear k X.left.Modules := modulesLinear k X
  have := finiteDimensional_hom_pointObject X hx 1
  have := finiteDimensional_end_pointObject X hx
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (finrank_hom_pointObject_shift_one X hx).symm (f := Linear.rightComp k _ e₀)).1
      ((injective_iff_map_eq_zero _).2 fun a ha ↦ ?_) e
  by_contra hne
  have := isIso_of_ne_zero_pointObject hx hne
  exact h₀ ((cancel_epi a).1 (ha.trans comp_zero.symm))

/-- **The transformation `𝟭 ⟶ [1]` of `D^b_coh(X)` with a given value at a closed point `x`** of a
smooth proper curve.  For every `e : 𝒪_x ⟶ 𝒪_x[1]` there is a transformation which commutes with the
shifts, is `e` at `𝒪_x`, and is zero at every indecomposable coherent sheaf not isomorphic to `𝒪_x`
([CS12, proof of Proposition 2.3]). -/
theorem exists_natTrans_shift_one_app_eq {x : X.left} (hx : IsClosed ({x} : Set X.left))
    (e : pointObject X.left x hx ⟶ (pointObject X.left x hx)⟦(1 : ℤ)⟧) :
    ∃ ζ : 𝟭 (BoundedCoherentDerived X.left) ⟶
        shiftFunctor (BoundedCoherentDerived X.left) (1 : ℤ),
      NatTrans.CommShift ζ ℤ ∧ ζ.app (pointObject X.left x hx) = e ∧
        ∀ K, indecomposableCoherent X.left K → IsEmpty (K ≅ pointObject X.left x hx) →
          ζ.app K = 0 := by
  obtain ⟨e₀, h₀, h⟩ := exists_natTrans_shift_one_pointObject X hx
  obtain ⟨a, rfl⟩ := exists_comp_eq_of_ne_zero X hx h₀ e
  exact h a

/-- **No finite-dimensional space contains all transformations `𝟭 ⟶ [1]` of `D^b_coh(X)` that
commute with the shifts**, for a smooth proper curve `X` over a field: the transformations `ζ_x`
attached to the infinitely many closed points are linearly independent. -/
theorem exists_natTrans_shift_one_notMem :
    letI : Linear k X.left.Modules := modulesLinear k X
    ∀ (V : Submodule k (𝟭 (BoundedCoherentDerived X.left) ⟶
        shiftFunctor (BoundedCoherentDerived X.left) (1 : ℤ))) [FiniteDimensional k V],
      ∃ ζ : 𝟭 (BoundedCoherentDerived X.left) ⟶
          shiftFunctor (BoundedCoherentDerived X.left) (1 : ℤ),
        NatTrans.CommShift ζ ℤ ∧ ζ ∉ V := by
  let : Linear k X.left.Modules := modulesLinear k X
  intro V _
  have (x : closedPoints X.left) :
      ∃ e : pointObject X.left x.1 (mem_closedPoints_iff.1 x.2) ⟶
        (pointObject X.left x.1 (mem_closedPoints_iff.1 x.2))⟦(1 : ℤ)⟧, e ≠ 0 :=
    have := nontrivial_hom_pointObject_shift_one X (mem_closedPoints_iff.1 x.2)
    exists_ne 0
  choose e he using this
  choose ζ hζ h₁ h₂ using fun x : closedPoints X.left ↦
    exists_natTrans_shift_one_app_eq X (mem_closedPoints_iff.1 x.2) (e x)
  have : Infinite (closedPoints X.left) :=
    (DCAG.EtaleCohomology.infinite_closedPoints_of_isCurve (k := k) X.hom).to_subtype
  obtain ⟨x, hx⟩ := exists_notMem_of_app_ne_zero
    (fun x : closedPoints X.left ↦ pointObject X.left x.1 (mem_closedPoints_iff.1 x.2)) ζ
    (fun x ↦ h₁ x ▸ he x)
    (fun x y hxy ↦ h₂ x _ (indecomposableCoherent_pointObject X _)
      (isEmpty_pointObject_iso _ _ fun h ↦ hxy (Subtype.ext h.symm))) V
  exact ⟨ζ x, hζ x, hx⟩

end Curve

end DCAG.Duality
