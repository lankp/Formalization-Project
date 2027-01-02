/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.TorIndependentBaseChangeIso
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedCoherent
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.FiniteSupportPushforward
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.LocallyConstantShift
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.OneDimensionalFibre
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.IntegralTransformQcoh.Convolution
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.CompactlySupportedCohomology.ProperPushforwardCoherent
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.TransformOfPoint
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.SkyscraperIso

/-!
# Families of shifted points

Let $k$ be an algebraically closed field, $Z$ a scheme of finite type over $k$, $Y$ a proper scheme
over $k$ and $E$ in $D^b_{\mathrm{coh}}(Z \times_k Y)$. For a closed point $z$ of $Z$ let
$\iota_z' \colon Y \to Z \times_k Y$ be the inclusion of the fibre. Suppose that $L(\iota_z')^*E$ is
a shift $\mathcal{O}_{y_z}[m_z]$ of the structure sheaf of a closed point of $Y$ for every closed
point $z$. Then the annihilator of $\bigoplus_i \mathcal{H}^i(E)$ defines a closed subscheme finite
over $Z$, the complex
$R(p_1)_*E$ is locally an invertible sheaf in one degree, and $E$ is the direct image of
$\mathcal{L}[\varsigma]$ along the graph of a morphism $Z \to Y$, for an invertible sheaf
$\mathcal{L}$ and a locally constant function $\varsigma$. The case of a constant function is proved
first; the level sets of $\varsigma$ are finitely many open and closed subschemes, over which the
morphism, the invertible sheaf and the isomorphism are glued.

## Main results

* `DCAG.FieldKernels.isFinite_annihilatorIdeal_cohomologySum`: the support is finite.
* `DCAG.FieldKernels.exists_locallyConstant_homology`: the function $m$ extends to a locally
  constant function, and the cohomology sheaves of $R(p_1)_*E$.
* `DCAG.FieldKernels.exists_iso_pushforward_graph_of_const`: the case of a constant $m$.
* `DCAG.FieldKernels.exists_iso_pushforward_graph`: the general case.

## References

* [Stacks, Tags 08IB, 0BCC, 0B8J, 0FZP]
-/

@[expose] public section

open AlgebraicGeometry.Scheme.Modules (derivedPullback derivedPushforward)
open AlgebraicGeometry CategoryTheory Limits
open DCAG.EtaleFrobenius (derivedStructureSheaf)
open DCAG.AlgebraicGeometry.TwistMapsInvertible
  (isInvertibleModule_of_forall_exists_restrict_isoUnit)
open DCAG.Cohomology.DerivedBaseChange
open DCAG.CompleteIntersection (skyscraperObj)

universe u

noncomputable section

namespace DCAG.FieldKernels

attribute [local instance 100000] HasDerivedCategory.standard

variable {k : Type u} [Field k] [IsAlgClosed k] {Z Y : Scheme.{u}} (a : Z ⟶ Spec (.of k))
  (b : Y ⟶ Spec (.of k)) [LocallyOfFiniteType a]

/-- The square with sides `fibreInclusion a b hz`, $b$, $p_1$ and the inclusion of $z$ is
cartesian. -/
theorem isPullback_fibreInclusion {z : Z} (hz : IsClosed ({z} : Set Z)) :
    IsPullback (fibreInclusion a b hz) b (pullback.fst a b) (pointOfClosedPoint a z hz) := by
  refine IsPullback.of_right ?_ (fibreInclusion_fst a b hz) (IsPullback.of_hasPullback a b).flip
  rw [fibreInclusion_snd, pointOfClosedPoint_comp]
  exact IsPullback.id_horiz b

/-- The direct image to the base field of the structure sheaf of a closed point. -/
def pushforwardSkyscraperIso [LocallyOfFiniteType b] {y : Y} (hy : IsClosed ({y} : Set Y)) :
    (derivedPushforward b).obj (skyscraperObj Y y) ≅ derivedStructureSheaf (Spec (.of k)) :=
  let q := Y.fromSpecResidueField y ≫ b
  have : IsIso q := by
    rw [show q = _ from (SpecMap_residueFieldIsoBase_inv b y hy).symm]
    infer_instance
  (Scheme.Modules.derivedPushforwardFactorIso (Y.fromSpecResidueField y) b q rfl).app
      (derivedStructureSheaf (Spec (Y.residueField y))) ≪≫
    (derivedPushforward q).mapIso (DCAG.Cohomology.DerivedProjectionFormula.derivedPullbackUnitIso
      q.toLRSHom.toShHom).symm ≪≫
    ((Scheme.Modules.derivedUnitIso q).app (derivedStructureSheaf (Spec (.of k)))).symm

/-- The support of $E$ meets the fibre of the first projection over the closed point $z$ in the
image of the support of $L(\iota_z')^*E$. -/
theorem derivedSupp_inter_preimage_fst [QuasiCompact a] [LocallyOfFiniteType b] [QuasiCompact b]
    {E : DerivedCategory (pullback a b).Modules} (hE : boundedCoherentDerived _ E) {z : Z}
    (hz : IsClosed ({z} : Set Z)) :
    Scheme.Modules.derivedSupp E ∩ pullback.fst a b ⁻¹' {z} =
      fibreInclusion a b hz ''
        Scheme.Modules.derivedSupp ((derivedPullback (fibreInclusion a b hz)).obj E) := by
  have hnoeth {W : Scheme.{u}} (c : W ⟶ Spec (.of k)) [LocallyOfFiniteType c] [QuasiCompact c] :
      IsNoetherian W :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian c
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace c }
  have := hnoeth b
  have := hnoeth (pullback.snd a b ≫ b)
  have hr : Set.range (fibreInclusion a b hz) = pullback.fst a b ⁻¹' {z} := by
    have h := isPullback_fibreInclusion a b hz
    rw [← h.isoPullback_hom_fst, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      Set.range_eq_univ.2 h.isoPullback.hom.surjective, Set.image_univ,
      Scheme.Pullback.range_fst]
    congr 1
    ext w
    simp [eq_comm]
  refine Eq.trans ?_ (congrArg (fibreInclusion a b hz '' ·)
    (Scheme.Modules.derivedSupp_derivedPullback_of_boundedCoherentDerived
      (fibreInclusion a b hz) hE)).symm
  rw [Set.image_preimage_eq_inter_range, hr]

/-- Base change: $L\iota_z^*R(p_1)_*E \cong Rb_*L(\iota_z')^*E$. -/
def fibrePushforwardIso [QuasiCompact b] [QuasiSeparated b]
    {E : DerivedCategory (pullback a b).Modules} (hE : boundedCoherentDerived _ E) {z : Z}
    (hz : IsClosed ({z} : Set Z)) :
    (derivedPullback (pointOfClosedPoint a z hz)).obj
      ((derivedPushforward (pullback.fst a b)).obj E) ≅
      (derivedPushforward b).obj ((derivedPullback (fibreInclusion a b hz)).obj E) := by
  have := torIndependent_of_flat_left (pullback.fst a b) (pointOfClosedPoint a z hz)
  have := derivedBaseChangeIsIsoOnQuasicoherent (fibreInclusion a b hz) b (pullback.fst a b)
    (pointOfClosedPoint a z hz) (isPullback_fibreInclusion a b hz) inferInstance inferInstance
    this (by exact congrArg (fun q ↦ (Scheme.Hom.toLRSHom q).toShHom) (fibreInclusion_fst a b hz)) E
    (boundedCoherentDerived_le_isQuasicoherent _ E hE)
  exact @asIso _ _ _ _ _ this

section Family

variable [QuasiCompact a] [IsProper b] {E : DerivedCategory (pullback a b).Modules}
  (hE : boundedCoherentDerived _ E) (y : {z : Z // IsClosed ({z} : Set Z)} → Y)
  (hy : ∀ z, IsClosed ({y z} : Set Y)) (m : {z : Z // IsClosed ({z} : Set Z)} → ℤ)
  (h : ∀ z, Nonempty ((derivedPullback (fibreInclusion a b z.2)).obj E ≅
    (skyscraperObj Y (y z))⟦m z⟧))

include hE hy h

/-- $\operatorname{Supp}(E) \cap p_1^{-1}(z) = \{(z, y_z)\}$. -/
theorem derivedSupp_inter_preimage_fst_of_iso (z : {z : Z // IsClosed ({z} : Set Z)}) :
    Scheme.Modules.derivedSupp E ∩ pullback.fst a b ⁻¹' {z.1} =
      {fibreInclusion a b z.2 (y z)} := by
  rw [derivedSupp_inter_preimage_fst a b hE z.2, Scheme.Modules.derivedSupp_eq_of_iso (h z).some,
    Scheme.Modules.derivedSupp_shift, CompleteIntersection.derivedSupp_skyscraperObj (hy z),
    Set.image_singleton]

/-- The closed subscheme $S$ of $Z \times_k Y$ defined by the annihilator of
$\bigoplus_i \mathcal{H}^i(E)$ is finite over $Z$. -/
theorem isFinite_annihilatorIdeal_cohomologySum (c d : ℤ) :
    IsFinite ((Scheme.Modules.annihilatorIdeal
      (Scheme.Modules.cohomologySum E c d)).subschemeι ≫ pullback.fst a b) := by
  have := LocallyOfFiniteType.jacobsonSpace a
  have hF := Scheme.Modules.isCoherent_cohomologySum c d hE.2
  have := SheafOfModules.isQuasicoherent_of_isCoherent (Scheme.Modules.cohomologySum E c d)
  have := hF.isFiniteType
  refine Scheme.Modules.isFinite_annihilatorIdeal_subschemeι_comp _ _ fun z hz ↦ ?_
  refine (Set.finite_singleton (fibreInclusion a b hz (y ⟨z, hz⟩))).subset ?_
  rw [← derivedSupp_inter_preimage_fst_of_iso a b hE y hy m h ⟨z, hz⟩]
  exact Set.inter_subset_inter_left _
    (Scheme.Modules.supp_cohomologySum_subset c d)

omit [QuasiCompact a] in
/-- $L\iota_z^*R(p_1)_*E \cong \mathcal{O}[m_z]$. -/
theorem nonempty_fibre_iso_single (z : {z : Z // IsClosed ({z} : Set Z)}) :
    Nonempty ((derivedPullback (pointOfClosedPoint a z.1 z.2)).obj
      ((derivedPushforward (pullback.fst a b)).obj E) ≅
      (DerivedCategory.singleFunctor (Spec (.of k)).Modules (-m z)).obj
        (SheafOfModules.unit (Spec (.of k)).ringCatSheaf)) := by
  let e₁ := fibrePushforwardIso a b hE z.2 ≪≫ (derivedPushforward b).mapIso (h z).some
  let e₂ : (derivedPushforward b).obj ((skyscraperObj Y (y z))⟦m z⟧) ≅
      ((derivedPushforward b).obj (skyscraperObj Y (y z)))⟦m z⟧ :=
    (Functor.commShiftIso (Scheme.Modules.derivedPushforward b) (m z)).app _
  exact ⟨e₁ ≪≫ e₂ ≪≫ (shiftFunctor _ (m z)).mapIso (pushforwardSkyscraperIso b (hy z)) ≪≫
    ((DerivedCategory.singleFunctors (Spec (.of k)).Modules).shiftIso (m z) (-m z) 0
      (by lia)).app _⟩

/-- The locally constant function $\varsigma$ with $\varsigma(z) = m_z$ for all closed points $z$,
such that $\mathcal{H}^i(R(p_1)_*E)$ is invertible near the points of $\varsigma^{-1}(-i)$ and
zero on the complement. -/
theorem exists_locallyConstant_homology :
    ∃ s : LocallyConstant Z ℤ, (∀ z, s z.1 = m z) ∧
      (∀ x, ∃ W : Z.Opens, x ∈ W ∧ Nonempty (Scheme.Modules.restrict
          ((DerivedCategory.homologyFunctor Z.Modules (-s x)).obj
            ((derivedPushforward (pullback.fst a b)).obj E)) W.ι ≅
        SheafOfModules.unit W.toScheme.ringCatSheaf)) ∧
      ∀ j, SheafOfModules.supp ((DerivedCategory.homologyFunctor Z.Modules j).obj
        ((derivedPushforward (pullback.fst a b)).obj E)) ⊆ s ⁻¹' {-j} := by
  have := LocallyOfFiniteType.jacobsonSpace a
  have := LocallyOfFiniteType.isLocallyNoetherian a
  have : IsNoetherian Z := { toCompactSpace := QuasiCompact.compactSpace_of_compactSpace a }
  have hR := mem_boundedCoherentDerived_derivedPushforward (pullback.fst a b) E hE
  refine Scheme.Modules.exists_locallyConstant_of_forall_isClosed _ m fun z ↦ ?_
  obtain ⟨W, hW, h₁, h₂⟩ :=
    Scheme.Modules.exists_opens_restrict_iso_unit_and_disjoint_supp
      (pointOfClosedPoint a z.1 z.2) hR (-m z) (nonempty_fibre_iso_single a b hE y hy m h z).some
      (IsLocalRing.closedPoint k)
  exact ⟨W, pointOfClosedPoint_apply a z.1 z.2 _ ▸ hW, h₁, h₂⟩

end Family

omit [IsAlgClosed k] [LocallyOfFiniteType a] in
/-- Let $F$ be a sheaf of finite type on $Z \times_k Y$ whose scheme-theoretic support is finite
over $Z$ and with $(p_1)_*F$ invertible. Then the support of $F$ is the graph of a morphism
$g \colon Z \to Y$, and $F \cong R(\operatorname{id}_Z, g)_*(p_1)_*F$ ([Stacks, Tag 0FZP]). -/
theorem exists_single_iso_pushforward_graph [IsProper b] (F : (pullback a b).Modules)
    [F.IsQuasicoherent] [F.IsFiniteType]
    [IsFinite ((Scheme.Modules.annihilatorIdeal F).subschemeι ≫ pullback.fst a b)]
    [hL : DCAG.SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.property
      ((Scheme.Modules.pushforward (pullback.fst a b)).obj F)] :
    ∃ (g : Z ⟶ Y) (w : g ≫ b = a),
      SheafOfModules.supp F ⊆ Set.range (pullback.lift (f := a) (g := b) (𝟙 Z) g (by simp [w])) ∧
      Nonempty ((DerivedCategory.singleFunctor (pullback a b).Modules 0).obj F ≅
        (derivedPushforward (pullback.lift (f := a) (g := b) (𝟙 Z) g (by simp [w]))).obj
          ((DerivedCategory.singleFunctor Z.Modules 0).obj
            ((Scheme.Modules.pushforward (pullback.fst a b)).obj F))) := by
  obtain ⟨h, h₁, ⟨e⟩⟩ := Scheme.Modules.exists_section_iso_pushforward_of_invertible_pushforward
    (pullback.fst a b) F
  have w : (h ≫ pullback.snd a b) ≫ b = a := by
    rw [Category.assoc, ← pullback.condition, reassoc_of% h₁]
  have hh : pullback.lift (𝟙 Z) (h ≫ pullback.snd a b) (by simp [w]) = h :=
    pullback.hom_ext (by simp [h₁]) (by simp)
  have : IsClosedImmersion h := by
    have : IsClosedImmersion (h ≫ pullback.fst a b) := h₁ ▸ inferInstance
    exact IsClosedImmersion.of_comp h (pullback.fst a b)
  refine ⟨h ≫ pullback.snd a b, w, ?_⟩
  rw [hh]
  refine ⟨?_, ⟨(DerivedCategory.singleFunctor _ 0).mapIso e ≪≫
    DCAG.AlgebraicGeometry.AffinePushforwardTExactness.derivedPushforwardSingleIso h 0 _
      (DCAG.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule _)⟩⟩
  rw [SheafOfModules.supp_eq_of_iso e, supp_pushforward_of_isClosedImmersion]
  exact Set.image_subset_range _ _

/-- In the case of a constant function $m$, the cohomology sheaves $\mathcal{H}^i(E)$ are zero for
$i \neq -m$, and $(p_1)_*\mathcal{H}^{-m}(E)$ is an invertible sheaf. -/
theorem isZero_homology_and_isInvertible_pushforward_of_const [QuasiCompact a] [IsProper b]
    {E : DerivedCategory (pullback a b).Modules} (hE : boundedCoherentDerived _ E)
    (y : {z : Z // IsClosed ({z} : Set Z)} → Y) (hy : ∀ z, IsClosed ({y z} : Set Y)) (m : ℤ)
    (h : ∀ z, Nonempty ((derivedPullback (fibreInclusion a b z.2)).obj E ≅
      (skyscraperObj Y (y z))⟦m⟧)) :
    (∀ i : ℤ, i ≠ -m → IsZero ((DerivedCategory.homologyFunctor _ i).obj E)) ∧
      DCAG.SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.property
        ((Scheme.Modules.pushforward (pullback.fst a b)).obj
          ((DerivedCategory.homologyFunctor _ (-m)).obj E)) := by
  have := LocallyOfFiniteType.jacobsonSpace a
  obtain ⟨s, hs, h₁, h₂⟩ := exists_locallyConstant_homology a b hE y hy (fun _ ↦ m) h
  have hsm (x : Z) : s x = m := by
    by_contra hx
    obtain ⟨c, hc, hc'⟩ := nonempty_inter_closedPoints (Z := s ⁻¹' {m}ᶜ) ⟨x, hx⟩
      (s.isLocallyConstant {m}).isClosed_compl.isLocallyClosed
    exact hc (hs ⟨c, hc'⟩)
  obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := hE.1
  have := (DerivedCategory.isGE_iff E c).2 fun i hi ↦ hc i hi
  have := (DerivedCategory.isLE_iff E d).2 fun i hi ↦ hd i hi
  have := isFinite_annihilatorIdeal_cohomologySum a b hE y hy (fun _ ↦ m) h c d
  have e := Scheme.Modules.nonempty_homology_derivedPushforward_iso_pushforward_homology
    (pullback.fst a b) c d hE.2
  refine ⟨fun i hi ↦ ?_, isInvertibleModule_of_forall_exists_restrict_isoUnit _ fun x ↦ ?_⟩
  · refine Scheme.Modules.isZero_homology_of_isZero_pushforward (pullback.fst a b) c d hE.2
      ((SheafOfModules.isZero_of_supp_eq_empty _ ?_).of_iso (e i).some.symm)
    exact Set.eq_empty_of_forall_notMem fun x hx ↦ hi (by have := h₂ i hx; simp [hsm] at this; lia)
  · obtain ⟨W, hW, ⟨u⟩⟩ := h₁ x
    rw [hsm x] at u
    exact ⟨W, hW, ⟨(Scheme.Modules.restrictFunctor W.ι).mapIso (e (-m)).some.symm ≪≫ u⟩⟩

/-- If $\mathcal{H}^i(E) = 0$ for $i \neq -m$ and $\mathcal{H}^{-m}(E) \cong Rf_*\mathcal{L}$, then
$E \cong Rf_*\mathcal{L}[m]$. -/
theorem nonempty_iso_derivedPushforward_shift {W X : Scheme.{u}} (f : W ⟶ X)
    {E : DerivedCategory X.Modules} {m : ℤ}
    (hzero : ∀ i : ℤ, i ≠ -m → IsZero ((DerivedCategory.homologyFunctor _ i).obj E))
    {L : W.Modules} (u : (DerivedCategory.singleFunctor X.Modules 0).obj
      ((DerivedCategory.homologyFunctor _ (-m)).obj E) ≅
        (derivedPushforward f).obj ((DerivedCategory.singleFunctor W.Modules 0).obj L)) :
    Nonempty (E ≅ (derivedPushforward f).obj
      (((DerivedCategory.singleFunctor W.Modules 0).obj L)⟦m⟧)) := by
  have : E.IsGE (-m) := (DerivedCategory.isGE_iff _ _).2 fun i hi ↦ hzero i hi.ne
  have : E.IsLE (-m) := (DerivedCategory.isLE_iff _ _).2 fun i hi ↦ hzero i hi.ne'
  obtain ⟨N, ⟨v⟩⟩ := E.exists_iso_singleFunctor_obj_of_isGE_of_isLE (-m)
  let v' := (DerivedCategory.homologyFunctor _ (-m)).mapIso v ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso _ (-m)).app N
  exact ⟨v ≪≫ (((DerivedCategory.singleFunctors _).shiftIso m (-m) 0 (by lia)).app N).symm ≪≫
    (shiftFunctor _ m).mapIso ((DerivedCategory.singleFunctor _ 0).mapIso v'.symm ≪≫ u) ≪≫
    ((Scheme.Modules.derivedPushforward _).commShiftIso m).symm.app _⟩

/-- The case of a constant function $\varsigma$: if $L(\iota_z')^*E$ is the structure sheaf of the
closed point $y_z$ in degree $-m$ for every closed point $z$ of $Z$, then there are a morphism
$g \colon Z \to Y$ over $k$ with $g(z) = y_z$ and an invertible sheaf $\mathcal{L}$ on $Z$ with
$E \cong R(\operatorname{id}_Z, g)_*\mathcal{L}[m]$. -/
theorem exists_iso_pushforward_graph_of_const [QuasiCompact a] [IsProper b]
    {E : DerivedCategory (pullback a b).Modules} (hE : boundedCoherentDerived _ E)
    (y : {z : Z // IsClosed ({z} : Set Z)} → Y) (hy : ∀ z, IsClosed ({y z} : Set Y)) (m : ℤ)
    (h : ∀ z, Nonempty ((derivedPullback (fibreInclusion a b z.2)).obj E ≅
      (skyscraperObj Y (y z))⟦m⟧)) :
    ∃ (g : Z ⟶ Y) (w : g ≫ b = a) (L : Z.Modules),
      DCAG.SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.property L ∧
      (∀ z, g z.1 = y z) ∧
      Nonempty (E ≅ (derivedPushforward (pullback.lift (f := a) (g := b) (𝟙 Z) g (by simp [w]))).obj
        (((DerivedCategory.singleFunctor Z.Modules 0).obj L)⟦m⟧)) := by
  obtain ⟨hzero, hL⟩ := isZero_homology_and_isInvertible_pushforward_of_const a b hE y hy m h
  -- the direct sum of the cohomology sheaves is the one in degree `-m`
  let F := Scheme.Modules.cohomologySum E (-m) (-m)
  obtain ⟨v⟩ := Scheme.Modules.nonempty_cohomologySum_iso (-m) (-m) (Set.left_mem_Icc.2 le_rfl)
    hzero
  have hF : F.IsCoherent := Scheme.Modules.isCoherent_cohomologySum (-m) (-m) hE.2
  have : F.IsQuasicoherent := SheafOfModules.isQuasicoherent_of_isCoherent F
  have := hF.isFiniteType
  have := isFinite_annihilatorIdeal_cohomologySum a b hE y hy (fun _ ↦ m) h (-m) (-m)
  have hL' := DCAG.SheafOfModules.isInvertible_of_iso Z.presheaf Z.ringCatSheaf.property
    ((Scheme.Modules.pushforward (pullback.fst a b)).mapIso v).symm
  obtain ⟨g, w, hsupp, ⟨u⟩⟩ := exists_single_iso_pushforward_graph a b F
  refine ⟨g, w, _, hL', fun z ↦ ?_, nonempty_iso_derivedPushforward_shift _ hzero
    ((DerivedCategory.singleFunctor _ 0).mapIso v.symm ≪≫ u)⟩
  obtain ⟨hq, -⟩ := (derivedSupp_inter_preimage_fst_of_iso a b hE y hy (fun _ ↦ m) h z).superset rfl
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hq
  obtain rfl : i = -m := by
    by_contra hne
    exact Set.notMem_empty _ ((SheafOfModules.supp_eq_empty_of_isZero (hzero i hne)).subset hi)
  obtain ⟨x, hx⟩ := hsupp ((SheafOfModules.supp_eq_of_iso v).superset hi)
  have h₁ := congrArg (pullback.fst a b) hx
  have h₂ := congrArg (pullback.snd a b) hx
  simp only [← Scheme.Hom.comp_apply, pullback.lift_fst, pullback.lift_snd, fibreInclusion_fst,
    fibreInclusion_snd] at h₁ h₂
  rw [Scheme.Hom.comp_apply, pointOfClosedPoint_apply] at h₁
  exact (congrArg g h₁).symm.trans h₂

section Reduction

variable {U : Scheme.{u}} (j : U ⟶ Z) [IsOpenImmersion j]

omit [IsAlgClosed k] in
include a in
/-- A closed point of an open subscheme of $Z$ is closed in $Z$. -/
theorem isClosed_singleton_of_isOpenImmersion {z : U} (hz : IsClosed ({z} : Set U)) :
    IsClosed ({j z} : Set Z) := by
  have := LocallyOfFiniteType.jacobsonSpace a
  exact (j.isOpenEmbedding.preimage_closedPoints ▸ hz : z ∈ j ⁻¹' closedPoints Z)

/-- The inclusion of the fibre over a closed point of an open subscheme of $Z$. -/
theorem fibreInclusion_comp_baseChangeInclusion {z : U} (hz : IsClosed ({z} : Set U)) :
    fibreInclusion (j ≫ a) b hz ≫ baseChangeInclusion a b j =
      fibreInclusion a b (isClosed_singleton_of_isOpenImmersion a j hz) := by
  have h : pointOfClosedPoint (j ≫ a) z hz ≫ j =
      pointOfClosedPoint a (j z) (isClosed_singleton_of_isOpenImmersion a j hz) :=
    ext_of_apply_closedPoint_eq a (by rw [Category.assoc, pointOfClosedPoint_comp])
      (pointOfClosedPoint_comp _ _ _)
      ((congrArg j (pointOfClosedPoint_apply (j ≫ a) z hz _)).trans
        (pointOfClosedPoint_apply a (j z) _ _).symm)
  apply pullback.hom_ext
  · rw [Category.assoc, baseChangeInclusion_fst, fibreInclusion_fst_assoc, h, fibreInclusion_fst]
  · rw [Category.assoc, baseChangeInclusion_snd, fibreInclusion_snd, fibreInclusion_snd]

omit [IsAlgClosed k] [LocallyOfFiniteType a] [IsOpenImmersion j] in
/-- The restriction of the graph of a morphism $g \colon Z \to Y$ to an open subscheme $U$ of $Z$ is
the graph of the restriction of $g$. -/
theorem isPullback_graph {g : Z ⟶ Y} (w : g ≫ b = a) {g' : U ⟶ Y} (w' : g' ≫ b = j ≫ a)
    (h : j ≫ g = g') :
    IsPullback j (pullback.lift (f := j ≫ a) (g := b) (𝟙 U) g' (by simp [w']))
      (pullback.lift (f := a) (g := b) (𝟙 Z) g (by simp [w])) (baseChangeInclusion a b j) := by
  refine IsPullback.of_bot ?_ ?_ (isPullback_baseChangeInclusion a b j)
  · rw [pullback.lift_fst, pullback.lift_fst]
    exact IsPullback.id_vert j
  · apply pullback.hom_ext <;> simp [h]

omit [IsAlgClosed k] [LocallyOfFiniteType a] in
/-- The restriction of a derived direct image along the graph of a morphism $g \colon Z \to Y$ to
$U \times_k Y$, for an open subscheme $U$ of $Z$. -/
def pullbackPushforwardGraphIso {g : Z ⟶ Y} (w : g ≫ b = a) {g' : U ⟶ Y} (w' : g' ≫ b = j ≫ a)
    (h : j ≫ g = g') (K : DerivedCategory Z.Modules) :
    (derivedPullback (baseChangeInclusion a b j)).obj
        ((derivedPushforward (pullback.lift (f := a) (g := b) (𝟙 Z) g (by simp [w]))).obj K) ≅
      (derivedPushforward (pullback.lift (f := j ≫ a) (g := b) (𝟙 U) g' (by simp [w']))).obj
        ((derivedPullback j).obj K) :=
  (derivedPushforwardRestrictIsoCanonical _ _ _ _
    (isPullback_toShHom_of_isOpenImmersion _ _ _ _ (isPullback_graph a b j w w' h))).app K

omit [IsAlgClosed k] [LocallyOfFiniteType a] [IsOpenImmersion j] in
/-- The image of the base change $j' \colon U \times_k Y \to Z \times_k Y$ is the preimage of the
image of $j \colon U \to Z$ under the first projection. -/
theorem range_baseChangeInclusion :
    Set.range (baseChangeInclusion a b j) = pullback.fst a b ⁻¹' Set.range j := by
  have h := isPullback_baseChangeInclusion a b j
  rw [← h.isoPullback_hom_fst, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    Set.range_eq_univ.2 h.isoPullback.hom.surjective, Set.image_univ, Scheme.Pullback.range_fst]

/-- The restriction to an open subscheme of an object of $D^b_{\mathrm{coh}}$ belongs to
$D^b_{\mathrm{coh}}$. -/
theorem boundedCoherentDerived_derivedPullback_of_isOpenImmersion {V X : Scheme.{u}} (f : V ⟶ X)
    [IsOpenImmersion f] [IsLocallyNoetherian X] {E : DerivedCategory X.Modules}
    (hE : boundedCoherentDerived X E) : boundedCoherentDerived V ((derivedPullback f).obj E) := by
  let e : (derivedPullback f).obj E ≅ (Scheme.Modules.restrictFunctor f).mapDerivedCategory.obj E :=
    (Scheme.Modules.derivedPullbackIsoMapDerivedCategoryRestrict f).app E
  have : (boundedCoherentDerived V).IsClosedUnderIsomorphisms :=
    DerivedCategoryB.derivedCategoryBBounded_isClosedUnderIsomorphisms _
      (WeakSerre.isWeakSerre_of_isWeakSerreClass _)
  exact (boundedCoherentDerived V).prop_of_iso e.symm (mem_boundedCoherentDerived_restrict f E hE)

/-- The restriction of $E$ to the fibre over a closed point $z$ of $U$ is its restriction to the
fibre over $z$ as a point of $Z$. -/
def fibreRestrictionIso (E : DerivedCategory (pullback a b).Modules) {z : U}
    (hz : IsClosed ({z} : Set U)) :
    (derivedPullback (fibreInclusion (j ≫ a) b hz)).obj
      ((derivedPullback (baseChangeInclusion a b j)).obj E) ≅
      (derivedPullback (fibreInclusion a b (isClosed_singleton_of_isOpenImmersion a j hz))).obj E :=
  (Scheme.Modules.derivedPullbackFactorIso _ _ _
    (fibreInclusion_comp_baseChangeInclusion a b j hz)).app E

/-- If the function $m$ is constant on the open subscheme $U$ of $Z$, then the restriction of $E$ to
$U \times_k Y$ is the direct image of the shift of an invertible sheaf along a graph. -/
theorem exists_iso_pushforward_graph_of_isOpenImmersion [QuasiCompact a] [IsProper b]
    {E : DerivedCategory (pullback a b).Modules} (hE : boundedCoherentDerived _ E)
    (y : {z : Z // IsClosed ({z} : Set Z)} → Y) (hy : ∀ z, IsClosed ({y z} : Set Y))
    (m : {z : Z // IsClosed ({z} : Set Z)} → ℤ)
    (h : ∀ z, Nonempty ((derivedPullback (fibreInclusion a b z.2)).obj E ≅
      (skyscraperObj Y (y z))⟦m z⟧))
    (i : ℤ) (hm : ∀ z, z.1 ∈ Set.range j → m z = i) :
    ∃ (g : U ⟶ Y) (w : g ≫ b = j ≫ a) (L : U.Modules),
      DCAG.SheafOfModules.IsInvertible U.presheaf U.ringCatSheaf.property L ∧
      (∀ (z : U) (hz : IsClosed ({j z} : Set Z)), g z = y ⟨j z, hz⟩) ∧
      Nonempty ((derivedPullback (baseChangeInclusion a b j)).obj E ≅
        (derivedPushforward (pullback.lift (f := j ≫ a) (g := b) (𝟙 U) g (by simp [w]))).obj
          (((DerivedCategory.singleFunctor U.Modules 0).obj L)⟦i⟧)) := by
  have : IsNoetherian Z :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian a
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace a }
  have := LocallyOfFiniteType.isLocallyNoetherian (pullback.fst a b)
  let c (z : {z : U // IsClosed ({z} : Set U)}) : {z : Z // IsClosed ({z} : Set Z)} :=
    ⟨j z.1, isClosed_singleton_of_isOpenImmersion a j z.2⟩
  have h' (z) : Nonempty ((derivedPullback (fibreInclusion (j ≫ a) b z.2)).obj
      ((derivedPullback (baseChangeInclusion a b j)).obj E) ≅ (skyscraperObj Y (y (c z)))⟦i⟧) := by
    rw [← hm (c z) ⟨_, rfl⟩]
    exact ⟨fibreRestrictionIso a b j E z.2 ≪≫ (h (c z)).some⟩
  obtain ⟨g, w, L, hL, hg, e⟩ := exists_iso_pushforward_graph_of_const (j ≫ a) b
    (boundedCoherentDerived_derivedPullback_of_isOpenImmersion _ hE) (fun z ↦ y (c z))
    (fun z ↦ hy _) i h'
  refine ⟨g, w, L, hL, fun z hz ↦ hg ⟨z, ?_⟩, e⟩
  rw [← Set.preimage_image_eq {z} j.isOpenEmbedding.injective, Set.image_singleton]
  exact hz.preimage j.continuous

end Reduction

/-- On the open set where the locally constant function `s` has the value `n`, the shift of `L₀` by
`s` is `L[n]`, for the restriction `L` of `L₀`. -/
private noncomputable def levelSetShiftIso {Z : Scheme.{u}} (s : LocallyConstant Z ℤ)
    (i : Set.range s) {L₀ : Z.Modules} {L : (Scheme.Modules.levelSet s i).toScheme.Modules}
    (e : Scheme.Modules.restrict L₀ (Scheme.Modules.levelSet s i).ι ≅ L) :
    (derivedPullback (Scheme.Modules.levelSet s i).ι).obj
      (Scheme.Modules.locallyConstantShift L₀ s) ≅
      ((DerivedCategory.singleFunctor _ 0).obj L)⟦i.1⟧ :=
  (Scheme.Modules.nonempty_derivedPullback_locallyConstantShift_iso L₀ s i).some ≪≫
    (shiftFunctor _ i.1).mapIso ((DerivedCategory.singleFunctor _ 0).mapIso e)

/-- **Lemma 3.6** (`lem:family`).

Source statement: "Assume that for every closed point $z$ of $Z$ there exist a closed point $y_z$
of $Y$ and an integer $m_z$ such that $\mathbf{L}(\iota_z^\prime)^\ast E \cong
\mathbf{R}(\iota_{y_z})_\ast \mathcal{O}_{\operatorname{Spec}(\kappa(y_z))}[m_z]$. Then there exist
a morphism $g\colon Z \to Y$ over $k$, an invertible sheaf $\mathcal{L}$ on $Z$, and a locally
constant function $\varsigma$ on $Z$ with integer values such that $g(z) = y_z$ and $\varsigma(z) =
m_z$ for all closed points $z$ of $Z$, and $E \cong \mathbf{R}(\operatorname{id}_Z, g)_\ast
\mathcal{L}[\varsigma]$."

Let $k$ be an algebraically closed field, $Z$ a scheme of finite type over $k$, $Y$ a proper
scheme over $k$ and $E$ in $D^b_{\mathrm{coh}}(Z \times_k Y)$. If for every closed point $z$ of $Z$
the complex $L(\iota_z')^*E$ is $\mathcal{O}_{y_z}[m_z]$ for a closed point $y_z$ of $Y$ and an
integer $m_z$, then there are a morphism $g \colon Z \to Y$ over $k$, an invertible sheaf
$\mathcal{L}$ on $Z$ and a locally constant function $\varsigma$ on $Z$ with $g(z) = y_z$ and
$\varsigma(z) = m_z$ for all closed points $z$, and
$E \cong R(\operatorname{id}_Z, g)_*\mathcal{L}[\varsigma]$. -/
@[paper Lan26n "lem:family"]
theorem exists_iso_pushforward_graph [QuasiCompact a] [IsProper b]
    {E : DerivedCategory (pullback a b).Modules} (hE : boundedCoherentDerived _ E)
    (y : {z : Z // IsClosed ({z} : Set Z)} → Y) (hy : ∀ z, IsClosed ({y z} : Set Y))
    (m : {z : Z // IsClosed ({z} : Set Z)} → ℤ)
    (h : ∀ z, Nonempty ((derivedPullback (fibreInclusion a b z.2)).obj E ≅
      (skyscraperObj Y (y z))⟦m z⟧)) :
    ∃ (g : Z ⟶ Y) (w : g ≫ b = a) (L : Z.Modules) (s : LocallyConstant Z ℤ),
      DCAG.SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.property L ∧
      (∀ z, g z.1 = y z ∧ s z.1 = m z) ∧
      Nonempty (E ≅ (derivedPushforward (pullback.lift (f := a) (g := b) (𝟙 Z) g (by simp [w]))).obj
        (Scheme.Modules.locallyConstantShift L s)) := by
  obtain ⟨s, hs, -, -⟩ := exists_locallyConstant_homology a b hE y hy m h
  have := QuasiCompact.compactSpace_of_compactSpace a
  have : Finite (Set.range s) := s.range_finite
  let U (i : Set.range s) := Scheme.Modules.levelSet s i
  have hU (x : Z) : ∃ i, x ∈ Set.range (U i).ι := ⟨⟨s x, x, rfl⟩, ⟨x, rfl⟩, rfl⟩
  have hd (i i' : Set.range s) (hi : i ≠ i') :
      Disjoint (Set.range (U i).ι) (Set.range (U i').ι) := by
    simpa using Scheme.Modules.disjoint_levelSet s (Subtype.coe_injective.ne hi)
  have key (i : Set.range s) := exists_iso_pushforward_graph_of_isOpenImmersion a b (U i).ι hE y hy
    m h i fun z ⟨x, hx⟩ ↦ (hs z).symm.trans (hx ▸ x.2)
  choose g w L hL hg e using key
  obtain ⟨g₀, hg₀⟩ := Scheme.exists_forall_comp_eq_of_disjoint (fun i ↦ (U i).ι) hU hd g
  obtain ⟨L₀, hL₀⟩ := Scheme.Modules.exists_forall_nonempty_restrict_iso (fun i ↦ (U i).ι) hd L
  have w₀ : g₀ ≫ b = a := Scheme.hom_ext_of_forall _ _ fun x ↦
    (hU x).elim fun i hi ↦ ⟨U i, by simpa using hi, by rw [← Category.assoc, hg₀, w]⟩
  refine ⟨g₀, w₀, L₀, s, ?_, fun z ↦ ⟨?_, hs z⟩, ?_⟩
  · refine DCAG.Modules.isInvertible_of_isInvertible_restrict_of_iSup_eq_top L₀ U
      (top_le_iff.1 fun x _ ↦ TopologicalSpace.Opens.mem_iSup.2 (by simpa using hU x)) fun i ↦ ?_
    have := hL i
    exact DCAG.SheafOfModules.isInvertible_of_iso _ _ (hL₀ i).some.symm
  · obtain ⟨i, x, hx⟩ := hU z.1
    have h₁ : g₀ ((U i).ι x) = g i x := by rw [← Scheme.Hom.comp_apply, hg₀]
    exact (congrArg g₀ hx.symm).trans (h₁.trans ((hg i x (hx ▸ z.2)).trans
      (congrArg y (Subtype.ext hx))))
  · refine Scheme.Modules.nonempty_iso_of_forall_derivedPullback_iso
      (fun i ↦ baseChangeInclusion a b (U i).ι) (fun x ↦ ?_) (fun i i' hi ↦ ?_) fun i ↦ ?_
    · simpa only [range_baseChangeInclusion, Set.mem_preimage] using hU (pullback.fst a b x)
    · simpa only [range_baseChangeInclusion] using (hd i i' hi).preimage _
    · exact ⟨(e i).some ≪≫ (derivedPushforward _).mapIso (levelSetShiftIso s i (hL₀ i).some).symm ≪≫
        (pullbackPushforwardGraphIso a b (U i).ι w₀ (w i) (hg₀ i) _).symm⟩

end DCAG.FieldKernels
