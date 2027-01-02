/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedPullbackToPoint
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.InvertibleTwist
public import Preliminaries.Tags.Attribute
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.GorensteinPoints
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.KernelFibres

/-!
# The degree of the dualizing sheaf on the fibres of the support

Let $Y_1$ and $Y_2$ be proper schemes over an algebraically closed field, $E$ the kernel of an
equivalence and $y'$ a closed point of $Y_2$ at which $Y_2$ is Gorenstein.  Write
$\iota_{y'}' \colon Y_1 \to Y_1 \times_k Y_2$ for the base change of the inclusion of $y'$.  Then
$Y_1$ is Gorenstein at every point of $(\iota_{y'}')^{-1}(\operatorname{Supp}(E))$.  If $Y_1$ is
integral, then $\omega_{Y_1}$ has degree zero on every curve in this closed subset.

## Main results

* `DCAG.FieldKernels.exists_isInvertible_dualizingSheaf_iso_of_isGorenstein`
* `DCAG.FieldKernels.IsPartnerKernel.isGorensteinLocalRing_stalk_of_mem_fibre`
* `DCAG.FieldKernels.IsPartnerKernel.invertibleCurveDegree_dualizingSheaf_eq_zero`

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 0A21, 0AYR, 0AYV.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits
open DCAG.Duality hiding derivedPullback derivedTensor
open DCAG.DerivedTensor.RingedSite (derivedTensorProductFunctor)
open DCAG.AlgebraicGeometry.ProperSupportCoherent
  (isPseudoCoherent_of_derivedCategoryBBounded_isCoherent)
open AlgebraicGeometry.Scheme.Modules
open DCAG.CompleteIntersection

universe u

attribute [local instance 100000] HasDerivedCategory.standard

namespace DCAG.FieldKernels

/-- **Notation 3.18**.

Source statement: "Suppose that $Z$ is Gorenstein at every point of $C$. [...]
$\mathbf{L}(\iota_C)^\ast \omega_Z$ is an invertible sheaf on $C$ placed in degree zero. In this
case, [Tag 0AYR] defines the degree of $\mathbf{L}(\iota_C)^\ast \omega_Z$."

**The dualizing sheaf on a curve in the Gorenstein locus.**  Let $f \colon Z \to
\operatorname{Spec}(k)$ be a variety and $i \colon C \to Z$ a morphism whose image consists of
points at which $Z$ is Gorenstein.  Then $\mathbf{L}i^*\omega_Z$ is an invertible sheaf in degree
zero.  Its degree is `invertibleCurveDegree` (Stacks, Tag 0AYR). -/
@[paper Lan26n "3.18"]
theorem exists_isInvertible_dualizingSheaf_iso_of_isGorenstein {k : Type u} [Field k]
    {Z C : Scheme.{u}} (f : Z ⟶ Spec (.of k)) [IsSeparated f] [LocallyOfFiniteType f]
    [QuasiCompact f] [IsLocallyNoetherian Z] [IsIntegral Z] (i : C ⟶ Z)
    (hC : ∀ c, Dualizing.IsGorensteinLocalRing (Z.presheaf.stalk (i c))) :
    ∃ N : C.Modules, DCAG.SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 N ∧
      Nonempty ((derivedPullback i).obj
        ((DerivedCategory.singleFunctor Z.Modules 0).obj (dualizingSheaf f)) ≅
        (DerivedCategory.singleFunctor C.Modules 0).obj N) := by
  obtain ⟨L, hL, ⟨a⟩, -⟩ := exists_isInvertible_derivedPullback_dualizingSheaf_iso f
  let j := IsOpenImmersion.lift (fieldGorensteinLocus f).ι i (by
    rintro _ ⟨c, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact hC c)
  exact ⟨(Scheme.Modules.pullback j).obj L, inferInstance,
    ⟨((Scheme.Modules.derivedPullbackFactorIso j _ i (IsOpenImmersion.lift_fac _ _ _)).app
      _).symm ≪≫ (derivedPullback j).mapIso a ≪≫
        (nonempty_derivedPullback_single_iso_of_isInvertible j L).some⟩⟩

namespace IsPartnerKernel

variable {k : Type u} [Field k] [IsAlgClosed k]
  {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ Spec (.of k)} {f₂ : Y₂ ⟶ Spec (.of k)}
  [AlgebraicGeometry.IsProper f₁] [AlgebraicGeometry.IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules} (hE : IsPartnerKernel f₁ f₂ E)
  {y' : Y₂} (hy' : IsClosed ({y'} : Set Y₂))
  (hG : have := isNoetherian_of_locallyOfFiniteType f₂
    Dualizing.IsGorensteinLocalRing (Y₂.presheaf.stalk y'))

section Points

omit [IsAlgClosed k] [AlgebraicGeometry.IsProper f₁] in
variable (f₁) in
/-- The projections of $\iota_{y'}'(y)$ are $y$ and $y'$. -/
theorem fst_snd_fibreInclusionSnd_apply [IsAlgClosed k] (y : Y₁) :
    pullback.fst f₁ f₂ (fibreInclusionSnd f₁ f₂ hy' y) = y ∧
      pullback.snd f₁ f₂ (fibreInclusionSnd f₁ f₂ hy' y) = y' := by
  constructor
  · rw [← Scheme.Hom.comp_apply]
    exact congr($(fibreInclusionSnd_fst f₁ f₂ hy') y)
  · have h : fibreInclusionSnd f₁ f₂ hy' y ∈ pullback.snd f₁ f₂ ⁻¹' {y'} :=
      range_fibreInclusionSnd f₁ f₂ hy' ▸ Set.mem_range_self y
    exact h

include hE hG

/-- If $Y_2$ is Gorenstein at the closed point $y'$, then $Y_1$ is Gorenstein at every closed point
$y$ of $(\iota_{y'}')^{-1}(\operatorname{Supp}(E))$: the closed point $(y, y')$ lies in
$\operatorname{Supp}(E)$. -/
theorem isGorensteinLocalRing_stalk_of_isClosed_of_mem_fibre {y : Y₁}
    (hyc : IsClosed ({y} : Set Y₁)) (hy : fibreInclusionSnd f₁ f₂ hy' y ∈ derivedSupp E) :
    have := isNoetherian_of_locallyOfFiniteType f₁
    Dualizing.IsGorensteinLocalRing (Y₁.presheaf.stalk y) := by
  obtain ⟨h₁, h₂⟩ := fst_snd_fibreInclusionSnd_apply f₁ (f₂ := f₂) hy' y
  generalize fibreInclusionSnd f₁ f₂ hy' y = v at h₁ h₂ hy
  subst h₁ h₂
  exact (hE.isGorensteinLocalRing_iff_of_mem_derivedSupp hy).2 hG

/-- **Lemma 3.19 (first claim)** (`lem:degree`).

Source statement: "Then $Y_1$ is Gorenstein at every point of
$(\iota_{y^\prime}^\prime)^{-1}(\operatorname{Supp}(E))$, and $\mathbf{L}(\iota_C)^\ast
\omega_{Y_1}$ has degree zero for every curve $C$ in $Y_1$ which is contained in
$(\iota_{y^\prime}^\prime)^{-1}(\operatorname{Supp}(E))$."

**Gorenstein points on the fibres.**  If $Y_2$ is Gorenstein at the closed point $y'$, then
$Y_1$ is Gorenstein at every point of $(\iota_{y'}')^{-1}(\operatorname{Supp}(E))$. -/
@[paper Lan26n "lem:degree" "(first claim)"]
theorem isGorensteinLocalRing_stalk_of_mem_fibre {y : Y₁}
    (hy : fibreInclusionSnd f₁ f₂ hy' y ∈ derivedSupp E) :
    have := isNoetherian_of_locallyOfFiniteType f₁
    Dualizing.IsGorensteinLocalRing (Y₁.presheaf.stalk y) := by
  obtain ⟨_, _, _⟩ := isNoetherian_of_isProper f₁ f₂
  -- the closed fibre is contained in the open Gorenstein locus, since its closed points are
  by_contra h
  have hF : IsClosed (fibreInclusionSnd f₁ f₂ hy' ⁻¹' derivedSupp E ∩
      (fieldGorensteinLocus f₁ : Set Y₁)ᶜ) :=
    ((isClosed_derivedSupp hE.mem_boundedCoherentDerived).preimage
      (fibreInclusionSnd f₁ f₂ hy').continuous).inter
        (fieldGorensteinLocus f₁).isOpen.isClosed_compl
  obtain ⟨z, ⟨hz, hzU⟩, hzc⟩ := hF.exists_closed_singleton ⟨y, hy, h⟩
  exact hzU (hE.isGorensteinLocalRing_stalk_of_isClosed_of_mem_fibre hy' hG hzc hz)

/-- For a closed point $y$ of $(\iota_{y'}')^{-1}(\operatorname{Supp}(E))$, the local rings of $Y_1$
at $y$ and of $Y_2$ at $y'$ have the same dimension. -/
theorem ringKrullDim_stalk_eq_of_mem_fibre {y : Y₁} (hyc : IsClosed ({y} : Set Y₁))
    (hy : fibreInclusionSnd f₁ f₂ hy' y ∈ derivedSupp E) :
    ringKrullDim (Y₁.presheaf.stalk y) = ringKrullDim (Y₂.presheaf.stalk y') := by
  have hv : IsClosed ({fibreInclusionSnd f₁ f₂ hy' y} : Set ↥(pullback f₁ f₂)) := by
    simpa using (fibreInclusionSnd f₁ f₂ hy').isClosedMap _ hyc
  have hG₁ := hE.isGorensteinLocalRing_stalk_of_isClosed_of_mem_fibre hy' hG hyc hy
  obtain ⟨h₁, h₂⟩ := fst_snd_fibreInclusionSnd_apply f₁ (f₂ := f₂) hy' y
  generalize fibreInclusionSnd f₁ f₂ hy' y = v at h₁ h₂ hy hv
  subst h₁ h₂
  exact hE.ringKrullDim_stalk_eq_of_mem_derivedSupp hy hv hG₁

include hy' in
/-- If $Y_1$ is integral, then the dimension of $\mathcal{O}_{Y_2, y'}$ is the dimension of
$Y_1$. -/
theorem ringKrullDim_stalk_eq_natDim_fst [IsIntegral Y₁] :
    ringKrullDim (Y₂.presheaf.stalk y') = (natDim Y₁ : WithBot ℕ∞) := by
  obtain ⟨_, _, _⟩ := isNoetherian_of_isProper f₁ f₂
  obtain ⟨y, hy, hyc⟩ := ((isClosed_derivedSupp hE.mem_boundedCoherentDerived).preimage
    (fibreInclusionSnd f₁ f₂ hy').continuous).exists_closed_singleton
    (hE.isConnected_preimage_fibreInclusionSnd hy').nonempty
  exact (hE.ringKrullDim_stalk_eq_of_mem_fibre hy' hG hyc hy).symm.trans
    (ringKrullDim_stalk_eq_natDim f₁ (.of_preirreducibleSpace Y₁) hyc)

end Points

section Twist

include hE hG

/-- **The twist on the fibres.**  Let $Y_1$ be integral of dimension $d$.  If $Y_2$ is Gorenstein at
$y'$, then $\mathbf{L}(\iota_{y'}')^*E \otimes^{\mathbf{L}}
f_1^!\mathcal{O}_{\operatorname{Spec}(k)} \cong \mathbf{L}(\iota_{y'}')^*E[d]$. -/
theorem nonempty_dualizingTwist_fibre_iso [IsIntegral Y₁] :
    Nonempty (((derivedTensor Y₁).flip.obj (dualizingComplex f₁)).obj
      ((derivedPullback (fibreInclusionSnd f₁ f₂ hy')).obj E) ≅
      ((derivedPullback (fibreInclusionSnd f₁ f₂ hy')).obj E)⟦(natDim Y₁ : ℤ)⟧) := by
  obtain ⟨_, _, _⟩ := isNoetherian_of_isProper f₁ f₂
  let ι := fibreInclusionSnd f₁ f₂ hy'
  let c := pointOfClosedPoint f₂ y' hy'
  obtain ⟨t⟩ := hE.nonempty_tensor_dualizingComplex_iso
  obtain ⟨n, ⟨e⟩⟩ := (isGorensteinLocalRing_stalk_iff_exists_iso_shift f₂ y').1 hG
  obtain ⟨d, hd, rfl⟩ := ringKrullDim_stalk_eq_of_iso_shift f₂ hy' e
  obtain rfl : d = natDim Y₁ := by
    exact_mod_cast hd.symm.trans (hE.ringKrullDim_stalk_eq_natDim_fst hy' hG)
  obtain ⟨a⟩ := nonempty_derivedPullback_Spec_iso_unit_shift c
    (isPseudoCoherent_dualizingComplex f₂) (natDim Y₁ : ℤ) fun p ↦ by
      rw [pointOfClosedPoint_apply]
      exact ⟨e⟩
  obtain ⟨b⟩ := nonempty_derivedPullback_unit_shift_iso f₁ (natDim Y₁ : ℤ)
  obtain ⟨r⟩ := nonempty_derivedTensor_unit_shift_iso ((derivedPullback ι).obj E) (natDim Y₁ : ℤ)
  let i₁ : (derivedPullback ι).obj
      ((derivedPullback (pullback.fst f₁ f₂)).obj (dualizingComplex f₁)) ≅
      dualizingComplex f₁ :=
    (Scheme.Modules.derivedPullbackFactorIso ι (pullback.fst f₁ f₂) (𝟙 Y₁)
      (fibreInclusionSnd_fst f₁ f₂ hy')).app _ ≪≫ (AlgebraicGeometry.derivedPullbackIdIso Y₁).app _
  let i₂ : (derivedPullback ι).obj
      ((derivedPullback (pullback.snd f₁ f₂)).obj (dualizingComplex f₂)) ≅ _ :=
    (Scheme.Modules.derivedPullbackFactorIso ι (pullback.snd f₁ f₂) (f₁ ≫ c)
      (fibreInclusionSnd_snd f₁ f₂ hy')).app _ ≪≫
    ((Scheme.Modules.derivedPullbackFactorIso f₁ c (f₁ ≫ c) rfl).app _).symm ≪≫
      (derivedPullback f₁).mapIso a ≪≫ b
  let T := (derivedTensorProductFunctor Y₁.toRingedSpace.sheaf).obj ((derivedPullback ι).obj E)
  exact ⟨(T.mapIso i₁).symm ≪≫ ((Scheme.Modules.derivedPullbackTensorIso ι _).app E).symm ≪≫
    (derivedPullback ι).mapIso t ≪≫
    (Scheme.Modules.derivedPullbackTensorIso ι _).app E ≪≫ T.mapIso i₂ ≪≫ r⟩

/-- **The twist of the cohomology sheaves.**  Let $e \colon U \to Y_1$ be the inclusion of the
Gorenstein locus and $L$ an invertible sheaf on $U$ with
$\mathbf{L}e^*\omega_{Y_1} \cong L$.  Then $\mathcal{H}^i(\mathbf{L}e^*\mathbf{L}(\iota_{y'}')^*E)
\otimes L \cong \mathcal{H}^i(\mathbf{L}e^*\mathbf{L}(\iota_{y'}')^*E)$ for every $i$. -/
theorem exists_isInvertible_homology_tensor_iso [IsIntegral Y₁] :
    have := isNoetherian_of_locallyOfFiniteType f₁
    ∃ L : (fieldGorensteinLocus f₁).toScheme.Modules,
      DCAG.SheafOfModules.IsInvertible (fieldGorensteinLocus f₁).toScheme.presheaf
        (fieldGorensteinLocus f₁).toScheme.ringCatSheaf.2 L ∧
      Nonempty ((derivedPullback (fieldGorensteinLocus f₁).ι).obj
          ((DerivedCategory.singleFunctor Y₁.Modules 0).obj (dualizingSheaf f₁)) ≅
        (DerivedCategory.singleFunctor _ 0).obj L) ∧
      ∀ i : ℤ, Nonempty (tensorObjRingedSpace _ ((DerivedCategory.homologyFunctor _ i).obj
          ((derivedPullback (fieldGorensteinLocus f₁).ι).obj
            ((derivedPullback (fibreInclusionSnd f₁ f₂ hy')).obj E))) L ≅
        (DerivedCategory.homologyFunctor _ i).obj ((derivedPullback (fieldGorensteinLocus f₁).ι).obj
          ((derivedPullback (fibreInclusionSnd f₁ f₂ hy')).obj E))) := by
  obtain ⟨_, _, _⟩ := isNoetherian_of_isProper f₁ f₂
  obtain ⟨L, hL, ⟨a⟩, ⟨b⟩⟩ := exists_isInvertible_derivedPullback_dualizingSheaf_iso f₁
  obtain ⟨t⟩ := hE.nonempty_dualizingTwist_fibre_iso hy' hG
  let u := (fieldGorensteinLocus f₁).ι
  let F := (derivedPullback (fibreInclusionSnd f₁ f₂ hy')).obj E
  let T := (derivedTensorProductFunctor
    (fieldGorensteinLocus f₁).toScheme.toRingedSpace.sheaf).obj ((derivedPullback u).obj F)
  let r : (derivedPullback u).obj (F⟦(natDim Y₁ : ℤ)⟧) ≅
      ((derivedPullback u).obj F)⟦(natDim Y₁ : ℤ)⟧ :=
    ((Scheme.Modules.derivedPullback u).commShiftIso (natDim Y₁ : ℤ)).app F
  obtain ⟨s⟩ := nonempty_derivedTensor_iso_of_shift
      ((T.mapIso (b ≪≫ (shiftFunctor _ _).mapIso a)).symm ≪≫
    ((Scheme.Modules.derivedPullbackTensorIso u _).app F).symm ≪≫ (derivedPullback u).mapIso t ≪≫
      r)
  exact ⟨L, hL, ⟨a⟩, nonempty_homology_tensor_iso_of_derivedTensor_iso L s⟩

end Twist

section Cohomology

include hE

/-- The complex $\mathbf{L}(\iota_{y'}')^*E$ is pseudo-coherent. -/
theorem isPseudoCoherent_fibre :
    RingedSpace.IsPseudoCoherent (X := Y₁.toRingedSpace)
      ((derivedPullback (fibreInclusionSnd f₁ f₂ hy')).obj E) :=
  have : AlgebraicGeometry.IsNoetherian (pullback f₁ f₂) := (isNoetherian_of_isProper f₁ f₂).2.2
  DerivedFibreBetti.isPseudoCoherent_derivedPullback _ _
    (isPseudoCoherent_of_derivedCategoryBBounded_isCoherent _ E hE.mem_boundedCoherentDerived)

variable {Z : Scheme.{u}} [AlgebraicGeometry.IsNoetherian Z] (g : Z ⟶ Y₁)

/-- The cohomology sheaves of $\mathbf{L}g^*\mathbf{L}(\iota_{y'}')^*E$ are coherent for a morphism
$g \colon Z \to Y_1$ of Noetherian schemes. -/
theorem isCoherent_homology_pullback_fibre (m : ℤ) :
    ((DerivedCategory.homologyFunctor Z.Modules m).obj ((derivedPullback g).obj
      ((derivedPullback (fibreInclusionSnd f₁ f₂ hy')).obj E))).IsCoherent :=
  have : AlgebraicGeometry.IsNoetherian (pullback f₁ f₂) := (isNoetherian_of_isProper f₁ f₂).2.2
  isCoherent_homology_of_isPseudoCoherent Z _
    (DerivedFibreBetti.isPseudoCoherent_derivedPullback g _ (hE.isPseudoCoherent_fibre hy')) m

/-- If $g(z)$ lies in $(\iota_{y'}')^{-1}(\operatorname{Supp}(E))$, then some cohomology sheaf of
$\mathbf{L}g^*\mathbf{L}(\iota_{y'}')^*E$ has a nonzero stalk at $z$. -/
theorem exists_mem_supp_homology_pullback_fibre {z : Z}
    (hz : fibreInclusionSnd f₁ f₂ hy' (g z) ∈ derivedSupp E) :
    ∃ m : ℤ, z ∈ SheafOfModules.supp ((DerivedCategory.homologyFunctor Z.Modules m).obj
      ((derivedPullback g).obj ((derivedPullback (fibreInclusionSnd f₁ f₂ hy')).obj E))) := by
  obtain ⟨_, _, _⟩ := isNoetherian_of_isProper f₁ f₂
  refine (mem_derivedSupp_iff
    ((derivedPullback g).obj ((derivedPullback (fibreInclusionSnd f₁ f₂ hy')).obj E)) z).1 ?_
  have h₁ := derivedSupp_derivedPullback_of_isPseudoCoherent g (hE.isPseudoCoherent_fibre hy')
  have h₂ := derivedSupp_derivedPullback_of_boundedCoherentDerived (fibreInclusionSnd f₁ f₂ hy')
    hE.mem_boundedCoherentDerived
  have h₃ : g z ∈ derivedSupp ((derivedPullback (fibreInclusionSnd f₁ f₂ hy')).obj E) :=
    (congrArg (g z ∈ ·) h₂).mpr hz
  exact (congrArg (z ∈ ·) h₁).mpr h₃

end Cohomology

section Curve

variable {C : Scheme.{u}} (i : C ⟶ Y₁)

include hE hG in
/-- A morphism into $(\iota_{y'}')^{-1}(\operatorname{Supp}(E))$ factors through the Gorenstein
locus of $Y_1$. -/
theorem range_subset_range_fieldGorensteinLocus_ι
    (hC : ∀ c, fibreInclusionSnd f₁ f₂ hy' (i c) ∈ derivedSupp E) :
    have := isNoetherian_of_locallyOfFiniteType f₁
    Set.range i ⊆ Set.range (fieldGorensteinLocus f₁).ι := by
  rintro _ _ ⟨c, rfl⟩
  rw [Scheme.Opens.range_ι]
  exact hE.isGorensteinLocalRing_stalk_of_mem_fibre hy' hG (hC c)

include hE hG in
/-- **Lemma 3.19 (last claim)** (`lem:degree`).

Source statement: "Then $Y_1$ is Gorenstein at every point of
$(\iota_{y^\prime}^\prime)^{-1}(\operatorname{Supp}(E))$, and $\mathbf{L}(\iota_C)^\ast
\omega_{Y_1}$ has degree zero for every curve $C$ in $Y_1$ which is contained in
$(\iota_{y^\prime}^\prime)^{-1}(\operatorname{Supp}(E))$."

**The degree of the dualizing sheaf on the fibres.**  Let $Y_1$ be a variety and $Y_2$ be
Gorenstein at the closed point $y'$.  Then $\mathbf{L}(\iota_C)^*\omega_{Y_1}$ has degree zero for
every curve $C$ in $Y_1$ which is contained in $(\iota_{y'}')^{-1}(\operatorname{Supp}(E))$. -/
@[paper Lan26n "lem:degree" "(last claim)"]
theorem invertibleCurveDegree_dualizingSheaf_eq_zero [IsIntegral Y₁] [IsClosedImmersion i]
    [IsCurve k (i ≫ f₁)] (hC : ∀ c, fibreInclusionSnd f₁ f₂ hy' (i c) ∈ derivedSupp E)
    (N : C.Modules)
    [DCAG.SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 N]
    (e : (derivedPullback i).obj
      ((DerivedCategory.singleFunctor Y₁.Modules 0).obj (dualizingSheaf f₁)) ≅
      (DerivedCategory.singleFunctor C.Modules 0).obj N) :
    invertibleCurveDegree k (i ≫ f₁)
      (IsCurve.topologicalKrullDim_eq_one (k := k) (f := i ≫ f₁)).le N = 0 := by
  obtain ⟨_, _, _⟩ := isNoetherian_of_isProper f₁ f₂
  obtain ⟨L, hL, ⟨a⟩, hT⟩ := hE.exists_isInvertible_homology_tensor_iso hy' hG
  let u := (fieldGorensteinLocus f₁).ι
  let j := IsOpenImmersion.lift u i
    (hE.range_subset_range_fieldGorensteinLocus_ι hy' hG i hC)
  have hj : j ≫ u = i := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨m, hm⟩ := hE.exists_mem_supp_homology_pullback_fibre hy' u (z := j (genericPoint C))
    ((congrArg (fun q : C ⟶ Y₁ ↦ fibreInclusionSnd f₁ f₂ hy' (q (genericPoint C)) ∈ derivedSupp E)
      hj).mpr (hC _))
  have hcoh := hE.isCoherent_homology_pullback_fibre hy' u m
  obtain ⟨n⟩ := nonempty_iso_pullback_of_derivedPullback_iso (N := N) j L
    ((derivedPullback j).mapIso a.symm ≪≫
      (Scheme.Modules.derivedPullbackFactorIso j u i hj).app _ ≪≫ e)
  obtain ⟨g⟩ := nonempty_pullback_tensor_iso j (hT m).some
  obtain ⟨g'⟩ := nonempty_tensor_iso_congr g n
  have : AlgebraicGeometry.IsNoetherian (pullback f₁ f₂) := (isNoetherian_of_isProper f₁ f₂).2.2
  have := LocallyOfFiniteType.isLocallyNoetherian i
  have := isCoherent_pullback j ((DerivedCategory.homologyFunctor _ m).obj
    ((derivedPullback u).obj ((derivedPullback (fibreInclusionSnd f₁ f₂ hy')).obj E)))
  refine invertibleCurveDegree_eq_zero_of_tensor_iso k (i ≫ f₁) N _ ?_ g'
  have := hcoh.isFiniteType
  rw [DCAG.Modules.supp_pullback]
  exact hm

end Curve

end IsPartnerKernel

end DCAG.FieldKernels
