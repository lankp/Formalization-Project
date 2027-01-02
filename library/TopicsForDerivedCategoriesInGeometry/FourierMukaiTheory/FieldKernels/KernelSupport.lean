/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointLemmas.LocallyBoundedBelow
public import Preliminaries.Tags.Attribute
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.FamilyOfPoints
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.InverseKernels
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.SchemeBiduality
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Invariance.Intrinsic
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.SkyscraperEndomorphisms

/-!
# The support of the kernel of a Fourier–Mukai equivalence

Let $Y_1$ and $Y_2$ be proper schemes over a field $k$ which are Fourier–Mukai partners given by
$E$.

## Main results

* `DCAG.FieldKernels.IsPartnerKernel.nonempty_relativeDual_rightKernel_iso`: the
  isomorphism $E \cong \mathbf{R}\mathcal{H}om(E^r, p_2^\times\mathcal{O}_{Y_2})$.
* `DCAG.FieldKernels.IsPartnerKernel.derivedSupp_rightKernel`:
  $\operatorname{Supp}(E^r) = \operatorname{Supp}(E)$.
* `DCAG.FieldKernels.IsPartnerKernel.exists_mem_derivedSupp_fst_eq` and
  `DCAG.FieldKernels.IsPartnerKernel.exists_mem_derivedSupp_snd_eq`: every closed point of
  $Y_1$ and of $Y_2$ is the image of a closed point of $\operatorname{Supp}(E)$.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier--Mukai theory for algebraic spaces*.
* [Stacks Project, Tag 08DL](https://stacks.math.columbia.edu/tag/08DL)
-/

@[expose] public noncomputable section

open AlgebraicGeometry.Scheme.Modules (derivedPullback derivedPushforward)
open AlgebraicGeometry CategoryTheory Limits
open DCAG.CategoricalPreliminaries DCAG.IntegralTransform
open DCAG.Duality hiding derivedPullback derivedPushforward
open DCAG.KunnethLowDegree (flat_of_spec_field)
open DCAG.CompleteIntersection
open DCAG.AlgebraicGeometry.ProperSupportCoherent
  (isPseudoCoherent_of_derivedCategoryBBounded_isCoherent)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace DCAG.IntegralTransform

/-- The support of $\mathbf{R}\mathcal{H}om(E, g^\times\mathcal{O}_Y)$ is contained in the support
of $E$, for a bounded complex $E$ with coherent cohomology: both restrict to zero on the complement
of $\operatorname{Supp}(E)$ ([Stacks, Tag 08DL]). -/
theorem derivedSupp_relativeDual_subset {X Y : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X]
    [AlgebraicGeometry.IsNoetherian Y] (g : X ⟶ Y) {E : DerivedCategory X.Modules}
    (hE : boundedCoherentDerived _ E) :
    Scheme.Modules.derivedSupp (g.relativeDual E) ⊆ Scheme.Modules.derivedSupp E := by
  let V : X.Opens := ⟨(Scheme.Modules.derivedSupp E)ᶜ,
    (Scheme.Modules.isClosed_derivedSupp hE).isOpen_compl⟩
  have hV : IsZero ((derivedPullback V.ι).obj E) := by
    refine (Scheme.Modules.isZero_iff_derivedSupp_eq_empty _).2
      ((Scheme.Modules.derivedSupp_derivedPullback_of_isOpenImmersion V.ι E).trans ?_)
    exact Set.eq_empty_of_forall_notMem fun x hx ↦ x.2 hx
  have hD : IsZero ((derivedPullback V.ι).obj (g.relativeDual E)) := by
    refine IsZero.of_iso ?_ (Scheme.Modules.derivedPullbackDerivedSheafHomIso V.ι E _
      (isPseudoCoherent_of_derivedCategoryBBounded_isCoherent X E hE)
      (RingedSpace.isLocallyBoundedBelow_of_isBoundedBelow (X := X.toRingedSpace) _
        (g.isBoundedBelow_twistedInverseImageQc_obj _
          (DerivedCategoryB.isBoundedBelow_singleFunctor_zero_obj _))))
    have := RingedSite.additive_derivedSheafHom_flip_obj
      (DCAG.SheafOfModules.ringedSite V.toScheme.sheaf)
      ((derivedPullback V.ι).obj g.twistedStructureSheaf.obj)
    exact Functor.map_isZero ((RingedSite.derivedSheafHomBifunctor
      (DCAG.SheafOfModules.ringedSite V.toScheme.sheaf)).flip.obj
        ((derivedPullback V.ι).obj g.twistedStructureSheaf.obj)) hV.op
  intro p hp
  by_contra h
  have h' := (Scheme.Modules.derivedSupp_derivedPullback_of_isOpenImmersion V.ι
    (g.relativeDual E)).symm.trans (Scheme.Modules.derivedSupp_eq_empty_of_isZero hD)
  exact h'.subset (show (⟨p, h⟩ : V) ∈ V.ι ⁻¹' _ from hp)

end DCAG.IntegralTransform

namespace DCAG.FieldKernels

variable {k : Type u} [Field k] {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ Spec (.of k)}
  {f₂ : Y₂ ⟶ Spec (.of k)} [IsProper f₁] [IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules} (hE : IsPartnerKernel f₁ f₂ E)

namespace IsPartnerKernel

include hE

/-- **Lemma 3.13 (1, first claim)** (`lem:support`).

Source statement: "There exists an isomorphism $E \cong \mathbf{R}\mathcal{H}om(E^r, (p_2)^!
\mathcal{O}_{Y_2})$, and $\operatorname{Supp}(E^r) = \operatorname{Supp}(E)$ as subsets of $Y_1
\times_k Y_2$."

$\mathbf{R}\mathcal{H}om(E^r, p_2^\times\mathcal{O}_{Y_2}) \cong E$ ([GL26, Lemma 8.5]). -/
@[paper Lan26n "lem:support" "(1, first claim)"]
theorem nonempty_relativeDual_rightKernel_iso :
    have := isNoetherian_of_locallyOfFiniteType f₂
    have := isNoetherian_of_locallyOfFiniteType (pullback.snd f₁ f₂)
    Nonempty ((pullback.snd f₁ f₂).relativeDual (rightKernel f₁ f₂ E) ≅ E) :=
  have ⟨_, _, _⟩ := isNoetherian_of_isProper f₁ f₂
  nonempty_relativeDual_relativeDual_iso _ hE.mem_boundedCoherentDerived
    hE.isRelativelyPerfectOver.2

/-- **Lemma 3.13 (1, second claim)** (`lem:support`).

Source statement: "There exists an isomorphism $E \cong \mathbf{R}\mathcal{H}om(E^r, (p_2)^!
\mathcal{O}_{Y_2})$, and $\operatorname{Supp}(E^r) = \operatorname{Supp}(E)$ as subsets of $Y_1
\times_k Y_2$."

**The support of the inverse kernel**:
$\operatorname{Supp}(E^r) = \operatorname{Supp}(E)$. -/
@[paper Lan26n "lem:support" "(1, second claim)"]
theorem derivedSupp_rightKernel :
    Scheme.Modules.derivedSupp (rightKernel f₁ f₂ E) = Scheme.Modules.derivedSupp E := by
  obtain ⟨_, _, _⟩ := isNoetherian_of_isProper f₁ f₂
  obtain ⟨i⟩ := hE.nonempty_relativeDual_rightKernel_iso
  refine (derivedSupp_relativeDual_subset _ hE.mem_boundedCoherentDerived).antisymm ?_
  rw [← Scheme.Modules.derivedSupp_eq_of_iso i]
  exact derivedSupp_relativeDual_subset (pullback.snd f₁ f₂) hE.boundedCoherentDerived_rightKernel

omit [IsProper f₁] [IsProper f₂] in
/-- The transform of a partner kernel is bijective on the morphisms between complexes with
quasi-coherent cohomology. -/
theorem map_bijective {M N : DerivedCategory Y₁.Modules} (hM : derivedQuasiCoherent Y₁ M)
    (hN : derivedQuasiCoherent Y₁ N) :
    Function.Bijective ((fourierMukai f₁ f₂ E).map : (M ⟶ N) → _) := by
  obtain ⟨h, h'⟩ := hE.isEquivalenceOn
  exact FullyFaithfulOn.map_bijective (Q := derivedQuasiCoherent Y₂)
    ⟨h, h'.full, h'.faithful⟩ hM hN

section Point

variable {y : Y₁} (hy : IsClosed ({y} : Set Y₁))

include hy

omit [IsProper f₂] in
/-- The endomorphism ring of the transform of the structure sheaf of a closed point is a field. -/
theorem isField_end_fourierMukai_skyscraperObj :
    IsField (End ((fourierMukai f₁ f₂ E).obj (skyscraperObj Y₁ y))) := by
  have := isNoetherian_of_locallyOfFiniteType f₁
  have hs := boundedCoherentDerived_le_isQuasicoherent _ _
    (derivedCategoryBBounded_isCoherent_skyscraperObj y hy)
  have hb := hE.map_bijective hs hs
  let e := MulEquiv.ofBijective ((fourierMukai f₁ f₂ E).mapEnd (skyscraperObj Y₁ y))
    ⟨fun a b h ↦ End.ext (hb.1 (congrArg End.asHom h)), fun g ↦
      ⟨.of (hb.2 g.asHom).choose, End.ext (hb.2 g.asHom).choose_spec⟩⟩
  exact e.symm.isField (isField_end_skyscraperObj hy)

omit [IsProper f₂] in
/-- The transform of the structure sheaf of a closed point is nonzero. -/
theorem not_isZero_fourierMukai_skyscraperObj :
    ¬ IsZero ((fourierMukai f₁ f₂ E).obj (skyscraperObj Y₁ y)) := fun h ↦
  (hE.isField_end_fourierMukai_skyscraperObj hy).exists_pair_ne.elim fun _ ⟨_, hab⟩ ↦
    hab (End.ext (h.eq_of_src _ _))

omit [IsProper f₂] in
/-- There are no nonzero morphisms from the transform of the structure sheaf of a closed point to
its shifts by negative integers. -/
theorem eq_zero_of_hom_fourierMukai_skyscraperObj_shift {i : ℤ} (hi : i < 0)
    (g : (fourierMukai f₁ f₂ E).obj (skyscraperObj Y₁ y) ⟶
      ((fourierMukai f₁ f₂ E).obj (skyscraperObj Y₁ y))⟦i⟧) : g = 0 := by
  have := isNoetherian_of_locallyOfFiniteType f₁
  have hs := derivedCategoryBBounded_isCoherent_skyscraperObj y hy
  have hq := boundedCoherentDerived_le_isQuasicoherent _ _ hs
  have hq' : derivedQuasiCoherent Y₁ ((shiftFunctor (DerivedCategory Y₁.Modules) i).obj
      (skyscraperObj Y₁ y)) :=
    have := DerivedCategoryB.derivedCategoryB_isStableUnderShift _
      (DCAG.AlgebraicGeometry.QuasicoherentWeakSerre.isQuasicoherent_isWeakSerre Y₁)
    ObjectProperty.le_shift (derivedQuasiCoherent Y₁) i _ hq
  let c := ((fourierMukai f₁ f₂ E).commShiftIso i).app (skyscraperObj Y₁ y)
  obtain ⟨a, ha⟩ := (hE.map_bijective hq hq').2 (g ≫ c.inv)
  have h0 : (fourierMukai f₁ f₂ E).map a = 0 :=
    (congrArg _ (eq_zero_of_hom_skyscraperObj_shift hy hi a)).trans (Functor.map_zero _ _ _)
  exact (cancel_mono c.inv).1 (ha.symm.trans (h0.trans zero_comp.symm))

/-- **Lemma 3.13 (2, first factor)** (`lem:support`).

Source statement: "For every closed point $y$ of $Y_1$ (resp. $y^\prime$ of $Y_2$), there exists a
closed point $v$ of $\operatorname{Supp}(E)$ with $p_1(v) = y$ (resp. $p_2(v) = y^\prime$)."

Every closed point of $Y_1$ is the image of a closed point of $\operatorname{Supp}(E)$. -/
@[paper Lan26n "lem:support" "(2, first factor)"]
theorem exists_mem_derivedSupp_fst_eq :
    ∃ v ∈ Scheme.Modules.derivedSupp E, IsClosed ({v} : Set ↥(pullback f₁ f₂)) ∧
      pullback.fst f₁ f₂ v = y := by
  obtain ⟨_, _, _⟩ := isNoetherian_of_isProper f₁ f₂
  have := flat_of_spec_field f₂
  let i := Y₁.fromSpecResidueField y
  let j := baseChangeInclusion f₁ f₂ i
  have := isClosed_singleton_iff_isClosedImmersion.1 hy
  have : AlgebraicGeometry.IsNoetherian (pullback (i ≫ f₁) f₂) :=
    isNoetherian_of_locallyOfFiniteType j
  have h : (Scheme.Modules.derivedSupp ((derivedPullback j).obj E)).Nonempty := by
    rw [Set.nonempty_iff_ne_empty, ne_eq, ← Scheme.Modules.isZero_iff_derivedSupp_eq_empty]
    let p := j ≫ pullback.snd f₁ f₂
    let : (derivedPushforward p).CommShift ℤ := instCommShiftDerivedPushforward p.toLRSHom.toShHom
    have : (derivedPushforward p).IsTriangulated :=
        isTriangulated_derivedPushforward p.toLRSHom.toShHom
    exact fun h0 ↦ hE.not_isZero_fourierMukai_skyscraperObj hy
      (((derivedPushforward p).map_isZero h0).of_iso (integralTransformSkyscraperIso f₁ f₂ hy E))
  rw [show Scheme.Modules.derivedSupp ((derivedPullback j).obj E) = _ from
    Scheme.Modules.derivedSupp_derivedPullback_of_boundedCoherentDerived j
      hE.mem_boundedCoherentDerived] at h
  obtain ⟨w, hw⟩ := h
  have hw' : pullback.fst f₁ f₂ (j w) = y := by
    rw [← Scheme.Hom.comp_apply, baseChangeInclusion_fst, Scheme.Hom.comp_apply]
    exact Scheme.fromSpecResidueField_apply _ _
  obtain ⟨v, hv, hvc⟩ := ((Scheme.Modules.isClosed_derivedSupp hE.mem_boundedCoherentDerived).inter
    (hy.preimage (pullback.fst f₁ f₂).continuous)).exists_closed_singleton ⟨j w, hw, hw'⟩
  exact ⟨v, hv.1, hvc, hv.2⟩

end Point

/-- **Lemma 3.13 (2, second factor)** (`lem:support`).

Source statement: "For every closed point $y$ of $Y_1$ (resp. $y^\prime$ of $Y_2$), there exists a
closed point $v$ of $\operatorname{Supp}(E)$ with $p_1(v) = y$ (resp. $p_2(v) = y^\prime$)."

Every closed point of $Y_2$ is the image of a closed point of $\operatorname{Supp}(E)$. -/
@[paper Lan26n "lem:support" "(2, second factor)"]
theorem exists_mem_derivedSupp_snd_eq {y : Y₂} (hy : IsClosed ({y} : Set Y₂)) :
    ∃ v ∈ Scheme.Modules.derivedSupp E, IsClosed ({v} : Set ↥(pullback f₁ f₂)) ∧
      pullback.snd f₁ f₂ v = y := by
  obtain ⟨_, _, _⟩ := isNoetherian_of_isProper f₁ f₂
  have : AlgebraicGeometry.IsNoetherian (pullback f₂ f₁) :=
    isNoetherian_of_locallyOfFiniteType (pullback.fst f₂ f₁)
  let s := pullbackSymmetry f₂ f₁
  obtain ⟨v, hv, hvc, hvy⟩ := hE.swapKernel_rightKernel.exists_mem_derivedSupp_fst_eq hy
  rw [show Scheme.Modules.derivedSupp (swapKernel f₁ f₂ (rightKernel f₁ f₂ E)) = _ from
    Scheme.Modules.derivedSupp_derivedPullback_of_boundedCoherentDerived s.hom
      hE.boundedCoherentDerived_rightKernel, hE.derivedSupp_rightKernel] at hv
  refine ⟨s.hom v, hv, ?_, ?_⟩
  · simpa using s.hom.isClosedMap _ hvc
  · rw [← Scheme.Hom.comp_apply, pullbackSymmetry_hom_comp_snd, hvy]

end IsPartnerKernel

end DCAG.FieldKernels
