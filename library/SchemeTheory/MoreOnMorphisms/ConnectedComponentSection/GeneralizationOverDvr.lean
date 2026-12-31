/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/ConnectedComponentSection/GeneralizationOverDvr.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Preliminaries.Topology.Noetherian.LocallyConnected
public import SchemeTheory.MoreOnMorphisms.ConnectedGenericFibre
public import SchemeTheory.MoreOnMorphisms.Section
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint
public import SchemeTheory.Varieties.ProperGeomConnected.Basic

/-!
# Generalizations of points of `X⁰` over a discrete valuation ring

Let `R` be a discrete valuation ring, let `f : X ⟶ Spec R` be flat and of finite presentation with a
section, and let `X⁰` be the union of the connected components of the fibres that meet the section.
If the closed fibre is reduced, then every generalization of a point of `X⁰` in the closed fibre
lies in `X⁰`.

## Main results

* `AlgebraicGeometry.ConnectedAlongSection.mem_locus_of_mem_connected_open`: a connected open
  subscheme that contains the closed point of the section has generic fibre in `X⁰`.
* `AlgebraicGeometry.ConnectedAlongSection.mem_locus_of_specializes_over_dvr`

## References

* [Stacks Project, Lemma 37.28.7 (Tag 055J)](https://stacks.math.columbia.edu/tag/055J)
* [Stacks Project, Situation 37.29.1 (Tag 055L)](https://stacks.math.columbia.edu/tag/055L)
* [Stacks Project, Lemma 37.29.5 (Tag 055Q)](https://stacks.math.columbia.edu/tag/055Q)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.AlgebraicGeometry.ProperGeomConnected (isOpen_connectedComponent_of_finite)

universe u

namespace AlgebraicGeometry

/-- The map from a scheme-theoretic fibre to the source is injective. -/
theorem Scheme.Hom.fiberι_injective {X Y : Scheme.{u}} (f : X ⟶ Y) (y : Y) :
    Function.Injective (f.fiberι y) := by
  intro a b h
  refine (f.fiberHomeo y).injective (Subtype.ext ?_)
  rw [f.fiberHomeo_apply, f.fiberHomeo_apply, h]

/-- The image in the source of a closed subset of the fibre over a closed point is closed. -/
theorem Scheme.Hom.isClosed_image_fiberι {X Y : Scheme.{u}} (f : X ⟶ Y) {y : Y}
    (hy : IsClosed ({y} : Set Y)) {A : Set (f.fiber y)} (hA : IsClosed A) :
    IsClosed (f.fiberι y '' A) := by
  have himg : f.fiberι y '' A = Subtype.val '' (f.fiberHomeo y '' A) := by
    rw [Set.image_image]
    exact Set.image_congr' fun a ↦ (f.fiberHomeo_apply y a).symm
  rw [himg]
  exact (hy.preimage f.continuous).isClosedMap_subtype_val _ ((f.fiberHomeo y).isClosedMap _ hA)

/-- In a Noetherian space, the connected component of a point inside an open set is open. -/
theorem isOpen_connectedComponentIn_of_noetherianSpace {α : Type*} [TopologicalSpace α]
    [NoetherianSpace α] {U : Set α} (hU : IsOpen U) {a : α} (ha : a ∈ U) :
    IsOpen (connectedComponentIn U a) := by
  rw [connectedComponentIn_eq_image ha]
  have : Finite (ConnectedComponents U) := NoetherianSpace.finite_connectedComponents _
  exact hU.isOpenMap_subtype_val _ (isOpen_connectedComponent_of_finite _)

namespace ConnectedAlongSection

/-- A point specializing to `a` lies in the connected component of `a`, the closure of a point being
connected. -/
private theorem mem_connectedComponent_of_specializes {α : Type*} [TopologicalSpace α]
    {a b : α} (h : b ⤳ a) : b ∈ connectedComponent a :=
  isConnected_singleton.closure.isPreconnected.subset_connectedComponent
    (specializes_iff_mem_closure.mp h) (subset_closure rfl)

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- With the two points of `Spec R` taken as variables. -/
private theorem connectedSpace_fiber_generic {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) [Flat f] [ConnectedSpace X]
    {σ η : ↥(Spec (CommRingCat.of R))} (hσ : σ = IsLocalRing.closedPoint R)
    (hη : η = (⟨⊥, inferInstance⟩ : PrimeSpectrum R)) (hred : IsReduced (f.fiber σ)) :
    ConnectedSpace (f.fiber η) := by
  subst hσ hη
  exact connectedSpace_fiber_bot_of_isReduced_fiber_closedPoint f

/-- The generic point of `Spec R` specializes to the closed point. -/
private theorem specializes_of_eq {σ η : ↥(Spec (CommRingCat.of R))}
    (hσ : σ = IsLocalRing.closedPoint R)
    (hη : η = (⟨⊥, inferInstance⟩ : PrimeSpectrum R)) : η ⤳ σ := by
  subst hσ hη
  exact IsLocalRing.specializes_closedPoint _

/-- The generic point of `Spec R` is not the closed point, `R` not being a field. -/
private theorem ne_of_eq {σ η : ↥(Spec (CommRingCat.of R))}
    (hσ : σ = IsLocalRing.closedPoint R)
    (hη : η = (⟨⊥, inferInstance⟩ : PrimeSpectrum R)) : η ≠ σ := by
  subst hσ hη
  exact fun h ↦ IsDiscreteValuationRing.not_a_field R (congrArg PrimeSpectrum.asIdeal h).symm

/-- The closed point of `Spec R` is a closed point. -/
private theorem isClosed_singleton_of_eq {σ : ↥(Spec (CommRingCat.of R))}
    (hσ : σ = IsLocalRing.closedPoint R) : IsClosed ({σ} : Set ↥(Spec (CommRingCat.of R))) := by
  subst hσ
  exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr
    (IsLocalRing.maximalIdeal.isMaximal R)

/-- Let `f : X ⟶ Spec R` be flat with a section `s`, where `R` is a discrete valuation ring whose
closed fibre is reduced. If `W` is a connected open subscheme of `X` containing the value of the
section at the closed point `σ`, then every point of `W` lying in the fibre over the generic point
`η` belongs to the locus `X⁰`. -/
theorem mem_locus_of_mem_connected_open {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    (s : Spec (CommRingCat.of R) ⟶ X) (hsec : s ≫ f = 𝟙 (Spec (CommRingCat.of R))) [Flat f]
    {σ η : ↥(Spec (CommRingCat.of R))} (hσ : σ = IsLocalRing.closedPoint R)
    (hη : η = (⟨⊥, inferInstance⟩ : PrimeSpectrum R)) (hred : IsReduced (f.fiber σ))
    (W : X.Opens) (hWconn : ConnectedSpace W.toScheme) (hsW : s σ ∈ W)
    {x' : X} (hx'W : x' ∈ W) (hx' : f x' = η) :
    x' ∈ (⟨X, Spec (CommRingCat.of R), f, s, hsec⟩ : ConnectedAlongSection.{u}).locus := by
  let D : ConnectedAlongSection.{u} := ⟨X, Spec (CommRingCat.of R), f, s, hsec⟩
  have hfs (y) : f (s y) = y := congrArg (fun m : Spec (.of R) ⟶ Spec (.of R) ↦ m y) hsec
  have : ConnectedSpace ((W.ι ≫ f).fiber η) :=
    connectedSpace_fiber_generic (W.ι ≫ f) hσ hη (isReduced_fiber_comp W.ι f σ)
  let ρ : (W.ι ≫ f).fiber η ⟶ f.fiber η :=
    pullback.lift ((W.ι ≫ f).fiberι η ≫ W.ι) ((W.ι ≫ f).fiberToSpecResidueField η) (by
      rw [Category.assoc]
      exact (W.ι ≫ f).fiber_fac η)
  have hρfst : ρ ≫ f.fiberι η = (W.ι ≫ f).fiberι η ≫ W.ι := pullback.lift_fst _ _ _
  have hρ : ∀ z, f.fiberι η (ρ z) = W.ι ((W.ι ≫ f).fiberι η z) := fun z ↦ by
    simpa only [Scheme.Hom.comp_apply] using
      congrArg (fun m : (W.ι ≫ f).fiber η ⟶ X ↦ m z) hρfst
  have hpoint : ∀ w : W.toScheme, f (W.ι w) = η →
      ∃ z, f.fiberι η (ρ z) = W.ι w := by
    intro w hw
    refine ⟨((W.ι ≫ f).fiberHomeo η).symm ⟨w, by
      rwa [Set.mem_preimage, Set.mem_singleton_iff, Scheme.Hom.comp_apply]⟩, ?_⟩
    rw [hρ, (W.ι ≫ f).fiberι_fiberHomeo_symm]
  obtain ⟨z₀, hz₀⟩ :=
    hpoint ⟨s η, ((specializes_of_eq hσ hη).map s.continuous).mem_open W.isOpen hsW⟩ (hfs _)
  obtain ⟨z₁, hz₁⟩ := hpoint ⟨x', hx'W⟩ hx'
  have hrange : Set.range ρ ⊆ D.fiberComponent η := by
    change Set.range ρ ⊆ connectedComponent (D.sectionPoint η)
    exact (isConnected_range ρ.continuous).isPreconnected.subset_connectedComponent
      ⟨z₀, f.fiberι_injective _ (hz₀.trans (D.fiberι_sectionPoint η).symm)⟩
  exact (D.mem_locus x').mpr ⟨η, ρ z₁, hrange ⟨z₁, rfl⟩, hz₁⟩

/-- If `L ⊆ F` is preconnected and contains `s` and `x`, then every point of `F` which
specializes to `x` lies in the connected component of `s` in `F`. -/
private theorem mem_connectedComponentIn_of_specializes {α : Type*} [TopologicalSpace α]
    {F L : Set α} (hL : IsPreconnected L) (hLF : L ⊆ F) {s x x' : α} (hs : s ∈ L) (hx : x ∈ L)
    (hx' : x' ∈ F) (h : x' ⤳ x) : x' ∈ connectedComponentIn F s := by
  rw [connectedComponentIn_eq (hL.subset_connectedComponentIn hs hLF hx),
    connectedComponentIn_eq_image (hLF hx)]
  exact ⟨⟨x', hx'⟩, mem_connectedComponent_of_specializes ((subtype_specializes_iff _ _).2 h), rfl⟩

/-- Let `f : X ⟶ Spec R` be flat and of finite presentation with a section `s`, where `R` is a
discrete valuation ring whose fibre over the closed point `σ` is reduced. If a point `x` over `σ`
lies in the locus `X⁰`, then so does every point over the generic point `η` which specializes to
`x`. -/
theorem mem_locus_of_specializes_over_dvr {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    (s : Spec (CommRingCat.of R) ⟶ X) (hsec : s ≫ f = 𝟙 (Spec (CommRingCat.of R)))
    (hfp : FinitePresentation f) [Flat f]
    {σ η : ↥(Spec (CommRingCat.of R))} (hσ : σ = IsLocalRing.closedPoint R)
    (hη : η = (⟨⊥, inferInstance⟩ : PrimeSpectrum R)) (hred : IsReduced (f.fiber σ))
    {x x' : X} (hx0 : f x = σ) (hx'0 : f x' = η)
    (hx : x ∈ (⟨X, Spec (CommRingCat.of R), f, s, hsec⟩ : ConnectedAlongSection.{u}).locus)
    (hspec : x' ⤳ x) :
    x' ∈ (⟨X, Spec (CommRingCat.of R), f, s, hsec⟩ : ConnectedAlongSection.{u}).locus := by
  let D : ConnectedAlongSection.{u} := ⟨X, Spec (CommRingCat.of R), f, s, hsec⟩
  obtain ⟨_, _, _⟩ := hfp
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := AlgebraicGeometry.IsNoetherian.mk
  have : NoetherianSpace (f.fiber σ) :=
    (noetherianSpace_iff_of_homeomorph (f.fiberHomeo σ)).mpr inferInstance
  have : Finite (ConnectedComponents (f.fiber σ)) :=
    TopologicalSpace.NoetherianSpace.finite_connectedComponents _
  have hA0 : IsOpen (D.fiberComponent σ) := isOpen_connectedComponent_of_finite _
  have hC : IsClosed (f.fiberι σ '' (D.fiberComponent σ)ᶜ) :=
    f.isClosed_image_fiberι (isClosed_singleton_of_eq hσ) hA0.isClosed_compl
  have hsub : f.fiberι σ '' D.fiberComponent σ ⊆ (f.fiberι σ '' (D.fiberComponent σ)ᶜ)ᶜ := by
    rintro - ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    exact hb (f.fiberι_injective _ hab ▸ ha)
  have hxL : x ∈ f.fiberι σ '' D.fiberComponent σ := by
    obtain ⟨y, z, hz, hzx⟩ := (D.mem_locus x).mp hx
    obtain rfl : y = σ := (hzx ▸ D.f.apply_fiberι y z : f x = y).symm.trans hx0
    exact ⟨z, hz, hzx⟩
  have hsL : s σ ∈ f.fiberι σ '' D.fiberComponent σ :=
    ⟨D.sectionPoint σ, D.sectionPoint_mem_fiberComponent σ, D.fiberι_sectionPoint σ⟩
  have hx'C : x' ∈ (f.fiberι σ '' (D.fiberComponent σ)ᶜ)ᶜ := by
    rintro ⟨a, -, rfl⟩
    exact ne_of_eq hσ hη (hx'0.symm.trans (f.apply_fiberι σ a))
  have hx'W : x' ∈ connectedComponentIn (f.fiberι σ '' (D.fiberComponent σ)ᶜ)ᶜ (s σ) :=
    mem_connectedComponentIn_of_specializes (isConnected_connectedComponent.image _
      (f.fiberι σ).continuous.continuousOn).isPreconnected hsub hsL hxL hx'C hspec
  exact mem_locus_of_mem_connected_open f s hsec hσ hη hred
    ⟨_, isOpen_connectedComponentIn_of_noetherianSpace hC.isOpen_compl (hsub hsL)⟩
    (isConnected_iff_connectedSpace.mp (isConnected_connectedComponentIn_iff.mpr (hsub hsL)))
    (mem_connectedComponentIn (hsub hsL)) hx'W hx'0

end ConnectedAlongSection

end AlgebraicGeometry
