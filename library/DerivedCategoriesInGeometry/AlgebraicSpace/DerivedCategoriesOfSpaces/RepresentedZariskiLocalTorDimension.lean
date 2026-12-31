/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/RepresentedZariskiLocalTorDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RelocalizeChartRestriction
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.RepresentedZariskiTorAmplitude
public import Preliminaries.Categories.Abelian.InjectiveResolutionLift
public import Preliminaries.SheavesOnSpaces.Sheaf.AbelianSheavesInLargerUniverses
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects

/-!
# Locally finite Tor dimension on a scheme and on its small étale site

Let `X ⟶ Y` be a morphism of schemes. The Tor amplitude over `Y` of `ε^* E` over an étale chart of
`X` is read at the points of `X` in the image of the chart.

## Main results

* `AlgebraicGeometry.Space.hasTorAmplitude_derivedRestriction_representedZariski_iff`: the Tor
  amplitude over an étale chart.
* `locallyHasFiniteTorDimension_derivedScalarRestriction_iff_representedZariskiDerivedPullback`: a
  complex on `X` has locally finite Tor dimension over `Y` if and only if its pullback to the small
  étale site has.

## References

* [Stacks Project, Tag 0DK7](https://stacks.math.columbia.edu/tag/0DK7)
-/

@[expose] public noncomputable section

attribute [local instance 2000] CategoryTheory.Abelian.hasBinaryBiproducts

open CategoryTheory CategoryTheory.Limits Opposite DCAG.TorAmplitude

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {T T' : BigFppfOver B S hS}
  (g : T ⟶ T')

attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat

/-- A complex has Tor amplitude in an interval on a slice of the small étale site if and only if its
stalks have it at every geometric point that lifts to the slice. -/
theorem hasTorAmplitude_derivedRestriction_iff_forall_relativeStalk
    (V : (inverseImageRingedSite B S hS (representedSpaceMap B S hS g)).C)
    (TV : DCAG.SheafOfModules.DerivedTensorProduct
      ((inverseImageRingedSite B S hS (representedSpaceMap B S hS g)).over V))
    (F : RingedSite.DerivedModules (inverseImageRingedSite B S hS (representedSpaceMap B S hS g)))
    (a b : ℤ) :
    DCAG.SheafOfModules.DerivedTensorProduct.HasTorAmplitude TV
        ((RingedSite.derivedRestriction
          (inverseImageRingedSite B S hS (representedSpaceMap B S hS g)) V).obj F) a b ↔
      ∀ (x : GeometricPoint B S hS (yoneda.obj T))
        (_ : (etaleSitePoint B S hS (yoneda.obj T) x
          (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)).fiber.obj V),
        HasTorAmplitudeCanonical (relativeStalkRing (representedSpaceMap B S hS g) x)
          ((DCAG.derivedModuleFiber
            (etaleSitePoint B S hS (yoneda.obj T) x
              (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T))
            (inverseImageRingedSite B S hS (representedSpaceMap B S hS g)).O).obj F) a b := by
  refine ⟨fun h x p => ?_, fun h => ?_⟩
  · exact (RingedSite.hasTorAmplitudeCanonical_derivedModuleFiber_derivedRestriction_iff
      (inverseImageRingedSite B S hS (representedSpaceMap B S hS g)) _ p F a b).1
      (DCAG.SheafOfModules.DerivedTensorProduct.hasTorAmplitudeCanonical_derivedModuleFiber
        _ _ a b h _)
  · have hcons := isConservativeFamilyOfPoints_etaleSitePointOver B S hS
      (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T) V
    refine
      DCAG.SheafOfModules.DerivedTensorProduct.hasTorAmplitude_of_forall_derivedModuleFiber_family
      TV _ a b _ hcons (fun ψ => ?_)
    exact (RingedSite.hasTorAmplitudeCanonical_derivedModuleFiber_derivedRestriction_iff
      (inverseImageRingedSite B S hS (representedSpaceMap B S hS g)) _ ψ.2 F a b).2 (h ψ.1 ψ.2)

/-- Let `V` be an étale chart of `X`. The pullback `ε^* E`, over the functions on `Y`, has Tor
amplitude in `[a, b]` over `V` if and only if the stalk `E_z` has it over the local ring of `Y` at
the image of `z`, for every point `z` of `X` in the image of `V`. -/
theorem hasTorAmplitude_derivedRestriction_representedZariski_iff
    (V : (inverseImageRingedSite B S hS (representedSpaceMap B S hS g)).C)
    (TV : DCAG.SheafOfModules.DerivedTensorProduct
      ((inverseImageRingedSite B S hS (representedSpaceMap B S hS g)).over V))
    (E : DerivedCategory (representedScheme B S hS T).Modules)
    (a b : ℤ) :
    DCAG.SheafOfModules.DerivedTensorProduct.HasTorAmplitude TV
        ((RingedSite.derivedRestriction
          (inverseImageRingedSite B S hS (representedSpaceMap B S hS g)) V).obj
          ((derivedScalarRestriction B S hS (representedSpaceMap B S hS g)).obj
            ((representedZariskiDerivedPullback B S hS T).obj E))) a b ↔
      ∀ v : chartScheme V, Scheme.Hom.HasTorAmplitudeAtPoint ((BigFppfOver.toScheme B S hS).map g)
        E ((representedChartSchemeMap V).base v) a b := by
  rw [hasTorAmplitude_derivedRestriction_iff_forall_relativeStalk]
  refine ⟨fun h v => ?_, fun h x p => ?_⟩
  · obtain ⟨x, p, hp⟩ := exists_geometricFiber_chartPoint_eq V v
    have hx := (hasTorAmplitudeCanonical_relativeStalk_representedZariski_iff g x E a b).1 (h x p)
    rwa [representedPoint_eq_of_geometricFiber x p, hp] at hx
  · refine (hasTorAmplitudeCanonical_relativeStalk_representedZariski_iff g x E a b).2 ?_
    rw [representedPoint_eq_of_geometricFiber x p]
    exact h _

/-- The structure morphism of an étale chart of a scheme is étale. -/
theorem etale_representedChartSchemeMap (V : SmallEtale B S hS (yoneda.obj T)) :
    Etale (representedChartSchemeMap V) :=
  etale_of_comp_etale_chart B S hS V.property (idEtaleChart B S hS T).property
    (by change yoneda.map (yoneda.preimage V.obj.hom) ≫ 𝟙 _ = V.obj.hom
        rw [Category.comp_id, Functor.map_preimage])

/-- The structure morphism of an open subscheme of an étale chart is its inclusion followed by the
structure morphism of the chart. -/
theorem representedChartSchemeMap_chartOpens (W : SmallEtale B S hS (yoneda.obj T))
    (O : (chartScheme W).Opens) :
    representedChartSchemeMap ((chartOpens B S hS W).obj O) =
      O.ι ≫ representedChartSchemeMap W := by
  have h : representedChartMap ((chartOpens B S hS W).obj O) =
      chartOpenOverι B S hS W O ≫ representedChartMap W := by
    apply yoneda.map_injective
    refine (Functor.map_preimage _ _).trans ?_
    exact (congrArg (yoneda.map (chartOpenOverι B S hS W O) ≫ ·)
      (Functor.map_preimage yoneda W.obj.hom).symm).trans
      (yoneda.map_comp (chartOpenOverι B S hS W O) (representedChartMap W)).symm
  exact (congrArg (BigFppfOver.toScheme B S hS).map h).trans
    ((BigFppfOver.toScheme B S hS).map_comp _ _)

/-- The structure morphism of a chart is the morphism of schemes of a morphism to the identity
chart. -/
theorem representedChartSchemeMap_eq_of_hom {V : SmallEtale B S hS (yoneda.obj T)}
    (k : V ⟶ idEtaleChart B S hS T) :
    representedChartSchemeMap V =
      (BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS (yoneda.obj T)).map k) := by
  have h : representedChartMap V = (SmallEtale.toOver B S hS (yoneda.obj T)).map k := by
    apply yoneda.map_injective
    rw [Functor.map_preimage]
    have hw := CostructuredArrow.w k.hom
    change yoneda.map k.hom.left ≫ 𝟙 _ = V.obj.hom at hw
    rw [Category.comp_id] at hw
    exact hw.symm
  exact congrArg (BigFppfOver.toScheme B S hS).map h

/-- If `ε^* E` has locally finite Tor dimension over `Y`, then every point of `X` is in the image of
an étale chart such that `E` has Tor amplitude in one interval at all points of this image. -/
private theorem exists_chart_hasTorAmplitudeAtPoint_of_locallyHasFiniteTorDimension
    (Tfam : ∀ U : (inverseImageRingedSite B S hS (representedSpaceMap B S hS g)).C,
      DCAG.SheafOfModules.DerivedTensorProduct
        ((inverseImageRingedSite B S hS (representedSpaceMap B S hS g)).over U))
    (E : DerivedCategory (representedScheme B S hS T).Modules)
    (h : DCAG.SheafOfModules.DerivedTensorProduct.LocallyHasFiniteTorDimension
      (X := inverseImageRingedSite B S hS (representedSpaceMap B S hS g)) Tfam
      ((derivedScalarRestriction B S hS (representedSpaceMap B S hS g)).obj
        ((representedZariskiDerivedPullback B S hS T).obj E)))
    (y : representedScheme B S hS T) :
    ∃ (V : SmallEtale B S hS (yoneda.obj T)) (a b : ℤ),
      y ∈ Set.range (representedChartSchemeMap V).base ∧
      ∀ v : chartScheme V, Scheme.Hom.HasTorAmplitudeAtPoint
        ((BigFppfOver.toScheme B S hS).map g) E ((representedChartSchemeMap V).base v) a b := by
  obtain ⟨R, hR, hfin⟩ := h (idEtaleChart B S hS T)
  have hcov := (SmallEtale.mem_topology_iff_exists_mem_range B S hS (yoneda.obj T) _).1 hR
  obtain ⟨V, k, ⟨V', l, k', hk', rfl⟩, ⟨z, hz⟩⟩ := hcov y
  obtain ⟨a, b, hab⟩ := hfin k' hk'
  refine ⟨V', a, b, ⟨((BigFppfOver.toScheme B S hS).map
    ((SmallEtale.toOver B S hS (yoneda.obj T)).map l)).base z, ?_⟩,
    (hasTorAmplitude_derivedRestriction_representedZariski_iff g V' (Tfam V') E a b).1 hab⟩
  rw [representedChartSchemeMap_eq_of_hom k', ← hz]
  exact (congrArg (fun φ => φ.base z) ((BigFppfOver.toScheme B S hS).map_comp _ _ ▸
    congrArg (BigFppfOver.toScheme B S hS).map
      ((SmallEtale.toOver B S hS (yoneda.obj T)).map_comp l k'))).symm

/-- Let `X ⟶ Y` be a morphism of schemes and `E` in `D(𝒪_X)`. Then `E` has locally finite Tor
dimension over `Y` if and only if `ε^* E` on the small étale site has. -/
@[stacks 0DK7 "part (2)"]
theorem locallyHasFiniteTorDimension_derivedScalarRestriction_iff_representedZariskiDerivedPullback
    (Tfam : ∀ U : (inverseImageRingedSite B S hS (representedSpaceMap B S hS g)).C,
      DCAG.SheafOfModules.DerivedTensorProduct
        ((inverseImageRingedSite B S hS (representedSpaceMap B S hS g)).over U))
    (E : DerivedCategory (representedScheme B S hS T).Modules) :
    DCAG.Cohomology.TorAmplitude.LocallyHasFiniteTorDimension
        (RingedSpace.inverseImage
          (representedScheme B S hS T').toRingedSpace
          ((BigFppfOver.toScheme B S hS).map g).base)
        ((Scheme.Hom.derivedScalarRestriction ((BigFppfOver.toScheme B S hS).map g)).obj E) ↔
      DCAG.SheafOfModules.DerivedTensorProduct.LocallyHasFiniteTorDimension Tfam
        ((derivedScalarRestriction B S hS (representedSpaceMap B S hS g)).obj
          ((representedZariskiDerivedPullback B S hS T).obj E)) := by
  open Scheme.Hom in
  rw [locallyHasFiniteTorDimension_derivedScalarRestriction_iff_cover_hasTorAmplitudeAtPoint]
  refine ⟨fun ⟨I, U, hU, hb⟩ W => ?_, fun h => ?_⟩
  · choose a b hab using hb
    let R : Presieve W := fun V _ => ∃ i, ∀ v : chartScheme V,
      (representedChartSchemeMap V).base v ∈ U i
    refine ⟨R, ?_, fun V k ⟨i, hi⟩ => ⟨a i, b i,
      (hasTorAmplitude_derivedRestriction_representedZariski_iff g V (Tfam V) E _ _).2
        fun v => hab i _ (hi v)⟩⟩
    refine (SmallEtale.mem_topology_iff_exists_mem_range B S hS (yoneda.obj T) _).2 fun z => ?_
    have hz : (representedChartSchemeMap W).base z ∈ iSup U := by rw [hU]; trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hz
    let O : (chartScheme W).Opens := (representedChartSchemeMap W) ⁻¹ᵁ U i
    refine ⟨(chartOpens B S hS W).obj O, chartOpensι W O,
      Sieve.le_generate R _ _ ⟨i, fun v => ?_⟩, ⟨⟨z, hi⟩, rfl⟩⟩
    have hv := congrArg (fun φ => φ.base v) (representedChartSchemeMap_chartOpens (T := T) W O)
    exact (congrArg (· ∈ U i) hv).mpr v.2
  · choose V a b hy hb using exists_chart_hasTorAmplitudeAtPoint_of_locallyHasFiniteTorDimension g
      Tfam E h
    have hopen : ∀ y, IsOpen (Set.range (representedChartSchemeMap (V y)).base) := fun y =>
      have := etale_representedChartSchemeMap (V y)
      (representedChartSchemeMap (V y)).isOpenMap.isOpen_range
    refine ⟨representedScheme B S hS T, fun y => ⟨_, hopen y⟩, ?_,
      fun y => ⟨a y, b y, ?_⟩⟩
    · exact top_unique fun y _ => TopologicalSpace.Opens.mem_iSup.2 ⟨y, hy y⟩
    · rintro _ ⟨v, rfl⟩
      exact hb y v

end AlgebraicGeometry.Space

end
