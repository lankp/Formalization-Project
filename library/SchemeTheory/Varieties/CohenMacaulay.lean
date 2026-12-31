/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
public import Mathlib.RingTheory.Localization.AtPrime.Extension
public import Preliminaries.CommutativeAlgebra.Ideal.Over.HeightOne
public import Preliminaries.CommutativeAlgebra.IntegralClosure.AlmostIntegral
public import Preliminaries.CommutativeAlgebra.KrullAkizuki.DominatingDimOne
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Dimension
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.OpenLocus
public import SchemeTheory.MorphismsOfSchemes.FiniteType.DimensionFormula
public import SchemeTheory.Varieties.Defs.Dimension.ClosedPoint
public import SchemeTheory.Varieties.Defs.Dimension.Components
public import SchemeTheory.Varieties.Defs.Dimension.NonemptyOpen
public import SchemeTheory.Varieties.Defs.Dimension.Trdeg

/-!
# Irreducible components and Cohen–Macaulay points of schemes over a field

Let $T$ be a scheme locally of finite type over a field.  If the local ring of $T$ at a closed point
$t$ is Cohen–Macaulay, then every irreducible component of $T$ through $t$ has dimension
$\dim(\mathcal{O}_{T,t})$.

## Main results

* `TopologicalSpace.NoetherianSpace.exists_mem_irreducibleComponents_topologicalKrullDim_eq`: some
  irreducible component of a nonempty Noetherian space has the dimension of the space.

In the namespace `AlgebraicGeometry`:

* `isOpen_isMaximalCohenMacaulay_stalk`: the Cohen–Macaulay locus of an affine scheme of finite type
  over a field is open.
* `ringKrullDim_stalk_eq_zero_of_isGenericPoint`: the local ring at the generic point of an
  irreducible component has dimension zero.
* `ker_stalkMap_mem_minimalPrimes`: an irreducible component through a point gives a minimal prime
  of the local ring.
* `topologicalKrullDim_eq_ringKrullDim_stalk_of_isMaximalCohenMacaulay`: the dimension of the
  irreducible components through a Cohen–Macaulay closed point.

## Implementation notes

That a local ring is Cohen–Macaulay is stated with AxiomMath's `Module.IsMaximalCohenMacaulay` for
the ring as a module over itself: its depth is its Krull dimension.

## References

* [Stacks] The Stacks Project, Tags 00RF, 0A21 and 0BUS.

## Tags

scheme, Cohen–Macaulay, irreducible component, Krull dimension
-/

public section

open CategoryTheory TopologicalSpace AlgebraicGeometry.Scheme.IdealSheafData

universe u

/-- A nonempty Noetherian topological space has an irreducible component of the same dimension: the
largest member of a chain of irreducible closed subsets is contained in an irreducible component
(AxiomMath's `AlgebraicGeometry.topologicalKrullDim_eq_iSup_irreducibleComponents`), and the
irreducible components are finite in number. -/
theorem TopologicalSpace.NoetherianSpace.exists_mem_irreducibleComponents_topologicalKrullDim_eq
    (T : Type*) [TopologicalSpace T] [NoetherianSpace T] [Nonempty T] :
    ∃ Z ∈ irreducibleComponents T, topologicalKrullDim Z = topologicalKrullDim T := by
  obtain ⟨Z, hZ, hmax⟩ := Set.exists_max_image (irreducibleComponents T)
    (fun Z ↦ topologicalKrullDim Z) NoetherianSpace.finite_irreducibleComponents
    ⟨_, irreducibleComponent_mem_irreducibleComponents (Classical.arbitrary T)⟩
  refine ⟨Z, hZ, le_antisymm (topologicalKrullDim_subspace_le T Z) ?_⟩
  rw [AlgebraicGeometry.topologicalKrullDim_eq_iSup_irreducibleComponents]
  exact iSup₂_le hmax

namespace AlgebraicGeometry

/-- The Cohen–Macaulay locus of an affine scheme of finite type over a field is open (Stacks,
Tag 00RF). -/
theorem isOpen_isMaximalCohenMacaulay_stalk {k : Type u} [Field k] {T : Scheme.{u}} [IsAffine T]
    (g : T ⟶ Spec (.of k)) [LocallyOfFiniteType g] :
    IsOpen {t : T | Module.IsMaximalCohenMacaulay (T.presheaf.stalk t) (T.presheaf.stalk t)} := by
  have hT := isAffineOpen_top T
  let : Algebra k Γ(T, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop).hom.toAlgebra
  have : Algebra.FiniteType k Γ(T, ⊤) := by
    have h : g.appTop.hom.FiniteType :=
      (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)).1 inferInstance
    exact h.comp (RingHom.FiniteType.of_surjective _
      (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv.surjective)
  have h := PrimeSpectrum.isOpen_setOf_isMaximalCohenMacaulay_localization k Γ(T, ⊤)
  let p : T → PrimeSpectrum Γ(T, ⊤) := fun t ↦ hT.primeIdealOf ⟨t, trivial⟩
  have hp : Continuous p :=
    hT.isoSpec.hom.continuous.comp (Continuous.subtype_mk continuous_id _)
  convert h.preimage hp using 1
  ext t
  let t' : (⊤ : T.Opens) := ⟨t, trivial⟩
  let := TopCat.Presheaf.algebra_section_stalk T.presheaf t'
  have := hT.isLocalization_stalk t'
  exact Module.isMaximalCohenMacaulay_self_iff_of_ringEquiv
    (IsLocalization.algEquiv (hT.primeIdealOf t').asIdeal.primeCompl
      (T.presheaf.stalk t) (Localization.AtPrime (hT.primeIdealOf t').asIdeal)).toRingEquiv

/-- The local ring of a scheme at the generic point of an irreducible component has dimension
zero. -/
theorem ringKrullDim_stalk_eq_zero_of_isGenericPoint {T : Scheme.{u}} {Z : Set T}
    (hZ : Z ∈ irreducibleComponents T) {η : T} (hη : IsGenericPoint η Z) :
    ringKrullDim (T.presheaf.stalk η) = 0 :=
  ringKrullDim_stalk_eq_zero_of_mem_genericPoints T η
    (hη.def.symm ▸ hZ : closure {η} ∈ irreducibleComponents T)

/-- Let $Z$ be an irreducible component of a scheme $T$ with its reduced structure, and $z \in Z$.
The kernel of $\mathcal{O}_{T,z} \to \mathcal{O}_{Z,z}$ is a minimal prime ideal. -/
theorem ker_stalkMap_mem_minimalPrimes {T : Scheme.{u}} {Z : Closeds T}
    (hZ : (Z : Set T) ∈ irreducibleComponents T) [IsIntegral (vanishingIdeal Z).subscheme]
    (z : (vanishingIdeal Z).subscheme) :
    RingHom.ker ((vanishingIdeal Z).subschemeι.stalkMap z).hom ∈
      minimalPrimes (T.presheaf.stalk ((vanishingIdeal Z).subschemeι z)) := by
  let i := (vanishingIdeal Z).subschemeι
  let φ := (i.stalkMap z).hom
  let F := T.fromSpecStalk (i z)
  have hp : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  refine ⟨⟨hp, bot_le⟩, fun q ⟨hq, _⟩ hqp ↦ ?_⟩
  have hη : F ⟨_, hp⟩ = i (genericPoint _) := by
    have h : (⟨_, hp⟩ : PrimeSpectrum _) = Spec.map (i.stalkMap z) (genericPoint (Spec _)) := by
      exact (congrArg (Spec.map (i.stalkMap z)) (genericPoint_eq_bot_of_affine _)).symm
    rw [h, ← Scheme.Hom.comp_apply, Scheme.SpecMap_stalkMap_fromSpecStalk, Scheme.Hom.comp_apply,
      fromSpecStalk_genericPoint]
  have hs : F ⟨q, hq⟩ ⤳ F ⟨_, hp⟩ :=
    ((PrimeSpectrum.le_iff_specializes ⟨q, hq⟩ ⟨_, hp⟩).1 hqp).map F.continuous
  have hg : IsGenericPoint (F ⟨_, hp⟩) (Z : Set T) := by
    have h := (genericPoint_spec (vanishingIdeal Z).subscheme).image i.continuous
    rwa [Set.image_univ, range_subschemeι_vanishingIdeal, Z.isClosed.closure_eq, ← hη] at h
  have hZq : (Z : Set T) = closure {F ⟨q, hq⟩} := hZ.eq_of_subset
    isIrreducible_singleton.closure (hg.def ▸ hs.closure_subset)
  have he : F ⟨_, hp⟩ = F ⟨q, hq⟩ := hg.eq hZq.symm
  exact (congrArg PrimeSpectrum.asIdeal (F.isEmbedding.injective he)).le

/-- Let $T$ be a scheme locally of finite type over a field and $t$ a closed point at which the
local ring is Cohen–Macaulay.  Then every irreducible component $Z$ of $T$ through $t$ satisfies
$\dim Z = \dim(\mathcal{O}_{T,t})$.

The minimal prime ideal $\mathfrak{p}$ of $\mathcal{O}_{T,t}$ given by $Z$ is an associated prime,
so $\dim(\mathcal{O}_{T,t}/\mathfrak{p}) = \dim(\mathcal{O}_{T,t})$ by AxiomMath's
`Module.ringKrullDim_quotient_eq_supportDim_and_minimal_support_of_mem_associatedPrimes` (Stacks,
Tag 0BUS). -/
theorem topologicalKrullDim_eq_ringKrullDim_stalk_of_isMaximalCohenMacaulay
    {k : Type u} [Field k] {T : Scheme.{u}} (g : T ⟶ Spec (.of k)) [LocallyOfFiniteType g]
    {Z : Set T} (hZ : Z ∈ irreducibleComponents T) {t : T} (htZ : t ∈ Z)
    (ht : IsClosed ({t} : Set T))
    (hCM : Module.IsMaximalCohenMacaulay (T.presheaf.stalk t) (T.presheaf.stalk t)) :
    topologicalKrullDim Z = ringKrullDim (T.presheaf.stalk t) := by
  have : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian g
  let Zc : Closeds T := ⟨Z, isClosed_of_mem_irreducibleComponents Z hZ⟩
  let i := (vanishingIdeal Zc).subschemeι
  have hr : Set.range i = Z := range_subschemeι_vanishingIdeal Zc
  have : IrreducibleSpace (vanishingIdeal Zc).subscheme :=
    irreducibleSpace_subscheme _ _ (hr.symm ▸ hZ.1)
  have : IsIntegral (vanishingIdeal Zc).subscheme := isIntegral_of_irreducibleSpace_of_isReduced _
  obtain ⟨z, rfl⟩ : t ∈ Set.range i := hr.symm ▸ htZ
  have hz : IsClosed ({z} : Set (vanishingIdeal Zc).subscheme) := by
    simpa [← Set.image_singleton, Set.preimage_image_eq _ i.isEmbedding.injective]
      using ht.preimage i.continuous
  have hp := ker_stalkMap_mem_minimalPrimes (Z := Zc) hZ z
  have ha : RingHom.ker (i.stalkMap z).hom ∈ associatedPrimes (T.presheaf.stalk (i z))
      (T.presheaf.stalk (i z)) := by
    refine Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes _ _ ?_
    rwa [Module.annihilator_eq_bot.2 inferInstance]
  have hd := (Module.ringKrullDim_quotient_eq_supportDim_and_minimal_support_of_mem_associatedPrimes
    (p := ⟨_, hp.1.1⟩) (hCM.trans (Module.supportDim_self_eq_ringKrullDim _).symm) ha).1
  rw [Module.supportDim_self_eq_ringKrullDim] at hd
  rw [← hd, ringKrullDim_eq_of_ringEquiv
      (RingHom.quotientKerEquivOfSurjective (i.stalkMap_surjective z)),
    ← topologicalKrullDimAt_eq_krullDimOfRing_stalk k _ (i ≫ g) z hz,
    ← topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k _ (i ≫ g) z]
  exact ((i.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr hr)).isHomeomorph.topologicalKrullDim_eq).symm

end AlgebraicGeometry
