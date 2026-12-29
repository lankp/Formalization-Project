/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/QuasiCoherent/FpqcEffective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.AffineQuasicoherentEffective
public import SchemeTheory.Descent.QuasiCoherent.FpqcRefinementTransport
public import SchemeTheory.Descent.QuasiCoherent.ZariskiEssSurj
public import SchemeTheory.TopologiesOnSchemes.Fpqc.StandardRefinement
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Effectivity of quasi-coherent descent data for an arbitrary fpqc covering family

The effectivity half of Stacks 023T says that for every fpqc covering family `{U i → S}` of a
scheme `S`, every quasi-coherent descent datum is effective. This file proves it over a spectrum
`Spec R` assuming the Zariski gluing `StandardSigmaEssSurj`, and over an arbitrary scheme assuming
either `StandardSigmaEssSurj` and the globalization `EffectiveOverSpecBaseGlobalizes`, or the
coproduct gluing `SigmaEssSurjOverAnyBase` and the one-element case
`EffectiveSigmaFamilyOverAnyBase`. It also proves the full faithfulness half of Stacks 023T at an
arbitrary index universe, and that every fpqc covering family is refined by one indexed in
`Type u`.

## Main definitions

* `AlgebraicGeometry.QuasicoherentDescentData.StandardSigmaEssSurj`: restriction of
  quasi-coherent descent data along the coproduct refinement of a finite jointly surjective flat
  affine covering of `Spec R` is essentially surjective.
* `AlgebraicGeometry.QuasicoherentDescentData.affineZeroHypercover`: an affine open covering of a
  scheme, as a `0`-hypercover for the fpqc precoverage.

## Main results

* `DCAG.Descent.isEffective_of_faithfullyFlat'`: for a faithfully flat `φ : R ⟶ S` of
  commutative rings, every quasi-coherent descent datum for the one-element family `Spec φ` is
  effective.
* `AlgebraicGeometry.QuasicoherentDescentData.isEffective_sigmaFamily_of_affine_flat`: descent
  data for the coproduct of a standard fpqc covering of `Spec R` are effective.
* `AlgebraicGeometry.QuasicoherentDescentData.isEffective_of_standardFpqc`: assuming
  `StandardSigmaEssSurj`, descent data for a standard fpqc covering of `Spec R` are effective
  (the effectivity half of Stacks 023S).
* `AlgebraicGeometry.QuasicoherentDescentData.isEffective_of_mem_fpqcPrecoverage_spec`: assuming
  `StandardSigmaEssSurj`, descent data for an arbitrary fpqc covering family of `Spec R` are
  effective.
* `…nonempty_fullyFaithful_canonicalDescentFunctor_of_mem_fpqcPrecoverage`:
  the full faithfulness half of Stacks 023T at an arbitrary index universe.

## Implementation notes

`AlgebraicGeometry.QuasicoherentDescentData.isEffective_sigmaFamily_of_affine_flat` needs the base
to be literally `Spec R`, not merely affine: moving the base of a one-element family to an
isomorphic scheme would need `canonicalDescentFunctorCompPullFunctorIso` along an isomorphism,
and it is available only over `𝟙 S`.

## References

* [Stacks Project, Tag 022E](https://stacks.math.columbia.edu/tag/022E)
* [Stacks Project, Tag 022F](https://stacks.math.columbia.edu/tag/022F)
* [Stacks Project, Tag 023E](https://stacks.math.columbia.edu/tag/023E)
* [Stacks Project, Tag 023S](https://stacks.math.columbia.edu/tag/023S)
* [Stacks Project, Tag 023T](https://stacks.math.columbia.edu/tag/023T)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct

universe v w t u

namespace DCAG.Descent

/-- For a faithfully flat morphism `φ : R ⟶ S` of commutative rings, every quasi-coherent descent
datum for the one-element family `Spec φ` is effective. -/
public theorem isEffective_of_faithfullyFlat' {R S : CommRingCat.{u}} (φ : R ⟶ S)
    (hφ : φ.hom.FaithfullyFlat) {ι : Type t} [Unique ι]
    (D : AlgebraicGeometry.QuasicoherentDescentData (fun _ : ι ↦ AlgebraicGeometry.Spec.map φ)) :
    D.IsEffective := by
  let _i : Algebra R S := φ.hom.toAlgebra
  have hofHom : CommRingCat.ofHom (algebraMap R S) = φ := by
    rw [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom]
  exact isEffective_of_faithfullyFlat_affine φ
    (hofHom ▸ (CommRingCat.isPushout_tensorProduct R S S).flip) D hφ MilnorPatching.tensorPushout

end DCAG.Descent

namespace AlgebraicGeometry

namespace QuasicoherentDescentData

/-- For every finite jointly surjective family of flat morphisms from affine schemes to a
spectrum `Spec R`, restriction of quasi-coherent descent data along the coproduct refinement
`AlgebraicGeometry.QuasicoherentDescentData.toSigmaFamily` is essentially surjective: every
quasi-coherent descent datum for the family is isomorphic to the restriction of one for the
one-element family `{∐ X i → Spec R}`. -/
public abbrev StandardSigmaEssSurj : Prop :=
  ∀ {R : CommRingCat.{u}} (𝒱 : PreZeroHypercover.{0} (Spec R)), Finite 𝒱.I₀ →
    (∀ i, IsAffine (𝒱.X i)) → (∀ i, Flat (𝒱.f i)) → (⋃ i, Set.range (𝒱.f i) = Set.univ) →
      (pullFunctor (toSigmaFamily 𝒱)).EssSurj

/-- Every quasi-coherent descent datum for the one-element family given by the coproduct of a
standard fpqc covering of `Spec R` is effective. -/
public theorem isEffective_sigmaFamily_of_affine_flat {R : CommRingCat.{u}}
    (𝒱 : PreZeroHypercover.{w} (Spec R)) [Finite 𝒱.I₀] [Small.{u} 𝒱.I₀]
    [∀ i, IsAffine (𝒱.X i)] [∀ i, Flat (𝒱.f i)]
    (hsurj : ⋃ i, Set.range (𝒱.f i) = Set.univ)
    (D : QuasicoherentDescentData (sigmaFamily 𝒱).f) : D.IsEffective := by
  have hsu₀ : Surjective (Sigma.desc 𝒱.f) := Surjective.sigmaDesc_of_union_range_eq_univ hsurj
  set e := (∐ 𝒱.X).isoSpec with he
  obtain ⟨φ, hφ⟩ : ∃ φ, Spec.map φ = e.inv ≫ Sigma.desc 𝒱.f := ⟨_, Spec.map_preimage _⟩
  obtain ⟨hfl, hsu⟩ : Flat (Spec.map φ) ∧ Surjective (Spec.map φ) := by
    rw [hφ]; exact ⟨inferInstance, inferInstance⟩
  refine isEffective_of_forall_isEffective_of_mem_fpqcPrecoverage
    (toSingletonFamily (PreZeroHypercover.singleton.{0} (Spec.map φ))
      (Sigma.desc 𝒱.f) (fun _ ↦ e.inv) (fun _ ↦ hφ.symm)) ?_
    (fun D ↦ DCAG.Descent.isEffective_of_faithfullyFlat' _
      ((flat_and_surjective_SpecMap_iff _).mp ⟨hfl, hsu⟩) D) D
  rw [PreZeroHypercover.presieve₀_singleton]
  exact Scheme.Hom.singleton_mem_fpqcPrecoverage _

/-- The effectivity half of Stacks 023S over `Spec R`, assuming `StandardSigmaEssSurj`: every
quasi-coherent descent datum for a standard fpqc covering of a spectrum (a finite jointly
surjective family of flat morphisms from affine schemes, Stacks 022F) is effective. -/
public theorem isEffective_of_standardFpqc (hess : StandardSigmaEssSurj.{u})
    {R : CommRingCat.{u}} (𝒱 : PreZeroHypercover.{0} (Spec R)) [Finite 𝒱.I₀]
    [∀ i, IsAffine (𝒱.X i)] [∀ i, Flat (𝒱.f i)]
    (hsurj : ⋃ i, Set.range (𝒱.f i) = Set.univ)
    (D : QuasicoherentDescentData 𝒱.f) : D.IsEffective :=
  have := hess 𝒱 ‹_› (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) hsurj
  isEffective_of_essSurj_pullFunctor_toSigmaFamily 𝒱
    (fun D₀ ↦ isEffective_sigmaFamily_of_affine_flat 𝒱 hsurj D₀) D

/-- The effectivity half of Stacks 023T over a spectrum, assuming `StandardSigmaEssSurj`: every
quasi-coherent descent datum for an arbitrary fpqc covering family of `Spec R` is effective. -/
public theorem isEffective_of_mem_fpqcPrecoverage_spec (hess : StandardSigmaEssSurj.{u})
    {R : CommRingCat.{u}} (𝒰 : PreZeroHypercover.{v} (Spec R))
    (h𝒰 : 𝒰.presieve₀ ∈ Scheme.fpqcPrecoverage (Spec R))
    (D : QuasicoherentDescentData 𝒰.f) : D.IsEffective := by
  obtain ⟨V, Φ, hfin, hV, -⟩ := exists_finite_affineCover_flat_refinement 𝒰 h𝒰
  have _hfin : Finite V.cover.toPreZeroHypercover.I₀ := hfin
  have _haff : ∀ i, IsAffine (V.cover.toPreZeroHypercover.X i) := fun i ↦
    inferInstanceAs (IsAffine (Spec (V.X i)))
  have _hflat : ∀ i, Flat (V.cover.toPreZeroHypercover.f i) := fun i ↦ V.map_prop i
  refine isEffective_of_forall_isEffective_of_hom Φ hV (fun D' ↦ ?_) D
  refine isEffective_of_standardFpqc hess V.cover.toPreZeroHypercover ?_ D'
  exact Set.eq_univ_iff_forall.mpr fun x ↦ Set.mem_iUnion.mpr ⟨V.idx x, V.covers x⟩

/-! ### Full faithfulness at an arbitrary index universe -/

/-- The full faithfulness half of Stacks 023T at an arbitrary index universe: for every fpqc
covering family of every scheme, the canonical descent functor on quasi-coherent modules is fully
faithful. -/
@[ega "IV 4.8.3" "more general", sga "1 VIII 1.2" "more general"]
public theorem nonempty_fullyFaithful_canonicalDescentFunctor_of_mem_fpqcPrecoverage
    {S : Scheme.{u}} (𝒰 : PreZeroHypercover.{v} S)
    (h𝒰 : 𝒰.presieve₀ ∈ Scheme.fpqcPrecoverage.{u} S) :
    Nonempty (canonicalDescentFunctor 𝒰.f).FullyFaithful :=
  have hpull := nonempty_fullyFaithful_pullFunctor_of_mem_fpqcPrecoverage
    (toTrivialFamily 𝒰) h𝒰
  have : ∀ i, IsOpenImmersion ((PreZeroHypercover.singleton.{0} (𝟙 S)).f i) := fun _ ↦
    inferInstanceAs (IsOpenImmersion (𝟙 S))
  have hsing : Nonempty
      (canonicalDescentFunctor (PreZeroHypercover.singleton.{0} (𝟙 S)).f).FullyFaithful :=
    DCAG.Descent.nonempty_fullyFaithful_canonicalDescentFunctor_zariski
      (f := (PreZeroHypercover.singleton.{0} (𝟙 S)).f)
      (by simpa [PreZeroHypercover.singleton] using Scheme.Hom.opensRange_of_isIso (𝟙 S))
  ⟨(hsing.some.comp hpull.some).ofIso
    (canonicalDescentFunctorCompPullFunctorIso (toTrivialFamily 𝒰))⟩

/-! ### A small refinement of an arbitrary fpqc covering -/

/-- The affine open covering `AlgebraicGeometry.Scheme.affineCover` of a scheme, as a
`0`-hypercover for the fpqc precoverage. -/
public noncomputable def affineZeroHypercover (S : Scheme.{u}) :
    Scheme.fpqcPrecoverage.ZeroHypercover.{u} S where
  __ := S.affineCover.toPreZeroHypercover
  mem₀ := by
    change _ ∈ Scheme.qcPrecoverage S ∧ _ ∈ Scheme.precoverage (@Flat.{u}) S
    exact ⟨Scheme.zariskiPrecoverage_le_qcPrecoverage _ S.affineCover.mem₀,
      (Scheme.presieve₀_mem_precoverage_iff _).mpr
        ⟨fun x ↦ ⟨_, S.affineCover.covers x⟩, fun i ↦ inferInstance⟩⟩

end QuasicoherentDescentData

end AlgebraicGeometry

end
