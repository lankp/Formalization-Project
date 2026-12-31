/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/QuasiCoherent/FpqcEffective.lean
StacksFrontier/AlgebraicGeometry/Descent/QuasiCoherent/FpqcEffectiveUnconditional.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.AffineQuasicoherentEffective
public import SchemeTheory.Descent.QuasiCoherent.Locality
public import SchemeTheory.Descent.QuasiCoherent.ZariskiEssSurj

/-!
# Effectivity of quasi-coherent descent data

Quasi-coherent descent data for an fpqc covering family of a scheme are effective, and the
canonical descent functor of such a family is fully faithful.

## Main results

* `DCAG.Descent.isEffective_of_faithfullyFlat'`: effectivity for a faithfully flat morphism of
  spectra.
* `AlgebraicGeometry.QuasicoherentDescentData.isEffective_of_affine_flat`: effectivity for a finite
  jointly surjective family of flat morphisms from affine schemes to a spectrum.
* `AlgebraicGeometry.QuasicoherentDescentData.isEffective_fpqcPrecoverage`: effectivity for an fpqc
  covering family of a scheme.
* `…nonempty_fullyFaithful_canonicalDescentFunctor_of_mem_fpqcPrecoverage`: full faithfulness.

## References

* [Stacks Project, Tag 022E](https://stacks.math.columbia.edu/tag/022E)
* [Stacks Project, Tag 023E](https://stacks.math.columbia.edu/tag/023E)
* [Stacks Project, Tag 023S](https://stacks.math.columbia.edu/tag/023S)
* [Stacks Project, Tag 023T](https://stacks.math.columbia.edu/tag/023T)
* [Stacks Project, Tag 03O8](https://stacks.math.columbia.edu/tag/03O8)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct

universe v w t u

namespace DCAG.Descent

/-- For a faithfully flat morphism `φ : R ⟶ S` of commutative rings, every quasi-coherent descent
datum for the one-element family `Spec φ` is effective. -/
theorem isEffective_of_faithfullyFlat' {R S : CommRingCat.{u}} (φ : R ⟶ S)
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

/-- A quasi-coherent descent datum for a family of which one member has a section is effective. -/
theorem isEffective_of_section {S : Scheme.{u}} (𝒰 : PreZeroHypercover.{v} S) (i : 𝒰.I₀)
    (s : S ⟶ 𝒰.X i) (hs : s ≫ 𝒰.f i = 𝟙 S) (D : QuasicoherentDescentData 𝒰.f) :
    D.IsEffective := by
  let Φ : (PreZeroHypercover.singleton.{0} (𝟙 S)).HomOver 𝒰 (𝟙 S) :=
    { s₀ _ := i
      h₀ _ := s
      w₀ _ := hs.trans (Category.comp_id _).symm }
  refine isEffective_of_forall_isEffective_of_mem_fpqcPrecoverage Φ ?_ (fun E ↦ ?_) D
  · rw [PreZeroHypercover.presieve₀_singleton]
    exact Scheme.Hom.singleton_mem_fpqcPrecoverage _
  · have : ∀ j, IsOpenImmersion ((PreZeroHypercover.singleton.{0} (𝟙 S)).f j) := fun _ ↦
      inferInstanceAs (IsOpenImmersion (𝟙 S))
    exact DCAG.Descent.isEffective_zariski _
      (by simpa [PreZeroHypercover.singleton] using Scheme.Hom.opensRange_of_isIso (𝟙 S)) E

/-- An open covering is an fpqc covering family. -/
theorem mem_fpqcPrecoverage_openCover {S : Scheme.{u}} (𝒰 : Scheme.OpenCover.{v} S) :
    𝒰.toPreZeroHypercover.presieve₀ ∈ Scheme.fpqcPrecoverage.{u} S :=
  Scheme.zariskiPrecoverage_le_fpqcPrecoverage _ 𝒰.mem₀

/-- Every quasi-coherent descent datum for the one-element family given by the coproduct of a
standard fpqc covering of `Spec R` is effective. -/
theorem isEffective_sigmaFamily_of_affine_flat {R : CommRingCat.{u}}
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

/-- Every quasi-coherent descent datum for a finite jointly surjective family of flat morphisms from
affine schemes to a spectrum is effective. -/
theorem isEffective_of_affine_flat {R : CommRingCat.{u}}
    (𝒱 : PreZeroHypercover.{0} (Spec R)) [Finite 𝒱.I₀]
    [∀ i, IsAffine (𝒱.X i)] [∀ i, Flat (𝒱.f i)]
    (hsurj : ⋃ i, Set.range (𝒱.f i) = Set.univ)
    (h𝒱 : 𝒱.presieve₀ ∈ Scheme.fpqcPrecoverage (Spec R))
    (D : QuasicoherentDescentData 𝒱.f) : D.IsEffective := by
  have : Surjective (Sigma.desc 𝒱.f) := Surjective.sigmaDesc_of_union_range_eq_univ hsurj
  refine isEffective_of_pullback₁ (𝒲 := sigmaFamily 𝒱) h𝒱 D ?_
    (isEffective_sigmaFamily_of_affine_flat 𝒱 hsurj) fun _ E ↦ ?_
  · rw [PreZeroHypercover.presieve₀_singleton]
    exact Scheme.Hom.singleton_mem_fpqcPrecoverage _
  refine isEffective_of_pullback₁ (𝒲 := (sigmaOpenCover 𝒱.X).toPreZeroHypercover)
    (mem_fpqcPrecoverage_pullback₁ 𝒱 h𝒱 (Sigma.desc 𝒱.f)) E
    (mem_fpqcPrecoverage_openCover _) (DCAG.Descent.isEffective_openCover _) fun i E' ↦ ?_
  exact isEffective_of_section
    ((𝒱.pullback₁ (Sigma.desc 𝒱.f)).pullback₁ ((sigmaOpenCover 𝒱.X).f i)) i
    (pullback.lift (𝟙 _) (pullback.lift (Sigma.ι 𝒱.X i) (𝟙 _)
      ((Sigma.ι_comp_desc 𝒱.f i).trans (Category.id_comp _).symm))
      ((Category.id_comp _).trans (pullback.lift_fst _ _ _).symm))
    (pullback.lift_fst _ _ _) E'

/-- Every quasi-coherent descent datum for an fpqc covering family of a spectrum is effective. -/
theorem isEffective_fpqcPrecoverage_spec {R : CommRingCat.{u}}
    (𝒰 : PreZeroHypercover.{v} (Spec R)) (h𝒰 : 𝒰.presieve₀ ∈ Scheme.fpqcPrecoverage (Spec R))
    (D : QuasicoherentDescentData 𝒰.f) : D.IsEffective := by
  obtain ⟨V, Φ, hfin, hV, -⟩ := exists_finite_affineCover_flat_refinement 𝒰 h𝒰
  have : Finite V.cover.toPreZeroHypercover.I₀ := hfin
  have : ∀ i, IsAffine (V.cover.toPreZeroHypercover.X i) := fun i ↦
    inferInstanceAs (IsAffine (Spec (V.X i)))
  have : ∀ i, Flat (V.cover.toPreZeroHypercover.f i) := fun i ↦ V.map_prop i
  refine isEffective_of_forall_isEffective_of_hom Φ hV (fun D' ↦ ?_) D
  exact isEffective_of_affine_flat V.cover.toPreZeroHypercover
    (Set.eq_univ_iff_forall.mpr fun x ↦ Set.mem_iUnion.mpr ⟨V.idx x, V.covers x⟩) hV D'

/-- Every quasi-coherent descent datum for an fpqc covering family of a scheme is effective. -/
@[stacks 023T "effectivity", stacks 03O8 "effectivity", sga "1 VIII 1.1" "effectivity",
  sga "4½ Arcata 1.4" "fpqc qcoh case"]
theorem isEffective_fpqcPrecoverage {S : Scheme.{u}} (𝒰 : PreZeroHypercover.{v} S)
    (h𝒰 : 𝒰.presieve₀ ∈ Scheme.fpqcPrecoverage.{u} S) (D : QuasicoherentDescentData 𝒰.f) :
    D.IsEffective :=
  isEffective_of_pullback₁ (𝒲 := S.affineCover.toPreZeroHypercover) h𝒰 D
    (mem_fpqcPrecoverage_openCover _) (DCAG.Descent.isEffective_openCover _) fun _ ↦
      isEffective_fpqcPrecoverage_spec _ (mem_fpqcPrecoverage_pullback₁ 𝒰 h𝒰 _)

/-! ### Full faithfulness -/

/-- The canonical descent functor on quasi-coherent modules is fully faithful for every fpqc
covering family of a scheme. -/
@[ega "IV 4.8.3" "more general", sga "1 VIII 1.2"]
theorem nonempty_fullyFaithful_canonicalDescentFunctor_of_mem_fpqcPrecoverage
    {S : Scheme.{u}} (𝒰 : PreZeroHypercover.{v} S)
    (h𝒰 : 𝒰.presieve₀ ∈ Scheme.fpqcPrecoverage.{u} S) :
    Nonempty (canonicalDescentFunctor 𝒰.f).FullyFaithful :=
  DCAG.Descent.nonempty_fullyFaithful_canonicalDescentFunctor_of_bijective fun M N hM hN ↦
    bijective_toDescentData_map_of_mem_fpqcPrecoverage 𝒰 h𝒰 M N hM hN

end QuasicoherentDescentData

end AlgebraicGeometry

end
