/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjModelStructureMap/CoefficientBaseChangeCartesian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Subobject
public import Mathlib.RingTheory.MvPolynomial
public import Preliminaries.ModulesOnSites.OverFunctorExact
public import Preliminaries.ModulesOnSites.Presheaf.WellPowered
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorCoherence
public import Preliminaries.SheavesOfModules.Cohomology.GlobalGeneration.Stalks
public import Preliminaries.SheavesOfModules.PicardBaseChange.InversePairing
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.Abelian
public import Preliminaries.Topology.Dimension.Codimension
public import SchemeTheory.ChowHomologyAndChernClasses.ComponentMultiplicity
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.Invertible
public import SchemeTheory.CohomologyOfSchemes.ClosedImmersionEuler.Basic
public import SchemeTheory.CohomologyOfSchemes.Coherent.Depth
public import SchemeTheory.CohomologyOfSchemes.CoherentSubquotients.Basic
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessDevissage.Basic
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import SchemeTheory.CohomologyOfSchemes.GlobalGeneration.ZeroDimensionalSupport
public import SchemeTheory.CohomologyOfSchemes.ProjModelStructureMap.Basic
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import SchemeTheory.ConstructionsOfSchemes.Blowup.ProjBaseChangeGlobal
public import SchemeTheory.ConstructionsOfSchemes.FiniteLocallyFree.Rank
public import SchemeTheory.ConstructionsOfSchemes.ProjModelStructureMap.BaseChange
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjSituation.MapBaseChange
public import SchemeTheory.Divisors.AssociatedPointsMono.Basic
public import SchemeTheory.Divisors.CoherentSubquotients.NowhereDense
public import SchemeTheory.Divisors.EmbeddedPoints.SupportStalk
public import SchemeTheory.Divisors.Meromorphic.SectionTransport
public import SchemeTheory.Divisors.MeromorphicSectionsConstant
public import SchemeTheory.Divisors.RegularSectionExistence
public import SchemeTheory.Divisors.SchemeTheoreticSupport.Basic
public import SchemeTheory.Divisors.TwistedSheaf.DifferenceSequences
public import SchemeTheory.Divisors.TwistedSheaf.PushforwardTwist
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Relative
public import SchemeTheory.LimitsOfSchemes.EventualMapEq
public import SchemeTheory.LimitsOfSchemes.ExtendScalarsCancel
public import SchemeTheory.LimitsOfSchemes.HomGlue
public import SchemeTheory.MorphismsOfSchemes.Proper.Projective
public import SchemeTheory.MorphismsOfSchemes.Scheme.QuasiCoherent.LargestSubsheaf
public import SchemeTheory.PropertiesOfSchemes.AmpleTransport.Basic
public import SchemeTheory.PropertiesOfSchemes.CardinalGeneratedSmall
public import SchemeTheory.PropertiesOfSchemes.Dimension
public import SchemeTheory.PropertiesOfSchemes.SubobjectSubmodule
public import SchemeTheory.Varieties.CurveTensorEulerUnit.Symmetry
public import SchemeTheory.Varieties.EulerCharDirectSum.Basic
public import SchemeTheory.Varieties.TwistedSheaf.ZeroDimensionalTensor

/-!
# Base change of `Proj R[T₀, …, Tₙ]` in the coefficient ring

For a ring homomorphism `f : R →+* S` the square of `Proj S[T₀, …, Tₙ] ⟶ Proj R[T₀, …, Tₙ]` over
`Spec S ⟶ Spec R` is cartesian, and `Proj R[T₀, …, Tₙ]` is isomorphic to projective `n`-space over
`R`.

## Main definitions

* `DCAG.ProjectiveCohomology.polyBaseChangeGradedHom` and
  `DCAG.ProjectiveCohomology.polyBaseChangeGradedInv`: the graded isomorphism `S ⊗[R] R[T₀, …, Tₙ] ≅
  S[T₀, …, Tₙ]` and its inverse.
* `DCAG.ProjectiveCohomology.projModelIso`: `Proj S[T₀, …, Tₙ]` is isomorphic to projective
  `n`-space `AlgebraicGeometry.projectiveSpaceOverRing`, the base change of the integral model along
  `Spec S ⟶ Spec ℤ`.

## Main results

* `DCAG.ProjectiveCohomology.map_baseChange_homogeneousSubmodule`: Extension of scalars of a
  polynomial algebra maps each homogeneous part onto the part of the same degree.
* `DCAG.ProjectiveCohomology.irrelevant_le_map_of_gradedRightInverse`: For a graded ring
  homomorphism with a graded right inverse, the irrelevant ideal of the target lies in the image of
  that of the source.
* `DCAG.ProjectiveCohomology.isPullback_projModelToSpec`: `Proj S[T₀, …, Tₙ]` is the base change of
  `Proj R[T₀, …, Tₙ]` along `Spec S ⟶ Spec R`, for every ring homomorphism `f : R →+* S` and with no
  further hypothesis.
* `DCAG.ProjectiveCohomology.isPullback_terminal_from_projModel`: The square of
  `DCAG.ProjectiveCohomology.isPullback_projModelToSpec` over the terminal scheme.
* `DCAG.ProjectiveCohomology.projModelIso_hom_structureMorphism` and
  `DCAG.ProjectiveCohomology.projModelIso_hom_toIntegralAtUniverse`: the comparison is a morphism
  over `Spec S`, and it carries `DCAG.ProjectiveCohomology.projModelMap` to the projection to the
  integral model.

## References

* [Stacks Project, Tag 01N2](https://stacks.math.columbia.edu/tag/01N2)
* [Stacks Project, Tag 01NF](https://stacks.math.columbia.edu/tag/01NF)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct
open HomogeneousIdeal HomogeneousLocalization Graded
open DCAG.AlgebraicGeometry.ProjPolyChart (integralCoeffHom)

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace DCAG.ProjectiveCohomology

/-! ### Irrelevant ideals under a graded homomorphism with a graded right inverse -/

section Irrelevant

variable {A B σ τ : Type*} [CommRing A] [CommRing B]
  [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]

/-- For a graded ring homomorphism with a graded right inverse, the irrelevant ideal of the target
lies in the image of that of the source. -/
theorem irrelevant_le_map_of_gradedRightInverse (e : 𝒜 →+*ᵍ ℬ) (e' : ℬ →+*ᵍ 𝒜)
    (h : e.comp e' = GradedRingHom.id ℬ) : ℬ₊ ≤ 𝒜₊.map e := by
  refine (HomogeneousIdeal.irrelevant_le _).2 fun i hi x hx ↦ ?_
  have hex : e (e' x) = x := congrFun (congrArg DFunLike.coe h) x
  exact hex ▸ Ideal.mem_map_of_mem e (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hi (map_mem e' hx))

end Irrelevant

/-! ### The graded isomorphism `S ⊗[R] R[T₀, …, Tₙ] ≅ S[T₀, …, Tₙ]` -/

section Degreewise

variable {σ : Type*} {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- `MvPolynomial.algebraTensorAlgEquiv` sends `1 ⊗ₜ p` to the coefficientwise image of `p`. -/
private theorem algebraTensorAlgEquiv_one_tmul (p : MvPolynomial σ R) :
    MvPolynomial.algebraTensorAlgEquiv R S ((1 : S) ⊗ₜ[R] p) =
      MvPolynomial.map (algebraMap R S) p := by
  rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]

/-- Extension of scalars of a polynomial algebra maps each homogeneous part onto the part of the
same degree. -/
theorem map_baseChange_homogeneousSubmodule (i : ℕ) :
    Submodule.map (MvPolynomial.algebraTensorAlgEquiv R S).toLinearMap
        ((MvPolynomial.homogeneousSubmodule σ R i).baseChange S) =
      MvPolynomial.homogeneousSubmodule σ S i := by
  rw [Submodule.baseChange_eq_span, Submodule.map_span]
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hx
    exact (algebraTensorAlgEquiv_one_tmul (S := S) p).symm ▸ hp.map (algebraMap R S)
  · rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported,
      AddMonoidAlgebra.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨d, hd, rfl⟩
    refine Submodule.subset_span ⟨TensorProduct.tmul R 1 (MvPolynomial.monomial d (1 : R)), ?_, ?_⟩
    · exact Submodule.mem_map.mpr
        ⟨MvPolynomial.monomial d 1, MvPolynomial.isHomogeneous_monomial 1 hd, rfl⟩
    · refine (algebraTensorAlgEquiv_one_tmul (S := S) _).trans ?_
      exact (MvPolynomial.map_monomial ..).trans (congrArg _ (map_one _))

end Degreewise

section GradedTransport

variable (σ : Type) (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

/-- The homomorphism of graded rings from `S ⊗[R] R[T₀, …, Tₙ]` to `S[T₀, …, Tₙ]`. -/
def polyBaseChangeGradedHom :
    (fun i ↦ (MvPolynomial.homogeneousSubmodule σ R i).baseChange S) →+*ᵍ
      MvPolynomial.homogeneousSubmodule σ S where
  __ := (MvPolynomial.algebraTensorAlgEquiv R S).toRingHom
  map_mem {i x} hx := by
    have h : (MvPolynomial.algebraTensorAlgEquiv R S).toLinearMap x ∈
        Submodule.map (MvPolynomial.algebraTensorAlgEquiv R S).toLinearMap
          ((MvPolynomial.homogeneousSubmodule σ R i).baseChange S) :=
      Submodule.mem_map_of_mem hx
    rwa [map_baseChange_homogeneousSubmodule] at h

/-- The inverse of `DCAG.ProjectiveCohomology.polyBaseChangeGradedHom`, carried by the inverse
of `MvPolynomial.algebraTensorAlgEquiv`. -/
def polyBaseChangeGradedInv :
    MvPolynomial.homogeneousSubmodule σ S →+*ᵍ
      fun i ↦ (MvPolynomial.homogeneousSubmodule σ R i).baseChange S where
  __ := (MvPolynomial.algebraTensorAlgEquiv R S).symm.toRingHom
  map_mem {i x} hx := by
    rw [← map_baseChange_homogeneousSubmodule (σ := σ) (R := R) (S := S) i] at hx
    obtain ⟨y, hy, hxy⟩ := Submodule.mem_map.mp hx
    have hsymm : (MvPolynomial.algebraTensorAlgEquiv R S).symm x = y :=
      hxy ▸ (MvPolynomial.algebraTensorAlgEquiv R S).symm_apply_apply y
    exact hsymm ▸ hy

/-- `DCAG.ProjectiveCohomology.polyBaseChangeGradedHom` agrees with
`MvPolynomial.algebraTensorAlgEquiv` on every element. -/
@[simp]
theorem polyBaseChangeGradedHom_apply (x : S ⊗[R] MvPolynomial σ R) :
    polyBaseChangeGradedHom σ R S x = MvPolynomial.algebraTensorAlgEquiv R S x := rfl

/-- `DCAG.ProjectiveCohomology.polyBaseChangeGradedInv` agrees with the inverse of
`MvPolynomial.algebraTensorAlgEquiv` on every element. -/
@[simp]
theorem polyBaseChangeGradedInv_apply (x : MvPolynomial σ S) :
    polyBaseChangeGradedInv σ R S x = (MvPolynomial.algebraTensorAlgEquiv R S).symm x := rfl

/-- `polyBaseChangeGradedInv` is a left inverse of `polyBaseChangeGradedHom` as graded ring
homomorphisms. -/
theorem polyBaseChangeGradedInv_comp_hom :
    (polyBaseChangeGradedInv σ R S).comp (polyBaseChangeGradedHom σ R S) =
      GradedRingHom.id (fun i ↦ (MvPolynomial.homogeneousSubmodule σ R i).baseChange S) :=
  GradedRingHom.ext fun x ↦ (MvPolynomial.algebraTensorAlgEquiv R S).symm_apply_apply x

/-- `polyBaseChangeGradedInv` is a right inverse of `polyBaseChangeGradedHom` as graded ring
homomorphisms. -/
theorem polyBaseChangeGradedHom_comp_inv :
    (polyBaseChangeGradedHom σ R S).comp (polyBaseChangeGradedInv σ R S) =
      GradedRingHom.id (MvPolynomial.homogeneousSubmodule σ S) :=
  GradedRingHom.ext fun x ↦ (MvPolynomial.algebraTensorAlgEquiv R S).apply_symm_apply x

/-- The containment of irrelevant ideals for
`DCAG.ProjectiveCohomology.polyBaseChangeGradedHom`. -/
theorem irrelevant_le_map_polyBaseChangeGradedHom :
    (MvPolynomial.homogeneousSubmodule σ S)₊ ≤
      (fun i ↦ (MvPolynomial.homogeneousSubmodule σ R i).baseChange S)₊.map
        (polyBaseChangeGradedHom σ R S) :=
  irrelevant_le_map_of_gradedRightInverse _ _ (polyBaseChangeGradedHom_comp_inv σ R S)

/-- The containment of irrelevant ideals for
`DCAG.ProjectiveCohomology.polyBaseChangeGradedInv`. -/
theorem irrelevant_le_map_polyBaseChangeGradedInv :
    (fun i ↦ (MvPolynomial.homogeneousSubmodule σ R i).baseChange S)₊ ≤
      (MvPolynomial.homogeneousSubmodule σ S)₊.map (polyBaseChangeGradedInv σ R S) :=
  irrelevant_le_map_of_gradedRightInverse _ _ (polyBaseChangeGradedInv_comp_hom σ R S)

/-- `DCAG.ProjectiveCohomology.polyGradedMap` is the inclusion `p ↦ 1 ⊗ₜ p` into the extension of
scalars followed by the isomorphism with `S[T₀, …, Tₙ]`. -/
theorem polyGradedMap_eq_comp_includeRight :
    polyGradedMap σ (algebraMap R S) =
      (polyBaseChangeGradedHom σ R S).comp
        (DCAG.ProjBaseChange.includeRight (MvPolynomial.homogeneousSubmodule σ R) S) :=
  GradedRingHom.ext fun p ↦ by
    exact (algebraTensorAlgEquiv_one_tmul (S := S) p).symm

end GradedTransport

/-! ### The degree-zero identifications -/

section DegreeZero

variable (R S : Type u) [CommRing R] [CommRing S]

/-- The map of `R` to the part of degree zero of the polynomial ring is the structure map. -/
theorem polyDegreeZeroHom_eq_ofHom_algebraMap (n : ℕ) :
    polyDegreeZeroHom R n = CommRingCat.ofHom (algebraMap R ↥(polyGrading R n 0)) :=
  CommRingCat.hom_ext (RingHom.ext fun _ ↦ Subtype.ext rfl)

/-- The isomorphism of the extension of scalars with `S[T₀, …, Tₙ]` sends the scalar `s ⊗ₜ 1` to the
constant polynomial `C s`. -/
theorem ofHom_gradedZeroRingHom_polyBaseChangeGradedHom_comp [Algebra R S] (n : ℕ) :
    CommRingCat.ofHom
        ((polyBaseChangeGradedHom (Fin (n + 1)) R S).gradedZeroRingHom.comp
          (algebraMap S ↥(DCAG.ProjBaseChange.grading
            (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) S 0))) =
      polyDegreeZeroHom S n := by
  refine CommRingCat.hom_ext (RingHom.ext fun s ↦ Subtype.ext ?_)
  change MvPolynomial.algebraTensorAlgEquiv R S
      (TensorProduct.tmul R s (1 : MvPolynomial (Fin (n + 1)) R)) =
    MvPolynomial.C s
  rw [MvPolynomial.algebraTensorAlgEquiv_tmul, map_one, MvPolynomial.smul_eq_C_mul, mul_one]

end DegreeZero

/-! ### The cartesian square, with no hypothesis -/

section Cartesian

variable (R S : Type u) [CommRing R] [CommRing S]

/-- The structure morphism of `Proj R[T₀, …, Tₙ]` factors through the spectrum of the part of degree
zero. -/
theorem toSpecZero_comp_Spec_map_ofHom_algebraMap (n : ℕ) :
    AlgebraicGeometry.Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap R ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R 0))) =
      projModelToSpec R n := by
  rw [projModelToSpec_eq, polyDegreeZeroHom_eq_ofHom_algebraMap]

/-- The structure morphism of `Proj S[T₀, …, Tₙ]` through the graded isomorphism with the extension
of scalars. -/
theorem map_polyBaseChangeGradedHom_comp_toSpecZero [Algebra R S] (n : ℕ) :
    AlgebraicGeometry.Proj.map (polyBaseChangeGradedHom (Fin (n + 1)) R S)
          (irrelevant_le_map_polyBaseChangeGradedHom (Fin (n + 1)) R S) ≫
        AlgebraicGeometry.Proj.toSpecZero (DCAG.ProjBaseChange.grading
            (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) S) ≫
          Spec.map (CommRingCat.ofHom (algebraMap S ↥(DCAG.ProjBaseChange.grading
            (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) S 0))) =
      projModelToSpec S n := by
  rw [AlgebraicGeometry.Proj.map_toSpecZero_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ofHom_gradedZeroRingHom_polyBaseChangeGradedHom_comp, projModelToSpec_eq]

/-- `Proj S[T₀, …, Tₙ]` is the base change of `Proj R[T₀, …, Tₙ]` along `Spec S ⟶ Spec R`, for every
ring homomorphism `f : R →+* S` and with no further hypothesis. -/
theorem isPullback_projModelToSpec (n : ℕ) (f : R →+* S) :
    IsPullback (projModelToSpec S n) (projModelMap n f)
      (Spec.map (CommRingCat.ofHom f)) (projModelToSpec R n) := by
  let _ : Algebra R S := f.toAlgebra
  have H := DCAG.ProjBaseChange.isPullback_map_of_baseChange
    (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) S
    (f := polyGradedMap (Fin (n + 1)) (algebraMap R S))
    (irrelevant_le_map_polyGradedMap (Fin (n + 1)) (algebraMap R S))
    (e := polyBaseChangeGradedHom (Fin (n + 1)) R S)
    (irrelevant_le_map_polyBaseChangeGradedHom (Fin (n + 1)) R S)
    (e' := polyBaseChangeGradedInv (Fin (n + 1)) R S)
    (irrelevant_le_map_polyBaseChangeGradedInv (Fin (n + 1)) R S)
    (polyBaseChangeGradedInv_comp_hom (Fin (n + 1)) R S)
    (polyBaseChangeGradedHom_comp_inv (Fin (n + 1)) R S)
    (polyGradedMap_eq_comp_includeRight (Fin (n + 1)) R S)
  rw [map_polyBaseChangeGradedHom_comp_toSpecZero R S n,
    toSpecZero_comp_Spec_map_ofHom_algebraMap R n] at H
  exact H.flip

end Cartesian

/-! ### The comparison of the two models over an arbitrary coefficient ring -/

section ModelComparison

variable (S : Type u) [CommRing S]

/-- The square of `DCAG.ProjectiveCohomology.isPullback_projModelToSpec` over the terminal scheme.
-/
theorem isPullback_terminal_from_projModel (n : ℕ) :
    IsPullback (projModelToSpec S n) (projModelMap n (integralCoeffHom S))
      (terminal.from (Spec (CommRingCat.of S)))
      (terminal.from (AlgebraicGeometry.projectiveSpaceAtUniverse.{u} n)) :=
  (isPullback_projModelToSpec (ULift.{u} ℤ) S n (integralCoeffHom S)).of_iso
    (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (AlgebraicGeometry.specULiftZIsTerminal.uniqueUpToIso terminalIsTerminal)
    (by simp) (by simp) (terminal.hom_ext _ _) (terminal.hom_ext _ _)

/-- `Proj S[T₀, …, Tₙ]` is isomorphic to projective `n`-space
`AlgebraicGeometry.projectiveSpaceOverRing`, the base change of the integral model along `Spec S ⟶
Spec ℤ`. -/
def projModelIso (n : ℕ) :
    AlgebraicGeometry.Proj (polyGrading S n) ≅
      AlgebraicGeometry.projectiveSpaceOverRing n (CommRingCat.of S) :=
  (isPullback_terminal_from_projModel S n).isoPullback

/-- The isomorphism of the two models is one over `Spec S`. -/
@[reassoc]
theorem projModelIso_hom_structureMorphism (n : ℕ) :
    (projModelIso S n).hom ≫
        pullback.fst (terminal.from (Spec (CommRingCat.of S)))
          (terminal.from (AlgebraicGeometry.projectiveSpaceAtUniverse.{u} n)) =
      projModelToSpec S n :=
  (isPullback_terminal_from_projModel S n).isoPullback_hom_fst

/-- The comparison sends `DCAG.ProjectiveCohomology.projModelMap` to the projection to the integral
model. -/
@[reassoc]
theorem projModelIso_hom_toIntegralAtUniverse (n : ℕ) :
    (projModelIso S n).hom ≫
        AlgebraicGeometry.projectiveSpaceOver.toIntegralAtUniverse n (Spec (CommRingCat.of S)) =
      projModelMap n (integralCoeffHom S) :=
  (isPullback_terminal_from_projModel S n).isoPullback_hom_snd

end ModelComparison

end DCAG.ProjectiveCohomology
