/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/DomainBaseDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Smooth.SmoothLocusAffine
public import SchemeTheory.MoreOnMorphisms.GenericFibre.FunctionFieldEssFiniteType
public import SchemeTheory.MoreOnMorphisms.GenericFibre.GeometricallyReducedOfTensor
public import SchemeTheory.MoreOnMorphisms.GenericFibre.IntegralModel
public import SchemeTheory.MoreOnMorphisms.GenericFibre.ModelAssembly
public import SchemeTheory.MoreOnMorphisms.GenericFibre.MonicModelOverField
public import SchemeTheory.MoreOnMorphisms.GenericFibre.SpecModel
public import SchemeTheory.MoreOnMorphisms.PolynomialIrreducibility

/-!
# Geometrically irreducible fibres over the spectrum of a domain

Let `X` be an integral scheme of finite type over the spectrum of a domain `R` whose generic fibre
is geometrically irreducible and whose function field stays a domain after base change to an
algebraic closure of the fraction field of `R`. A hypersurface over `R` with this function field has
geometrically irreducible fibres over a principal open, and comparison with `X` gives geometrically
irreducible fibres of `X` over a nonempty open subscheme.

## Main results

* `AlgebraicGeometry.exists_open_geometricallyIrreducible_of_isDomain_tensor`

## References

* [Stacks Project, Lemma 37.27.5 (Tag 0559)](https://stacks.math.columbia.edu/tag/0559)
-/

@[expose] public section

open CategoryTheory

open scoped TensorProduct

universe u

namespace AlgebraicGeometry

/-- Let `R` be a domain and let `f : X ⟶ Spec R` be a finite type morphism with `X` integral, whose
generic point lies over the generic point of `Spec R` and whose fibre there is geometrically
irreducible. If the residue field of `X` at its generic point stays a domain after base change to an
algebraic closure of the residue field of `Spec R` at its generic point, then `X` has geometrically
irreducible fibres over a nonempty open subscheme of `Spec R`. -/
theorem exists_open_geometricallyIrreducible_of_isDomain_tensor (R : CommRingCat.{u}) [IsDomain R]
    {X : Scheme.{u}} (f : X ⟶ Spec R) [IsIntegral X] [LocallyOfFiniteType f] [QuasiCompact f]
    (hgen : f (genericPoint X) = genericPoint (Spec R))
    (hgi : GeometricallyIrreducible (f.fiberToSpecResidueField (genericPoint (Spec R))))
    (hdom : letI := residueFieldAlgebraOfEq f hgen
      IsDomain (X.residueField (genericPoint X) ⊗[(Spec R).residueField (genericPoint (Spec R))]
        AlgebraicClosure ((Spec R).residueField (genericPoint (Spec R))))) :
    ∃ V : (Spec R).Opens, Nonempty V ∧ GeometricallyIrreducible (f ∣_ V) := by
  let K := (Spec R).residueField (genericPoint (Spec R))
  let L := X.residueField (genericPoint X)
  let : Algebra R K := specResidueFieldAlgebra R (genericPoint (Spec R))
  let : Algebra K L := residueFieldAlgebraOfEq f hgen
  have : IsFractionRing R K := isFractionRing_specResidueField_genericPoint R
  have : Algebra.EssFiniteType K L := essFiniteType_specResidueField_residueField R f hgen
  have : Algebra.IsGeometricallyReduced K L :=
    Algebra.isGeometricallyReduced_of_isDomain_tensor_isAlgClosure K L (AlgebraicClosure K) hdom
  obtain ⟨n, v, P, hv, hmonic, hker, hirr, -⟩ :=
    Algebra.exists_monic_mvPolynomial_model_of_isDomain_tensor R K L (AlgebraicClosure K) hdom
  obtain ⟨ψ, hψ, hψR, -, hfrac⟩ :=
    MvPolynomial.exists_quotient_injective_isFractionRing_of_monic v hv hmonic hker
  obtain ⟨a, ha, haP⟩ :=
    MvPolynomial.exists_away_irreducible_map R K (AlgebraicClosure K) (Fin (n + 1)) P hirr
  let S : CommRingCat.{u} := .of (MvPolynomial (Fin (n + 1)) R ⧸ Ideal.span {P})
  let φ : R ⟶ S := CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin (n + 1)) R ⧸ Ideal.span {P}))
  let : Algebra S L := ψ.toAlgebra
  have : IsDomain S := hψ.isDomain ψ
  have hφ : Function.Injective φ.hom := fun x y h ↦ IsFractionRing.injective R K <|
    (algebraMap K L).injective ((hψR x).symm.trans ((congrArg ψ h).trans (hψR y)))
  have : LocallyOfFiniteType (Spec.map φ) :=
    locallyOfFiniteType_specMap (R := R) (A := MvPolynomial (Fin (n + 1)) R ⧸ Ideal.span {P})
  let W : (Spec R).Opens := PrimeSpectrum.basicOpen a
  refine exists_open_geometricallyIrreducible_of_specModel φ hφ f hgen hfrac ?_ hgi (W := W)
    (genericPoint_mem_basicOpen R ha) fun y hy ↦
      geometricallyIrreducible_fiber_specMap_mvPolynomialQuotient P (fun κ _ θ hθ ↦ ?_) hy
  · rw [← algebraMap_comp_residueFieldMapOfEq R f hgen]
    exact CommRingCat.hom_ext (RingHom.ext hψR)
  · have h := haP κ (IsLocalization.Away.lift a (isUnit_iff_ne_zero.2 hθ))
    rwa [IsLocalization.Away.lift_comp] at h

end AlgebraicGeometry
