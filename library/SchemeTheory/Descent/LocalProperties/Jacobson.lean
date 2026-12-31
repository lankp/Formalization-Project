/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/LocalProperties/Jacobson.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.CommutativeAlgebra.FinitePresentation.ColimitsII.QuasiFiniteFactorization
public import Preliminaries.CommutativeAlgebra.Jacobson.Constructions
public import SchemeTheory.Descent.LocalProperties.Criterion

/-!
# Being Jacobson is local in the fppf topology

## Main results

* `AlgebraicGeometry.isJacobsonRing_of_faithfullyFlat_quasiFinite`: a ring with a faithfully flat,
  quasi-finite algebra that is Jacobson is Jacobson.
* `AlgebraicGeometry.jacobsonSpace_isLocal_fppf`: being Jacobson is local in the fppf topology.

## References

* [Stacks Project, Tag 0368](https://stacks.math.columbia.edu/tag/0368)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- If `p` is the only prime over `p` that does not contain `f`, then all primes over `q`, a prime
lying over `p`, that do not contain the image of `f` lie over `p`. -/
private theorem vCapD_subset_preimage {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (p : PrimeSpectrum A) (q : PrimeSpectrum B) {f : A}
    (hq : Ideal.comap (algebraMap A B) q.asIdeal = p.asIdeal) (hp : closureInterBasicOpen p f = {p})
      :
    closureInterBasicOpen q (algebraMap A B f) ⊆ PrimeSpectrum.comap (algebraMap A B) ⁻¹' {p} := by
  intro r hr
  have hrp : PrimeSpectrum.comap (algebraMap A B) r ∈ closureInterBasicOpen p f :=
    ⟨hq ▸ Ideal.comap_mono hr.1, hr.2⟩
  rwa [hp] at hrp

/-- The Jacobson property of rings descends along a
faithfully flat quasi-finite algebra. -/
theorem isJacobsonRing_of_faithfullyFlat_quasiFinite {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [Module.FaithfullyFlat A B] [Algebra.QuasiFinite A B]
    (hB : IsJacobsonRing B) : IsJacobsonRing A := by
  classical
  by_contra hA
  obtain ⟨p, f, hp, hf, hsingleton, -⟩ :=
    exists_isField_localization_of_not_isJacobsonRing hA
  obtain ⟨m, hm, hpm⟩ := p.asIdeal.exists_le_maximal p.isPrime.ne_top
  have : p.asIdeal.IsPrime := p.isPrime
  have : m.IsPrime := hm.isPrime
  obtain ⟨m', hm'⟩ :=
    PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := A) (B := B) ⟨m, hm.isPrime⟩
  have hm'ideal : Ideal.comap (algebraMap A B) m'.asIdeal = m :=
    congrArg PrimeSpectrum.asIdeal hm'
  have : m'.asIdeal.LiesOver m := ⟨hm'ideal.symm⟩
  obtain ⟨q, hqm, hqprime, hqover⟩ :=
    Ideal.exists_ideal_le_liesOver_of_le (p := p.asIdeal) m'.asIdeal hpm
  have hqcontract : Ideal.comap (algebraMap A B) q = p.asIdeal := hqover.over.symm
  let q' : PrimeSpectrum B := ⟨q, hqprime⟩
  have hqnotmax : ¬ q'.asIdeal.IsMaximal := by
    intro hqmax
    have hqeq : q = m'.asIdeal := hqmax.eq_of_le m'.isPrime.ne_top hqm
    have hpeq : p.asIdeal = m := by rw [← hqcontract, hqeq, hm'ideal]
    exact hp (hpeq ▸ hm)
  have hfB : algebraMap A B f ∉ q := by rwa [← hqcontract, Ideal.mem_comap] at hf
  exact (Algebra.QuasiFinite.finite_comap_preimage_singleton (R := A) (S := B) p).not_infinite
    ((infinite_closureInterBasicOpen hB q' (algebraMap A B f) hqnotmax hfB).mono
      (vCapD_subset_preimage p q' hqcontract hsingleton))

private instance jacobsonSpace_isClosedUnderIsomorphisms :
    ObjectProperty.IsClosedUnderIsomorphisms (fun X : Scheme.{u} ↦ JacobsonSpace X) where
  of_iso {X _Y} e hX :=
    have : JacobsonSpace X := hX
    JacobsonSpace.of_isClosedEmbedding (Scheme.homeoOfIso e.symm).isClosedEmbedding

private instance jacobsonSpace_isLocal_zariski :
    ObjectProperty.IsLocal (fun X : Scheme.{u} ↦ JacobsonSpace X)
      Scheme.zariskiPrecoverage :=
  isLocal_zariskiPrecoverage_of_openCover _
    (fun {X} U hX ↦
      have : JacobsonSpace X := hX
      JacobsonSpace.of_isOpenEmbedding (X := U.toScheme) U.ι.isOpenEmbedding)
    fun _ hU h ↦ (TopologicalSpace.IsOpenCover.jacobsonSpace_iff hU).mpr h

/-- The ring of global sections of an affine Jacobson scheme is a Jacobson ring. -/
private theorem isJacobsonRing_of_jacobsonSpace {X : Scheme.{u}} [IsAffine X]
    (hX : JacobsonSpace X) : IsJacobsonRing Γ(X, ⊤) :=
  have : JacobsonSpace X := hX
  PrimeSpectrum.isJacobsonRing_iff_jacobsonSpace.mpr
    (JacobsonSpace.of_isClosedEmbedding X.isoSpec.hom.homeomorph.symm.isClosedEmbedding)

/-- An affine scheme whose ring of global sections is Jacobson is Jacobson. -/
private theorem jacobsonSpace_of_isJacobsonRing {X : Scheme.{u}} [IsAffine X]
    (hX : IsJacobsonRing Γ(X, ⊤)) : JacobsonSpace X :=
  have : JacobsonSpace (PrimeSpectrum Γ(X, ⊤)) :=
    PrimeSpectrum.isJacobsonRing_iff_jacobsonSpace.mp hX
  JacobsonSpace.of_isClosedEmbedding X.isoSpec.hom.homeomorph.isClosedEmbedding

/-- Being Jacobson is local for fppf coverings of schemes. -/
@[stacks 0368]
instance jacobsonSpace_isLocal_fppf :
    ObjectProperty.IsLocal (fun X : Scheme.{u} ↦ JacobsonSpace X)
      Scheme.fppfPrecoverage := by
  refine isLocal_fppfPrecoverage_of_affine (fun X : Scheme.{u} ↦ JacobsonSpace X) ?_ ?_
  · intro X S _ _ f _ hfp hSjac
    have : JacobsonSpace S := hSjac
    have : LocallyOfFinitePresentation f := hfp.locallyOfFinitePresentation
    exact LocallyOfFiniteType.jacobsonSpace f
  · intro X S hX hS f hflat hfp hsurj hXjac
    have : IsAffine X := hX
    have : IsAffine S := hS
    let : Algebra Γ(S, ⊤) Γ(X, ⊤) := f.appTop.hom.toAlgebra
    have : LocallyOfFinitePresentation f := hfp.locallyOfFinitePresentation
    have : Module.FaithfullyFlat Γ(S, ⊤) Γ(X, ⊤) :=
      RingHom.faithfullyFlat_algebraMap_iff.mp <| by
        simpa [RingHom.algebraMap_toAlgebra] using
          (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine f).mp ⟨hflat, hsurj⟩
    have : Algebra.FinitePresentation Γ(S, ⊤) Γ(X, ⊤) :=
      RingHom.finitePresentation_algebraMap.mp
        (by simpa [RingHom.algebraMap_toAlgebra] using f.finitePresentation_appTop)
    obtain ⟨B', _, _, _, _, _, _, _⟩ :=
      Algebra.exists_quasiFinite_faithfullyFlat_finitePresentation
        (R := Γ(S, ⊤)) (S := Γ(X, ⊤))
    have : IsJacobsonRing Γ(X, ⊤) := isJacobsonRing_of_jacobsonSpace hXjac
    have : Algebra.FiniteType Γ(X, ⊤) B' :=
      Algebra.FiniteType.of_restrictScalars_finiteType Γ(S, ⊤) Γ(X, ⊤) B'
    exact jacobsonSpace_of_isJacobsonRing <| isJacobsonRing_of_faithfullyFlat_quasiFinite
      (A := Γ(S, ⊤)) (B := B') (isJacobsonRing_of_finiteType (A := Γ(X, ⊤)))

end AlgebraicGeometry
