/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Defs/Dimension/Formula.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Preliminaries.CommutativeAlgebra.Spectrum.Prime.LocalDimension
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Topology.Dimension.Krull
public import SchemeTheory.Varieties.Defs.Dimension.NonemptyOpen
public import SchemeTheory.Varieties.Defs.Dimension.ResidueField

/-!
# The dimension formula for a scheme locally of finite type over a field

Let `X` be a scheme locally of finite type over a field `k`. The dimension of `X` at a point `x` is
the sum of the transcendence degree over `k` of the residue field at `x` and of the Krull dimension
of the local ring at `x`.

## Main results

* `AlgebraicGeometry.topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk`: the dimension formula at a
  point of a scheme locally of finite type over a field.

## References

* [Stacks Project, Tag 0A21](https://stacks.math.columbia.edu/tag/0A21)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- Let `R` be a `k`-algebra. The residue field of the scheme `Spec R` at `y` has the transcendence
degree over `k` of the residue field of the prime ideal `y`. -/
private lemma trdeg_residueField_Spec {k : Type u} [Field k] {R : CommRingCat.{u}} (φ : .of k ⟶ R)
    (g : Spec R ⟶ Spec (.of k)) (hg : g = Spec.map φ) (y : PrimeSpectrum R) :
    letI : Algebra k R := φ.hom.toAlgebra
    letI : Algebra k ((Spec R).residueField y) := ((Scheme.ΓSpecIso (.of k)).inv ≫
      g.appTop ≫ (Spec R).Γevaluation y).hom.toAlgebra
    Algebra.trdeg k ((Spec R).residueField y) = Algebra.trdeg k y.asIdeal.ResidueField := by
  subst hg
  let _ : Algebra k R := φ.hom.toAlgebra
  let _ : Algebra k ((Spec R).residueField y) := ((Scheme.ΓSpecIso (.of k)).inv ≫
    (Spec.map φ).appTop ≫ (Spec R).Γevaluation y).hom.toAlgebra
  have h : φ ≫ CommRingCat.ofHom (algebraMap R y.asIdeal.ResidueField) ≫
      (Scheme.Spec.residueFieldIso R y).inv = (Scheme.ΓSpecIso (.of k)).inv ≫
        (Spec.map φ).appTop ≫ (Spec R).Γevaluation y := by
    refine (congrArg (φ ≫ ·) (Scheme.Spec.algebraMap_residueFieldIso_inv R y)).trans ?_
    exact Scheme.ΓSpecIso_inv_naturality_assoc φ _
  exact (AlgEquiv.ofRingEquiv (R := k)
    (f := (Scheme.Spec.residueFieldIso R y).commRingCatIsoToRingEquiv.symm)
    fun a ↦ congr($h a)).trdeg_eq.symm

/-- **Stacks Project, Tag 0A21.** The dimension at a point of a scheme locally of finite type
over a field is the transcendence degree of its residue field plus the dimension of its local
ring. -/
@[stacks 0A21 "dimension_formula",
  ega "IV 13.3.4" "special case",
  ega "IV 17.15.8",
  ega "IV 5.2.3",
  sga "1 II 5.8" "partial",
  sga "1 II 5.9" "n = trdeg_k κ(x) + p"]
theorem topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk
    (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    (x : X) :
    letI : Algebra k (X.residueField x) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation x).hom.toAlgebra
    topologicalKrullDimAt X x =
      (Cardinal.toENat (Algebra.trdeg k (X.residueField x)) : WithBot ℕ∞) +
        ringKrullDim (X.presheaf.stalk x) := by
  obtain ⟨R, φ, i, y, _, hφ, hi, rfl⟩ := exists_isOpenImmersion_Spec_finiteType f x
  let _ : Algebra k R := φ.hom.toAlgebra
  have : Algebra.FiniteType k R := hφ
  let p : PrimeSpectrum R := y
  have hstalk : ringKrullDim (X.presheaf.stalk (i y)) = p.asIdeal.height := by
    rw [ringKrullDim_stalk_eq_coheight, coheight_eq_of_isOpenImmersion]
    exact congrArg _ (idealHeight_eq_coheight R p).symm
  have hdim : topologicalKrullDimAt X (i y) =
      ((p.asIdeal.height + Cardinal.toENat (Algebra.trdeg k p.asIdeal.ResidueField) : ℕ∞) :
        WithBot ℕ∞) :=
    (i.isOpenEmbedding.topologicalKrullDimAt_eq y).trans
      (PrimeSpectrum.topologicalKrullDimAt_eq_height_add_trdeg_residueField k p)
  rw [hdim, hstalk, trdeg_residueField_of_surjectiveOnStalks k f i y,
    trdeg_residueField_Spec φ (i ≫ f) hi p, add_comm, WithBot.coe_add]

end AlgebraicGeometry

end
