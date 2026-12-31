/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/EtaleNeighbourhood/ResidueField.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Preliminaries.CommutativeAlgebra.Etale.ResidueFieldExtension
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MoreOnMorphisms.Flatness.EtaleNeighborhood
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Affine.ResidueField
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Residue fields of étale neighbourhoods

## Main results

* `AlgebraicGeometry.exists_etaleNeighborhood_residueField_algEquiv`: a finite separable extension
  of the residue field at `s` is the residue field of an étale neighbourhood of `s`.
* `AlgebraicGeometry.exists_etaleNeighborhood_residueField_algEquiv_and_isAffine`: the neighbourhood
  can be chosen affine.

## References

* [Stacks Project, Tag 02LF](02LF)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u v

namespace AlgebraicGeometry

/-- For a chart `i : Spec R ⟶ S` and `f : R ⟶ T`, the map on residue fields of `Spec T ⟶ Spec R ⟶ S`
is that of `i` followed by the map on residue fields of primes given by `f`. -/
private lemma residueFieldMap_specMap_comp {S : Scheme.{u}} {s : S}
    (R : CommRingCat.{u}) (i : Spec R ⟶ S) (y : Spec R) (hy : i y = s)
    (T : CommRingCat.{u}) (f : R ⟶ T) (z : Spec T) (hz : Spec.map f z = y) :
    ((S.residueFieldCongr hy).inv ≫
      (i.residueFieldMap y) ≫
      (Scheme.Spec.residueFieldIso R y).hom ≫
      CommRingCat.ofHom (Ideal.ResidueField.map y.asIdeal z.asIdeal f.hom
        (by rw [← hz]; rfl))).hom =
      ((S.residueFieldCongr (by simpa [hz] using hy)).inv ≫
        ((Spec.map f ≫ i).residueFieldMap z) ≫
        (Scheme.Spec.residueFieldIso T z).hom).hom := by
  subst y
  rw [← specResidueFieldMap_bridge f z]
  simp only [CommRingCat.ofHom_hom, Scheme.residueFieldMap_comp, Iso.hom_inv_id_assoc]
  exact congrArg (fun k ↦ ((S.residueFieldCongr hy).inv ≫ k).hom) (Category.assoc _ _ _).symm

/-- Let `K ≃ κ(p)` and let `k` be a finite separable extension of `K`.  Then there are an étale
`R`-algebra `T` and a prime `q` of `T` over `p` with `κ(q) ≃ k` over `K`. -/
private lemma exists_etale_residueField_ringEquiv {R : Type u} [CommRing R] (p : Ideal R)
    [p.IsPrime] {K : Type u} {k : Type v} [Field K] [Field k] [Algebra K k] [Module.Finite K k]
    [Algebra.IsSeparable K k] (h : K ≃+* p.ResidueField) :
    ∃ (T : Type u) (_ : CommRing T) (_ : Algebra R T) (_ : Algebra.Etale R T) (q : Ideal T)
      (_ : q.IsPrime) (_ : q.LiesOver p) (e : q.ResidueField ≃+* k),
      ∀ a, e (Ideal.ResidueField.map p q (algebraMap R T) (q.over_def p) (h a)) =
        algebraMap K k a := by
  let : Algebra p.ResidueField k := ((algebraMap K k).comp h.symm.toRingHom).toAlgebra
  have hk (a : K) : algebraMap p.ResidueField k (h a) = algebraMap K k a :=
    congrArg (algebraMap K k) (h.symm_apply_apply a)
  have : Module.Finite p.ResidueField k :=
    Module.Finite.of_equiv_equiv h (RingEquiv.refl k) (RingHom.ext hk)
  have : Algebra.IsSeparable p.ResidueField k :=
    Algebra.IsSeparable.of_equiv_equiv h (RingEquiv.refl k) (RingHom.ext hk)
  obtain ⟨T, _, _, _, q, _, _, e, he⟩ := Algebra.exists_etale_liesOver_residueFieldRingEquiv p k
  exact ⟨T, _, _, ‹_›, q, ‹_›, ‹_›, e, fun a ↦ (RingHom.congr_fun he (h a)).trans (hk a)⟩

/-- A finite separable extension of `κ(s)` is the residue field at the distinguished point of an
affine étale neighbourhood of `s`.  See also [EGA IV, 18.8.6], [SGA 2, XIV 3.4]. -/
theorem exists_etaleNeighborhood_residueField_algEquiv_and_isAffine
    (S : Scheme.{u}) (s : S) (k : Type v) [Field k]
    [Algebra (S.residueField s) k]
    [Module.Finite (S.residueField s) k]
    [Algebra.IsSeparable (S.residueField s) k] :
    ∃ U : EtaleNeighborhood S s,
      letI := U.residueFieldMap.hom.toAlgebra
      Nonempty (U.scheme.residueField U.point ≃ₐ[S.residueField s] k) ∧ IsAffine U.scheme := by
  obtain ⟨R, i, _, y, hy⟩ := S.exists_Spec_apply_eq s
  obtain ⟨T, _, _, _, q, _, _, e, he⟩ := exists_etale_residueField_ringEquiv (k := k) y.asIdeal
    ((S.residueFieldCongr hy).symm ≪≫ asIso (i.residueFieldMap y) ≪≫
      Scheme.Spec.residueFieldIso R y).commRingCatIsoToRingEquiv
  let f : R ⟶ CommRingCat.of T := CommRingCat.ofHom (algebraMap R T)
  let z : Spec (CommRingCat.of T) := ⟨q, inferInstance⟩
  have hz : Spec.map f z = y := PrimeSpectrum.ext (q.over_def y.asIdeal).symm
  have : Etale (Spec.map f) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
  let U : EtaleNeighborhood S s :=
    { scheme := Spec (CommRingCat.of T)
      point := z
      toBase := Spec.map f ≫ i
      map_point := by simpa [hz] using hy }
  let := U.residueFieldMap.hom.toAlgebra
  exact ⟨U, ⟨AlgEquiv.ofRingEquiv (f :=
    (Scheme.Spec.residueFieldIso (CommRingCat.of T) z).commRingCatIsoToRingEquiv.trans e) fun a ↦
      (congrArg e (RingHom.congr_fun
        (residueFieldMap_specMap_comp R i y hy (CommRingCat.of T) f z hz) a)).symm.trans (he a)⟩,
    inferInstance⟩

/-- A finite separable extension of `κ(s)` is the residue field at the distinguished point of an
étale neighbourhood of `s`.  See also [EGA IV, 18.8.6]. -/
@[stacks 02LF, sga "2 XIV 3.4"]
theorem exists_etaleNeighborhood_residueField_algEquiv
    (S : Scheme.{u}) (s : S) (k : Type v) [Field k]
    [Algebra (S.residueField s) k]
    [Module.Finite (S.residueField s) k]
    [Algebra.IsSeparable (S.residueField s) k] :
    ∃ U : EtaleNeighborhood S s,
      letI := U.residueFieldMap.hom.toAlgebra
      Nonempty (U.scheme.residueField U.point ≃ₐ[S.residueField s] k) := by
  obtain ⟨U, hU, -⟩ := exists_etaleNeighborhood_residueField_algEquiv_and_isAffine S s k
  exact ⟨U, hU⟩

end AlgebraicGeometry
