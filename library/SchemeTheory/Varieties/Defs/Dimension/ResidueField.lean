/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Defs/Dimension/ResidueField.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.Ideal.Height
public import SchemeTheory.Varieties.Defs.Dimension.NoetherianFibre

/-!
# Residue fields of a scheme over a field

Let `f : X ⟶ Spec k` be a scheme over a field. The residue field `κ(x)` at a point `x` is a
`k`-algebra by the composite of `k ⟶ Γ(X, ⊤)` with the evaluation at `x`. If `f` is locally of
finite type, then `κ(x)` is a finitely generated extension of `k`.

## Main results

* `AlgebraicGeometry.residueField_isScalarTower`: the `k`-algebra structure on `κ(x)` factors
  through the residue field of `Spec k` at `f x`.
* `AlgebraicGeometry.residueField_essFiniteType`, `AlgebraicGeometry.residueField_finTrdeg`: if `f`
  is locally of finite type, then `κ(x)` is a finitely generated extension of `k` and has finite
  transcendence degree.
* `AlgebraicGeometry.trdeg_residueField_of_surjectiveOnStalks`: a morphism surjective on stalks
  preserves the transcendence degree of residue fields.
* `AlgebraicGeometry.IsAffineOpen.ringKrullDim_stalk_eq_height`: on an affine open the dimension of
  a local ring is the height of the corresponding prime.

## References

* [Stacks Project, Tag 0A21](https://stacks.math.columbia.edu/tag/0A21)
-/

@[expose] public section

open CategoryTheory CommRingCat

universe u

namespace AlgebraicGeometry

/-- The residue field of `Spec k` at a point is a finitely generated extension of `k`. -/
theorem spec_residueField_essFiniteType (k : Type u) [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (x : X) :
    letI : Algebra k ((Spec (.of k)).residueField (f x)) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (Spec (.of k)).Γevaluation (f x)).hom.toAlgebra
    Algebra.EssFiniteType k ((Spec (.of k)).residueField (f x)) := by
  let : Algebra k ((Spec (.of k)).residueField (f x)) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (Spec (.of k)).Γevaluation (f x)).hom.toAlgebra
  have hf : Function.Surjective (algebraMap k ((Spec (.of k)).residueField (f x))) :=
    (asIso ((Scheme.ΓSpecIso (.of k)).inv ≫
      (Spec (.of k)).Γevaluation (f x))).commRingCatIsoToRingEquiv.surjective
  exact RingHom.essFiniteType_algebraMap.mp (RingHom.FiniteType.of_surjective _ hf).essFiniteType

/-- The value of a global section at `g y`, mapped to the residue field at `y`, is the value at `y`
of the pullback of the section. -/
private theorem comp_Γevaluation_comp_residueFieldMap {X Y : Scheme.{u}} (g : Y ⟶ X) (y : Y)
    {R : CommRingCat.{u}} (φ : R ⟶ Γ(X, ⊤)) :
    φ ≫ X.Γevaluation (g y) ≫ g.residueFieldMap y = φ ≫ g.appTop ≫ Y.Γevaluation y := by
  rw [Scheme.Γevaluation_naturality g y]

/-- The `k`-algebra structure on the residue field of `X` at `x` factors through the residue
field of `Spec k` at `f x`. -/
theorem residueField_isScalarTower (k : Type u) [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (x : X) :
    letI : Algebra k ((Spec (.of k)).residueField (f x)) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (Spec (.of k)).Γevaluation (f x)).hom.toAlgebra
    letI : Algebra k (X.residueField x) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation x).hom.toAlgebra
    letI : Algebra ((Spec (.of k)).residueField (f x)) (X.residueField x) :=
      (f.residueFieldMap x).hom.toAlgebra
    IsScalarTower k ((Spec (.of k)).residueField (f x)) (X.residueField x) := by
  let : Algebra k ((Spec (.of k)).residueField (f x)) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (Spec (.of k)).Γevaluation (f x)).hom.toAlgebra
  let : Algebra k (X.residueField x) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation x).hom.toAlgebra
  let : Algebra ((Spec (.of k)).residueField (f x)) (X.residueField x) :=
    (f.residueFieldMap x).hom.toAlgebra
  apply IsScalarTower.of_algebraMap_eq'
  exact (congrArg CommRingCat.Hom.hom
    (comp_Γevaluation_comp_residueFieldMap f x (Scheme.ΓSpecIso (.of k)).inv)).symm

/-- For a morphism locally of finite type to the spectrum of a field, every residue field is a
finitely generated extension of that field. -/
theorem residueField_essFiniteType (k : Type u) [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (x : X) :
    letI : Algebra k (X.residueField x) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation x).hom.toAlgebra
    Algebra.EssFiniteType k (X.residueField x) := by
  let : Algebra k ((Spec (.of k)).residueField (f x)) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (Spec (.of k)).Γevaluation (f x)).hom.toAlgebra
  let : Algebra k (X.residueField x) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation x).hom.toAlgebra
  let : Algebra.EssFiniteType k ((Spec (.of k)).residueField (f x)) :=
    spec_residueField_essFiniteType k f x
  let : Algebra ((Spec (.of k)).residueField (f x)) (X.residueField x) :=
    (f.residueFieldMap x).hom.toAlgebra
  let : IsScalarTower k ((Spec (.of k)).residueField (f x)) (X.residueField x) :=
    residueField_isScalarTower k f x
  let : Algebra.EssFiniteType ((Spec (.of k)).residueField (f x)) (X.residueField x) :=
    residueField_essFiniteType_of_locallyOfFiniteType f x
  exact Algebra.EssFiniteType.comp k ((Spec (.of k)).residueField (f x)) _

/-- For a morphism locally of finite type to the spectrum of a field, every residue field has
finite transcendence degree over that field. -/
theorem residueField_finTrdeg (k : Type u) [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (x : X) :
    letI : Algebra k (X.residueField x) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation x).hom.toAlgebra
    FinTrdeg k (X.residueField x) := by
  let : Algebra k (X.residueField x) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation x).hom.toAlgebra
  let : Algebra.EssFiniteType k (X.residueField x) := residueField_essFiniteType k f x
  infer_instance

/-- If a morphism of schemes over a field is surjective on stalks, then the residue fields at a
point and at its image have the same transcendence degree. -/
theorem trdeg_residueField_of_surjectiveOnStalks
    (k : Type u) [Field k] {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k))
    (i : Y ⟶ X) [SurjectiveOnStalks i] (y : Y) :
    letI : Algebra k (X.residueField (i y)) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation (i y)).hom.toAlgebra
    letI : Algebra k (Y.residueField y) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (i ≫ f).appTop ≫ Y.Γevaluation y).hom.toAlgebra
    Algebra.trdeg k (X.residueField (i y)) = Algebra.trdeg k (Y.residueField y) := by
  let : Algebra k (X.residueField (i y)) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation (i y)).hom.toAlgebra
  let : Algebra k (Y.residueField y) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (i ≫ f).appTop ≫ Y.Γevaluation y).hom.toAlgebra
  have hs : Function.Surjective (i.residueFieldMap y).hom := by
    have h := (Y.residue_surjective y).comp (i.stalkMap_surjective y)
    change Function.Surjective (i.stalkMap y ≫ Y.residue y).hom at h
    rw [← Scheme.residue_residueFieldMap i y] at h
    exact Function.Surjective.of_comp (g := (X.residue (i y)).hom) h
  have hcomm (a : k) : i.residueFieldMap y (algebraMap k (X.residueField (i y)) a) =
      algebraMap k (Y.residueField y) a := by
    have h := comp_Γevaluation_comp_residueFieldMap i y
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop)
    simp only [Category.assoc, ← Scheme.Hom.comp_appTop_assoc] at h
    exact congr($h a)
  exact (AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective (i.residueFieldMap y).hom
    ⟨(i.residueFieldMap y).hom.injective, hs⟩) hcomm).trdeg_eq

/-- The dimension of the local ring at a point `x` of an affine open `U` is the height of the prime
of `Γ(X, U)` corresponding to `x`. -/
theorem IsAffineOpen.ringKrullDim_stalk_eq_height
    {X : Scheme} {U : X.Opens} (hU : IsAffineOpen U) (x : X) (hx : x ∈ U) :
    ringKrullDim (X.presheaf.stalk x) = (hU.primeIdealOf ⟨x, hx⟩).asIdeal.height :=
  let _ := X.presheaf.algebra_section_stalk ⟨x, hx⟩
  (hU.isLocalization_stalk ⟨x, hx⟩).ringKrullDim_eq_height

end AlgebraicGeometry

end
