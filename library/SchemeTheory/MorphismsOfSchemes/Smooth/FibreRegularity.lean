/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Smooth/FibreRegularity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
public import Preliminaries.CommutativeAlgebra.KrullAkizuki.DominatingDimOne
public import Preliminaries.CommutativeAlgebra.IntegralClosure.AlmostIntegral
public import Preliminaries.CommutativeAlgebra.Ideal.Over.HeightOne
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import SchemeTheory.MoreOnMorphisms.FibreStalk
public import SchemeTheory.MorphismsOfSchemes.FiniteType.DimensionFormula
public import SchemeTheory.MorphismsOfSchemes.Smooth.AtPoint
public import SchemeTheory.MorphismsOfSchemes.Smooth.LocusBaseChange
public import Preliminaries.CommutativeAlgebra.FormallySmooth.Field
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.ClosedPointRegularity
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.LocalDimensionCriterion
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Preliminaries.CommutativeAlgebra.Separable.PerfectField
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.FlatLocalHom
public import Preliminaries.CommutativeAlgebra.KrullDimension.BaseChange
public import Preliminaries.CommutativeAlgebra.RingHom.FinitePresentation
public import Preliminaries.CommutativeAlgebra.Syntomic.Defs
public import Preliminaries.CommutativeAlgebra.Smooth.LocusBaseChange
public import Preliminaries.CommutativeAlgebra.Separable.Defs
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Smoothness and regularity over a field

* `AlgebraicGeometry.smoothAt_iff_isRegularLocalRing_stalk`: a scheme locally of finite type over a
  field is smooth at a point with separable residue field if and only if its local ring there is
  regular.

## References

* [Stacks Project, Tag 00TV](https://stacks.math.columbia.edu/tag/00TV)
-/

public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The value at `x` of the pullback of a global function to an open neighbourhood of `x` is that of
its pullback. -/
private theorem appLE_top_evaluation {X S : Scheme.{u}} (f : X ⟶ S) (V : X.Opens) (x : X)
    (hxV : x ∈ V) (hVU : V ≤ f ⁻¹ᵁ ⊤) :
    f.appLE ⊤ V hVU ≫ X.evaluation V x hxV = f.appTop ≫ X.Γevaluation x := by
  simp only [Scheme.Hom.appLE, Scheme.evaluation, Scheme.Γevaluation, Scheme.Hom.appTop,
    Category.assoc]
  rw [← Category.assoc (X.presheaf.map (homOfLE hVU).op), X.presheaf.germ_res]
  simp

/-- On an affine open `V` of `X` the map from the global sections of `S` to the residue field of the
prime of a point `x` is the evaluation at `x`, up to the isomorphism of the residue fields. -/
private theorem algebraMap_residueField_comp_appLE {X S : Scheme.{u}} (f : X ⟶ S) {V : X.Opens}
    (hV : IsAffineOpen V) {x : X} (hxV : x ∈ V) (hVU : V ≤ f ⁻¹ᵁ ⊤) :
    (algebraMap Γ(X, V) (hV.primeIdealOf ⟨x, hxV⟩).asIdeal.ResidueField).comp
        (f.appLE ⊤ V hVU).hom =
      (residueFieldEquivOfAffineOpen V hV x hxV : X.residueField x →+* _).comp
        (f.appTop ≫ X.Γevaluation x).hom := by
  rw [← appLE_top_evaluation f V x hxV hVU]
  exact RingHom.ext fun a =>
    (residueFieldEquivOfAffineOpen_evaluation V hV x hxV (f.appLE ⊤ V hVU a)).symm

/-- A morphism locally of finite type to the spectrum of a field is smooth at `x` if and only if the
ring map of stalks at `x` is formally smooth. -/
private lemma smoothAt_iff_formallySmooth_stalkMap {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (x : X) :
    InfinitesimalLifting.SmoothAt f x ↔ (f.stalkMap x).hom.FormallySmooth :=
  ⟨InfinitesimalLifting.SmoothAt.formallySmooth_stalkMap f x,
    InfinitesimalLifting.formallySmooth_stalkMap_smoothAt f x⟩

/-- Let `X` be a scheme locally of finite type over a field `k` and `x` a point with residue field
separable over `k`. Then `X` is smooth over `k` at `x` if and only if `𝒪_{X,x}` is a regular local
ring. -/
@[ega "IV 17.15.1",
  ega "IV 17.15.9" "a)",
  sga "1 II 5.10" "more general",
  sga "1 II 5.3" "more general"]
theorem smoothAt_iff_isRegularLocalRing_stalk {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (x : X)
    (hsep : letI : Algebra k (X.residueField x) :=
        ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation x).hom.toAlgebra
      Algebra.IsSeparableExtension k (X.residueField x)) :
    InfinitesimalLifting.SmoothAt f x ↔ IsRegularLocalRing (X.presheaf.stalk x) := by
  let _ : Algebra k (X.residueField x) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation x).hom.toAlgebra
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hVU : V ≤ f ⁻¹ᵁ (⊤ : (Spec (.of k)).Opens) := by simp
  let _ : Field Γ(Spec (.of k), ⊤) :=
    ((Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.isField (Field.toIsField k)).toField
  let _ : Algebra Γ(Spec (.of k), ⊤) Γ(X, V) := (f.appLE ⊤ V hVU).hom.toAlgebra
  have : Algebra.FiniteType Γ(Spec (.of k), ⊤) Γ(X, V) :=
    f.finiteType_appLE (isAffineOpen_top _) hV hVU
  have : (hV.primeIdealOf ⟨x, hxV⟩).asIdeal.IsPrime := (hV.primeIdealOf ⟨x, hxV⟩).isPrime
  let _ : Algebra Γ(X, V) (X.presheaf.stalk x) := X.presheaf.algebra_section_stalk ⟨x, hxV⟩
  have : IsLocalization.AtPrime (X.presheaf.stalk x) (hV.primeIdealOf ⟨x, hxV⟩).asIdeal :=
    hV.isLocalization_stalk ⟨x, hxV⟩
  set q := (hV.primeIdealOf ⟨x, hxV⟩).asIdeal
  let e : X.residueField x ≃+* q.ResidueField := residueFieldEquivOfAffineOpen V hV x hxV
  have : Algebra.IsSeparableExtension Γ(Spec (.of k), ⊤) q.ResidueField := by
    rw [← Algebra.FormallySmooth.iff_isSeparableExtension, ← RingHom.formallySmooth_algebraMap,
      IsScalarTower.algebraMap_eq Γ(Spec (.of k), ⊤) Γ(X, V) q.ResidueField]
    refine (algebraMap_residueField_comp_appLE f hV hxV hVU).symm ▸ ?_
    refine (RingHom.FormallySmooth.respectsIso.cancel_right_isIso
      (f.appTop ≫ X.Γevaluation x) e.toCommRingCatIso.hom).mpr ?_
    refine (RingHom.FormallySmooth.respectsIso.cancel_left_isIso
      (Scheme.ΓSpecIso (.of k)).inv (f.appTop ≫ X.Γevaluation x)).mp ?_
    exact RingHom.formallySmooth_algebraMap.mpr
      ((Algebra.FormallySmooth.iff_isSeparableExtension k _).mpr hsep)
  exact (smoothAt_iff_formallySmooth_stalkMap f x).trans <| (formallySmooth_stalkMap_iff
    (⊤ : (Spec (.of k)).Opens) (isAffineOpen_top _) V hV hVU hxV).trans <|
      Algebra.isSmoothAt_iff_isRegularLocalRing (k := Γ(Spec (.of k), ⊤)) q (X.presheaf.stalk x)

end AlgebraicGeometry
