/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/RelativeAssassinTwo/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Preliminaries.CommutativeAlgebra.Ideal.GoingUp
public import SchemeTheory.Divisors.MorphismAssociatedPoints.BaseChange

/-!
# Relative assassins under algebraic base change

The relative assassin of a pulled-back quasi-coherent module is always contained in the inverse
image of the original relative assassin. If the base-change morphism is locally quasi-finite,
or more generally induces algebraic extensions on all residue fields, this containment is an
equality.

## Main results

* `AlgebraicGeometry.relativeAssassin_pullback_subset_preimage`: after arbitrary base change, the
  relative assassin of the pulled-back module is contained in the inverse image of the original
  relative assassin
* `AlgebraicGeometry.preimage_relativeAssassin_eq_pullback_of_locallyQuasiFinite`: a locally
  quasi-finite base change pulls the relative assassin back exactly

## References

* [Stacks Project, Tag 05KL](https://stacks.math.columbia.edu/tag/05KL)
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

private theorem specPoint_mem_component_of_integral {K A : Type*} [Field K] [CommRing A]
    [Algebra K A] [Algebra.IsIntegral K A] (p : PrimeSpectrum A) :
    ∃ Z ∈ irreducibleComponents (PrimeSpectrum A), IsGenericPoint p Z := by
  have hmin : p.asIdeal ∈ minimalPrimes A := by
    rw [minimalPrimes_eq_minimals]
    exact ⟨p.isPrime, fun q _ hqp =>
      ((Algebra.IsIntegral.isMaximal_of_isPrime (k := K) (S := A) q).eq_of_le
        p.isPrime.ne_top hqp).symm.le⟩
  exact ⟨PrimeSpectrum.zeroLocus p.asIdeal,
    by rwa [PrimeSpectrum.zeroLocus_ideal_mem_irreducibleComponents, p.isPrime.radical],
    isGenericPoint_def.mpr (PrimeSpectrum.closure_singleton p)⟩

private theorem tensor_inl_integral_of_isAlgebraic
    {X S S' : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S)
    (T : Scheme.Pullback.Triplet f g)
    (h : letI := ((S.residueFieldCongr T.hy).inv ≫ g.residueFieldMap T.y).hom.toAlgebra
      Algebra.IsAlgebraic (S.residueField T.s) (S'.residueField T.y)) :
    letI := T.tensorInl.hom.toAlgebra
    Algebra.IsIntegral (X.residueField T.x) (T.tensor : Type u) := by
  let _ := ((S.residueFieldCongr T.hy).inv ≫ g.residueFieldMap T.y).hom.toAlgebra
  have hi : ((S.residueFieldCongr T.hy).inv ≫ g.residueFieldMap T.y).hom.IsIntegral :=
    (Algebra.isAlgebraic_iff_isIntegral.mp h).isIntegral
  let _ := T.tensorInl.hom.toAlgebra
  exact ⟨RingHom.isIntegral_isStableUnderBaseChange.pushout_inl RingHom.isIntegral_respectsIso
    ((S.residueFieldCongr T.hx).inv ≫ f.residueFieldMap T.x) _ hi⟩

private theorem residueField_algebraic_over_triplet_base
    {X S S' : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S)
    (T : Scheme.Pullback.Triplet f g)
    (hg : ∀ y : S',
      letI := (g.residueFieldMap y).hom.toAlgebra
      Algebra.IsAlgebraic (S.residueField (g y)) (S'.residueField y)) :
    letI := ((S.residueFieldCongr T.hy).inv ≫ g.residueFieldMap T.y).hom.toAlgebra
    Algebra.IsAlgebraic (S.residueField T.s) (S'.residueField T.y) := by
  let K : Type u := S.residueField T.s
  let K' : Type u := S.residueField (g T.y)
  let B : Type u := S'.residueField T.y
  let e : K ≃+* K' := (S.residueFieldCongr T.hy).symm.commRingCatIsoToRingEquiv
  let : Algebra K B :=
    (((S.residueFieldCongr T.hy).inv ≫ g.residueFieldMap T.y).hom).toAlgebra
  let : Algebra K' B := (g.residueFieldMap T.y).hom.toAlgebra
  have heq : (algebraMap K' B).comp (e : K →+* K') =
      ((RingEquiv.refl B : B ≃+* B) : B →+* B).comp (algebraMap K B) := by
    change (g.residueFieldMap T.y).hom.comp (e : K →+* K') =
      ((S.residueFieldCongr T.hy).inv ≫ g.residueFieldMap T.y).hom
    rw [show (e : K →+* K') = (S.residueFieldCongr T.hy).inv.hom from
      Iso.commRingCatIsoToRingEquiv_toRingHom (S.residueFieldCongr T.hy).symm,
      ← CommRingCat.hom_comp]
  exact (Algebra.isAlgebraic_ringHom_iff_of_comp_eq e (RingEquiv.refl B) heq).mp (hg T.y)

private theorem residueField_finite_of_locallyQuasiFinite
    {S' S : Scheme.{u}} (g : S' ⟶ S) [LocallyQuasiFinite g] (y : S') :
    letI := (g.residueFieldMap y).hom.toAlgebra
    Module.Finite (S.residueField (g y)) (S'.residueField y) := by
  let R : Type u := S.presheaf.stalk (g y)
  let A : Type u := S'.presheaf.stalk y
  let φ : R →+* A := (g.stalkMap y).hom
  let : Algebra R A := φ.toAlgebra
  have : Algebra.QuasiFinite R A :=
    RingHom.quasiFinite_algebraMap.mp (Scheme.Hom.quasiFiniteAt g y)
  let : Algebra R (IsLocalRing.ResidueField A) :=
    ((IsLocalRing.residue A).comp φ).toAlgebra
  let : Algebra A (IsLocalRing.ResidueField A) := (IsLocalRing.residue A).toAlgebra
  have : Algebra.QuasiFinite A (IsLocalRing.ResidueField A) :=
    Algebra.QuasiFinite.of_surjective_algHom (Algebra.ofId A _) IsLocalRing.residue_surjective
  have : IsScalarTower R A (IsLocalRing.ResidueField A) := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.QuasiFinite R (IsLocalRing.ResidueField A) := Algebra.QuasiFinite.trans R A _
  let : Algebra (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField A) :=
    (IsLocalRing.ResidueField.map φ).toAlgebra
  have : IsScalarTower R (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField A) :=
    IsScalarTower.of_algebraMap_eq'
      (RingHom.ext fun x => (IsLocalRing.ResidueField.map_residue φ x).symm)
  have : Algebra.QuasiFinite (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField A) :=
    Algebra.QuasiFinite.of_restrictScalars R _ _
  change Module.Finite (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField A)
  exact Module.Finite.of_quasiFinite

private theorem specOfPoint_mem_irreducibleComponents_of_isAlgebraic
    {X S S' : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S)
    (hg : ∀ s' : S',
      letI := (g.residueFieldMap s').hom.toAlgebra
      Algebra.IsAlgebraic (S.residueField (g s')) (S'.residueField s'))
    (x' : pullback (C := Scheme.{u}) f g) :
    ∃ Z ∈ irreducibleComponents (Spec (Scheme.Pullback.Triplet.ofPoint x').tensor),
      IsGenericPoint (Scheme.Pullback.SpecOfPoint x') Z := by
  let T := Scheme.Pullback.Triplet.ofPoint x'
  let : Algebra (X.residueField T.x) (T.tensor : Type u) := T.tensorInl.hom.toAlgebra
  have : Algebra.IsIntegral (X.residueField T.x) (T.tensor : Type u) :=
    tensor_inl_integral_of_isAlgebraic f g T (residueField_algebraic_over_triplet_base f g T hg)
  exact specPoint_mem_component_of_integral (K := X.residueField T.x)
    (A := (T.tensor : Type u)) (Scheme.Pullback.SpecOfPoint x')

/-- The inverse image of the relative assassin is the relative assassin of the pullback when all
residue-field extensions of `g` are algebraic. -/
private theorem preimage_relativeAssassin_eq_pullback_of_forall_isAlgebraic
    {X S S' : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S) (F : X.Modules)
    [F.IsQuasicoherent] [LocallyOfFiniteType f]
    (hg : ∀ s' : S',
      letI := (g.residueFieldMap s').hom.toAlgebra
      Algebra.IsAlgebraic (S.residueField (g s')) (S'.residueField s')) :
    (pullback.fst (C := Scheme.{u}) f g) ⁻¹' DCAG.Divisors.relativeAssassin f F =
      DCAG.Divisors.relativeAssassin (pullback.snd (C := Scheme.{u}) f g)
        ((Scheme.Modules.pullback (pullback.fst (C := Scheme.{u}) f g)).obj F) := by
  ext x'
  rw [mem_relativeAssassin_pullback_iff]
  exact ⟨fun hx => ⟨hx, specOfPoint_mem_irreducibleComponents_of_isAlgebraic f g hg x'⟩,
    And.left⟩

/-- After arbitrary base change, the relative assassin of the pulled-back module is contained in the
inverse image of the original relative assassin ([Stacks, Tag 05KL]). -/
@[stacks 05KL "unconditional containment"]
public theorem relativeAssassin_pullback_subset_preimage
    {X S S' : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S) (F : X.Modules)
    [F.IsQuasicoherent] [LocallyOfFiniteType f] :
    DCAG.Divisors.relativeAssassin (pullback.snd (C := Scheme.{u}) f g)
        ((Scheme.Modules.pullback (pullback.fst (C := Scheme.{u}) f g)).obj F) ⊆
      (pullback.fst (C := Scheme.{u}) f g) ⁻¹'
        DCAG.Divisors.relativeAssassin f F :=
  fun x' hx' => ((mem_relativeAssassin_pullback_iff f g F x').mp hx').1

/-- A locally quasi-finite base change pulls the relative assassin back exactly ([Stacks, Tag
05KL]). -/
@[stacks 05KL "equality for locally quasi-finite base change"]
public theorem preimage_relativeAssassin_eq_pullback_of_locallyQuasiFinite
    {X S S' : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S) (F : X.Modules)
    [F.IsQuasicoherent] [LocallyOfFiniteType f]
    [LocallyQuasiFinite g] :
    (pullback.fst (C := Scheme.{u}) f g) ⁻¹' DCAG.Divisors.relativeAssassin f F =
      DCAG.Divisors.relativeAssassin (pullback.snd (C := Scheme.{u}) f g)
        ((Scheme.Modules.pullback (pullback.fst (C := Scheme.{u}) f g)).obj F) := by
  have hg : ∀ s' : S',
      let := (g.residueFieldMap s').hom.toAlgebra
      Algebra.IsAlgebraic (S.residueField (g s')) (S'.residueField s') := by
    intro s'
    let := (g.residueFieldMap s').hom.toAlgebra
    have := residueField_finite_of_locallyQuasiFinite g s'
    exact Algebra.IsAlgebraic.of_finite _ _
  exact preimage_relativeAssassin_eq_pullback_of_forall_isAlgebraic f g F hg

end AlgebraicGeometry

end
