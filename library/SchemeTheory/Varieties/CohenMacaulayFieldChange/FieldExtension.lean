/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/CohenMacaulayFieldChange/FieldExtension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; proofs, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Noetherian
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Defs
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.FieldExtension
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.LocusBaseChange
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.OpenLocus
public import Preliminaries.CommutativeAlgebra.Depth.Defs.Defs
public import Preliminaries.CommutativeAlgebra.Flat.BaseChange
public import Preliminaries.CommutativeAlgebra.Sequence.RegularLocus
public import Preliminaries.CommutativeAlgebra.Serre.FlatAscent
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MoreOnMorphisms.LocalRing
public import SchemeTheory.Varieties.Geometrically.RegularNoetherian
public import SchemeTheory.Varieties.Morphisms.CohenMacaulay.FieldExtensionStalk

/-!
# Cohen-Macaulay local rings after extension of the ground field

Let `X` be a scheme over a field `k` and let `K / k` be a field extension.  If the local ring of `X`
at a point `x` or the extension `K / k` is essentially of finite type over `k`, then the local ring
at a point of the base change over `x` is Cohen-Macaulay if and only if the local ring at `x` is.

## Main results

* `AlgebraicGeometry.isCohenMacaulayLocalRing_stalk_baseChange_iff`

## References

* [Stacks Project, Tag 045P](https://stacks.math.columbia.edu/tag/045P)
-/

@[expose] public section

open CategoryTheory Limits
open RingTheory.Sequence
open IsLocalRing
open scoped TensorProduct

universe u

namespace AlgebraicGeometry

attribute [local instance] Algebra.TensorProduct.rightAlgebra
attribute [local instance] Localization.AtPrime.algebraOfLiesOver

/-- For a local ring `R` and an ideal `I` such that `R ⧸ I` is a Cohen-Macaulay local ring, the
depth of `R ⧸ I` over `R` is the dimension of `R ⧸ I`. -/
private theorem depth_quotient_eq_ringKrullDim {R : Type*} [CommRing R] [IsLocalRing R]
    (I : Ideal R) [IsLocalRing (R ⧸ I)] (h : Module.IsMaximalCohenMacaulay (R ⧸ I) (R ⧸ I)) :
    (Module.depth R (maximalIdeal R) (R ⧸ I) : WithBot ℕ∞) = ringKrullDim (R ⧸ I) := by
  rwa [Module.depth_eq_depth_self_of_surjective_algebraMap (A := R) (B := R ⧸ I)
    Ideal.Quotient.mk_surjective]

/-- Let `S` be an algebra over a field `k`, let `K / k` be a field extension and let `T = S ⊗[k] K`.
Let `r` be a prime ideal of `T` with Noetherian local ring, lying over the prime ideal `q` of `S`,
and assume that `κ(q)` or `K` is essentially of finite type over `k`.  Then `S_q` is Cohen-Macaulay
if and only if `T_r` is. -/
@[ega "IV 6.7.1" "Clause (i), special case",
  ega "IV 6.7.1.1" "more general",
  sga "3 VIA 1.1.1" "special case"]
private theorem isMaximalCohenMacaulay_localizationAtPrime_iff
    (k K S T : Type*) [Field k] [Field K] [CommRing S] [CommRing T]
    [Algebra k K] [Algebra k S] [Algebra k T] [Algebra K T] [Algebra S T]
    [IsScalarTower k K T] [IsScalarTower k S T] [Algebra.IsPushout k S K T]
    (r : Ideal T) [r.IsPrime] [IsNoetherianRing (Localization.AtPrime r)]
    (hfg : Algebra.EssFiniteType k (r.under S).ResidueField ∨ Algebra.EssFiniteType k K) :
    Module.IsMaximalCohenMacaulay (Localization.AtPrime (r.under S))
        (Localization.AtPrime (r.under S)) ↔
      Module.IsMaximalCohenMacaulay (Localization.AtPrime r) (Localization.AtPrime r) := by
  have : Module.Flat S T :=
    Module.Flat.of_linearEquiv (Algebra.IsPushout.equiv k S K T).symm.toLinearEquiv
  have : IsLocalHom (algebraMap (Localization.AtPrime (r.under S)) (Localization.AtPrime r)) := by
    rw [Localization.AtPrime.algebraMap_eq]
    exact Localization.isLocalHom_localRingHom _ _ _ Ideal.LiesOver.over
  rw [Module.isMaximalCohenMacaulay_self_iff_of_flat (Localization.AtPrime (r.under S))
    (Localization.AtPrime r)]
  refine (and_iff_left ?_).symm
  have hmap : (maximalIdeal (Localization.AtPrime (r.under S))).map
      (algebraMap (Localization.AtPrime (r.under S)) (Localization.AtPrime r)) =
      (r.under S).map (algebraMap S (Localization.AtPrime r)) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  rw [hmap]
  have := DCAG.RegularSequence.FibrewiseLocus.isLocalRing_fiberLocalRing S r
  refine depth_quotient_eq_ringKrullDim _
    (Algebra.isMaximalCohenMacaulay_quotient_map_under_localizationAtPrime r fun Q _ ↦ ?_)
  exact DCAG.CohenMacaulay.FiniteTypeBaseChange.isMaximalCohenMacaulay_localization_of_ringEquiv
    ((Algebra.TensorProduct.congr
        (AlgEquiv.refl : (r.under S).ResidueField ≃ₐ[S] (r.under S).ResidueField)
        (Algebra.IsPushout.equiv k S K T).symm).toRingEquiv.trans
      (Algebra.TensorProduct.cancelBaseChange k S (r.under S).ResidueField (r.under S).ResidueField
        K).toRingEquiv)
    (Algebra.TensorProduct.isNoetherianRing_and_isCohenMacaulay_of_essFiniteType k _ K hfg).2 Q

/-- Let `A` be a local algebra over a field `k`, let `K / k` be a field extension and let
`T = A ⊗[k] K`.  Let `B` be a Noetherian local ring that is the localization of `T` at a prime ideal
over the maximal ideal of `A`, and assume that `A` or `K` is essentially of finite type over `k`.
Then `A` is Cohen-Macaulay if and only if `B` is. -/
private theorem isMaximalCohenMacaulay_iff_of_isPushout
    (k K A T B : Type*) [Field k] [Field K] [CommRing A] [IsLocalRing A] [CommRing T]
    [Algebra k K] [Algebra k A] [Algebra k T] [Algebra K T] [Algebra A T]
    [IsScalarTower k K T] [IsScalarTower k A T] [Algebra.IsPushout k A K T]
    [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra T B]
    (r : Ideal T) [r.IsPrime] [IsLocalization.AtPrime B r] (hr : r.under A = maximalIdeal A)
    (hfg : Algebra.EssFiniteType k A ∨ Algebra.EssFiniteType k K) :
    Module.IsMaximalCohenMacaulay A A ↔ Module.IsMaximalCohenMacaulay B B := by
  let eB := (IsLocalization.algEquiv r.primeCompl B (Localization.AtPrime r)).toRingEquiv
  have : IsNoetherianRing (Localization.AtPrime r) := isNoetherianRing_of_ringEquiv B eB
  have : IsLocalization.AtPrime A (r.under A) := IsLocalization.self fun x hx ↦
    IsLocalRing.notMem_maximalIdeal.mp fun h ↦ hx (hr.symm ▸ h)
  let eA := (IsLocalization.algEquiv (r.under A).primeCompl A
    (Localization.AtPrime (r.under A))).toRingEquiv
  rw [Module.isMaximalCohenMacaulay_self_iff_of_ringEquiv eA,
    Module.isMaximalCohenMacaulay_self_iff_of_ringEquiv eB]
  exact isMaximalCohenMacaulay_localizationAtPrime_iff k K A T r
    (hfg.imp_left fun (_ : Algebra.EssFiniteType k A) ↦ Algebra.EssFiniteType.comp k A _)

/-- Let `X` be a scheme over a field `k`, let `K / k` be a field extension and let `x'` be a point
of the base change over the point `x` of `X`, both with Noetherian local rings.  If the local ring
at `x` or the field `K` is essentially of finite type over `k`, then the local ring at `x` is
Cohen-Macaulay if and only if the local ring at `x'` is. -/
@[ega "IV 6.3.5" "special case", ega "IV 6.7.2" "more general", sga "3 VIA 1.1.1" "more general"]
theorem isCohenMacaulayLocalRing_stalk_baseChange_iff
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) (x : X)
    (x' : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme))
    (hx' : (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).base x' = x)
    [IsNoetherianRing (X.presheaf.stalk x)]
    [IsNoetherianRing
      ((pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).presheaf.stalk x')]
    (hfg : letI : Algebra k (X.presheaf.stalk x) := (fieldToStalk f x).hom.toAlgebra
      Algebra.EssFiniteType k (X.presheaf.stalk x) ∨ Algebra.EssFiniteType k K) :
    IsCohenMacaulayLocalRing (X.presheaf.stalk x) ↔
      IsCohenMacaulayLocalRing
        ((pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).presheaf.stalk x') := by
  subst hx'
  let x := (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).base x'
  let α := fieldToStalk f x
  let β : CommRingCat.of k ⟶ CommRingCat.of K := CommRingCat.ofHom (algebraMap k K)
  obtain ⟨φ, hφ, -, hloc⟩ := stalkBaseChange_isLocalization k K X f x'
  let T : CommRingCat := pushout α β
  let _ : Algebra k (X.presheaf.stalk x) := α.hom.toAlgebra
  let _ : Algebra (X.presheaf.stalk x) T := (pushout.inl α β).hom.toAlgebra
  let _ : Algebra K T := (pushout.inr α β).hom.toAlgebra
  let _ : Algebra k T := (α ≫ pushout.inl α β).hom.toAlgebra
  have : IsScalarTower k (X.presheaf.stalk x) T := .of_algebraMap_eq' rfl
  have : IsScalarTower k K T := .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom pushout.condition)
  have : Algebra.IsPushout k (X.presheaf.stalk x) K T :=
    CommRingCat.isPushout_iff_isPushout.mp (IsPushout.of_hasPushout α β)
  let _ : Algebra T _ := φ.hom.toAlgebra
  let r : Ideal T := Ideal.comap φ.hom (maximalIdeal _)
  have : r.IsPrime := Ideal.comap_isPrime _ _
  have : IsLocalization.AtPrime
      ((pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).presheaf.stalk x') r := hloc
  have hr : r.under (X.presheaf.stalk x) = maximalIdeal _ :=
    (Ideal.comap_comap _ _).trans ((congrArg (fun ρ ↦ Ideal.comap ρ.hom (maximalIdeal _)) hφ).trans
      (IsLocalRing.maximalIdeal_comap _))
  exact (isCohenMacaulayLocalRing_iff_isMaximalCohenMacaulay _).trans
    ((isMaximalCohenMacaulay_iff_of_isPushout k K _ T _ _ hr hfg).trans
      (isCohenMacaulayLocalRing_iff_isMaximalCohenMacaulay _).symm)

end AlgebraicGeometry

end
