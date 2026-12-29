/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProEtale/Site/GeometricPointStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.CategoryTheory.Limits.Elements
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import SchemeTheory.EtaleCohomology.HenselianRings.StrictHenselization
public import SchemeTheory.ProEtaleCohomology.Morphisms.WeaklyEtale.IndEtale
public import Mathlib.RingTheory.Etale.Weakly
public import SchemeTheory.Schemes.Perfect.BaseChangeStalk
public import Preliminaries.CommutativeAlgebra.Flat.Localization
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Basic
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Defs
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Existence
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.Existence
public import Preliminaries.CommutativeAlgebra.HenselizationUniverse.Basic
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Descent
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Descent
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Localization.Integral
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CommutativeAlgebra.Category.Ring.Epi.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Instances
public import Mathlib.RingTheory.Polynomial.Subring
public import Mathlib.RingTheory.RingHom.PurelyInseparable
public import Preliminaries.CommutativeAlgebra.Henselian.QuasiFinite
public import Preliminaries.CommutativeAlgebra.TensorProduct.LocalAlgebra
public import Mathlib.Algebra.Algebra.Subalgebra.Directed
public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Etale.Finite
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.IdempotentFG
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import Mathlib.RingTheory.Jacobson.Artinian
public import Mathlib.RingTheory.Unramified.Field
public import Preliminaries.CommutativeAlgebra.Category.Ring.FinitePresentation
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Ideal.Pure
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.KrullDimension.Zero
public import Mathlib.RingTheory.LocalProperties.Reduced
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Module
public import Mathlib.RingTheory.Flat.Tensor
public import Preliminaries.CommutativeAlgebra.MinimalPrimes.Reduced
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Basic
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.FormallyUnramified
public import Mathlib.Algebra.Algebra.Epi
public import Mathlib.Algebra.Category.Ring.Epi
public import Mathlib.Algebra.Category.Ring.Instances
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Algebra.Category.Ring.Under.Limits
public import Mathlib.Algebra.Field.ULift
public import Mathlib.Algebra.Ring.ULift
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.Pi
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.BaseChange
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.QuasiFinite
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Classical points of the small pro-étale site

Let `S` be a scheme and `s` a geometric point of `S`. The strict henselization of `S` at `s`,
that is the spectrum of the étale local ring `𝒪_{S, s}^{sh}`, is an object of the small
pro-étale site of `S`, it carries a canonical lift of `s`, and evaluating a presheaf on the
small pro-étale site at that object computes the stalk of the presheaf at `s`, naturally in the
presheaf.

## Main results

* `AlgebraicGeometry.weaklyEtale_strictHenselizationToBase`: **Stacks Project, Tag 0993.** The
  structure morphism of the strict henselization is weakly étale, so the strict henselization is
  an object of the small pro-étale site.
* `AlgebraicGeometry.strictHenselizationSectionsEquivStalk`, `_apply` and `_natural`: sections
  over the strict henselization are canonically the stalk, by the colimit insertion at the
  canonical neighbourhood, naturally in the presheaf.

## Implementation notes

Membership in the small pro-étale site is weak étaleness of the structure morphism, which is how
Mathlib's `AlgebraicGeometry.Scheme.ProEt` is defined, so the object claim of the source is
exactly `weaklyEtale_strictHenselizationToBase`. The source's "canonical isomorphism" is
produced as the colimit insertion at the canonical neighbourhood: the construction is named,
`strictHenselizationSectionsEquivStalk_apply` identifies it with that insertion, and
`strictHenselizationSectionsEquivStalk_natural` is the functoriality the source asks for.

The lifting property behind initiality is
`exists_lift_of_strictlyHenselian_of_weaklyEtale`: over the spectrum of a strictly henselian
local ring a weakly étale morphism admits a unique lift through any prescribed lift over the
closed point. It rests on Olivier's theorem in the form
`bijective_algebraMap_of_weaklyEtale_of_isLocalHom` (Stacks, Tag 092Z) applied to the stalk of
the fibre product at the chosen point.

## References

* [Stacks Project, Tag 0993](https://stacks.math.columbia.edu/tag/0993)
* [Stacks Project, Tag 092Z](https://stacks.math.columbia.edu/tag/092Z)
* [Stacks Project, Tag 094Z](https://stacks.math.columbia.edu/tag/094Z)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite IsLocalRing

universe u v

/-! ### Transport of strict henselianity along a ring isomorphism -/

/-- A ring isomorphic to a strictly henselian local ring is a strictly henselian local ring. -/
theorem StrictlyHenselianLocalRing.of_ringEquiv {R T : Type*} [CommRing R] [CommRing T]
    [StrictlyHenselianLocalRing R] (e : R ≃+* T) : StrictlyHenselianLocalRing T := by
  let : IsLocalRing T := e.isLocalRing
  let : HenselianLocalRing T := HenselianLocalRing.of_ringEquiv e
  let : IsSepClosed (ResidueField T) := IsSepClosed.of_ringEquiv (ResidueField.mapEquiv e).symm
  exact ⟨⟩

/-- A localization is weakly étale as an algebra. -/
theorem Algebra.WeaklyEtale.of_isLocalization (R : Type u) (T : Type u) [CommRing R] [CommRing T]
    [Algebra R T] (M : Submonoid R) [IsLocalization M T] : Algebra.WeaklyEtale R T :=
  (weaklyEtale_of_isLocalization_etale_filteredColimit.{u, u, u} R).1 T M

namespace AlgebraicGeometry

/-! ### Weak étaleness of the canonical morphism from a stalk -/

/-- The spectrum of a weakly étale ring homomorphism is a weakly étale morphism of schemes. -/
theorem weaklyEtale_specMap {R T : CommRingCat.{u}} (f : R ⟶ T)
    (h : @Algebra.WeaklyEtale R T _ _ f.hom.toAlgebra) : WeaklyEtale (Spec.map f) := by
  let : Algebra R T := f.hom.toAlgebra
  refine (weaklyEtale_iff _).mpr ⟨Flat.SpecMap_iff.mpr ?_, ?_⟩
  · exact RingHom.flat_algebraMap_iff.mpr h.flat
  · rw [show f = CommRingCat.ofHom (algebraMap R T) from rfl, diagonal_SpecMap R T]
    refine MorphismProperty.comp_mem @Flat _ _ ?_ inferInstance
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact h.flat_lmul'

/-- The canonical morphism from the spectrum of a local ring of a scheme is weakly étale: on an
affine open neighbourhood it is the spectrum of a localization of the sections there. -/
theorem weaklyEtale_fromSpecStalk (X : Scheme.{u}) (x : X) :
    WeaklyEtale (X.fromSpecStalk x) := by
  let U := (X.affineCover.f (X.affineCover.idx x)).opensRange
  have hU : IsAffineOpen U := isAffineOpen_opensRange _
  have hx : x ∈ U := X.affineCover.covers x
  change WeaklyEtale (hU.fromSpecStalk hx)
  dsimp only [IsAffineOpen.fromSpecStalk]
  have hwe : WeaklyEtale (Spec.map (X.presheaf.germ U x hx)) := by
    refine weaklyEtale_specMap _ ?_
    let : Algebra Γ(X, U) ↥(X.presheaf.stalk x) := (X.presheaf.germ U x hx).hom.toAlgebra
    have : IsLocalization (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
        ↥(X.presheaf.stalk x) := hU.isLocalization_stalk ⟨x, hx⟩
    exact Algebra.WeaklyEtale.of_isLocalization _ _
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
  infer_instance

/-! ### The strict henselization as a classical point of the pro-étale site -/

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (s : GeometricPoint S)

/-- The étale local ring at a geometric point is strictly henselian: it is isomorphic to the
strict henselization of the ordinary local ring at the image point. -/
@[sga "4 VIII 4.4" "A^hs, special case", sga "4½ Arcata 2.3.1" "special case"]
instance strictlyHenselianLocalRing_etaleLocalRing :
    StrictlyHenselianLocalRing ↥(etaleLocalRing B S hS s) :=
  StrictlyHenselianLocalRing.of_ringEquiv (etaleLocalRingEquivStrictHenselization B S hS s)

/-- Geometric evaluation of étale germs is a local homomorphism: through the identification with
the strict henselization it is the residue map followed by field embeddings. -/
instance isLocalHom_structureSheafStalkToGeometricField :
    IsLocalHom (structureSheafStalkToGeometricField B S hS s) := by
  let R := S.presheaf.stalk (s.hom (closedPoint s.residueField))
  let κsep := separableClosure (ResidueField R) s.residueField
  let T := geometricHenselizationTower S s
  let e := (etaleLocalRing_strictHenselization_canonical B S hS s T).val
  let φ : T.strictHenselization →+* s.residueField :=
    κsep.val.toRingHom.comp
      (T.strictHenselizationResidueEquiv.symm.toRingHom.comp (residue T.strictHenselization))
  have hφ : structureSheafStalkToGeometricField B S hS s = φ.comp e.symm.toRingHom := by
    ext a
    have ha := (etaleLocalRing_strictHenselization_canonical B S hS s T).property.2 (e.symm a)
    change structureSheafStalkToGeometricField B S hS s (e (e.symm a)) = φ (e.symm a) at ha
    change structureSheafStalkToGeometricField B S hS s a = φ (e.symm a)
    simpa only [RingEquiv.apply_symm_apply] using ha
  rw [hφ]
  have : IsLocalHom e.symm.toRingHom := IsLocalHom.of_surjective _ e.symm.surjective
  have : IsLocalHom T.strictHenselizationResidueEquiv.symm.toRingHom :=
    IsLocalHom.of_surjective _ T.strictHenselizationResidueEquiv.symm.surjective
  have : IsLocalHom (T.strictHenselizationResidueEquiv.symm.toRingHom.comp
      (residue T.strictHenselization)) := RingHom.isLocalHom_comp _ _
  have : IsLocalHom φ := RingHom.isLocalHom_comp _ _
  exact RingHom.isLocalHom_comp _ _

/-- **Stacks Project, Tag 0993.** The canonical morphism from the strict henselization of `S` at
a geometric point `s` is weakly étale, so the strict henselization is an object of the small
pro-étale site of `S`. It is the spectrum of an ind-étale ring map followed by the canonical
morphism from the local ring at the image of `s`. -/
@[stacks 0993 "the pro-étale object"]
theorem weaklyEtale_strictHenselizationToBase :
    WeaklyEtale (strictHenselizationToBase B S hS s) := by
  have halg : Algebra.WeaklyEtale ↥(S.presheaf.stalk (s.hom (closedPoint s.residueField)))
      ↥(etaleLocalRing B S hS s) :=
    Algebra.weaklyEtale_of_ind_etale (indEtale_etaleLocalRing B S hS s)
  have hspec : WeaklyEtale (Spec.map (CommRingCat.ofHom
      (structureSheafStalkFromLocalRing B S hS s))) := by
    refine weaklyEtale_specMap _ ?_
    rwa [show (CommRingCat.ofHom (structureSheafStalkFromLocalRing B S hS s)).hom.toAlgebra =
      etaleLocalRingAlgebra B S hS s from (algebraMap_etaleLocalRing B S hS s).symm ▸ rfl]
  have : WeaklyEtale (S.fromSpecStalk (s.hom (closedPoint s.residueField))) :=
    weaklyEtale_fromSpecStalk S _
  change WeaklyEtale (Spec.map (CommRingCat.ofHom (structureSheafStalkFromLocalRing B S hS s)) ≫
    S.fromSpecStalk (s.hom (closedPoint s.residueField)))
  infer_instance

end AlgebraicGeometry

end
