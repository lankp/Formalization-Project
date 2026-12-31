/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalFunctions/SpecReesRelativeSpec.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.CompactSubset.RestrictionUnivLE
public import Preliminaries.CohomologyOnSites.Cech.DegreeZeroAndSheafCondition
public import Preliminaries.CohomologyOnSites.Cech.FirstVanishingAndSections
public import Preliminaries.CohomologyOnSites.Cech.InjectivePresheafVanishing
public import Preliminaries.CohomologyOnSites.Cech.IntegralComplexIsAResolution
public import Preliminaries.CohomologyOnSites.HigherDirectImage.PushforwardVanishingOnACover
public import SchemeTheory.CohomologyOfSchemes.BaseReesPullback
public import SchemeTheory.CohomologyOfSchemes.CohomologyGradedReesBaseChange
public import SchemeTheory.ConstructionsOfSchemes.RelativeSpecClosedImmersion.Basic
public import SchemeTheory.EtaleCohomology.CechComparison.QuasiCoherentAffineAcyclicity
public import SchemeTheory.EtaleCohomology.CechComparison.SmallEtaleHigherDirectImageVanishing
public import SchemeTheory.MoreOnGroupoidSchemes.SectionsOnIntersection
public import SchemeTheory.MorphismsOfSchemes.RelativeSpecOpenRestriction.GeneralBaseChange
public import SchemeTheory.MorphismsOfSchemes.SheafifyStalk.Basic

/-!
# The spectrum of a Rees algebra as a relative spectrum

Let `I` be an ideal of a ring `A` and `B = ⨁ₙ Iⁿ` its Rees algebra.  The sheaf of algebras `⨁ₙ Ĩⁿ`
on `Spec A` is the direct image of the structure sheaf of `Spec B`.

## Main definitions

* `reesAlgebraCongr`: the isomorphism of Rees algebras given by an isomorphism of rings.
* `isoOfSectionsIso`: sheaves of algebras on an affine scheme with isomorphic global sections are
  isomorphic.
* `specReesAlgebraSheafIso`: the isomorphism of `⨁ₙ Ĩⁿ` with the direct image.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01LQ, 02O8
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DCAG.Blowup DCAG.RelativeSpec DCAG.AffineAlgebraEquivalence
open DCAG.AlgebraicGeometry.GradedProperCohomology
open scoped DirectSum

universe u

namespace DCAG.Blowup

/-! ### Rees algebras and isomorphisms of rings -/

variable {R R' : Type*} [CommRing R] [CommRing R'] (e : R ≃+* R')

/-- Let `J` be the image of the ideal `I` under an isomorphism of rings.  A polynomial lies in the
Rees algebra of `I` if and only if its image lies in that of `J`. -/
theorem mem_reesAlgebra_map_iff {I : Ideal R} {J : Ideal R'}
    (h : J = I.map (e : R →+* R')) (f : Polynomial R) :
    f.map (e : R →+* R') ∈ reesAlgebra J ↔ f ∈ reesAlgebra I := by
  subst h
  simp only [mem_reesAlgebra_iff, Polynomial.coeff_map, ← Ideal.map_pow]
  refine forall_congr' fun i ↦ ?_
  exact Ideal.apply_mem_of_equiv_iff (f := e) (I := I ^ i) (x := f.coeff i)

/-- The isomorphism of Rees algebras given by an isomorphism of rings that maps `I` to `J`. -/
def reesAlgebraCongr {I : Ideal R} {J : Ideal R'} (h : J = I.map (e : R →+* R')) :
    ↥(reesAlgebra I) ≃+* ↥(reesAlgebra J) where
  toFun x := ⟨(x : Polynomial R).map (e : R →+* R'), (mem_reesAlgebra_map_iff e h _).2 x.2⟩
  invFun y := ⟨(y : Polynomial R').map (e.symm : R' →+* R), by
    refine (mem_reesAlgebra_map_iff e h _).1 ?_
    rw [Polynomial.map_map]
    simp⟩
  left_inv x := by ext1; simp [Polynomial.map_map]
  right_inv y := by ext1; simp [Polynomial.map_map]
  map_mul' x y := by ext1; simp
  map_add' x y := by ext1; simp

/-- The isomorphism of Rees algebras is compatible with the isomorphism of rings. -/
theorem reesAlgebraCongr_algebraMap {I : Ideal R} {J : Ideal R'}
    (h : J = I.map (e : R →+* R')) (r : R) :
    reesAlgebraCongr e h (algebraMap R ↥(reesAlgebra I) r)
      = algebraMap R' ↥(reesAlgebra J) (e r) := by
  ext1
  simp [reesAlgebraCongr]

end DCAG.Blowup

namespace DCAG.RelativeSpec.AlgebraSheaf

/-! ### Sheaves of algebras on an affine scheme -/

variable {X : Scheme.{u}} [IsAffine X] (A B : AlgebraSheaf.{u} X)
  [A.IsQuasicoherent] [B.IsQuasicoherent]

/-- On an affine scheme two quasi-coherent sheaves of algebras are isomorphic if their global
sections are isomorphic as algebras. -/
def isoOfSectionsIso (e : A.sections ⊤ ≅ B.sections ⊤)
    (he : A.unitTop ≫ e.hom = B.unitTop) : A ≅ B :=
  have he' : B.unitTop ≫ e.inv = A.unitTop := by
    rw [← he, Category.assoc, e.hom_inv_id, Category.comp_id]
  { hom := algebraHom A B he
    inv := algebraHom B A he'
    hom_inv_id := by
      refine Under.UnderMorphism.ext (Sheaf.hom_ext (hom_ext_app_top A ?_))
      change (algebraHom A B he).right.hom.app (op ⊤) ≫
        (algebraHom B A he').right.hom.app (op ⊤) = _
      exact (congrArg₂ (· ≫ ·) (algebraHom_right_app_top A B he)
        (algebraHom_right_app_top B A he')).trans e.hom_inv_id
    inv_hom_id := by
      refine Under.UnderMorphism.ext (Sheaf.hom_ext (hom_ext_app_top B ?_))
      change (algebraHom B A he').right.hom.app (op ⊤) ≫
        (algebraHom A B he).right.hom.app (op ⊤) = _
      rw [algebraHom_right_app_top, algebraHom_right_app_top, e.inv_hom_id]
      rfl }

/-- The same isomorphism, given by an isomorphism of rings of global sections. -/
def isoOfSectionsRingEquiv (ρ : ↥(A.sections ⊤) ≃+* ↥(B.sections ⊤))
    (hρ : ∀ r, ρ (A.unitTop.hom r) = B.unitTop.hom r) : A ≅ B :=
  isoOfSectionsIso A B
    { hom := CommRingCat.ofHom (ρ : ↥(A.sections ⊤) →+* ↥(B.sections ⊤))
      inv := CommRingCat.ofHom (ρ.symm : ↥(B.sections ⊤) →+* ↥(A.sections ⊤))
      hom_inv_id := CommRingCat.hom_ext (RingHom.ext fun x ↦ ρ.symm_apply_apply x)
      inv_hom_id := CommRingCat.hom_ext (RingHom.ext fun x ↦ ρ.apply_symm_apply x) }
    (CommRingCat.hom_ext (RingHom.ext hρ))

end DCAG.RelativeSpec.AlgebraSheaf

namespace DCAG.Cohomology.FormalFunctions

variable {A : Type u} [CommRing A] (I : Ideal A)

/-! ### The Rees algebra sheaf on `Spec A` -/

/-- The sheaf of algebras `⨁ₙ Ĩⁿ` on `Spec A`. -/
abbrev specReesAlgebraSheaf : AlgebraSheaf (Spec (.of A)) :=
  reesAlgebraSheaf (specIdealSheaf I)

/-- The isomorphism of `A` with the functions on `Spec A`. -/
abbrev specTopEquiv : A ≃+* ↥Γ(Spec (.of A), ⊤) :=
  (Scheme.ΓSpecIso (.of A)).symm.commRingCatIsoToRingEquiv

/-- The global sections of `Ĩ` are `I`. -/
theorem specIdealSheaf_ideal_top :
    (specIdealSheaf I).ideal ⟨⊤, isAffineOpen_top _⟩
      = I.map ((specTopEquiv (A := A)) : A →+* ↥Γ(Spec (.of A), ⊤)) := by
  rw [show ((specTopEquiv (A := A)) : A →+* ↥Γ(Spec (.of A), ⊤))
    = (Scheme.ΓSpecIso (.of A)).inv.hom from rfl]
  simp

/-- The global sections of `⨁ₙ Ĩⁿ` are the Rees algebra of `I`. -/
def specReesSectionsEquiv : ↥(reesAlgebra I) ≃+* ↥((specReesAlgebraSheaf I).sections ⊤) :=
  (reesAlgebraCongr (specTopEquiv (A := A)) (specIdealSheaf_ideal_top I)).trans
    (reesSectionsRingEquiv (specIdealSheaf I) ⟨⊤, isAffineOpen_top _⟩)

/-- The isomorphism of the global sections with the Rees algebra is one of algebras over `A`. -/
theorem specReesSectionsEquiv_algebraMap (r : A) :
    specReesSectionsEquiv I (algebraMap A ↥(reesAlgebra I) r)
      = (specReesAlgebraSheaf I).unitTop.hom (specTopEquiv r) := by
  change reesSectionsRingEquiv (specIdealSheaf I) ⟨⊤, isAffineOpen_top _⟩
    (reesAlgebraCongr (specTopEquiv (A := A)) (specIdealSheaf_ideal_top I)
      (algebraMap A ↥(reesAlgebra I) r)) = _
  rw [reesAlgebraCongr_algebraMap]
  exact reesSectionsRingEquiv_algebraMap (specIdealSheaf I) ⟨⊤, isAffineOpen_top _⟩ _

/-! ### The relative spectrum -/

/-- The isomorphism of the global sections of `⨁ₙ Ĩⁿ` and of the direct image of the structure sheaf
of `Spec B`. -/
def specReesPushforwardSectionsEquiv :
    ↥((specReesAlgebraSheaf I).sections ⊤) ≃+*
      ↥((pushforwardAlgebra (reesSpecToBase I)).sections ⊤) :=
  (specReesSectionsEquiv I).symm.trans
    (Scheme.ΓSpecIso (.of ↥(reesAlgebra I))).symm.commRingCatIsoToRingEquiv

/-- This isomorphism is one of algebras over the functions on `Spec A`. -/
theorem specReesPushforwardSectionsEquiv_unitTop (r : ↥Γ(Spec (.of A), ⊤)) :
    specReesPushforwardSectionsEquiv I ((specReesAlgebraSheaf I).unitTop.hom r)
      = (pushforwardAlgebra (reesSpecToBase I)).unitTop.hom r := by
  have hsym : (specReesSectionsEquiv I).symm ((specReesAlgebraSheaf I).unitTop.hom r)
      = algebraMap A ↥(reesAlgebra I) (specTopEquiv.symm r) := by
    refine (specReesSectionsEquiv I).injective ?_
    rw [RingEquiv.apply_symm_apply, specReesSectionsEquiv_algebraMap]
    simp
  have hnat := congrArg (fun k : CommRingCat.of A ⟶ Γ(Spec (.of ↥(reesAlgebra I)), ⊤) ↦
      k.hom (specTopEquiv.symm r))
    (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (algebraMap A ↥(reesAlgebra I))))
  change (Scheme.ΓSpecIso (.of ↥(reesAlgebra I))).inv.hom
    ((specReesSectionsEquiv I).symm ((specReesAlgebraSheaf I).unitTop.hom r)) = _
  rw [hsym]
  refine hnat.trans ?_
  change (reesSpecToBase I).appTop.hom
    ((Scheme.ΓSpecIso (.of A)).inv.hom (specTopEquiv.symm r)) = _
  congr 1
  change specTopEquiv (A := A) (specTopEquiv.symm r) = r
  simp

/-- The isomorphism of `⨁ₙ Ĩⁿ` with the direct image of the structure sheaf of `Spec B`. -/
def specReesAlgebraSheafIso :
    specReesAlgebraSheaf I ≅ pushforwardAlgebra (reesSpecToBase I) :=
  letI := isQuasicoherent_pushforwardAlgebra (reesSpecToBase I)
  AlgebraSheaf.isoOfSectionsRingEquiv _ _ (specReesPushforwardSectionsEquiv I)
    (specReesPushforwardSectionsEquiv_unitTop I)

end DCAG.Cohomology.FormalFunctions
