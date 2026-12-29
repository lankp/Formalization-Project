/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Etale/OverField.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Etale.Finite
public import SchemeTheory.MorphismsOfSchemes.Etale.Defs
public import SchemeTheory.MorphismsOfSchemes.Unramified.Fibers
public import SchemeTheory.Schemes.Immersion.Monomorphism
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Étale schemes over a field and fibres of étale morphisms

A scheme étale over the spectrum of a field is precisely a disjoint union of spectra of finite
separable extensions of that field. Consequently, every fibre of an étale morphism has this form
over the residue field of its base point.

## Main definitions

No new definitions are introduced.

## Main results

* `AlgebraicGeometry.etale_iff_iso_coproduct_spectra_finite_separable` characterizes morphisms
  étale over a field by such a decomposition.
* `AlgebraicGeometry.isFinite_of_isAffine_of_etale_over_field`: an *affine* scheme étale over
  the spectrum of a field is finite over it.

## Implementation notes

The isomorphism with the coproduct is required to respect the given morphism to the spectrum of
the base field. A finite separable extension is expressed by `Module.Finite` together with
`Algebra.IsSeparable`.

For an affine source the decomposition is finite, and the morphism to the spectrum of the base
field is finite. Both come from the ring-theoretic structure of an étale algebra over a field
(`Algebra.Etale.iff_exists_algEquiv_prod`, `Algebra.FormallyUnramified.finite_of_free`) applied to
the global sections, rather than from the decomposition of the scheme: the general decomposition
says nothing about the size of its index set.

Over a field, étaleness coincides with unramifiedness: a morphism to the spectrum of a field is
locally of finite type and formally unramified exactly when it is étale, because finite type over
a field upgrades to finite presentation. The characterization is therefore obtained from the
corresponding statement for unramified morphisms, and the statement about fibres follows from it
by base change along the inclusion of the residue field of the base point.

## References

* [Stacks Project, Tag 03PC](https://stacks.math.columbia.edu/tag/03PC)
* [Stacks Project, Tag 02GL](https://stacks.math.columbia.edu/tag/02GL)
* [Stacks Project, Tag 03II](https://stacks.math.columbia.edu/tag/03II)
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

/-- **Stacks Project, Tag 03PC (over a field).** A morphism to the spectrum of a field is
étale if and only if its source is, over that spectrum, a coproduct of spectra of finite
separable field extensions. -/
@[stacks 03PC "over_field", stacks 03II "etale_over_field",
  ega "IV 17.6.2" "base = Spec k", sga "4½ Arcata 2.1.2" "a)"]
public theorem etale_iff_iso_coproduct_spectra_finite_separable
    (k : Type u) [Field k] {U : Scheme.{u}} (f : U ⟶ Spec (.of k)) :
    Etale f ↔
      ∃ (I : Type u) (K : I → Type u) (_ : ∀ i, Field (K i))
        (_ : ∀ i, Algebra k (K i)) (_ : ∀ i, Module.Finite k (K i))
        (_ : ∀ i, Algebra.IsSeparable k (K i))
        (e : U ≅ ∐ fun i ↦ Spec (.of (K i))),
        e.hom ≫ Sigma.desc (fun i ↦ Spec.map (CommRingCat.ofHom (algebraMap k (K i)))) = f := by
  constructor
  · intro hf
    exact (unramified_iff_iso_coproduct_spectra_finite_separable k f).mp
      ((unramified_iff_locallyOfFiniteType_and_formallyUnramified f).mpr
        ⟨inferInstance, inferInstance⟩)
  · rintro ⟨I, K, hK, hAlg, hFin, hSep, e, he⟩
    let (i : I) : Field (K i) := hK i
    let (i : I) : Algebra k (K i) := hAlg i
    let (i : I) : Module.Finite k (K i) := hFin i
    let (i : I) : Algebra.IsSeparable k (K i) := hSep i
    let : IsZariskiLocalAtSource (@Etale : MorphismProperty Scheme.{u}) :=
      HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Etale)
    let : Etale (Sigma.desc fun i ↦ Spec.map (CommRingCat.ofHom (algebraMap k (K i)))) :=
      IsZariskiLocalAtSource.sigmaDesc (fun i ↦ by
        rw [HasRingHomProperty.Spec_iff (P := @Etale)]
        change (algebraMap k (K i)).Etale
        rw [RingHom.etale_algebraMap]
        exact ⟨Algebra.FormallyEtale.of_isSeparable k (K i),
          Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩)
    rw [← he]
    infer_instance

add_to_stacks 02GL "part (1)"
  AlgebraicGeometry.etale_iff_iso_coproduct_spectra_finite_separable

/-! ### Affine schemes étale over a field -/

section Affine

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- The algebra structure on the global sections of a scheme over the spectrum of a field,
induced by the structure morphism through the identification of `k` with the global sections of
`Spec k`. -/
public noncomputable abbrev globalSectionsAlgebra : Algebra k Γ(X, ⊤) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom.toAlgebra

/-- The global sections of an affine scheme étale over the spectrum of a field form an étale
algebra over that field. -/
public theorem algebra_etale_globalSections [IsAffine X] [Etale f] :
    letI := globalSectionsAlgebra k f
    Algebra.Etale k Γ(X, ⊤) := by
  let := globalSectionsAlgebra k f
  have happ : RingHom.Etale f.appTop.hom :=
    (HasRingHomProperty.iff_of_isAffine (P := @Etale)).mp inferInstance
  have hφ : RingHom.Etale ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom :=
    (RingHom.Etale.respectsIso.cancel_left_isIso (Scheme.ΓSpecIso (.of k)).inv f.appTop).2 happ
  rw [← RingHom.etale_algebraMap]
  exact hφ

/-- **An affine scheme étale over the spectrum of a field is finite over it.** The global
sections form an étale algebra over the field, hence a finite module over it. -/
public theorem isFinite_of_isAffine_of_etale_over_field [IsAffine X] [Etale f] : IsFinite f := by
  let := globalSectionsAlgebra k f
  let : Algebra.Etale k Γ(X, ⊤) := algebra_etale_globalSections k f
  have hmod : Module.Finite k Γ(X, ⊤) := Algebra.FormallyUnramified.finite_of_free k Γ(X, ⊤)
  have hspec : IsFinite (Spec.map ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop)) :=
    (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 hmod)
  have hf : X.isoSpec.hom ≫ Spec.map ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop) = f := by
    calc
      X.isoSpec.hom ≫ Spec.map ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop) =
          X.isoSpec.hom ≫ Spec.map f.appTop ≫ Spec.map (Scheme.ΓSpecIso (.of k)).inv := by
        rw [Spec.map_comp]
      _ = (f ≫ (Spec (.of k)).isoSpec.hom) ≫ Spec.map (Scheme.ΓSpecIso (.of k)).inv := by
        rw [← Category.assoc, Scheme.isoSpec_hom_naturality f]
      _ = f := by
        change (f ≫ (Spec (.of k)).toSpecΓ) ≫ Spec.map (Scheme.ΓSpecIso (.of k)).inv = f
        rw [Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  have : IsFinite (X.isoSpec.hom ≫ Spec.map ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop)) :=
    inferInstance
  rwa [hf] at this

end Affine

end AlgebraicGeometry
