/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QuasiCompactColimit/AffineCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.PropertiesOfSchemes.AlgebraSheafModuleFunctor.Colimit
public import SchemeTheory.PropertiesOfSchemes.IntegralApproximation.Subalgebra
public import SchemeTheory.PropertiesOfSchemes.QuasiCompactColimit.Basic
public import SchemeTheory.PropertiesOfSchemes.QuasiCompactColimit.Pointwise

/-!
# Colimits of sheaves of algebras, checked on affine opens

## Main definitions

* `DCAG.QuasiCompactColimit.algebraSectionsFunctor`: the sections over an open, as a functor on
  sheaves of algebras.

## Main results

* `DCAG.QuasiCompactColimit.nonempty_isColimit_of_affineOpens`: a cocone of a connected diagram of
  sheaves of algebras is a colimit if its sections over the affine opens are.
* `DCAG.QuasiCompactColimit.nonempty_isColimit_of_sections_of_mono`: a cocone of a filtered diagram
  with monomorphisms as components is a colimit if every section over an affine open comes from the
  diagram.

## References

* [Stacks Project, Tag 05JT](https://stacks.math.columbia.edu/tag/05JT)
* [Stacks Project, Tag 0817](https://stacks.math.columbia.edu/tag/0817)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open DCAG.RelativeSpec

universe v' u' u

namespace DCAG.QuasiCompactColimit

variable {X : Scheme.{u}}

/-- The sections over an open, as a functor on sheaves of algebras. -/
def algebraSectionsFunctor (U : X.Opens) : AlgebraSheaf X ⥤ CommRingCat.{u} :=
  Under.forget X.sheaf ⋙ sectionsFunctor U

/-- The value of `algebraSectionsFunctor U` at `A` is the ring of sections of `A` over `U`. -/
@[simp]
theorem algebraSectionsFunctor_obj (U : X.Opens) (A : AlgebraSheaf X) :
    (algebraSectionsFunctor U).obj A = A.right.obj.obj (op U) := rfl

/-- The value of `algebraSectionsFunctor U` at `f` is the component of `f` at `U`. -/
@[simp]
theorem algebraSectionsFunctor_map (U : X.Opens) {A B : AlgebraSheaf X} (f : A ⟶ B) :
    (algebraSectionsFunctor U).map f = f.right.hom.app (op U) := rfl

variable {K : Type u'} [Category.{v'} K] {F : K ⥤ AlgebraSheaf X}

/-- A cocone of a connected diagram of sheaves of algebras is a colimit if its sections over every
affine open are. -/
theorem nonempty_isColimit_of_affineOpens [IsConnected K] (c : Cocone F)
    (h : ∀ U : X.Opens, IsAffineOpen U →
      Nonempty (IsColimit ((algebraSectionsFunctor U).mapCocone c))) :
    Nonempty (IsColimit c) := by
  refine (AlgebraSheaf.nonempty_isColimit_iff c).2 ?_
  refine nonempty_isColimit_of_basis _ (B := fun U : X.affineOpens ↦ (U : X.Opens)) ?_ ?_
  · rw [Subtype.range_coe]
    exact X.isBasis_affineOpens
  · exact fun U ↦ h U U.2

/-- A cocone of a filtered diagram of sheaves of algebras is a colimit if over every affine open its
components are injective and jointly surjective. -/
theorem nonempty_isColimit_of_sections [IsFiltered K] (c : Cocone F)
    (hinj : ∀ U : X.Opens, IsAffineOpen U →
      ∀ k : K, Function.Injective ((algebraSectionsFunctor U).map (c.ι.app k)))
    (hsurj : ∀ U : X.Opens, IsAffineOpen U → ∀ x : (algebraSectionsFunctor U).obj c.pt,
      ∃ (k : K) (y : (algebraSectionsFunctor U).obj (F.obj k)),
        (algebraSectionsFunctor U).map (c.ι.app k) y = x) :
    Nonempty (IsColimit c) :=
  let := IsFiltered.isConnected (C := K)
  nonempty_isColimit_of_affineOpens c fun U hU ↦
    ⟨isColimitOfInjective _ (hsurj U hU) (hinj U hU)⟩

/-- A cocone of a filtered diagram of sheaves of algebras whose components are monomorphisms is a
colimit if over every affine open every section comes from the diagram. -/
theorem nonempty_isColimit_of_sections_of_mono [IsFiltered K] (c : Cocone F)
    (hmono : ∀ k : K, Mono (c.ι.app k))
    (hsurj : ∀ U : X.Opens, IsAffineOpen U → ∀ x : (algebraSectionsFunctor U).obj c.pt,
      ∃ (k : K) (y : (algebraSectionsFunctor U).obj (F.obj k)),
        (algebraSectionsFunctor U).map (c.ι.app k) y = x) :
    Nonempty (IsColimit c) := by
  refine nonempty_isColimit_of_sections c (fun U _ k ↦ ?_) hsurj
  have := hmono k
  exact DCAG.AlgebraicGeometry.IntegralSubalgebras.injective_app_of_mono (c.ι.app k) U

end DCAG.QuasiCompactColimit
