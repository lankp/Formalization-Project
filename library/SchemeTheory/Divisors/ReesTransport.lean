/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/ReesTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Blowup.ProjBaseChangeGlobal
public import SchemeTheory.ConstructionsOfSchemes.Limits.ProjGradedSurjection01N0
public import SchemeTheory.Divisors.AlgebraicGeometry.Blowup.Basic

/-!
# Rees algebras and homomorphisms of rings

Let `φ : R ⟶ S` be a homomorphism of rings that maps an ideal `I` onto generators of an ideal `J`.
It gives a homomorphism of the Rees algebras, and a morphism of the blowups over `Spec φ`. If `φ` is
an isomorphism, then so is this morphism.

## Main definitions

* `DCAG.Blowup.reesGradedHom`: the homomorphism of the Rees algebras.

## Main results

* `DCAG.Blowup.isIso_map_reesGradedHom`
* `DCAG.Blowup.map_reesGradedHom_comp_toSpec`

## References

* [Stacks Project, Tag 01OG](https://stacks.math.columbia.edu/tag/01OG)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.Blowup

variable {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (I : Ideal R) (J : Ideal S)

/-- The homomorphism of Rees algebras given by a homomorphism of rings: it is applied to the
coefficients. -/
def reesAlgebraHom (h : Ideal.map φ I = J) : reesAlgebra I →+* reesAlgebra J where
  toFun f := ⟨Polynomial.map φ (f : Polynomial R), by
    rw [mem_reesAlgebra_iff]
    intro i
    rw [Polynomial.coeff_map, ← h, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ ((mem_reesAlgebra_iff I _).mp f.2 i)⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' _ _ := Subtype.ext (by simp)

/-- The homomorphism `reesAlgebraHom` applies `φ` to the coefficients. -/
@[simp]
theorem coe_reesAlgebraHom (h : Ideal.map φ I = J) (f : reesAlgebra I) :
    ((reesAlgebraHom φ I J h f : reesAlgebra J) : Polynomial S) =
      Polynomial.map φ (f : Polynomial R) := rfl

/-- The homomorphism of Rees algebras given by a homomorphism of rings, as a homomorphism of graded
rings. -/
def reesGradedHom (h : Ideal.map φ I = J) : reesGrading I →+*ᵍ reesGrading J where
  __ := reesAlgebraHom φ I J h
  map_mem := by
    intro d x hx i hi
    rw [show ((reesAlgebraHom φ I J h x : reesAlgebra J) : Polynomial S) =
      Polynomial.map φ (x : Polynomial R) from rfl, Polynomial.coeff_map,
      (mem_reesGrading_iff I).mp hx i hi, map_zero]

/-- The homomorphism `reesGradedHom` applies `φ` to the coefficients. -/
@[simp]
theorem coe_reesGradedHom (h : Ideal.map φ I = J) (f : reesAlgebra I) :
    ((reesGradedHom φ I J h f : reesAlgebra J) : Polynomial S) =
      Polynomial.map φ (f : Polynomial R) := rfl

/-- If `g ∘ f` is the identity, then so is its application to the coefficients of a polynomial. -/
private theorem map_map_eq_self {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (g : B →+* A) (hgf : g.comp f = RingHom.id A) (p : Polynomial A) :
    Polynomial.map g (Polynomial.map f p) = p := by
  rw [Polynomial.map_map, hgf, Polynomial.map_id]

/-- If `ψ ∘ φ` is the identity, then so is the composite of the homomorphisms of Rees algebras. -/
theorem reesGradedHom_comp (h : Ideal.map φ I = J) (ψ : S →+* R) (h' : Ideal.map ψ J = I)
    (hψφ : ψ.comp φ = RingHom.id R) :
    (reesGradedHom ψ J I h').comp (reesGradedHom φ I J h) = GradedRingHom.id (reesGrading I) := by
  refine GradedRingHom.ext fun f ↦ Subtype.ext ?_
  exact map_map_eq_self φ ψ hψφ _

/-- If `φ ∘ ψ` is the identity, then the homomorphism of Rees algebras given by `φ` is surjective.
-/
theorem surjective_reesGradedHom (h : Ideal.map φ I = J) (ψ : S →+* R) (h' : Ideal.map ψ J = I)
    (hφψ : φ.comp ψ = RingHom.id S) : Function.Surjective (reesGradedHom φ I J h) := by
  intro g
  refine ⟨reesGradedHom ψ J I h' g, Subtype.ext ?_⟩
  exact map_map_eq_self ψ φ hφψ _

/-- The morphism of blowups given by an isomorphism of rings is an isomorphism. -/
theorem isIso_map_reesGradedHom (h : Ideal.map φ I = J) (ψ : S →+* R) (h' : Ideal.map ψ J = I)
    (hψφ : ψ.comp φ = RingHom.id R) (hφψ : φ.comp ψ = RingHom.id S) :
    IsIso (Proj.map (reesGradedHom φ I J h)
      (Proj.irrelevant_le_map_of_surjective _
        (surjective_reesGradedHom φ I J h ψ h' hφψ))) :=
  Proj.isIso_map _
    (Proj.irrelevant_le_map_of_surjective _ (surjective_reesGradedHom ψ J I h' φ h hψφ))
    (reesGradedHom_comp φ I J h ψ h' hψφ) (reesGradedHom_comp ψ J I h' φ h hφψ)

/-- In degree zero, the homomorphism of Rees algebras given by `φ` is `φ`. -/
theorem gradedZeroRingHom_reesGradedHom (h : Ideal.map φ I = J) :
    (reesGradedHom φ I J h).gradedZeroRingHom.comp (reesGradingZeroEquiv I).toRingHom =
      (reesGradingZeroEquiv J).toRingHom.comp φ := by
  refine RingHom.ext fun r ↦ Subtype.ext (Subtype.ext ?_)
  change Polynomial.map φ ((algebraMap R (reesAlgebra I) r : Polynomial R)) =
    ((algebraMap S (reesAlgebra J) (φ r) : Polynomial S))
  simp

/-- The morphism of blowups given by `φ` is compatible with `Spec φ`. -/
theorem map_reesGradedHom_comp_toSpec (h : Ideal.map φ I = J)
    (hle : HomogeneousIdeal.irrelevant (reesGrading J) ≤
      (HomogeneousIdeal.irrelevant (reesGrading I)).map (reesGradedHom φ I J h)) :
    Proj.map (reesGradedHom φ I J h) hle ≫ toSpec I =
      toSpec J ≫ Spec.map (CommRingCat.ofHom φ) := by
  change Proj.map (reesGradedHom φ I J h) hle ≫
      (Proj.toSpecZero (reesGrading I) ≫
        Spec.map (CommRingCat.ofHom (reesGradingZeroEquiv I).toRingHom)) =
    (Proj.toSpecZero (reesGrading J) ≫
      Spec.map (CommRingCat.ofHom (reesGradingZeroEquiv J).toRingHom)) ≫
      Spec.map (CommRingCat.ofHom φ)
  rw [← Category.assoc, Proj.map_toSpecZero, Category.assoc, Category.assoc, ← Spec.map_comp,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
    gradedZeroRingHom_reesGradedHom]

end DCAG.Blowup

end
