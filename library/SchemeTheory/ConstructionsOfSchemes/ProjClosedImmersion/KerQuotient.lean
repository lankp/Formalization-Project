/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjClosedImmersion/KerQuotient.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Preliminaries.CommutativeAlgebra.GradedAlgebra.NoetherianModel
public import SchemeTheory.ConstructionsOfSchemes.ProjClosedImmersion.Quotient
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjSituation.MapBaseChange
public import SchemeTheory.Divisors.ProjRegrading

/-!
# A surjection of graded rings is the quotient by its kernel

Let `f : 𝒜 →+*ᵍ ℬ` be a surjective map of graded rings.  Then `𝒜 ⧸ ker f ≅ ℬ` as graded
rings, and `Proj ℬ ⟶ Proj 𝒜` is the isomorphism `Proj ℬ ≅ Proj (𝒜 ⧸ ker f)` followed by the closed
immersion into `Proj 𝒜`.

## Main definitions

* `DCAG.GradedKerQuotient.homogeneousKer`: the kernel of `f`, as a homogeneous ideal.
* `DCAG.GradedKerQuotient.desc`: the map `𝒜 ⧸ ker f →+*ᵍ ℬ`.
* `DCAG.GradedKerQuotient.inv`: its inverse.
* `DCAG.GradedKerQuotient.projIso`: the isomorphism `Proj ℬ ≅ Proj (𝒜 ⧸ ker f)`.

## Main results

* `DCAG.GradedKerQuotient.projMap_eq`: the factorization of `Proj ℬ ⟶ Proj 𝒜`.

## References

* [Stacks Project, Tag 01N0](https://stacks.math.columbia.edu/tag/01N0)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory HomogeneousIdeal
open DCAG.HomogeneousIdeal

namespace DCAG.GradedKerQuotient

universe u

variable {σ τ A B : Type u} [CommRing A] [CommRing B]
  [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
  (𝒜 : ℕ → σ) (ℬ : ℕ → τ) [GradedRing 𝒜] [GradedRing ℬ]

/-- The kernel of a map of graded rings, as a homogeneous ideal. -/
def homogeneousKer (f : 𝒜 →+*ᵍ ℬ) : HomogeneousIdeal 𝒜 :=
  ⟨RingHom.ker (f : A →+* B), DCAG.GradedModel.isHomogeneous_ker 𝒜 ℬ f⟩

/-- An element lies in the kernel of `f` if and only if `f` sends it to zero. -/
theorem mem_homogeneousKer_iff (f : 𝒜 →+*ᵍ ℬ) (x : A) :
    x ∈ (homogeneousKer 𝒜 ℬ f).toIdeal ↔ f x = 0 := RingHom.mem_ker

/-- The ring map `𝒜 ⧸ ker f → ℬ` induced by `f`. -/
def descRingHom (f : 𝒜 →+*ᵍ ℬ) : (A ⧸ (homogeneousKer 𝒜 ℬ f).toIdeal) →+* B :=
  Ideal.Quotient.lift _ (f : A →+* B) fun _ ha ↦ ha

/-- The map `𝒜 ⧸ ker f → ℬ` sends the class of `a` to `f a`. -/
@[simp]
theorem descRingHom_mk (f : 𝒜 →+*ᵍ ℬ) (a : A) :
    descRingHom 𝒜 ℬ f (Ideal.Quotient.mk (homogeneousKer 𝒜 ℬ f).toIdeal a) = f a :=
  Ideal.Quotient.lift_mk _ _ _

/-- The map `𝒜 ⧸ ker f → ℬ` is injective. -/
theorem injective_descRingHom (f : 𝒜 →+*ᵍ ℬ) : Function.Injective (descRingHom 𝒜 ℬ f) :=
  RingHom.kerLift_injective (f : A →+* B)

/-- If `f` is surjective, so is `𝒜 ⧸ ker f → ℬ`. -/
theorem surjective_descRingHom (f : 𝒜 →+*ᵍ ℬ) (hf : Function.Surjective f) :
    Function.Surjective (descRingHom 𝒜 ℬ f) :=
  Ideal.Quotient.lift_surjective_of_surjective _ _ hf

/-- The isomorphism of rings `𝒜 ⧸ ker f ≃ ℬ` for a surjective `f`. -/
def descRingEquiv (f : 𝒜 →+*ᵍ ℬ) (hf : Function.Surjective f) :
    (A ⧸ (homogeneousKer 𝒜 ℬ f).toIdeal) ≃+* B :=
  RingEquiv.ofBijective (descRingHom 𝒜 ℬ f)
    ⟨injective_descRingHom 𝒜 ℬ f, surjective_descRingHom 𝒜 ℬ f hf⟩

/-- The isomorphism `descRingEquiv` is the map `descRingHom`. -/
theorem descRingEquiv_apply (f : 𝒜 →+*ᵍ ℬ) (hf : Function.Surjective f)
    (x : A ⧸ (homogeneousKer 𝒜 ℬ f).toIdeal) :
    descRingEquiv 𝒜 ℬ f hf x = descRingHom 𝒜 ℬ f x := rfl

/-- The map of graded rings `𝒜 ⧸ ker f → ℬ` induced by `f`. -/
def desc (f : 𝒜 →+*ᵍ ℬ) : quotientGrading (homogeneousKer 𝒜 ℬ f) →+*ᵍ ℬ where
  __ := descRingHom 𝒜 ℬ f
  map_mem := by
    rintro i x ⟨a, ha, rfl⟩
    exact (descRingHom_mk 𝒜 ℬ f a) ▸ f.map_mem ha

/-- The map of graded rings `𝒜 ⧸ ker f → ℬ` sends the class of `a` to `f a`. -/
@[simp]
theorem desc_mk (f : 𝒜 →+*ᵍ ℬ) (a : A) :
    desc 𝒜 ℬ f (Ideal.Quotient.mk (homogeneousKer 𝒜 ℬ f).toIdeal a) = f a :=
  descRingHom_mk 𝒜 ℬ f a

/-- The map `f` is the quotient map followed by `𝒜 ⧸ ker f → ℬ`. -/
theorem desc_comp_quotientMk (f : 𝒜 →+*ᵍ ℬ) :
    (desc 𝒜 ℬ f).comp (quotientMk (homogeneousKer 𝒜 ℬ f)) = f :=
  GradedRingHom.ext fun a ↦ desc_mk 𝒜 ℬ f a

/-- The inverse `ℬ → 𝒜 ⧸ ker f` of `desc 𝒜 ℬ f` for a surjective `f`, as a map of graded rings. -/
def inv (f : 𝒜 →+*ᵍ ℬ) (hf : Function.Surjective f) :
    ℬ →+*ᵍ quotientGrading (homogeneousKer 𝒜 ℬ f) where
  __ := (descRingEquiv 𝒜 ℬ f hf).symm.toRingHom
  map_mem := by
    intro i y hy
    obtain ⟨a, ha⟩ :=
      Proj.gradedAddHom_surjective_of_surjective f hf i ⟨y, hy⟩
    have hay : f (a : A) = y := congrArg Subtype.val ha
    have hmk : (descRingEquiv 𝒜 ℬ f hf).symm y =
        Ideal.Quotient.mk (homogeneousKer 𝒜 ℬ f).toIdeal (a : A) := by
      rw [← hay, ← descRingHom_mk 𝒜 ℬ f (a : A),
        ← descRingEquiv_apply 𝒜 ℬ f hf, RingEquiv.symm_apply_apply]
    exact hmk ▸ mk_mem_quotientGrading _ a.2

/-- The composite `𝒜 ⧸ ker f → ℬ → 𝒜 ⧸ ker f` is the identity. -/
theorem inv_comp_desc (f : 𝒜 →+*ᵍ ℬ) (hf : Function.Surjective f) :
    (inv 𝒜 ℬ f hf).comp (desc 𝒜 ℬ f) =
      GradedRingHom.id (quotientGrading (homogeneousKer 𝒜 ℬ f)) :=
  GradedRingHom.ext fun x ↦ (descRingEquiv 𝒜 ℬ f hf).symm_apply_apply x

/-- The composite `ℬ → 𝒜 ⧸ ker f → ℬ` is the identity. -/
theorem desc_comp_inv (f : 𝒜 →+*ᵍ ℬ) (hf : Function.Surjective f) :
    (desc 𝒜 ℬ f).comp (inv 𝒜 ℬ f hf) = GradedRingHom.id ℬ :=
  GradedRingHom.ext fun y ↦ (descRingEquiv 𝒜 ℬ f hf).apply_symm_apply y

/-- The irrelevant ideal of `ℬ` is generated by the image of that of `𝒜 ⧸ ker f`. -/
theorem irrelevant_le_map_desc (f : 𝒜 →+*ᵍ ℬ) (hf : Function.Surjective f) :
    ℬ₊ ≤ (quotientGrading (homogeneousKer 𝒜 ℬ f))₊.map (desc 𝒜 ℬ f) :=
  DCAG.GradedRegrading.irrelevant_le_map_of_comp_eq_id (desc_comp_inv 𝒜 ℬ f hf)

/-- The irrelevant ideal of `𝒜 ⧸ ker f` is generated by the image of that of `ℬ`. -/
theorem irrelevant_le_map_inv (f : 𝒜 →+*ᵍ ℬ) (hf : Function.Surjective f) :
    (quotientGrading (homogeneousKer 𝒜 ℬ f))₊ ≤ ℬ₊.map (inv 𝒜 ℬ f hf) :=
  DCAG.GradedRegrading.irrelevant_le_map_of_comp_eq_id (inv_comp_desc 𝒜 ℬ f hf)

/-- The isomorphism `Proj ℬ ≅ Proj (𝒜 ⧸ ker f)` for a surjective `f`. -/
def projIso (f : 𝒜 →+*ᵍ ℬ) (hf : Function.Surjective f) :
    AlgebraicGeometry.Proj ℬ ≅
      AlgebraicGeometry.Proj (quotientGrading (homogeneousKer 𝒜 ℬ f)) :=
  @asIso _ _ _ _ _ (Proj.isIso_map (irrelevant_le_map_desc 𝒜 ℬ f hf)
    (irrelevant_le_map_inv 𝒜 ℬ f hf) (inv_comp_desc 𝒜 ℬ f hf) (desc_comp_inv 𝒜 ℬ f hf))

/-- The isomorphism `projIso` is induced by `𝒜 ⧸ ker f → ℬ`. -/
theorem projIso_hom (f : 𝒜 →+*ᵍ ℬ) (hf : Function.Surjective f) :
    (projIso 𝒜 ℬ f hf).hom = Proj.map (desc 𝒜 ℬ f) (irrelevant_le_map_desc 𝒜 ℬ f hf) := rfl

/-- The irrelevant ideal of `𝒜 ⧸ ker f` is generated by the image of that of `𝒜`. -/
theorem irrelevant_le_map_quotientMk (f : 𝒜 →+*ᵍ ℬ) :
    (quotientGrading (homogeneousKer 𝒜 ℬ f))₊ ≤ 𝒜₊.map (quotientMk (homogeneousKer 𝒜 ℬ f)) :=
  Proj.irrelevant_le_map_of_surjective _ (surjective_quotientMk _)

/-- For a surjective `f`, the morphism `Proj ℬ ⟶ Proj 𝒜` is the isomorphism
`Proj ℬ ≅ Proj (𝒜 ⧸ ker f)` followed by the morphism induced by the quotient map. -/
theorem projMap_eq (f : 𝒜 →+*ᵍ ℬ) (hf : Function.Surjective f) (hirr : ℬ₊ ≤ 𝒜₊.map f) :
    Proj.map f hirr = (projIso 𝒜 ℬ f hf).hom ≫
      Proj.map (quotientMk (homogeneousKer 𝒜 ℬ f)) (irrelevant_le_map_quotientMk 𝒜 ℬ f) := by
  rw [projIso_hom, ← Proj.map_comp]
  exact Proj.map_congr (desc_comp_quotientMk 𝒜 ℬ f) _ hirr

end DCAG.GradedKerQuotient
