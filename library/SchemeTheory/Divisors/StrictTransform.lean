/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/StrictTransform.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Divisors.ReesSheafData
public import SchemeTheory.PropertiesOfSchemes.Sheaves.Modules.SupportedSubmodule

/-!
# Strict transforms along a blowup

Let `f : X ⟶ S` be a morphism of schemes and `b : S' ⟶ S` the blowup of `S` in an ideal sheaf `ℐ`,
with exceptional divisor `E`. The strict transform of a module on `X` is the quotient of its
pullback to `X ×_S S'` by the sections with support in the inverse image of `E`. The strict
transform of `X` is the closed subscheme of `X ×_S S'` given by the functions with such support.

## Main definitions

* `DCAG.Blowup.blowUpPullback`: the base change `X ×_S S'`.
* `DCAG.Blowup.exceptionalPullbackSet`: the inverse image of `E`, with complement
  `DCAG.Blowup.exceptionalPullbackCompl`.
* `DCAG.Blowup.strictTransformSheaf`: the strict transform of a module.
* `DCAG.Blowup.strictTransform`: the strict transform of `X`, with ideal
  `DCAG.Blowup.strictTransformIdeal`.

## Main results

* `DCAG.Blowup.strictTransformIdeal_eq_ker`: the strict transform of `X` is the closure of the
  complement of the inverse image of `E`.

## References

* [Stacks Project, Tag 07ZP](https://stacks.math.columbia.edu/tag/07ZP)
* [Stacks Project, Tag 080D](https://stacks.math.columbia.edu/tag/080D)
* [Stacks Project, Tag 084L](https://stacks.math.columbia.edu/tag/084L)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.SheafOfModules

/-- Let `V` be the complement of a subset `Z` of a scheme. The functions on `U` with support in `Z`
are the kernel of the restriction to `V`. -/
theorem supportedSectionsSubmodule_unit_eq_ker {T : Scheme.{u}} (Z : Set T) {V : T.Opens}
    (hV : (V : Set T) = Zᶜ) (U : T.Opens) :
    (supportedSectionsSubmodule Z
      (_root_.SheafOfModules.unit T.ringCatSheaf)).toSubmodule.obj (op U) =
      RingHom.ker ((Scheme.Opens.ι V).app U).hom := by
  obtain ⟨W, i, hWset, hker⟩ : ∃ (W : T.Opens) (i : op U ⟶ op W),
      (W : Set T) = (U : Set T) ∩ Zᶜ ∧
        RingHom.ker ((Scheme.Opens.ι V).app U).hom = RingHom.ker (T.presheaf.map i).hom := by
    refine ⟨V.ι ''ᵁ (V.ι ⁻¹ᵁ U),
      (homOfLE (x := V.ι ''ᵁ V.ι ⁻¹ᵁ U) (Set.image_preimage_subset _ _)).op, ?_, ?_⟩
    · rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
        TopologicalSpace.Opens.coe_inf, hV]
      exact Set.inter_comm _ _
    · exact congrArg (fun k ↦ RingHom.ker (CommRingCat.Hom.hom k)) (Scheme.Opens.ι_app V U)
  rw [hker]
  exact SetLike.ext fun s ↦ mem_supportedSectionsSubmodule_iff_map_eq_zero Z _ i hWset s

end AlgebraicGeometry.SheafOfModules

namespace DCAG.Blowup

variable {X S : Scheme.{u}} (f : X ⟶ S) (ℐ : S.IdealSheafData)

/-- The base change of `X` to the blowup of `S` in `ℐ`. -/
abbrev blowUpPullback : Scheme.{u} := pullback f (blowUpToBase ℐ)

/-- The projection of `X ×_S S'` to `X`. -/
abbrev blowUpPullbackToSource : blowUpPullback f ℐ ⟶ X := pullback.fst f (blowUpToBase ℐ)

/-- The projection of `X ×_S S'` to the blowup. -/
abbrev blowUpPullbackToBlowUp : blowUpPullback f ℐ ⟶ blowUp ℐ := pullback.snd f (blowUpToBase ℐ)

/-- The inverse image of the exceptional divisor in `X ×_S S'`. -/
abbrev exceptionalPullbackSet : Set (blowUpPullback f ℐ) :=
  (blowUpPullbackToBlowUp f ℐ).base ⁻¹' (exceptionalIdeal ℐ).support

/-- The inverse image of the exceptional divisor is closed. -/
theorem isClosed_exceptionalPullbackSet : IsClosed (exceptionalPullbackSet f ℐ) :=
  (exceptionalIdeal ℐ).support.isClosed.preimage (blowUpPullbackToBlowUp f ℐ).continuous

/-- The complement of the inverse image of the exceptional divisor. -/
def exceptionalPullbackCompl : (blowUpPullback f ℐ).Opens :=
  ⟨(exceptionalPullbackSet f ℐ)ᶜ, (isClosed_exceptionalPullbackSet f ℐ).isOpen_compl⟩

/-- The set of points of `exceptionalPullbackCompl` is the complement of `exceptionalPullbackSet`.
-/
@[simp]
theorem coe_exceptionalPullbackCompl :
    (exceptionalPullbackCompl f ℐ : Set (blowUpPullback f ℐ)) =
      (exceptionalPullbackSet f ℐ)ᶜ :=
  rfl

/-- The inverse image of the exceptional divisor in `X ×_S S'` is that of the support of `ℐ`. -/
theorem exceptionalPullbackSet_eq_preimage_support :
    exceptionalPullbackSet f ℐ =
      (blowUpPullbackToBlowUp f ℐ ≫ blowUpToBase ℐ).base ⁻¹' ℐ.support :=
  congrArg (fun Z : TopologicalSpace.Closeds (blowUp ℐ) ↦
    (blowUpPullbackToBlowUp f ℐ).base ⁻¹' (Z : Set (blowUp ℐ)))
    (Scheme.IdealSheafData.support_comap ℐ (blowUpToBase ℐ))

/-- The strict transform of a module `ℱ` on `X`: the quotient of its pullback to `X ×_S S'` by the
sections with support in the inverse image of the exceptional divisor. -/
@[stacks 080D "strict transform of a module"]
abbrev strictTransformSheaf (ℱ : X.Modules) : (blowUpPullback f ℐ).Modules :=
  cokernel (SheafOfModules.supportedSectionsSubmodule (exceptionalPullbackSet f ℐ)
    ((Scheme.Modules.pullback (blowUpPullbackToSource f ℐ)).obj ℱ)).ι

/-- The ideal sheaf of the functions on `X ×_S S'` with support in the inverse image of the
exceptional divisor. -/
@[stacks 080D "ideal of the strict transform of a scheme"]
def strictTransformIdeal : (blowUpPullback f ℐ).IdealSheafData :=
  Scheme.IdealSheafData.ofIdeals fun U ↦
    (SheafOfModules.supportedSectionsSubmodule (exceptionalPullbackSet f ℐ)
      (SheafOfModules.unit (blowUpPullback f ℐ).ringCatSheaf)).toSubmodule.obj (op U.1)

/-- The ideal of the strict transform is the kernel of the restriction to the complement of the
inverse image of the exceptional divisor. -/
theorem strictTransformIdeal_eq_ker :
    strictTransformIdeal f ℐ = (Scheme.Opens.ι (exceptionalPullbackCompl f ℐ)).ker := by
  rw [strictTransformIdeal, Scheme.Hom.ker]
  exact congrArg Scheme.IdealSheafData.ofIdeals
    (funext fun U ↦ SheafOfModules.supportedSectionsSubmodule_unit_eq_ker _ rfl U.1)

/-- The strict transform of `X`: the closed subscheme of `X ×_S S'` given by the functions with
support in the inverse image of the exceptional divisor. -/
@[stacks 080D "strict transform of a scheme"]
abbrev strictTransform : Scheme.{u} := (strictTransformIdeal f ℐ).subscheme

/-- The inclusion of the strict transform of `X` in `X ×_S S'`. -/
def strictTransformι : strictTransform f ℐ ⟶ blowUpPullback f ℐ :=
  (strictTransformIdeal f ℐ).subschemeι

/-- The inclusion of the strict transform of `X` in `X ×_S S'` is a closed immersion. -/
instance : IsClosedImmersion (strictTransformι f ℐ) :=
  inferInstanceAs (IsClosedImmersion (strictTransformIdeal f ℐ).subschemeι)

end DCAG.Blowup

end
