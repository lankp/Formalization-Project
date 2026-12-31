/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/AlmostBlowUp/IsomorphismAwayFromCenter.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import SchemeTheory.Divisors.EffectiveCartier
public import SchemeTheory.Divisors.IsomorphismOffCenter.Basic
public import SchemeTheory.MoreOnFlatness.MoreMorphisms.AlmostBlowUp.SupportedSections
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint

/-!
# Closed subschemes that are isomorphisms outside a closed subset

Let $Z$ be a closed subset of a scheme $X$. The ideal of sections supported on $Z$ is the kernel of
the inclusion of the complement. It is the largest ideal sheaf whose closed subscheme is $X$ over
the complement of $Z$.

## Main results

* `AlgebraicGeometry.supportedSectionsIdeal_eq_complementKernel`
* `AlgebraicGeometry.restrict_isIso_iff_comap_bot`: a closed subscheme is everything over an open if
  and only if the restriction of its ideal is zero
* `AlgebraicGeometry.isIso_restrict_iff_le_supportedSectionsIdeal`

## References

* [Stacks Project, Tag 0EV6](https://stacks.math.columbia.edu/tag/0EV6)
* [Stacks Project, Tag 0EV8](https://stacks.math.columbia.edu/tag/0EV8)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The ideal of sections supported on a closed subset is the kernel of the inclusion of its
complement. -/
theorem supportedSectionsIdeal_eq_complementKernel {X : Scheme.{u}} (Z : Set X)
    (hZ : IsClosed Z) :
    supportedSectionsIdeal Z =
      (Scheme.Opens.ι (X := X) ⟨Zᶜ, hZ.isOpen_compl⟩).ker := by
  let U : X.Opens := ⟨Zᶜ, hZ.isOpen_compl⟩
  let j : U.toScheme ⟶ X := U.ι
  let F := SheafOfModules.unit X.ringCatSheaf
  let N := Scheme.Modules.supportedSectionsSubmodule Z F
  have hN (V : X.affineOpens) : N.toSubmodule.obj (op V.1) =
      RingHom.ker (j.app V.1).hom := by
    ext s
    change s ∈ (Scheme.Modules.supportedSectionsSubmodule Z
      (SheafOfModules.unit X.ringCatSheaf)).toSubmodule.obj (op V.1) ↔
        (j.app V.1).hom s = 0
    convert supported_iff_restrict_eq_zero Z hZ
      (SheafOfModules.unit X.ringCatSheaf) V.1 s using 1
    rfl
  change Scheme.IdealSheafData.ofIdeals
      (fun V : X.affineOpens => N.toSubmodule.obj (op V.1)) =
    Scheme.IdealSheafData.ofIdeals
      (fun V : X.affineOpens => RingHom.ker (j.app V.1).hom)
  exact congrArg _ (funext hN)

/-- The closed immersion of an ideal sheaf is an isomorphism over an open `U` if and only if the
inverse image of the ideal sheaf on `U` is zero. -/
theorem restrict_isIso_iff_comap_bot {X : Scheme.{u}} (J : X.IdealSheafData)
    (U : X.Opens) :
    IsIso (J.subschemeι ∣_ U) ↔ J.comap U.ι = ⊥ := by
  let e : (J.comap U.ι).subscheme ≅ (J.subschemeι ⁻¹ᵁ U).toScheme :=
    J.comapIso U.ι ≪≫ CategoryTheory.Limits.pullbackSymmetry U.ι J.subschemeι ≪≫
      pullbackRestrictIsoRestrict J.subschemeι U
  have he : e.hom ≫ (J.subschemeι ∣_ U) = (J.comap U.ι).subschemeι := by
    simp [e]
  rw [← isIso_comp_left_iff e.hom (J.subschemeι ∣_ U), he,
    IsClosedImmersion.isIso_iff_ker_eq_bot, Scheme.IdealSheafData.ker_subschemeι]

/-- The closed immersion of an ideal sheaf is an isomorphism over the complement of a closed subset
`Z` if and only if the ideal sheaf is contained in the ideal of sections supported on `Z`. -/
@[stacks 0EV8 "(1) iff (2)"]
theorem isIso_restrict_iff_le_supportedSectionsIdeal {X : Scheme.{u}} (Z : Set X)
    (hZ : IsClosed Z) (J : X.IdealSheafData) :
    IsIso (J.subschemeι ∣_ (⟨Zᶜ, hZ.isOpen_compl⟩ : X.Opens)) ↔
      J ≤ supportedSectionsIdeal Z := by
  rw [restrict_isIso_iff_comap_bot, supportedSectionsIdeal_eq_complementKernel Z hZ,
    ← Scheme.IdealSheafData.map_bot (Scheme.Opens.ι (X := X) ⟨Zᶜ, hZ.isOpen_compl⟩),
    Scheme.IdealSheafData.le_map_iff_comap_le, le_bot_iff]

end AlgebraicGeometry

end
