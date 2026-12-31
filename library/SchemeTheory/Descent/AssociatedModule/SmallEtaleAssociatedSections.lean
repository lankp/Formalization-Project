/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/SmallEtaleAssociatedSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.AssociatedModule.SmallEtaleLocalBijectivity

/-!
# The associated module on the small étale site as a sheaf of sections

Let `𝓕` be a quasi-coherent module on a scheme `S`. The associated module `𝓕^a` on the small étale
site of `S` is the sheaf `(g : T ⟶ S) ↦ Γ(T, g^* 𝓕)`.

## Main definitions

* `AlgebraicGeometry.SmallEtale.associatedSectionsSheaf`: the sheaf `(g : T ⟶ S) ↦ Γ(T, g^* 𝓕)`.
* `AlgebraicGeometry.SmallEtale.associatedModuleIsoSectionsSheaf`: its isomorphism with `𝓕^a`.

## References

* [Stacks Project, Tag 03DS](https://stacks.math.columbia.edu/tag/03DS)
* [Stacks Project, Tag 03DT](https://stacks.math.columbia.edu/tag/03DT)
* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
* [Stacks Project, Tag 070S](https://stacks.math.columbia.edu/tag/070S)
-/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  (F : S.Modules) [F.IsQuasicoherent]

/-- The sheaf of modules `(g : T ⟶ S) ↦ Γ(T, g^* 𝓕)` on the small étale site of `S`, for a
quasi-coherent module `𝓕` on `S`. -/
noncomputable def associatedSectionsSheaf :
    SheafOfModules.{u} (structureSheaf B S hS) :=
  ⟨sectionsPresheafOfModules B S hS F, isSheaf_sectionsPresheafOfModules B S hS F⟩

/-- The underlying presheaf of modules of `associatedSectionsSheaf`. -/
@[simp]
theorem associatedSectionsSheaf_val :
    (associatedSectionsSheaf B S hS F).val = sectionsPresheafOfModules B S hS F :=
  rfl

/-- The associated module `𝓕^a` of a quasi-coherent module `𝓕` on `S` is isomorphic to the sheaf
`(g : T ⟶ S) ↦ Γ(T, g^* 𝓕)` on the small étale site. -/
noncomputable def associatedModuleIsoSectionsSheaf :
    (associatedModule B S hS).obj F ≅ associatedSectionsSheaf B S hS F :=
  (associatedModuleSheafificationIso B S hS).app F ≪≫
    @asIso _ _ _ _ _ (isIso_sheafification_map_sectionsComparison B S hS F) ≪≫
      (asIso ((PresheafOfModules.sheafificationAdjunction
        (𝟙 (structureSheaf B S hS).obj)).counit)).app (associatedSectionsSheaf B S hS F)

end AlgebraicGeometry.SmallEtale

end
