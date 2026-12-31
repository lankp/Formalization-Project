/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/ImmersionsAndAffine/SchemeTheoreticImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.Topology.Constructible
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.Closure.ImageQuasicoherent

/-!
# Scheme-theoretic image of a section over an open

* `AlgebraicGeometry.isIso_pullback_snd_imageι_comp_of_section`: for a separated morphism `f : X ⟶
  Y` and a section over a retrocompact open `V` of `Y`, the scheme-theoretic image of the section is
  isomorphic to `V` over `V`.

## References

* [Stacks Project, Tag 0CNG](https://stacks.math.columbia.edu/tag/0CNG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry

/-- If an isomorphism followed by `g` is an isomorphism, so is `g`. -/
private theorem isIso_of_hom_comp_eq {C : Type*} [Category C] {A B D : C} (e : A ≅ B)
    {g : B ⟶ D} {k : A ⟶ D} (h : e.hom ≫ g = k) (hk : IsIso k) : IsIso g := by
  have : IsIso (e.hom ≫ g) := h ▸ hk
  exact IsIso.of_isIso_comp_left e.hom g

/-- If the image of the restriction of `s` to `f⁻¹(V)` is isomorphic to `V`, so is the restriction
to `f⁻¹(V)` of the image of `s`. -/
private theorem isIso_pullbackFst_comp_morphismRestrict
    {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Opens) (s : V.toScheme ⟶ X) [QuasiCompact s]
    (hs : IsIso ((s ∣_ f ⁻¹ᵁ V).imageι ≫ f ∣_ V)) :
    IsIso (pullback.fst (f ⁻¹ᵁ V).ι s.imageι ≫ f ∣_ V) :=
  isIso_of_hom_comp_eq (imageMorphismRestrictIso s (f ⁻¹ᵁ V))
    (by rw [← Category.assoc, imageMorphismRestrictIso_hom_fst]) hs

/-- If `g` is separated and `t ≫ g` is an isomorphism, the scheme-theoretic image of `t` is mapped
isomorphically by `g`. -/
private theorem isIso_imageι_comp_of_isIso_comp {T U V : Scheme.{u}} (t : T ⟶ U) (g : U ⟶ V)
    [IsSeparated g] [IsIso (t ≫ g)] : IsIso (t.imageι ≫ g) := by
  have : IsClosedImmersion t := IsClosedImmersion.of_comp t g
  have h : IsIso (t.toImage ≫ t.imageι ≫ g) := by rwa [t.toImage_imageι_assoc]
  exact (isIso_comp_left_iff t.toImage (t.imageι ≫ g)).mp h

/-- **Stacks 0CNG.** Let `f : X ⟶ Y` be separated, `V` a retrocompact open of `Y` and `s` a section
of `f` over `V`. The scheme-theoretic image of `s` is isomorphic to `V` over `V`. -/
@[stacks 0CNG]
lemma isIso_pullback_snd_imageι_comp_of_section {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsSeparated f] (V : Y.Opens) (hV : IsRetrocompact (V : Set Y))
    (s : V.toScheme ⟶ X) (hs : s ≫ f = V.ι) :
    IsIso (pullback.snd (s.imageι ≫ f) V.ι) := by
  let : QuasiCompact V.ι :=
    (quasiCompact_iff_isSpectralMap).2
      ((IsRetrocompact_iff_isSpectralMap_subtypeVal).mp hV)
  let : QuasiCompact s := by
    have hcomp : QuasiCompact (s ≫ f) := by simpa [hs]
    exact QuasiCompact.of_comp s f
  let U : X.Opens := f ⁻¹ᵁ V
  have hD : s ⁻¹ᵁ U = ⊤ := by
    dsimp [U]; rw [← Scheme.Hom.comp_preimage, hs]; simp
  have hcomp : (s ∣_ U) ≫ (f ∣_ V) = (s ⁻¹ᵁ U).ι := by
    apply (cancel_mono V.ι).mp
    rw [Category.assoc, morphismRestrict_ι, morphismRestrict_ι_assoc, hs]
  have : IsIso ((s ∣_ U) ≫ (f ∣_ V)) := by
    rw [hcomp, hD]
    exact V.toScheme.topIso.isIso_hom
  have hfst : IsIso (pullback.fst U.ι s.imageι ≫ f ∣_ V) :=
    isIso_pullbackFst_comp_morphismRestrict f V s (isIso_imageι_comp_of_isIso_comp _ _)
  have : IsIso (s.imageι ∣_ U ≫ f ∣_ V) :=
    isIso_of_hom_comp_eq
      (pullbackSymmetry U.ι s.imageι ≪≫ pullbackRestrictIsoRestrict s.imageι U)
      (by simp [pullbackRestrictIsoRestrict_hom_morphismRestrict_assoc]) hfst
  have : IsIso ((s.imageι ≫ f) ∣_ V) := by rwa [morphismRestrict_comp]
  rw [← pullbackRestrictIsoRestrict_hom_morphismRestrict]
  infer_instance
end AlgebraicGeometry
