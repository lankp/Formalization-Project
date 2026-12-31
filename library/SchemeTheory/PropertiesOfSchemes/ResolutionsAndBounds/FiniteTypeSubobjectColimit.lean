/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ResolutionsAndBounds/FiniteTypeSubobjectColimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Subobject
public import Mathlib.Topology.Sheaves.LocallySurjective
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeSubobjectExtension
public import SchemeTheory.PropertiesOfSchemes.Scheme.QuasicoherentSubobjectGluing.FiniteTypeCover

/-!
# Quasi-coherent modules as colimits of their submodules of finite type

Let `F` be a quasi-coherent module on a quasi-compact and quasi-separated scheme.

## Main definitions

* `AlgebraicGeometry.isColimitFiniteTypeQuasicoherentSubobjectCocone`: `F` is the colimit of its
  quasi-coherent submodules of finite type ([Stacks, Tag 01PG]).

## Main results

* `AlgebraicGeometry.exists_finiteTypeQuasicoherentSubobject_section`: every section of `F` over a
  quasi-compact open lies in a quasi-coherent submodule of finite type.
* `AlgebraicGeometry.iSup_finiteTypeQuasicoherentSubobject_eq_top`: `F` is the supremum of its
  quasi-coherent submodules of finite type.

## References

* [Stacks Project, Tag 01PF](https://stacks.math.columbia.edu/tag/01PF)
* [Stacks Project, Tag 01PG](https://stacks.math.columbia.edu/tag/01PG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open SheafOfModules

universe u

namespace AlgebraicGeometry

/-- On a quasi-compact and quasi-separated scheme, every section of a quasi-coherent module `F` over
a quasi-compact open lies in a quasi-coherent submodule of `F` of finite type. -/
theorem exists_finiteTypeQuasicoherentSubobject_section {X : Scheme.{u}} (F : X.Modules)
    [CompactSpace X] [QuasiSeparatedSpace X] [F.IsQuasicoherent]
    (W : X.Opens) (hW : IsCompact (W : Set X)) (s : Γ(F, W)) :
    ∃ G : Subobject F, (G : X.Modules).IsQuasicoherent ∧ (G : X.Modules).IsFiniteType ∧
      ∃ t : Γ((G : X.Modules), W), G.arrow.app W t = s := by
  obtain ⟨⟨G, hqc, hft⟩, t, ht⟩ := exists_finiteTypeQuasicoherentSubobject_section_of_extension
    F W s fun G _ _ ↦ exists_finiteTypeQuasicoherentSubobject_extension F W hW G
  exact ⟨G, hqc, hft, t, ht⟩

/-- A section of a submodule is a section of every larger submodule. -/
private lemma exists_section_of_le {X : Scheme.{u}} {F : X.Modules} {A C : Subobject F}
    (h : A ≤ C) (V : X.Opens) (u : Γ((A : X.Modules), V)) :
    ∃ v : Γ((C : X.Modules), V), C.arrow.app V v = A.arrow.app V u :=
  ⟨(Subobject.ofLE A C h).app V u, by
    change ((Subobject.ofLE A C h ≫ C.arrow).app V) u = _
    rw [Subobject.ofLE_arrow]⟩

/-- A quasi-coherent module on a quasi-compact and quasi-separated scheme is the supremum of its
quasi-coherent submodules of finite type. -/
lemma iSup_finiteTypeQuasicoherentSubobject_eq_top
    {X : Scheme.{u}} (F : X.Modules)
    [CompactSpace X] [QuasiSeparatedSpace X] [F.IsQuasicoherent] :
    (⨆ G : FiniteTypeQuasicoherentSubobject F, G.1) = ⊤ := by
  classical
  let J := FiniteTypeQuasicoherentSubobject F
  let S : Subobject F := ⨆ G : J, G.1
  let q : (S : X.Modules) ⟶ F := S.arrow
  let T := SheafOfModules.toSheaf X.ringCatSheaf
  let qSheaf := T.map q
  have hqSheaf : Epi qSheaf := by
    apply (TopCat.Sheaf.isLocallySurjective_iff_epi qSheaf).1
    rw [TopCat.Presheaf.isLocallySurjective_iff]
    intro U t x hx
    obtain ⟨W, hW, hxW, hWU⟩ := exists_isAffineOpen_mem_and_subset hx
    have hWle : W ≤ U := fun y hy ↦ hWU hy
    let sW : Γ(F, W) := F.presheaf.map (homOfLE hWle).op t
    obtain ⟨G, hGqc, hGft, tG, htG⟩ :=
      exists_finiteTypeQuasicoherentSubobject_section F W hW.isCompact sW
    let GJ : J := ⟨G, hGqc, hGft⟩
    obtain ⟨v, hv⟩ := exists_section_of_le (le_iSup (fun G : J ↦ G.1) GJ) W tG
    exact ⟨W, hWle, ⟨v, hv.trans htG⟩, hxW⟩
  have : Epi q := T.epi_of_epi_map hqSheaf
  have : IsIso q := isIso_of_mono_of_epi q
  simpa only [q, Subobject.mk_arrow] using Subobject.mk_eq_top_of_isIso q

/-- A quasi-coherent module on a quasi-compact and quasi-separated scheme is the colimit of its
quasi-coherent submodules of finite type ([Stacks, Tag 01PG]). -/
@[stacks 01PG, ega "I 9.4.9" "quasi-compact scheme"]
noncomputable def isColimitFiniteTypeQuasicoherentSubobjectCocone
    {X : Scheme.{u}} (F : X.Modules)
    [CompactSpace X] [QuasiSeparatedSpace X] [F.IsQuasicoherent] :
    IsColimit (finiteTypeQuasicoherentSubobjectCocone F) := by
  let P := finiteTypeQuasicoherentSubobjectProperty F
  let J := FiniteTypeQuasicoherentSubobject F
  have : ObjectProperty.Small.{u} P :=
    ObjectProperty.Small.of_le (P := P) (Q := ⊤) (fun _ _ ↦ trivial)
  have : LocallySmall.{u} (Subobject F) := CategoryTheory.locallySmall_of_thin
  have : LocallySmall.{u} J := locallySmall_of_faithful P.ι
  have : EssentiallySmall.{u} J := essentiallySmall_of_small_of_locallySmall J
  let e : J ≌ SmallModel.{u} J := equivSmallModel J
  have : IsFiltered (SmallModel.{u} J) := IsFiltered.of_equivalence e
  let D : J ⥤ MonoOver F := P.ι ⋙ Subobject.representative
  have hsup : (⨆ G : SmallModel.{u} J, (e.inverse.obj G).1) = ⊤ := by
    refine top_unique ((iSup_finiteTypeQuasicoherentSubobject_eq_top F).ge.trans
      (iSup_le fun G ↦ ?_))
    exact (P.ι.map (e.unitIso.hom.app G)).le.trans
      (le_iSup (fun G : SmallModel.{u} J ↦ (e.inverse.obj G).1) (e.functor.obj G))
  have htop : Subobject.mk (𝟙 F) =
      ⨆ G : SmallModel.{u} J, Subobject.mk ((e.inverse ⋙ D).obj G).obj.hom := by
    rw [← Subobject.top_eq_id]
    simpa [D, Subobject.mk_arrow] using hsup.symm
  let c : Cocone (D ⋙ MonoOver.forget F) := Cocone.mk (Over.mk (𝟙 F))
    { app G := (MonoOver.forget F).map (MonoOver.leTop (D.obj G))
      naturality _ _ f := Over.OverMorphism.ext (Subobject.underlying_arrow f.hom) }
  have : Mono (c.whisker e.inverse).pt.hom := inferInstanceAs (Mono (𝟙 F))
  have hc : IsColimit ((Over.forget F).mapCocone c) :=
    (IsColimit.whiskerEquivalenceEquiv e.symm).symm
      (IsGrothendieckAbelian.isColimitMapCoconeOfSubobjectMkEqISup (e.inverse ⋙ D)
        (c.whisker e.inverse) htop)
  exact IsColimit.ofIsoColimit hc (Cocone.ext (Iso.refl F) fun _ ↦ Category.comp_id _)

end AlgebraicGeometry
