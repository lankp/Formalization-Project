/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Scheme/QuasicoherentSubobjectGluing/FiniteTypeCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeSubobjects

/-!
# Sections in quasi-coherent submodules of finite type

## Main results

* `AlgebraicGeometry.exists_finiteTypeQuasicoherentSubobject_section_of_extension`: let `F` be a
  quasi-coherent module on a scheme and `W` an open such that every quasi-coherent submodule of
  finite type of `F|_W` extends to one of `F`. Then every section of `F` over `W` lies in a
  quasi-coherent submodule of `F` of finite type.

## References

* [Stacks Project, Tag 01PG](https://stacks.math.columbia.edu/tag/01PG)
* [Stacks Project, Tag 01PF](https://stacks.math.columbia.edu/tag/01PF)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry

universe u

variable {X : Scheme.{u}}

/-- The global sections of the restriction of `M` to `W` are the sections of `M` over `W`. -/
def restrictTopIso (M : X.Modules) (W : X.Opens) :
    Γ(M.restrict W.ι, ⊤) ≅ Γ(M, W) :=
  M.restrictAppIso W.ι ⊤ ≪≫ M.presheaf.mapIso (eqToIso (by simp)).op

/-- The isomorphism `restrictTopIso` is natural in the module. -/
lemma restrictTopIso_naturality {M N : X.Modules} (φ : M ⟶ N) (W : X.Opens) :
    ((Scheme.Modules.restrictFunctor W.ι).map φ).app ⊤ ≫ (restrictTopIso N W).hom =
      (restrictTopIso M W).hom ≫ φ.app W := by
  change φ.app (W.ι ''ᵁ ⊤) ≫ N.presheaf.map _ = M.presheaf.map _ ≫ φ.app W
  exact (φ.mapPresheaf.naturality _).symm

/-- The compatible family of sections given by a global section. -/
private def sectionsOfTop (M : X.Modules) (sTop : Γ(M, ⊤)) : M.sections :=
  M.val.sectionsMk (fun U ↦ M.val.map (homOfLE (le_top (a := U.unop))).op sTop)
    (by
      intro U V f
      change M.val.presheaf.map f
        (M.val.presheaf.map (homOfLE (le_top (a := U.unop))).op sTop) = _
      exact (M.val.presheaf.map_comp_apply _ f sTop).symm.trans
        (congrArg (fun j ↦ M.val.presheaf.map j sTop) (Subsingleton.elim _ _)))

/-- The family `sectionsOfTop M s` has the value `s` on the whole space. -/
private lemma sectionsOfTop_top (M : X.Modules) (sTop : Γ(M, ⊤)) :
    (sectionsOfTop M sTop).val (op ⊤) = sTop := by
  change M.val.presheaf.map (homOfLE (le_top (a := (⊤ : X.Opens)))).op sTop = sTop
  exact congr($(M.val.presheaf.map_id (op ⊤)) sTop)

/-- A section of a quasi-coherent module `F` over `W` lies in a quasi-coherent submodule of finite
type of `F|_W`. -/
private lemma exists_finiteTypeQuasicoherentSubobject_of_section
    (F : X.Modules) [F.IsQuasicoherent] (W : X.Opens) (s : Γ(F, W)) :
    ∃ (I : Subobject (F.restrict W.ι)) (_ : (I : W.toScheme.Modules).IsQuasicoherent)
      (_ : (I : W.toScheme.Modules).IsFiniteType) (y : Γ((I : W.toScheme.Modules), ⊤)),
      (restrictTopIso F W).hom (I.arrow.app ⊤ y) = s := by
  let Fw : W.toScheme.Modules := F.restrict W.ι
  let O : W.toScheme.Modules := SheafOfModules.unit W.toScheme.ringCatSheaf
  have : O.IsQuasicoherent := (unit_isQuasicoherent_and_isFiniteType (X := W.toScheme)).1
  have : O.IsFiniteType := (unit_isQuasicoherent_and_isFiniteType (X := W.toScheme)).2
  let sTop : Γ(Fw, ⊤) := (restrictTopIso F W).inv s
  let sLoc : Fw.sections := sectionsOfTop Fw sTop
  let f : O ⟶ Fw := Fw.unitHomEquiv.symm sLoc
  let I : Subobject Fw := imageSubobject f
  let g : O ⟶ (I : W.toScheme.Modules) := factorThruImageSubobject f
  let t : (I : W.toScheme.Modules).sections := (I : W.toScheme.Modules).unitHomEquiv g
  refine ⟨I, imageSubobject_isQuasicoherent f, imageSubobject_isFiniteType f,
    t.val (op ⊤), ?_⟩
  have h : I.arrow.app ⊤ (t.val (op ⊤)) = sTop := by
    change (SheafOfModules.sectionsMap I.arrow t).val (op ⊤) = sTop
    rw [← SheafOfModules.unitHomEquiv_comp_apply g I.arrow]
    refine (congrArg (fun φ : O ⟶ Fw ↦ (Fw.unitHomEquiv φ).val (op ⊤))
      (imageSubobject_arrow_comp f)).trans ?_
    exact (congrArg (fun z : Fw.sections ↦ z.val (op ⊤))
      (Fw.unitHomEquiv.apply_symm_apply sLoc)).trans (sectionsOfTop_top Fw sTop)
  rw [h]
  exact (restrictTopIso F W).inv_hom_id_apply s

/-- Let `F` be a quasi-coherent module and `W` an open such that every quasi-coherent submodule of
finite type of `F|_W` extends to one of `F`. Then every section of `F` over `W` lies in a
quasi-coherent submodule of `F` of finite type. -/
theorem exists_finiteTypeQuasicoherentSubobject_section_of_extension
    (F : X.Modules) [F.IsQuasicoherent] (W : X.Opens) (s : Γ(F, W))
    (hext : ∀ G : Subobject (F.restrict W.ι),
      (G : W.toScheme.Modules).IsQuasicoherent → (G : W.toScheme.Modules).IsFiniteType →
      ∃ G' : Subobject F, (G' : X.Modules).IsQuasicoherent ∧ (G' : X.Modules).IsFiniteType ∧
        ∃ e : (G' : X.Modules).restrict W.ι ≅ (G : W.toScheme.Modules),
          (Scheme.Modules.restrictFunctor W.ι).map G'.arrow = e.hom ≫ G.arrow) :
    ∃ (G : FiniteTypeQuasicoherentSubobject F) (z : Γ((G.1 : X.Modules), W)),
      G.1.arrow.app W z = s := by
  obtain ⟨I, hIqc, hIft, y, hy⟩ := exists_finiteTypeQuasicoherentSubobject_of_section F W s
  obtain ⟨G', hG'qc, hG'ft, e, he⟩ := hext I hIqc hIft
  refine ⟨⟨G', hG'qc, hG'ft⟩,
    (restrictTopIso (G' : X.Modules) W).hom (e.inv.app ⊤ y), ?_⟩
  have hnat := ConcreteCategory.congr_hom
    (restrictTopIso_naturality (G'.arrow) W) (e.inv.app ⊤ y)
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnat
  have hid : Scheme.Modules.Hom.app e.hom ⊤ (Scheme.Modules.Hom.app e.inv ⊤ y) = y := by
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, e.inv_hom_id]
    simp
  rwa [← hnat, he, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, hid]

end AlgebraicGeometry
