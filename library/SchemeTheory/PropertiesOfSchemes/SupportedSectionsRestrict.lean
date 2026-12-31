/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/SupportedSectionsRestrict.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.MoreOnFlatness.Flattening.SupportedSectionsFlatPullback

/-!
# Sections with support, isomorphisms and restriction to an open

Let `Z` be a subset of a scheme `X` and `F` a module.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.supportedSectionsRestrictIso`: the submodule of sections with
  support in `Z` commutes with restriction along an open immersion.
* `AlgebraicGeometry.Scheme.Modules.pullbackSupportedQuotientIso`: so does the quotient by it.

## Main results

* `AlgebraicGeometry.Scheme.Modules.mem_supportedSectionsSubmodule_iso_iff`: isomorphisms preserve
  sections with support in `Z`.

## References

* [Stacks Project, Tag 084L](https://stacks.math.columbia.edu/tag/084L)
* [Stacks Project, Tag 080D](https://stacks.math.columbia.edu/tag/080D)
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- A section has support in `Z` if and only if its image under an isomorphism has. -/
lemma mem_supportedSectionsSubmodule_iso_iff (Z : Set X) {F G : X.Modules} (e : F ≅ G)
    (U : X.Opens) (s : Γ(F, U)) :
    e.hom.app U s ∈ (supportedSectionsSubmodule Z G).toSubmodule.obj (op U) ↔
      s ∈ (supportedSectionsSubmodule Z F).toSubmodule.obj (op U) := by
  refine ⟨fun hs ↦ ?_, map_mem_supportedSectionsSubmodule Z e.hom U s⟩
  have ht := map_mem_supportedSectionsSubmodule Z e.inv U (e.hom.app U s) hs
  have hcancel : e.inv.app U (e.hom.app U s) = s :=
    ConcreteCategory.congr_hom
      (congrArg (fun k : F ⟶ F ↦ k.val.app (op U)) e.hom_inv_id) s
  rwa [hcancel] at ht

/-- A section of the restriction of `F` along an open immersion `j` has support in the preimage of
`Z` if and only if the section of `F` over the image has support in `Z`. -/
lemma mem_supportedSectionsSubmodule_restrict_iff {Y : Scheme.{u}} (j : Y ⟶ X)
    [IsOpenImmersion j] (Z : Set X) (F : X.Modules) (U : Y.Opens) (s : Γ(F.restrict j, U)) :
    s ∈ (supportedSectionsSubmodule (j.base ⁻¹' Z) (F.restrict j)).toSubmodule.obj (op U) ↔
      (restrictAppIso j F U).hom s ∈
        (supportedSectionsSubmodule Z F).toSubmodule.obj (op (j ''ᵁ U)) := by
  rw [mem_supportedSectionsSubmodule_iff, mem_supportedSectionsSubmodule_iff]
  have key (x : Y) (hx : x ∈ U) :
      (restrictStalkNatIso j x).hom.app F ((F.restrict j).presheaf.germ U x hx s) =
        F.presheaf.germ (j ''ᵁ U) (j.base x) ⟨x, hx, rfl⟩ ((restrictAppIso j F U).hom s) :=
    ConcreteCategory.congr_hom (germ_restrictStalkNatIso_hom_app j x F hx) s
  constructor
  · intro hs y hy hyZ
    obtain ⟨x, hx, rfl⟩ := hy
    refine (key x hx).symm.trans ?_
    refine Eq.trans (congrArg (ConcreteCategory.hom
      ((restrictStalkNatIso j x).hom.app F)) (hs x hx hyZ)) ?_
    exact map_zero _
  · intro hs x hx hxZ
    refine (ConcreteCategory.bijective_of_isIso
      ((restrictStalkNatIso j x).hom.app F)).injective ?_
    exact ((key x hx).trans (hs (j.base x) ⟨x, hx, rfl⟩ hxZ)).trans (map_zero _).symm

/-- A section of the restriction of `F` along an open immersion `j` has support in `Z' = j⁻¹(Z)` if
and only if the section of `F` over the image has support in `Z`. -/
lemma mem_supportedSectionsSubmodule_restrict_iff' {Y : Scheme.{u}} (j : Y ⟶ X)
    [IsOpenImmersion j] (Z : Set X) (Z' : Set Y) (hZ : Z' = j.base ⁻¹' Z) (F : X.Modules)
    (U : Y.Opens) (s : Γ(F.restrict j, U)) :
    s ∈ (supportedSectionsSubmodule Z' (F.restrict j)).toSubmodule.obj (op U) ↔
      (restrictAppIso j F U).hom s ∈
        (supportedSectionsSubmodule Z F).toSubmodule.obj (op (j ''ᵁ U)) := by
  subst hZ
  exact mem_supportedSectionsSubmodule_restrict_iff j Z F U s

/-- The restriction of the submodule of sections with support in `Z` is that of the sections of the
restriction with support in the preimage. -/
def supportedSectionsRestrictIso {Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
    (Z : Set X) (F : X.Modules) :
    (supportedSectionsObj Z F).restrict j ≅
      supportedSectionsObj (j.base ⁻¹' Z) (F.restrict j) := by
  let A : Y.Modules := (supportedSectionsObj Z F).restrict j
  let P := supportedSectionsSubmodule (j.base ⁻¹' Z) (F.restrict j)
  let φ : A ⟶ P.toSheafOfModules :=
    { val :=
        { app := fun U ↦ ModuleCat.ofHom (X := A.val.obj U)
            (Y := P.toSheafOfModules.val.obj U)
            { toFun := fun s ↦ ⟨s.1,
                (mem_supportedSectionsSubmodule_restrict_iff j Z F (unop U) s.1).mpr s.2⟩
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          naturality := by intros; rfl } }
  let ψ : P.toSheafOfModules ⟶ A :=
    { val :=
        { app := fun U ↦ ModuleCat.ofHom (X := P.toSheafOfModules.val.obj U)
            (Y := A.val.obj U)
            { toFun := fun s ↦ ⟨s.1,
                (mem_supportedSectionsSubmodule_restrict_iff j Z F (unop U) s.1).mp s.2⟩
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          naturality := by intros; rfl } }
  exact ⟨φ, ψ, rfl, rfl⟩

/-- The isomorphism `supportedSectionsRestrictIso` commutes with the inclusions. -/
@[reassoc]
lemma supportedSectionsRestrictIso_hom_ι {Y : Scheme.{u}} (j : Y ⟶ X)
    [IsOpenImmersion j] (Z : Set X) (F : X.Modules) :
    (supportedSectionsRestrictIso j Z F).hom ≫
        supportedSectionsι (j.base ⁻¹' Z) (F.restrict j) =
      (restrictFunctor j).map (supportedSectionsι Z F) :=
  rfl

/-- The quotient by the sections with support in `Z` commutes with pullback along an open
immersion. -/
def pullbackSupportedQuotientIso {Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
    (Z : Set X) (F : X.Modules) :
    (Scheme.Modules.pullback j).obj (cokernel (supportedSectionsι Z F)) ≅
      cokernel (supportedSectionsι (j.base ⁻¹' Z) ((Scheme.Modules.pullback j).obj F)) :=
  ((restrictFunctorIsoPullback j).app (cokernel (supportedSectionsι Z F))).symm ≪≫
    PreservesCokernel.iso (restrictFunctor j) (supportedSectionsι Z F) ≪≫
    cokernel.mapIso ((restrictFunctor j).map (supportedSectionsι Z F))
      (supportedSectionsι (j.base ⁻¹' Z) (F.restrict j))
      (supportedSectionsRestrictIso j Z F) (Iso.refl _)
      (by rw [Iso.refl_hom, Category.comp_id, supportedSectionsRestrictIso_hom_ι]) ≪≫
    _root_.DCAG.SupportedQuotient.supportedSectionsCokernelIso (j.base ⁻¹' Z)
      ((restrictFunctorIsoPullback j).app F)

/-- The quotient by the sections with support in `Z` commutes with pullback along an open immersion,
for a module isomorphic to the pullback and a subset equal to the preimage. -/
def supportedQuotientRestrictIso {Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
    (Z : Set X) (Z' : Set Y) (hZ : Z' = j.base ⁻¹' Z) (A : X.Modules) (A' : Y.Modules)
    (e : A' ≅ (Scheme.Modules.pullback j).obj A) :
    cokernel (supportedSectionsι Z' A') ≅
      (Scheme.Modules.pullback j).obj (cokernel (supportedSectionsι Z A)) := by
  subst hZ
  exact _root_.DCAG.SupportedQuotient.supportedSectionsCokernelIso (j.base ⁻¹' Z) e ≪≫
    (pullbackSupportedQuotientIso j Z A).symm

end AlgebraicGeometry.Scheme.Modules
