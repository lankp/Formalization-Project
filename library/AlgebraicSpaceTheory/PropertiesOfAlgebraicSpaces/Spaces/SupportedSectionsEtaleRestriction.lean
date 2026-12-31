/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SupportedSectionsEtaleRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SectionsWithSupportEtaleLocal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsOnSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleCompIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.Topology.Sheaves.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.ToposInverseImageExact
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FiniteTypeExtension

/-!
# Sections supported on a subset and étale inverse image

Let `f : X ⟶ Y` be an étale morphism of algebraic spaces, `T ⊆ |Y|` a set of points and `G` an
`𝒪_Y`-module. The inverse image along `f` of the subsheaf of sections of `G` supported on `T`
(Stacks 0859) is the subsheaf of sections of `f^*G` supported on `|f|⁻¹T`, and likewise for the
quotients.

## Main definitions

* `AlgebraicGeometry.Space.supportedSectionsSubmoduleMap` and
  `AlgebraicGeometry.Space.supportedSectionsSubmoduleMapIso`: the morphism, and the isomorphism, of
  the subsheaves of supported sections induced by one of modules.
* `AlgebraicGeometry.Space.etaleRestrictionSupportedSectionsSheaf`: the étale restriction of the
  subsheaf of supported sections, as a submodule of the étale inverse image.

## Main results

* `AlgebraicGeometry.Space.sectionSupportedIn_etaleModulePullback_iff`: a section of `f^*G` over a
  chart of `X` is supported on `|f|⁻¹T` exactly when the corresponding section of `G` over this
  chart of `Y` is supported on `T`.
* `AlgebraicGeometry.Space.etaleRestrictionSupportedSectionsSheaf_eq`: the étale restriction of the
  subsheaf of supported sections is the subsheaf of supported sections of the étale inverse image.
* `AlgebraicGeometry.Space.supportedSectionsQuotientMapIso`: isomorphic modules have isomorphic
  quotients by the supported sections.
* `AlgebraicGeometry.Space.etaleSupportedSectionsQuotientIso` and
  `AlgebraicGeometry.Space.modulePullbackSupportedSectionsQuotientIso`: the quotient by the
  supported sections commutes with étale restriction and with `f^*`.

## References

* [Stacks Project, Tag 0859](https://stacks.math.columbia.edu/tag/0859)
* [Stacks Project, Tag 085A](https://stacks.math.columbia.edu/tag/085A)
* [Stacks Project, Tag 04KB](https://stacks.math.columbia.edu/tag/04KB)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03LW](https://stacks.math.columbia.edu/tag/03LW)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u m

namespace AlgebraicGeometry.Space

/-! ### Functoriality of the supported-section subsheaf in the module -/

section Functoriality

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)
    (T : Set (points B S hS F)) {G₁ G₂ G₃ : Modules.{u, m} B S hS F hF}

/-- A morphism of modules carries a section supported in `T` to a section supported in `T`. -/
theorem SectionSupportedIn.map (ψ : G₁ ⟶ G₂) (V : SmallEtale B S hS F)
    (s : G₁.val.obj (op V)) (hs : SectionSupportedIn B S hS F hF T G₁ V s) :
    SectionSupportedIn B S hS F hF T G₂ V (ψ.val.app (op V) s) :=
  fun _ hx ↦ hs (supportOfSection_map_subset B S hS F
    ((SheafOfModules.toSheaf _).map ψ) V s hx)

/-- The morphism of the subsheaves of sections supported in `T` induced by a morphism `ψ` of
modules. -/
def supportedSectionsSubmoduleMap (ψ : G₁ ⟶ G₂) :
    (supportedSectionsSubmodule B S hS F hF T G₁).toSheafOfModules ⟶
      (supportedSectionsSubmodule B S hS F hF T G₂).toSheafOfModules :=
  ⟨{ app := fun V ↦ ModuleCat.ofHom
       ((ψ.val.app V).hom.restrict (p := (supportedSectionsSubmodule B S hS F hF T G₁).obj V)
         (q := (supportedSectionsSubmodule B S hS F hF T G₂).obj V)
         (fun _ hx ↦ SectionSupportedIn.map B S hS F hF T ψ V.unop _ hx))
     naturality := fun f ↦ by
       ext x
       exact Subtype.ext (PresheafOfModules.naturality_apply ψ.val f x.1) }⟩

/-- The induced morphism of supported-section subsheaves is compatible with the inclusions into the
ambient modules: it is the restriction of `ψ` and nothing else. -/
theorem supportedSectionsSubmoduleMap_comp_ι (ψ : G₁ ⟶ G₂) :
    supportedSectionsSubmoduleMap B S hS F hF T ψ ≫
        (supportedSectionsSubmodule B S hS F hF T G₂).ι =
      (supportedSectionsSubmodule B S hS F hF T G₁).ι ≫ ψ := rfl

/-- The identity induces the identity on the supported-section subsheaf. -/
theorem supportedSectionsSubmoduleMap_id :
    supportedSectionsSubmoduleMap B S hS F hF T (𝟙 G₁) = 𝟙 _ := rfl

/-- The induced morphism of supported-section subsheaves is compatible with composition. -/
theorem supportedSectionsSubmoduleMap_comp (ψ : G₁ ⟶ G₂) (χ : G₂ ⟶ G₃) :
    supportedSectionsSubmoduleMap B S hS F hF T (ψ ≫ χ) =
      supportedSectionsSubmoduleMap B S hS F hF T ψ ≫
        supportedSectionsSubmoduleMap B S hS F hF T χ := rfl

/-- An isomorphism of modules induces an isomorphism of their supported-section subsheaves, by
functoriality of `AlgebraicGeometry.Space.supportedSectionsSubmoduleMap`. -/
def supportedSectionsSubmoduleMapIso (ψ : G₁ ≅ G₂) :
    (supportedSectionsSubmodule B S hS F hF T G₁).toSheafOfModules ≅
      (supportedSectionsSubmodule B S hS F hF T G₂).toSheafOfModules where
  hom := supportedSectionsSubmoduleMap B S hS F hF T ψ.hom
  inv := supportedSectionsSubmoduleMap B S hS F hF T ψ.inv
  hom_inv_id := by
    rw [← supportedSectionsSubmoduleMap_comp, ψ.hom_inv_id, supportedSectionsSubmoduleMap_id]
  inv_hom_id := by
    rw [← supportedSectionsSubmoduleMap_comp, ψ.inv_hom_id, supportedSectionsSubmoduleMap_id]

end Functoriality

/-! ### The quotient by the supported sections, along an isomorphism of modules -/

section QuotientFunctoriality

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)
    (T : Set (points B S hS F)) {G₁ G₂ : Modules.{u, u} B S hS F hF}

/-- **The quotient of a module by its sections supported on `T` is carried along an isomorphism of
the module.**  The isomorphism of the subsheaves is
`AlgebraicGeometry.Space.supportedSectionsSubmoduleMapIso`, and it commutes with the two inclusions,
so `CategoryTheory.Limits.cokernel.mapIso` applies. -/
def supportedSectionsQuotientMapIso (ψ : G₁ ≅ G₂) :
    cokernel (supportedSectionsSubmodule B S hS F hF T G₁).ι ≅
      cokernel (supportedSectionsSubmodule B S hS F hF T G₂).ι :=
  cokernel.mapIso _ _ (supportedSectionsSubmoduleMapIso B S hS F hF T ψ) ψ
    (supportedSectionsSubmoduleMap_comp_ι B S hS F hF T ψ.hom)

end QuotientFunctoriality

/-! ### Étale restriction of the supported-section subsheaf -/

section EtaleRestriction

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- Étale restriction of modules is additive: it is restriction of sections, and addition of
morphisms of modules is computed sectionwise. -/
instance additive_etaleModulePullback (f : X ⟶ Y) (hf : IsEtale B S hS f.hom) :
    (etaleModulePullback.{u, u} B S hS f hf).Additive :=
  ⟨by intros; ext W; rfl⟩

/-- Being supported on a set of points is unchanged by étale restriction. A section of the étale
pullback `f^*G` over an étale chart `V` of `X` is supported on `|f|⁻¹T` exactly when the
corresponding section of `G` over the postcomposite chart `V ⟶ X ⟶ Y` is supported on `T`. -/
theorem sectionSupportedIn_etaleModulePullback_iff (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)
    (T : Set (points B S hS Y.1)) (G : Modules.{u, u} B S hS Y.1 Y.2)
    (V : SmallEtale B S hS X.1)
    (s : ((etaleModulePullback B S hS f hf).obj G).val.obj (op V)) :
    SectionSupportedIn B S hS X.1 X.2 (pointsMap B S hS X.1 f.hom ⁻¹' T)
        ((etaleModulePullback B S hS f hf).obj G) V s ↔
      SectionSupportedIn B S hS Y.1 Y.2 T G ((smallEtalePostcomp B S hS f hf).obj V) s :=
  sectionSupportedOn_etaleAbelianRestriction_iff B S hS f hf T
    (moduleAddSheaf B S hS Y.1 Y.2 G) V s

/-- The étale restriction of the supported-section subsheaf of `G`, as a family of submodules of the
étale pullback `f^*G` indexed by the étale charts of `X`: its sections over a chart `V` are the
sections of `G` over the postcomposite chart `V ⟶ X ⟶ Y` that are supported on `T`. -/
def etaleRestrictionSupportedSections (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)
    (T : Set (points B S hS Y.1)) (G : Modules.{u, u} B S hS Y.1 Y.2) :
    ((etaleModulePullback B S hS f hf).obj G).val.Submodule where
  obj V := (supportedSectionsSubmodule B S hS Y.1 Y.2 T G).toSubmodule.obj
    ((smallEtalePostcomp B S hS f hf).op.obj V)
  map g := (supportedSectionsSubmodule B S hS Y.1 Y.2 T G).toSubmodule.map
    ((smallEtalePostcomp B S hS f hf).op.map g)

/-- Over every étale chart of `X`, the étale restriction of the subsheaf of supported sections of
`G` is the subsheaf of supported sections of `f^*G`. -/
theorem etaleRestrictionSupportedSections_eq (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)
    (T : Set (points B S hS Y.1)) (G : Modules.{u, u} B S hS Y.1 Y.2) :
    etaleRestrictionSupportedSections B S hS f hf T G =
      (supportedSectionsSubmodule B S hS X.1 X.2 (pointsMap B S hS X.1 f.hom ⁻¹' T)
        ((etaleModulePullback B S hS f hf).obj G)).toSubmodule :=
  PresheafOfModules.Submodule.ext fun V ↦ by
    ext s
    exact (sectionSupportedIn_etaleModulePullback_iff B S hS f hf T G V.unop s).symm

/-- The étale restriction of the subsheaf of sections of `G` supported in `T`, as a submodule of
`f^*G`. -/
def etaleRestrictionSupportedSectionsSheaf (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)
    (T : Set (points B S hS Y.1)) (G : Modules.{u, u} B S hS Y.1 Y.2) :
    ((etaleModulePullback B S hS f hf).obj G).Submodule where
  toSubmodule := etaleRestrictionSupportedSections B S hS f hf T G
  isSheaf := by
    rw [etaleRestrictionSupportedSections_eq]
    exact (supportedSectionsSubmodule B S hS X.1 X.2 (pointsMap B S hS X.1 f.hom ⁻¹' T)
      ((etaleModulePullback B S hS f hf).obj G)).isSheaf

/-- **The étale restriction of the supported-section subsheaf of `G` *is* the supported-section
subsheaf of `f^*G`**, as an equality of sheaf submodules of `f^*G`. -/
theorem etaleRestrictionSupportedSectionsSheaf_eq (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)
    (T : Set (points B S hS Y.1)) (G : Modules.{u, u} B S hS Y.1 Y.2) :
    etaleRestrictionSupportedSectionsSheaf B S hS f hf T G =
      supportedSectionsSubmodule B S hS X.1 X.2 (pointsMap B S hS X.1 f.hom ⁻¹' T)
        ((etaleModulePullback B S hS f hf).obj G) :=
  SheafOfModules.Submodule.ext (etaleRestrictionSupportedSections_eq B S hS f hf T G)

/-- The étale restriction of the inclusion of the supported-section subsheaf is the inclusion of its
étale restriction, so the two cokernels are the same object. -/
theorem cokernel_etaleModulePullback_map_supportedSections_ι (f : X ⟶ Y)
    (hf : IsEtale B S hS f.hom) (T : Set (points B S hS Y.1))
    (G : Modules.{u, u} B S hS Y.1 Y.2) :
    cokernel ((etaleModulePullback.{u, u} B S hS f hf).map
        (supportedSectionsSubmodule B S hS Y.1 Y.2 T G).ι) =
      cokernel (etaleRestrictionSupportedSectionsSheaf B S hS f hf T G).ι := by
  unfold SheafOfModules.Submodule.ι
  rfl

/-- The quotient of `f^*G` by the étale restriction of the subsheaf of supported sections of `G` is
its quotient by the subsheaf of supported sections of `f^*G`. -/
theorem cokernel_etaleRestrictionSupportedSectionsSheaf_ι (f : X ⟶ Y)
    (hf : IsEtale B S hS f.hom) (T : Set (points B S hS Y.1))
    (G : Modules.{u, u} B S hS Y.1 Y.2) :
    cokernel (etaleRestrictionSupportedSectionsSheaf B S hS f hf T G).ι =
      cokernel (supportedSectionsSubmodule B S hS X.1 X.2 (pointsMap B S hS X.1 f.hom ⁻¹' T)
        ((etaleModulePullback B S hS f hf).obj G)).ι :=
  congrArg (fun N : ((etaleModulePullback B S hS f hf).obj G).Submodule ↦ cokernel N.ι)
    (etaleRestrictionSupportedSectionsSheaf_eq B S hS f hf T G)

/-- Étale restriction commutes with the quotient by the subsheaf of supported sections. -/
def etaleModulePullbackSupportedSectionsCokernelIso (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)
    (T : Set (points B S hS Y.1)) (G : Modules.{u, u} B S hS Y.1 Y.2) :
    (etaleModulePullback.{u, u} B S hS f hf).obj
        (cokernel (supportedSectionsSubmodule B S hS Y.1 Y.2 T G).ι) ≅
      cokernel ((etaleModulePullback.{u, u} B S hS f hf).map
        (supportedSectionsSubmodule B S hS Y.1 Y.2 T G).ι) :=
  have := preservesFiniteColimits_etaleModulePullback B S hS f hf
  PreservesCokernel.iso (etaleModulePullback.{u, u} B S hS f hf)
    (supportedSectionsSubmodule B S hS Y.1 Y.2 T G).ι

/-- The quotient of a module by its sections supported on `T` commutes with étale restriction. For
an étale `f : X ⟶ Y`, the étale restriction of the quotient of `G` by its sections supported on `T`
is the quotient of `f^*G` by its sections supported on `|f|⁻¹T`. -/
def etaleSupportedSectionsQuotientIso (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)
    (T : Set (points B S hS Y.1)) (G : Modules.{u, u} B S hS Y.1 Y.2) :
    (etaleModulePullback.{u, u} B S hS f hf).obj
        (cokernel (supportedSectionsSubmodule B S hS Y.1 Y.2 T G).ι) ≅
      cokernel (supportedSectionsSubmodule B S hS X.1 X.2 (pointsMap B S hS X.1 f.hom ⁻¹' T)
        ((etaleModulePullback B S hS f hf).obj G)).ι :=
  (etaleModulePullbackSupportedSectionsCokernelIso B S hS f hf T G).trans
    ((eqToIso (cokernel_etaleModulePullback_map_supportedSections_ι B S hS f hf T G)).trans
      (eqToIso (cokernel_etaleRestrictionSupportedSectionsSheaf_ι B S hS f hf T G)))

/-- **The quotient of a module by its sections supported on `T` commutes with pullback along an
étale morphism**, for the pullback `f^*` of Stacks 03LU: the pullback of the quotient of `G` by its
sections supported on `T` is the quotient of `f^*G` by its sections supported on `|f|⁻¹T`. -/
def modulePullbackSupportedSectionsQuotientIso (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)
    (T : Set (points B S hS Y.1)) (G : Modules.{u, u} B S hS Y.1 Y.2) :
    (modulePullback B S hS f).obj
        (cokernel (supportedSectionsSubmodule B S hS Y.1 Y.2 T G).ι) ≅
      cokernel (supportedSectionsSubmodule B S hS X.1 X.2 (pointsMap B S hS X.1 f.hom ⁻¹' T)
        ((modulePullback B S hS f).obj G)).ι :=
  (((modulePullbackIsoEtaleModulePullback B S hS f hf).app
      (cokernel (supportedSectionsSubmodule B S hS Y.1 Y.2 T G).ι)).trans
    (etaleSupportedSectionsQuotientIso B S hS f hf T G)).trans
      (supportedSectionsQuotientMapIso B S hS X.1 X.2 (pointsMap B S hS X.1 f.hom ⁻¹' T)
        ((modulePullbackIsoEtaleModulePullback B S hS f hf).app G).symm)

end EtaleRestriction

end AlgebraicGeometry.Space
