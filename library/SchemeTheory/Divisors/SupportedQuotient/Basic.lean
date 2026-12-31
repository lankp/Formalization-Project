/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SupportedQuotient/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.CardinalGeneration.Basic
public import SchemeTheory.PropertiesOfSchemes.SupportedSections

/-!
# The quotient by the sections supported in a closed subset

Let `X` be a scheme, `V ⊆ X` an open subset and `F` a sheaf of `𝒪_X`-modules. The sections of `F`
supported in the closed complement of `V` form a submodule `Γ_{Vᶜ}(F)`. The projection `F ⟶ F /
Γ_{Vᶜ}(F)` is, up to a unique isomorphism, the epimorphism out of `F` which becomes an isomorphism
after restriction to `V` and whose target has no nonzero local sections supported in `Vᶜ`.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.supportedSectionsObj`: the sections of `F` supported in `Z`, as
  a sheaf of modules on `X`
* `AlgebraicGeometry.Scheme.Modules.supportedSectionsι`: the inclusion of the sections of `F`
  supported in `Z`, as a morphism of sheaves of modules on `X`
* `AlgebraicGeometry.Scheme.Modules.supportedQuotientToRestriction`: the map from the quotient of
  `F` by the sections supported in the complement of `V` into the pushforward of the restriction of
  `F` to `V`
* `DCAG.Abelian.isoOfEpiSameKernel`: two epimorphisms out of a common source which kill the same
  morphisms into that source have isomorphic targets

## Main results

* `AlgebraicGeometry.Scheme.Modules.mem_supportedSectionsSubmodule_compl_iff_unit_app_eq_zero`: a
  section of `F` over `U` is supported in the complement of an open `V` exactly when the unit of the
  restriction adjunction along `V` kills it
* `AlgebraicGeometry.Scheme.Modules.isLimitKernelForkSupportedSectionsιCompl`: the sections
  supported in the complement of `V` are precisely the kernel of the unit of the restriction
  adjunction along `V`
* `AlgebraicGeometry.Scheme.Modules.isIso_restrictFunctor_map_cokernel_π`: the quotient map by the
  sections supported in the complement of `V` becomes an isomorphism after restriction to `V`
* `AlgebraicGeometry.Scheme.Modules.supportedSections_compl_cokernel_eq_zero`: the quotient of `F`
  by the sections supported in the complement of `V` has no nonzero local sections supported in the
  complement of `V`
* `AlgebraicGeometry.Scheme.Modules.exists_cokernelSupportedSectionsIso`: an epimorphism out of `F`
  which becomes an isomorphism on `V` and whose target has monomorphic unit is the quotient map,
  compatibly
* `AlgebraicGeometry.Scheme.Modules.supportedSections_eq_zero_of_mono`: having no nonzero sections
  supported in a subset passes to submodules
* `AlgebraicGeometry.Scheme.Modules.supportedSections_eq_zero_of_restrict`: having no nonzero
  sections supported in a subset is inherited by the restriction along an open immersion, for the
  preimage of that subset
* `AlgebraicGeometry.Scheme.Modules.supportedSections_eq_zero_of_pullback`: having no nonzero
  sections supported in a subset is inherited by the pullback along an open immersion, for the
  preimage of that subset
* `AlgebraicGeometry.Scheme.Modules.isIso_restrictFunctor_map_pullback_map`: restricting to an open
  and then pulling back along an open immersion: if a morphism becomes an isomorphism over `V`, its
  pullback becomes an isomorphism over the preimage of `V`
* `AlgebraicGeometry.Scheme.Modules.isIso_restrictFunctor_map_of_le`: becoming an isomorphism over
  an open is inherited by smaller opens

## References

* [Stacks Project, Tag 084L](https://stacks.math.columbia.edu/tag/084L)
* [Stacks Project, Tag 080D](https://stacks.math.columbia.edu/tag/080D)
* [Stacks Project, Tag 080I](https://stacks.math.columbia.edu/tag/080I)
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace

universe u

namespace DCAG.Abelian

/-- Two epimorphisms out of a common source which kill the same morphisms into that source have
isomorphic targets. -/
public def isoOfEpiSameKernel {C : Type*} [Category* C] [Abelian C]
    {A B D : C} (p : A ⟶ B) (q : A ⟶ D) [Epi p] [Epi q]
    (h : ∀ {W : C} (f : W ⟶ A), f ≫ p = 0 ↔ f ≫ q = 0) :
    B ≅ D :=
  ((ShortComplex.mk (kernel.ι p) p (kernel.condition p)).exact_of_f_is_kernel
      (kernelIsKernel p)).gIsCokernel.coconePointUniqueUpToIso
    ((ShortComplex.mk (kernel.ι p) q
      ((h (kernel.ι p)).mp (kernel.condition p))).exact_of_f_is_kernel
        (KernelFork.isLimitOfIsLimitOfIff' (kernelIsKernel p) q fun _ f ↦ h f)).gIsCokernel

/-- `DCAG.Abelian.isoOfEpiSameKernel` identifies the two epimorphisms. -/
public lemma isoOfEpiSameKernel_fac {C : Type*} [Category* C] [Abelian C]
    {A B D : C} (p : A ⟶ B) (q : A ⟶ D) [Epi p] [Epi q]
    (h : ∀ {W : C} (f : W ⟶ A), f ≫ p = 0 ↔ f ≫ q = 0) :
    p ≫ (isoOfEpiSameKernel p q h).hom = q := by
  unfold isoOfEpiSameKernel
  exact IsColimit.comp_coconePointUniqueUpToIso_hom
    (s := CokernelCofork.ofπ p (kernel.condition p)) _ _ WalkingParallelPair.one

end DCAG.Abelian

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- The sections of `F` supported in `Z`, as a sheaf of modules on `X`. -/
public abbrev supportedSectionsObj (Z : Set X) (F : X.Modules) : X.Modules :=
  (supportedSectionsSubmodule Z F).toSheafOfModules

/-- The inclusion of the sections of `F` supported in `Z`, as a morphism of sheaves of modules
on `X`. -/
public abbrev supportedSectionsι (Z : Set X) (F : X.Modules) : supportedSectionsObj Z F ⟶ F :=
  (supportedSectionsSubmodule Z F).ι

/-- The inclusion of the sections of `F` supported in `Z` is a monomorphism. -/
public instance mono_supportedSectionsι (Z : Set X) (F : X.Modules) :
    Mono (supportedSectionsι Z F) :=
  (SheafOfModules.forget X.ringCatSheaf).mono_of_mono_map
    (PresheafOfModules.mono_of_injective fun _ ↦ Subtype.val_injective)

/-- A section of `F` over `U` is supported in the complement of an open `V` exactly when it
restricts to zero on `U ⊓ V`. -/
public lemma mem_supportedSectionsSubmodule_compl_iff_restrict_eq_zero
    (V : X.Opens) (F : X.Modules) (U : X.Opens) (s : Γ(F, U)) :
    s ∈ (supportedSectionsSubmodule (V : Set X)ᶜ F).toSubmodule.obj (op U) ↔
      F.presheaf.map (homOfLE (show U ⊓ V ≤ U from inf_le_left)).op s = 0 := by
  rw [mem_supportedSectionsSubmodule_iff]
  constructor
  · intro hs
    apply TopCat.Presheaf.IsSheaf.section_ext F.isSheaf
    intro x hx
    have hz : F.presheaf.germ (U ⊓ V) x hx
        (F.presheaf.map (homOfLE (show U ⊓ V ≤ U from inf_le_left)).op s) =
        F.presheaf.germ (U ⊓ V) x hx 0 := by
      rw [TopCat.Presheaf.germ_res_apply, map_zero]
      exact hs x hx.1 (by simpa using hx.2)
    obtain ⟨W, hxW, i, j, h⟩ := F.presheaf.germ_eq x hx hx _ _ hz
    refine ⟨W, i.le, hxW, ?_⟩
    simpa only [Subsingleton.elim j (homOfLE i.le), Subsingleton.elim i (homOfLE i.le)] using h
  · intro hs x hx hxV
    change F.presheaf.germ U x hx s = 0
    rw [← TopCat.Presheaf.germ_res_apply F.presheaf
      (homOfLE (show U ⊓ V ≤ U from inf_le_left)) x ⟨hx, by simpa using hxV⟩, hs, map_zero]

/-- A section of `F` over `U` is supported in the complement of an open `V` exactly when the
unit of the restriction adjunction along `V` kills it. -/
public lemma mem_supportedSectionsSubmodule_compl_iff_unit_app_eq_zero
    (V : X.Opens) (F : X.Modules) (U : X.Opens) (s : Γ(F, U)) :
    s ∈ (supportedSectionsSubmodule (V : Set X)ᶜ F).toSubmodule.obj (op U) ↔
      ((restrictAdjunction V.ι).unit.app F).app U s = 0 := by
  rw [mem_supportedSectionsSubmodule_compl_iff_restrict_eq_zero]
  change _ ↔ F.presheaf.map (homOfLE (V.ι.image_preimage_le U)).op s = 0
  have h : V.ι ''ᵁ (V.ι ⁻¹ᵁ U) = U ⊓ V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_comm]
  have aux (W : X.Opens) (i : W ≤ U) (hW : W = U ⊓ V) :
      (F.presheaf.map (homOfLE (show U ⊓ V ≤ U from inf_le_left)).op s = 0) ↔
        F.presheaf.map (homOfLE i).op s = 0 := by
    subst W
    rfl
  exact aux _ _ h

/-- The inclusion of the sections supported in the complement of `V` is killed by the unit of
the restriction adjunction along `V`. -/
public lemma supportedSectionsι_compl_comp_unit (V : X.Opens) (F : X.Modules) :
    supportedSectionsι (V : Set X)ᶜ F ≫ (restrictAdjunction V.ι).unit.app F = 0 :=
  Scheme.Modules.hom_ext _ _ fun U ↦ by
    ext s
    exact (mem_supportedSectionsSubmodule_compl_iff_unit_app_eq_zero V F U s.1).mp s.2

/-- The sections supported in the complement of `V` are precisely the kernel of the unit of the
restriction adjunction along `V`. -/
public def isLimitKernelForkSupportedSectionsιCompl (V : X.Opens) (F : X.Modules) :
    IsLimit (KernelFork.ofι (supportedSectionsι (V : Set X)ᶜ F)
      (supportedSectionsι_compl_comp_unit V F)) := by
  apply KernelFork.IsLimit.ofι'
  intro A k hk
  refine ⟨⟨{ app := fun U ↦ ModuleCat.ofHom ((k.val.app U).hom.codRestrict _ fun s ↦ ?_)
             naturality := ?_ }⟩, ?_⟩
  · refine (mem_supportedSectionsSubmodule_compl_iff_unit_app_eq_zero V F U.unop _).mpr ?_
    exact congrArg (fun t : A ⟶ (pushforward V.ι).obj (F.restrict V.ι) ↦ t.val.app U s) hk
  · intro U W i
    ext s
    exact Subtype.ext (PresheafOfModules.naturality_apply k.val i s)
  · rfl

/-- The map from the quotient of `F` by the sections supported in the complement of `V` into
the pushforward of the restriction of `F` to `V`. -/
public def supportedQuotientToRestriction (V : X.Opens) (F : X.Modules) :
    cokernel (supportedSectionsι (V : Set X)ᶜ F) ⟶ (pushforward V.ι).obj (F.restrict V.ι) :=
  cokernel.desc _ ((restrictAdjunction V.ι).unit.app F) (supportedSectionsι_compl_comp_unit V F)

/-- The quotient map by the sections supported in the complement of `V`, followed by
`supportedQuotientToRestriction`, is the unit of the restriction adjunction along `V`. -/
@[simp]
public lemma cokernel_π_comp_supportedQuotientToRestriction (V : X.Opens) (F : X.Modules) :
    cokernel.π (supportedSectionsι (V : Set X)ᶜ F) ≫ supportedQuotientToRestriction V F =
      (restrictAdjunction V.ι).unit.app F :=
  cokernel.π_desc _ _ _

/-- The quotient of `F` by the sections supported in the complement of `V` injects into the
pushforward of the restriction of `F` to `V`. -/
public lemma mono_supportedQuotientToRestriction (V : X.Opens) (F : X.Modules) :
    Mono (supportedQuotientToRestriction V F) :=
  ((ShortComplex.mk _ _ (supportedSectionsι_compl_comp_unit V F)).exact_of_f_is_kernel
    (isLimitKernelForkSupportedSectionsιCompl V F)).mono_cokernelDesc

/-- The unit of the restriction adjunction along `V` is a monomorphism on the quotient of `F`
by the sections supported in the complement of `V`. -/
public lemma mono_unit_app_cokernel_supportedSectionsι_compl (V : X.Opens) (F : X.Modules) :
    Mono ((restrictAdjunction V.ι).unit.app (cokernel (supportedSectionsι (V : Set X)ᶜ F))) := by
  have : Mono (supportedQuotientToRestriction V F) := mono_supportedQuotientToRestriction V F
  have : IsIso ((restrictAdjunction V.ι).unit.app
    ((pushforward V.ι).obj (F.restrict V.ι))) := inferInstance
  have hnat : (restrictAdjunction V.ι).unit.app (cokernel (supportedSectionsι (V : Set X)ᶜ F)) ≫
      (restrictFunctor V.ι ⋙ pushforward V.ι).map (supportedQuotientToRestriction V F) =
      supportedQuotientToRestriction V F ≫
        (restrictAdjunction V.ι).unit.app ((pushforward V.ι).obj (F.restrict V.ι)) :=
    ((restrictAdjunction V.ι).unit.naturality (supportedQuotientToRestriction V F)).symm
  exact mono_of_mono_fac hnat

/-- The quotient of `F` by the sections supported in the complement of `V` has no nonzero local
sections supported in the complement of `V`. -/
public lemma supportedSections_compl_cokernel_eq_zero (V : X.Opens) (F : X.Modules)
    (U : X.Opens) (s : Γ(cokernel (supportedSectionsι (V : Set X)ᶜ F), U))
    (hs : s ∈ (supportedSectionsSubmodule (V : Set X)ᶜ
      (cokernel (supportedSectionsι (V : Set X)ᶜ F))).toSubmodule.obj (op U)) :
    s = 0 := by
  have := mono_unit_app_cokernel_supportedSectionsι_compl V F
  refine DCAG.AlgebraicGeometry.CardinalGeneration.injective_app_of_mono
    ((restrictAdjunction V.ι).unit.app (cokernel (supportedSectionsι (V : Set X)ᶜ F))) U ?_
  exact ((mem_supportedSectionsSubmodule_compl_iff_unit_app_eq_zero V _ U s).mp hs).trans
    (map_zero _).symm

/-- The quotient map by the sections supported in the complement of `V` becomes an isomorphism
after restriction to `V`. -/
public lemma isIso_restrictFunctor_map_cokernel_π (V : X.Opens) (F : X.Modules) :
    IsIso ((restrictFunctor V.ι).map (cokernel.π (supportedSectionsι (V : Set X)ᶜ F))) := by
  have : IsIso ((restrictFunctor V.ι).map ((restrictAdjunction V.ι).unit.app F)) := inferInstance
  have hfac : (restrictFunctor V.ι).map (cokernel.π (supportedSectionsι (V : Set X)ᶜ F)) ≫
      (restrictFunctor V.ι).map (supportedQuotientToRestriction V F) =
      (restrictFunctor V.ι).map ((restrictAdjunction V.ι).unit.app F) := by
    rw [← Functor.map_comp, cokernel_π_comp_supportedQuotientToRestriction]
  have : Mono ((restrictFunctor V.ι).map (cokernel.π (supportedSectionsι (V : Set X)ᶜ F))) :=
    mono_of_mono_fac hfac
  exact isIso_of_mono_of_epi _

/-- Composing with a morphism that restricts to a monomorphism on `V`, and whose target has
monomorphic unit, detects vanishing on `V`. -/
public lemma comp_eq_zero_iff_restrictFunctor_map_eq_zero (V : X.Opens) {A B D : X.Modules}
    (q : A ⟶ B) [Mono ((restrictAdjunction V.ι).unit.app B)]
    [Mono ((restrictFunctor V.ι).map q)] (f : D ⟶ A) :
    f ≫ q = 0 ↔ (restrictFunctor V.ι).map f = 0 := by
  constructor
  · intro hf
    rw [← cancel_mono ((restrictFunctor V.ι).map q), zero_comp, ← Functor.map_comp, hf,
      Functor.map_zero]
  · intro hf
    have hnat : (f ≫ q) ≫ (restrictAdjunction V.ι).unit.app B =
        (restrictAdjunction V.ι).unit.app D ≫
          (restrictFunctor V.ι ⋙ pushforward V.ι).map (f ≫ q) :=
      (restrictAdjunction V.ι).unit.naturality (f ≫ q)
    rw [← cancel_mono ((restrictAdjunction V.ι).unit.app B), zero_comp, hnat]
    change (restrictAdjunction V.ι).unit.app D ≫
      (pushforward V.ι).map ((restrictFunctor V.ι).map (f ≫ q)) = 0
    simp [hf]

/-- An epimorphism out of `F` which becomes an isomorphism on `V` and whose target has monomorphic
unit is the quotient map, compatibly. -/
public lemma exists_cokernelSupportedSectionsIso (V : X.Opens) {F Q : X.Modules} (q : F ⟶ Q)
    [Epi q] [Mono ((restrictAdjunction V.ι).unit.app Q)]
    [Mono ((restrictFunctor V.ι).map q)] :
    ∃ e : cokernel (supportedSectionsι (V : Set X)ᶜ F) ≅ Q,
      cokernel.π (supportedSectionsι (V : Set X)ᶜ F) ≫ e.hom = q := by
  have := mono_unit_app_cokernel_supportedSectionsι_compl V F
  have := isIso_restrictFunctor_map_cokernel_π V F
  have h {W : X.Modules} (f : W ⟶ F) :
      f ≫ cokernel.π (supportedSectionsι (V : Set X)ᶜ F) = 0 ↔ f ≫ q = 0 :=
    (comp_eq_zero_iff_restrictFunctor_map_eq_zero V _ f).trans
      (comp_eq_zero_iff_restrictFunctor_map_eq_zero V q f).symm
  exact ⟨DCAG.Abelian.isoOfEpiSameKernel _ q h, DCAG.Abelian.isoOfEpiSameKernel_fac _ q h⟩

/-- A sheaf of modules with no nonzero local sections supported in the complement of `V` has
monomorphic unit for the restriction adjunction along `V`. -/
public lemma mono_unit_app_of_supportedSections_eq_zero (V : X.Opens) (F : X.Modules)
    (h : ∀ (U : X.Opens) (s : Γ(F, U)),
      s ∈ (supportedSectionsSubmodule (V : Set X)ᶜ F).toSubmodule.obj (op U) → s = 0) :
    Mono ((restrictAdjunction V.ι).unit.app F) := by
  apply (SheafOfModules.forget X.ringCatSheaf).mono_of_mono_map
  apply PresheafOfModules.mono_of_injective
  intro U
  refine (injective_iff_map_eq_zero _).mpr fun s hs ↦ ?_
  exact h U.unop s
    ((mem_supportedSectionsSubmodule_compl_iff_unit_app_eq_zero V F U.unop s).mpr hs)

/-- A morphism of sheaves of modules carries sections supported in a subset to sections
supported in that subset. -/
public lemma map_mem_supportedSectionsSubmodule {F G : X.Modules} (Z : Set X) (φ : F ⟶ G)
    (U : X.Opens) (s : Γ(F, U))
    (hs : s ∈ (supportedSectionsSubmodule Z F).toSubmodule.obj (op U)) :
    φ.app U s ∈ (supportedSectionsSubmodule Z G).toSubmodule.obj (op U) := by
  rw [mem_supportedSectionsSubmodule_iff] at hs ⊢
  intro x hx hxZ
  have hz := hs x hx hxZ
  change F.presheaf.germ U x hx s = 0 at hz
  change G.presheaf.germ U x hx (φ.app U s) = 0
  refine (TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx φ.mapPresheaf s).symm.trans ?_
  refine (congrArg _ hz).trans ?_
  exact map_zero _

/-- Having no nonzero sections supported in a subset passes to submodules. -/
public lemma supportedSections_eq_zero_of_mono {F G : X.Modules} (Z : Set X) (φ : F ⟶ G)
    (hφ : Mono φ)
    (hG : ∀ (U : X.Opens) (s : Γ(G, U)),
      s ∈ (supportedSectionsSubmodule Z G).toSubmodule.obj (op U) → s = 0)
    (U : X.Opens) (s : Γ(F, U))
    (hs : s ∈ (supportedSectionsSubmodule Z F).toSubmodule.obj (op U)) : s = 0 := by
  have := hφ
  refine DCAG.AlgebraicGeometry.CardinalGeneration.injective_app_of_mono φ U ?_
  exact (hG U (φ.app U s) (map_mem_supportedSectionsSubmodule Z φ U s hs)).trans (map_zero _).symm

/-- Having no nonzero sections supported in a subset is inherited by the restriction along an
open immersion, for the preimage of that subset. -/
public lemma supportedSections_eq_zero_of_restrict {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] (Z : Set Y) (F : Y.Modules)
    (hF : ∀ (U : Y.Opens) (s : Γ(F, U)),
      s ∈ (supportedSectionsSubmodule Z F).toSubmodule.obj (op U) → s = 0)
    (U : X.Opens) (s : Γ(F.restrict f, U))
    (hs : s ∈ (supportedSectionsSubmodule (f.base ⁻¹' Z)
      (F.restrict f)).toSubmodule.obj (op U)) : s = 0 := by
  refine (AddCommGrpCat.mono_iff_injective (restrictAppIso f F U).hom).mp inferInstance ?_
  rw [map_zero]
  refine hF _ _ ?_
  rw [mem_supportedSectionsSubmodule_iff] at hs ⊢
  intro y hy hyZ
  obtain ⟨x, hx, rfl⟩ := hy
  have hz := hs x hx hyZ
  change (F.restrict f).presheaf.germ U x hx s = 0 at hz
  have h := congrArg (fun a : Γ(F.restrict f, U) ⟶ F.presheaf.stalk (f x) ↦ a s)
    (germ_restrictStalkNatIso_hom_app f x F hx)
  change F.presheaf.germ (f ''ᵁ U) (f x) _ ((restrictAppIso f F U).hom s) = 0
  refine h.symm.trans ?_
  change (restrictStalkNatIso f x).hom.app F ((F.restrict f).presheaf.germ U x hx s) = 0
  refine (congrArg _ hz).trans ?_
  exact map_zero _

/-- Having no nonzero sections supported in a subset is inherited by the pullback along an open
immersion, for the preimage of that subset. -/
public lemma supportedSections_eq_zero_of_pullback {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] (Z : Set Y) (F : Y.Modules)
    (hF : ∀ (U : Y.Opens) (s : Γ(F, U)),
      s ∈ (supportedSectionsSubmodule Z F).toSubmodule.obj (op U) → s = 0)
    (U : X.Opens) (s : Γ((Scheme.Modules.pullback f).obj F, U))
    (hs : s ∈ (supportedSectionsSubmodule (f.base ⁻¹' Z)
      ((Scheme.Modules.pullback f).obj F)).toSubmodule.obj (op U)) : s = 0 :=
  supportedSections_eq_zero_of_mono _ ((restrictFunctorIsoPullback f).app F).inv
    inferInstance (supportedSections_eq_zero_of_restrict f Z F hF) U s hs

/-- Restricting to an open and then pulling back along an open immersion: if a morphism becomes
an isomorphism over `V`, its pullback becomes an isomorphism over the preimage of `V`. -/
public lemma isIso_restrictFunctor_map_pullback_map {X Y : Scheme.{u}} (f : X ⟶ Y)
    (V : Y.Opens) {F G : Y.Modules} (q : F ⟶ G)
    [IsIso ((restrictFunctor V.ι).map q)] :
    IsIso ((restrictFunctor (f ⁻¹ᵁ V).ι).map ((Scheme.Modules.pullback f).map q)) := by
  have : IsIso ((Scheme.Modules.pullback V.ι).map q) :=
    (NatIso.isIso_map_iff (restrictFunctorIsoPullback V.ι) q).mp inferInstance
  have e : Scheme.Modules.pullback f ⋙ Scheme.Modules.pullback (f ⁻¹ᵁ V).ι ≅
      Scheme.Modules.pullback V.ι ⋙ Scheme.Modules.pullback (f ∣_ V) :=
    pullbackComp _ _ ≪≫ pullbackCongr (morphismRestrict_ι f V).symm ≪≫ (pullbackComp _ _).symm
  have : IsIso ((Scheme.Modules.pullback (f ⁻¹ᵁ V).ι).map
      ((Scheme.Modules.pullback f).map q)) := (NatIso.isIso_map_iff e q).mpr (by
    change IsIso ((Scheme.Modules.pullback (f ∣_ V)).map ((Scheme.Modules.pullback V.ι).map q))
    infer_instance)
  exact (NatIso.isIso_map_iff (restrictFunctorIsoPullback (f ⁻¹ᵁ V).ι)
    ((Scheme.Modules.pullback f).map q)).mpr inferInstance

/-- Becoming an isomorphism over an open is inherited by smaller opens. -/
public lemma isIso_restrictFunctor_map_of_le {X : Scheme.{u}} {U V : X.Opens} (h : U ≤ V)
    {F G : X.Modules} (q : F ⟶ G) [IsIso ((restrictFunctor V.ι).map q)] :
    IsIso ((restrictFunctor U.ι).map q) := by
  have e : restrictFunctor U.ι ≅ restrictFunctor V.ι ⋙ restrictFunctor (X.homOfLE h) :=
    restrictFunctorCongr (X.homOfLE_ι h).symm ≪≫ restrictFunctorComp _ _
  exact (NatIso.isIso_map_iff e q).mpr (by
    change IsIso ((restrictFunctor (X.homOfLE h)).map ((restrictFunctor V.ι).map q))
    infer_instance)

end AlgebraicGeometry.Scheme.Modules

end
