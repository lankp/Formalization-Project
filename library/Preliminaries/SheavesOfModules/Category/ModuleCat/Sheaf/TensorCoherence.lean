/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorCoherence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
public import Preliminaries.Categories.Functor.Bifunctor
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.CategoryTheory.Abelian.Pseudoelements
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Preliminaries.ModulesOnSites.Sheaf.SheafFlatCover

/-!
# Restriction of tensor products of sheaves of modules to an object

## Main definitions

* `DCAG.TensorCoherence.tensorSheafOverHom`: the morphism `F|_U ⊗ G|_U ⟶ (F ⊗ G)|_U`.
* `DCAG.TensorCoherence.tensorSheafOverIso`: the isomorphism `F|_U ⊗ G|_U ≅ (F ⊗ G)|_U`.
* `DCAG.TensorCoherence.tensorSheafUnitIso`: the isomorphism `𝒪 ⊗ G ≅ G` of sheaves of modules.

## Main results

* `DCAG.TensorCoherence.isIso_sheafificationHomEquiv_symm`: a locally bijective morphism from a
  presheaf of modules to a sheaf of modules makes the sheaf the sheafification of the presheaf.

## References

* [Stacks Project, Tag 03EM](https://stacks.math.columbia.edu/tag/03EM)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe t v u w

namespace DCAG.TensorCoherence

section Restriction

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  {D : Type*} [Category D] {FD : D → D → Type*} {CD : D → Type t}
  [∀ X Y, FunLike (FD X Y) (CD X) (CD Y)] [ConcreteCategory.{t} D FD]
  {F₁ F₂ : Cᵒᵖ ⥤ D} (φ : F₁ ⟶ F₂) (U : C)

/-- The restriction of a morphism of presheaves to the localization at `U`. -/
abbrev overWhisker : (Over.forget U).op ⋙ F₁ ⟶ (Over.forget U).op ⋙ F₂ :=
  Functor.whiskerLeft (Over.forget U).op φ

/-- The restriction of a locally injective morphism is locally injective. -/
theorem isLocallyInjective_overWhisker' (h : Presheaf.IsLocallyInjective J φ) :
    Presheaf.IsLocallyInjective (J.over U) (overWhisker φ U) where
  equalizerSieve_mem {Z} x y hxy :=
    J.overEquiv_symm_mem_over Z.unop (Presheaf.equalizerSieve (F := F₁) x y)
      (h.equalizerSieve_mem x y hxy)

/-- The restriction of a locally surjective morphism is locally surjective. -/
theorem isLocallySurjective_overWhisker' (h : Presheaf.IsLocallySurjective J φ) :
    Presheaf.IsLocallySurjective (J.over U) (overWhisker φ U) where
  imageSieve_mem {Z} s :=
    J.overEquiv_symm_mem_over Z (Presheaf.imageSieve φ s) (h.imageSieve_mem s)

instance isLocallyInjective_overWhisker [Presheaf.IsLocallyInjective J φ] :
    Presheaf.IsLocallyInjective (J.over U) (overWhisker φ U) :=
  isLocallyInjective_overWhisker' J φ U inferInstance

instance isLocallySurjective_overWhisker [Presheaf.IsLocallySurjective J φ] :
    Presheaf.IsLocallySurjective (J.over U) (overWhisker φ U) :=
  isLocallySurjective_overWhisker' J φ U inferInstance

/-- A composition of locally injective morphisms is locally injective. -/
theorem isLocallyInjective_of_fac {F₃ : Cᵒᵖ ⥤ D} {ψ : F₂ ⟶ F₃} {φψ : F₁ ⟶ F₃}
    (fac : φ ≫ ψ = φψ) (hφ : Presheaf.IsLocallyInjective J φ)
    (hψ : Presheaf.IsLocallyInjective J ψ) : Presheaf.IsLocallyInjective J φψ := by
  subst fac
  have := hφ
  have := hψ
  infer_instance

/-- A composition of locally surjective morphisms is locally surjective. -/
theorem isLocallySurjective_of_fac {F₃ : Cᵒᵖ ⥤ D} {ψ : F₂ ⟶ F₃} {φψ : F₁ ⟶ F₃}
    (fac : φ ≫ ψ = φψ) (hφ : Presheaf.IsLocallySurjective J φ)
    (hψ : Presheaf.IsLocallySurjective J ψ) : Presheaf.IsLocallySurjective J φψ := by
  subst fac
  have := hφ
  have := hψ
  infer_instance

end Restriction

section Uniqueness

/-- Let the counit of `L ⊣ G` be an isomorphism.  If `L g` is an isomorphism, then so is the adjoint
of `g`. -/
theorem isIso_homEquiv_symm {D : Type*} [Category D] {E : Type*} [Category E]
    {L : D ⥤ E} {G : E ⥤ D} (adj : L ⊣ G) [IsIso adj.counit] {X : D} {Y : E}
    (g : X ⟶ G.obj Y) (hg : IsIso (L.map g)) : IsIso ((adj.homEquiv X Y).symm g) := by
  have := hg
  rw [Adjunction.homEquiv_counit]
  infer_instance

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {R₀ : Cᵒᵖ ⥤ RingCat.{w}} {R : Sheaf J RingCat.{w}} (α : R₀ ⟶ R.obj)
  [Presheaf.IsLocallyInjective J α] [Presheaf.IsLocallySurjective J α]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

/-- A locally bijective morphism from a presheaf of modules to a sheaf of modules makes the sheaf
the sheafification of the presheaf. -/
theorem isIso_sheafificationHomEquiv_symm {P : PresheafOfModules.{w} R₀}
    {T : SheafOfModules.{w} R}
    (u : P ⟶ (SheafOfModules.forget R ⋙ PresheafOfModules.restrictScalars α).obj T)
    (hinj : Presheaf.IsLocallyInjective J ((PresheafOfModules.toPresheaf R₀).map u))
    (hsurj : Presheaf.IsLocallySurjective J ((PresheafOfModules.toPresheaf R₀).map u)) :
    IsIso ((PresheafOfModules.sheafificationHomEquiv α).symm u) := by
  have := hinj
  have := hsurj
  rw [← isIso_iff_of_reflects_iso _ (SheafOfModules.toSheaf.{w} R),
    PresheafOfModules.toSheaf_map_sheafificationHomEquiv_symm]
  have h : IsIso ((presheafToSheaf J AddCommGrpCat.{w}).map
      ((PresheafOfModules.toPresheaf R₀).map u)) :=
    (J.W_iff _).1 (J.W_of_isLocallyBijective _)
  exact isIso_homEquiv_symm _ _ h

end Uniqueness

section SealedUniqueness

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {O : Sheaf J CommRingCat.{w}} [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]

/-- The statement of `isIso_sheafificationHomEquiv_symm` for
`DCAG.SheafOfModules.Tensor.sheafificationAdjunction`. -/
theorem isIso_sheafificationAdjunction_homEquiv_symm
    {P : PresheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O).obj}
    {T : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)}
    (u : P ⟶ (SheafOfModules.forget _ ⋙ PresheafOfModules.restrictScalars (𝟙 _)).obj T)
    (hinj : Presheaf.IsLocallyInjective J ((PresheafOfModules.toPresheaf _).map u))
    (hsurj : Presheaf.IsLocallySurjective J ((PresheafOfModules.toPresheaf _).map u)) :
    IsIso (((DCAG.SheafOfModules.Tensor.sheafificationAdjunction O).homEquiv P T).symm u) := by
  have := hinj
  have := hsurj
  refine isIso_homEquiv_symm _ u ?_
  rw [← isIso_iff_of_reflects_iso _ (SheafOfModules.toSheaf.{w} _), ← Functor.comp_map,
    NatIso.isIso_map_iff (DCAG.SheafOfModules.Tensor.sheafificationCompToSheaf O) u]
  exact (J.W_iff _).1 (J.W_of_isLocallyBijective _)

/-- The adjoint of `u` under `sheafificationForgetAdjunction` is that under
`sheafificationAdjunction`. -/
lemma sheafificationForgetAdjunction_homEquiv_symm_apply
    {P : PresheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O).obj}
    {T : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)}
    (u : P ⟶ (SheafOfModules.forget _).obj T) :
    ((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction O).homEquiv P T).symm u =
      ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction O).homEquiv P T).symm
        (u ≫ (DCAG.SheafOfModules.Tensor.forgetCompRestrictScalarsIdIso O).inv.app T) :=
  Adjunction.homEquiv_ofNatIsoRight_symm_apply _ _ u

/-- The statement of `isIso_sheafificationHomEquiv_symm` for
`DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction`. -/
theorem isIso_sheafificationForgetAdjunction_homEquiv_symm
    {P : PresheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O).obj}
    {T : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)}
    (u : P ⟶ (SheafOfModules.forget _).obj T)
    (hinj : Presheaf.IsLocallyInjective J ((PresheafOfModules.toPresheaf _).map u))
    (hsurj : Presheaf.IsLocallySurjective J ((PresheafOfModules.toPresheaf _).map u)) :
    IsIso (((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction O).homEquiv P T).symm
      u) := by
  have := hinj
  have := hsurj
  rw [sheafificationForgetAdjunction_homEquiv_symm_apply]
  refine isIso_sheafificationAdjunction_homEquiv_symm _ ?_ ?_ <;>
  · rw [Functor.map_comp]
    infer_instance

/-- The morphism from a presheaf of modules to its sheafification is locally injective. -/
theorem isLocallyInjective_sheafificationForgetAdjunction_unit_app
    (M : PresheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O).obj) :
    PresheafOfModules.IsLocallyInjective J
      ((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction O).unit.app M) := by
  rw [DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction_unit_app,
    PresheafOfModules.IsLocallyInjective, Functor.map_comp]
  infer_instance

/-- The morphism from a presheaf of modules to its sheafification is locally surjective. -/
theorem isLocallySurjective_sheafificationForgetAdjunction_unit_app
    (M : PresheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O).obj) :
    PresheafOfModules.IsLocallySurjective J
      ((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction O).unit.app M) := by
  rw [DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction_unit_app,
    PresheafOfModules.IsLocallySurjective, Functor.map_comp]
  infer_instance

end SealedUniqueness

section TensorOver

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {O : Sheaf J CommRingCat.{w}}

/-- The restriction of presheaves of modules to the localization at `U`. -/
noncomputable abbrev presheafOver (U : C) :
    PresheafOfModules.{w} (DCAG.ringPresheaf O.obj) ⥤
      PresheafOfModules.{w} (DCAG.ringPresheaf ((Over.forget U).op ⋙ O.obj)) :=
  PresheafOfModules.pushforward (F := Over.forget U)
    (𝟙 (DCAG.ringPresheaf ((Over.forget U).op ⋙ O.obj)))

/-- The tensor product of presheaves of modules commutes with restriction to the localization at
`U`. -/
noncomputable def tensorOverPresheafIso (U : C)
    (P Q : PresheafOfModules.{w} (DCAG.ringPresheaf O.obj)) :
    DCAG.presheafTensorObj ((presheafOver U).obj P) ((presheafOver U).obj Q) ≅
      (presheafOver U).obj (DCAG.presheafTensorObj P Q) :=
  PresheafOfModules.isoMk (fun _ ↦ Iso.refl _) (by intros; rfl)

variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [∀ U : C, (J.over U).HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
  (F G : SheafOfModules.{w} (DCAG.commRingSheafToRingSheaf O))

/-- The morphism from the tensor product of the restrictions as presheaves to the restriction of `F
⊗ G`. -/
noncomputable def tensorOverUnit (U : C) :
    DCAG.presheafTensorObj ((presheafOver U).obj F.val) ((presheafOver U).obj G.val) ⟶
      (SheafOfModules.forget _).obj
        ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} O).flip.obj G).obj
          F).over U) :=
  (tensorOverPresheafIso U F.val G.val).hom ≫
    (presheafOver U).map ((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction O).unit.app
      (DCAG.presheafTensorObj F.val G.val))

/-- The morphism `F|_U ⊗ G|_U ⟶ (F ⊗ G)|_U`. -/
noncomputable def tensorSheafOverHom (U : C) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{max u v, v, w, w, w} (O.over U)).flip.obj
        (G.over U)).obj (F.over U) ⟶
      (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} O).flip.obj G).obj F).over U :=
  ((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction (O.over U)).homEquiv _ _).symm
    (tensorOverUnit F G U)

omit [∀ U : C, (J.over U).HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{w}] in
/-- The morphism `tensorOverUnit` is the restriction of the morphism of a presheaf to its
sheafification. -/
lemma toPresheaf_map_tensorOverUnit (U : C) :
    (PresheafOfModules.toPresheaf (DCAG.ringPresheaf ((Over.forget U).op ⋙ O.obj))).map
        (tensorOverPresheafIso U F.val G.val).hom ≫
      overWhisker ((PresheafOfModules.toPresheaf (DCAG.commRingSheafToRingSheaf O).obj).map
        ((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction O).unit.app
          (DCAG.presheafTensorObj F.val G.val))) U =
      (PresheafOfModules.toPresheaf _).map (tensorOverUnit F G U) :=
  ((PresheafOfModules.toPresheaf _).map_comp (tensorOverPresheafIso U F.val G.val).hom
    ((presheafOver U).map ((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction O).unit.app
      (DCAG.presheafTensorObj F.val G.val)))).symm

instance isIso_tensorSheafOverHom (U : C) : IsIso (tensorSheafOverHom F G U) := by
  have h₁ : Presheaf.IsLocallyInjective (J.over U)
      ((PresheafOfModules.toPresheaf (DCAG.ringPresheaf ((Over.forget U).op ⋙ O.obj))).map
        (tensorOverPresheafIso U F.val G.val).hom) := inferInstance
  have h₂ : Presheaf.IsLocallySurjective (J.over U)
      ((PresheafOfModules.toPresheaf (DCAG.ringPresheaf ((Over.forget U).op ⋙ O.obj))).map
        (tensorOverPresheafIso U F.val G.val).hom) := inferInstance
  exact isIso_sheafificationForgetAdjunction_homEquiv_symm (O := O.over U) (tensorOverUnit F G U)
    (isLocallyInjective_of_fac (J.over U) _ (toPresheaf_map_tensorOverUnit F G U) h₁
      (isLocallyInjective_overWhisker' J _ U
        (isLocallyInjective_sheafificationForgetAdjunction_unit_app
          (DCAG.presheafTensorObj F.val G.val))))
    (isLocallySurjective_of_fac (J.over U) _ (toPresheaf_map_tensorOverUnit F G U) h₂
      (isLocallySurjective_overWhisker' J _ U
        (isLocallySurjective_sheafificationForgetAdjunction_unit_app
          (DCAG.presheafTensorObj F.val G.val))))

/-- The isomorphism `F|_U ⊗ G|_U ≅ (F ⊗ G)|_U`. -/
noncomputable def tensorSheafOverIso (U : C) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{max u v, v, w, w, w} (O.over U)).flip.obj
        (G.over U)).obj (F.over U) ≅
      (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} O).flip.obj G).obj F).over U :=
  asIso (tensorSheafOverHom F G U)

end TensorOver

section Unitor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {O : Sheaf J CommRingCat.{w}}

/-- The tensor product `DCAG.presheafTensorObj` is that of Mathlib. -/
noncomputable def tensorObjMonoidalIso
    (P Q : PresheafOfModules.{w} (DCAG.ringPresheaf O.obj)) :
    DCAG.presheafTensorObj P Q ≅ MonoidalCategory.tensorObj P Q :=
  PresheafOfModules.isoMk (fun _ ↦ Iso.refl _) (by
    intro X Y f
    refine ModuleCat.hom_ext (TensorProduct.ext (by ext x y; rfl)))

/-- The isomorphism `𝒪 ⊗ Q ≅ Q` of presheaves of modules. -/
noncomputable def tensorObjUnitIso (Q : PresheafOfModules.{w} (DCAG.ringPresheaf O.obj)) :
    DCAG.presheafTensorObj (PresheafOfModules.unit (DCAG.ringPresheaf O.obj)) Q ≅ Q :=
  tensorObjMonoidalIso _ Q ≪≫ MonoidalCategory.leftUnitor Q

variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

/-- The isomorphism `𝒪 ⊗ G ≅ G` of sheaves of modules. -/
noncomputable def tensorSheafUnitIso
    (G : SheafOfModules.{w} (DCAG.commRingSheafToRingSheaf O)) :
    (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} O).flip.obj G)).obj
        (SheafOfModules.unit (DCAG.commRingSheafToRingSheaf O)) ≅ G :=
  DCAG.SheafOfModules.Tensor.sheafTensorObjIso O _ G ≪≫
    (DCAG.moduleSheafification O).mapIso (tensorObjUnitIso G.val) ≪≫ DCAG.sheafifyValIso O G

end Unitor

end DCAG.TensorCoherence

end
