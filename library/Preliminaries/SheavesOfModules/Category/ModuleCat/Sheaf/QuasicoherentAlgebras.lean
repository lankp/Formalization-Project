/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/QuasicoherentAlgebras.lean
and StacksFrontier/AlgebraicGeometry/Divisors/Reflexive/ConstantRank.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.FreePowerSheafify
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentOnSiteOfPresentation
public import Mathlib.Topology.Sheaves.Module
public import Preliminaries.ModulesOnSites.Sheaf.FreePowerPresentation
public import Preliminaries.ModulesOnSites.Sheaf.QuasicoherentCoprod
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SlicePowerRestriction

/-!
# Exterior powers of quasi-coherent modules

## Main definitions

* `DCAG.SheafOfModules.PushforwardSheafification.pushforwardSheafifyIso`: the sheafification of
  modules commutes with the direct image along a continuous and cocontinuous functor.
* `PresheafOfModules.extPowPushforwardIso`: the presheaf of exterior powers commutes with the direct
  image.
* `DCAG.SheafOfModules.exteriorPowerPushforwardIso`: the exterior power commutes with the direct
  image along a continuous and cocontinuous functor.
* `DCAG.SheafOfModules.presentationOfIso`: a presentation of a module as one of an isomorphic
  module.
* `DCAG.SheafOfModules.openSubspace`: an open subset of a ringed space, as a ringed space.
* `DCAG.SheafOfModules.openSubspaceEquiv`: the modules on `X` over `U` are the modules on the open
  subspace `U`.

## Main results

* `DCAG.SheafOfModules.nonempty_presentation_exteriorPower`: the exterior powers of a module with a
  presentation have one.
* `DCAG.SheafOfModules.nonempty_presentation_exteriorPower_over`: the exterior powers of a module
  with a presentation over an open set have one over this set.
* `DCAG.SheafOfModules.isQuasicoherent_exteriorPower`: the exterior powers of a quasi-coherent
  module are quasi-coherent.

## References

* [Stacks Project, Tag 01CJ](https://stacks.math.columbia.edu/tag/01CJ)
* [Stacks Project, Tag 01CK](https://stacks.math.columbia.edu/tag/01CK)
* [Stacks Project, Tag 01CL](https://stacks.math.columbia.edu/tag/01CL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
  AlgebraicGeometry TopologicalSpace RingedSpaceModuleAdjunction

attribute [local instance_reducible] CategoryTheory.sheafCompose
  AlgebraicGeometry.SheafedSpace.sheaf

universe w t v u v' u'

/-! ### Sheafification commutes with pushforward along a cocontinuous functor -/

namespace DCAG.SheafOfModules.PushforwardSheafification

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  (J : GrothendieckTopology C) {K : GrothendieckTopology D} (G : C ⥤ D)
  [G.IsContinuous J K] (R : Sheaf K RingCat.{t})

/-- The direct image of a sheaf of rings along `G`. -/
noncomputable abbrev pushforwardRingSheaf : Sheaf J RingCat.{t} :=
  (G.sheafPushforwardContinuous RingCat.{t} J K).obj R

/-- The direct image of presheaves of modules along `G`. -/
noncomputable abbrev presheafPushforwardFunctor :
    PresheafOfModules.{w} R.obj ⥤ PresheafOfModules.{w} (pushforwardRingSheaf J G R).obj :=
  PresheafOfModules.pushforward.{w} (F := G) (𝟙 (pushforwardRingSheaf J G R).obj)

/-- The direct image of sheaves of modules along `G`. -/
noncomputable abbrev sheafPushforwardFunctor :
    _root_.SheafOfModules.{w} R ⥤ _root_.SheafOfModules.{w} (pushforwardRingSheaf J G R) :=
  _root_.SheafOfModules.pushforward.{w} (𝟙 (pushforwardRingSheaf J G R))

variable [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [G.IsCocontinuous J K] (P : PresheafOfModules.{w} R.obj)

/-- The direct image of the morphism from `P` to its sheafification. -/
noncomputable def pushforwardUnit :
    (presheafPushforwardFunctor.{w} J G R).obj P ⟶
      (PresheafOfModules.restrictScalars (𝟙 (pushforwardRingSheaf J G R).obj)).obj
        ((sheafPushforwardFunctor.{w} J G R).obj
          ((PresheafOfModules.sheafification.{w} (𝟙 R.obj)).obj P)).val where
  app V := ((PresheafOfModules.sheafificationAdjunction.{w} (𝟙 R.obj)).unit.app P).app
    (G.op.obj V)
  naturality f :=
    ((PresheafOfModules.sheafificationAdjunction.{w} (𝟙 R.obj)).unit.app P).naturality
      (G.op.map f)

/-- The morphism `pushforwardUnit` as one of presheaves of groups. -/
noncomputable def pushforwardToSheafify :
    ((presheafPushforwardFunctor.{w} J G R).obj P).presheaf ⟶
      (PresheafOfModules.toPresheaf (pushforwardRingSheaf J G R).obj).obj
        ((sheafPushforwardFunctor.{w} J G R).obj
          ((PresheafOfModules.sheafification.{w} (𝟙 R.obj)).obj P)).val :=
  (PresheafOfModules.toPresheaf (pushforwardRingSheaf J G R).obj).map
    (pushforwardUnit.{w} J G R P)

omit [G.IsCocontinuous J K] in
/-- The morphism `pushforwardToSheafify` is that of the sheafification of the presheaf of groups. -/
theorem pushforwardToSheafify_eq : pushforwardToSheafify.{w} J G R P =
    Functor.whiskerLeft G.op (CategoryTheory.toSheafify K P.presheaf) := rfl

/-- The morphism `pushforwardToSheafify` is locally surjective. -/
theorem isLocallySurjective_pushforwardToSheafify :
    Presheaf.IsLocallySurjective J (pushforwardToSheafify.{w} J G R P) := by
  rw [pushforwardToSheafify_eq]
  exact Presheaf.isLocallySurjective_whisker J K G _

/-- The morphism `pushforwardToSheafify` is locally injective. -/
theorem isLocallyInjective_pushforwardToSheafify :
    Presheaf.IsLocallyInjective J (pushforwardToSheafify.{w} J G R P) := by
  rw [pushforwardToSheafify_eq]
  exact Presheaf.isLocallyInjective_whisker J K G _

variable [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The morphism from the sheafification of the direct image to the direct image of the
sheafification. -/
noncomputable def pushforwardSheafifyHom :
    (PresheafOfModules.sheafification.{w} (𝟙 (pushforwardRingSheaf J G R).obj)).obj
        ((presheafPushforwardFunctor.{w} J G R).obj P) ⟶
      (sheafPushforwardFunctor.{w} J G R).obj
        ((PresheafOfModules.sheafification.{w} (𝟙 R.obj)).obj P) :=
  (PresheafOfModules.sheafificationHomEquiv (𝟙 (pushforwardRingSheaf J G R).obj)).symm
    (pushforwardUnit.{w} J G R P)

/-- The morphism `pushforwardSheafifyHom` is an isomorphism for a cocontinuous functor. -/
instance isIso_pushforwardSheafifyHom : IsIso (pushforwardSheafifyHom.{w} J G R P) :=
  SliceSheafification.isIso_sheafificationHomEquiv_symm.{w}
    (R₀ := (pushforwardRingSheaf J G R).obj) (Rs := pushforwardRingSheaf J G R)
    (P := (presheafPushforwardFunctor.{w} J G R).obj P)
    (T := (sheafPushforwardFunctor.{w} J G R).obj
      ((PresheafOfModules.sheafification.{w} (𝟙 R.obj)).obj P))
    (𝟙 (pushforwardRingSheaf J G R).obj) (pushforwardUnit.{w} J G R P)
    (isLocallyInjective_pushforwardToSheafify.{w} J G R P)
    (isLocallySurjective_pushforwardToSheafify.{w} J G R P)

/-- The sheafification of modules commutes with the direct image along a continuous and cocontinuous
functor. -/
noncomputable def pushforwardSheafifyIso :
    (PresheafOfModules.sheafification.{w} (𝟙 (pushforwardRingSheaf J G R).obj)).obj
        ((presheafPushforwardFunctor.{w} J G R).obj P) ≅
      (sheafPushforwardFunctor.{w} J G R).obj
        ((PresheafOfModules.sheafification.{w} (𝟙 R.obj)).obj P) :=
  asIso (pushforwardSheafifyHom.{w} J G R P)

end DCAG.SheafOfModules.PushforwardSheafification

/-! ### The sectionwise powers commute with pushforward -/

namespace PresheafOfModules

section SitePushforward

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (G : C ⥤ D)
  {O : Dᵒᵖ ⥤ CommRingCat.{w}} (n : ℕ)
  (P : PresheafOfModules.{w} (O ⋙ forget₂ CommRingCat.{w} RingCat.{w}))

/-- The direct image of presheaves of modules along `G`. -/
noncomputable abbrev sitePushforward :
    PresheafOfModules.{w} (O ⋙ forget₂ CommRingCat.{w} RingCat.{w}) ⥤
      PresheafOfModules.{w} (G.op ⋙ (O ⋙ forget₂ CommRingCat.{w} RingCat.{w})) :=
  pushforward₀.{w} G (O ⋙ forget₂ CommRingCat.{w} RingCat.{w})

/-! #### Symmetric powers -/

/-! #### Exterior powers -/

/-- The morphism of `extPowPushforwardIso` on groups. -/
noncomputable def extPowPushforwardAb :
    ((sitePushforward G (O := O)).obj (extPow n P)).presheaf ⟶
      (extPow (O := G.op ⋙ O) n ((sitePushforward G (O := O)).obj P)).presheaf where
  app X := 𝟙 (((sitePushforward G (O := O)).obj (extPow n P)).presheaf.obj X)
  naturality _ _ _ := by ext x; rfl

/-- The inverse of `extPowPushforwardIso` on groups. -/
noncomputable def extPowPushforwardAbInv :
    (extPow (O := G.op ⋙ O) n ((sitePushforward G (O := O)).obj P)).presheaf ⟶
      ((sitePushforward G (O := O)).obj (extPow n P)).presheaf where
  app X := 𝟙 ((extPow (O := G.op ⋙ O) n ((sitePushforward G (O := O)).obj P)).presheaf.obj X)
  naturality _ _ _ := by ext x; rfl

/-- The presheaf of exterior powers commutes with the direct image. -/
noncomputable def extPowPushforwardIso :
    (sitePushforward G (O := O)).obj (extPow n P) ≅
      extPow (O := G.op ⋙ O) n ((sitePushforward G (O := O)).obj P) where
  hom := homMk (extPowPushforwardAb G n P) (fun _ _ _ ↦ rfl)
  inv := homMk (extPowPushforwardAbInv G n P) (fun _ _ _ ↦ rfl)
  hom_inv_id := by ext X x; rfl
  inv_hom_id := by ext X x; rfl

/-- The isomorphism `extPowPushforwardIso` is the identity on sections. -/
@[simp]
theorem extPowPushforwardAb_app (X : Cᵒᵖ) : (extPowPushforwardAb G n P).app X =
    𝟙 (((sitePushforward G (O := O)).obj (extPow n P)).presheaf.obj X) := rfl

/-! ### The degree-zero symmetric power -/

section SymPowZero

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}}
  (F : PresheafOfModules.{w} (O ⋙ forget₂ _ RingCat))

/-- `SymmetricAlgebra.symmetricPowerZeroEquiv` with its type spelled at the sections of
`PresheafOfModules.unit` and of `PresheafOfModules.symPow`. -/
noncomputable def symPowZeroApp (X : Cᵒᵖ) :
    (PresheafOfModules.unit (O ⋙ forget₂ _ RingCat)).obj X ≃ₗ[(O ⋙ forget₂ _ RingCat).obj X]
      (symPow 0 F).obj X :=
  SymmetricAlgebra.symmetricPowerZeroEquiv _ _

/-- **The zeroth sectionwise symmetric power is the free presheaf of modules of rank one.**
The symmetric analogue of `PresheafOfModules.extPowZeroIso`. -/
noncomputable def symPowZeroIso :
    PresheafOfModules.unit (O ⋙ forget₂ _ RingCat) ≅ symPow 0 F :=
  PresheafOfModules.isoMk (fun X => (symPowZeroApp F X).toModuleIso) fun {X Y} f => by
    refine ModuleCat.hom_ext (LinearMap.ext fun r => Subtype.ext ?_)
    exact (SymmetricAlgebra.mapₛₗ_algebraMap ((O ⋙ forget₂ _ RingCat).map f).hom
      (F.restrictₛₗ f) r).symm

end SymPowZero

end SitePushforward

end PresheafOfModules

/-! ### The power comparisons for a pushforward -/

namespace DCAG.SheafOfModules

open _root_.PresheafOfModules DCAG.SheafOfModules.PushforwardSheafification

variable {Cs : Type u} [Category.{v} Cs] {Ct : Type u'} [Category.{v'} Ct]
  (Js : GrothendieckTopology Cs) {Jt : GrothendieckTopology Ct} (G : Cs ⥤ Ct)
  [G.IsContinuous Js Jt] [G.IsCocontinuous Js Jt]
  {Osharp : Sheaf Jt CommRingCat.{w}}
  [Jt.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Js.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Jt.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify Jt AddCommGrpCat.{w}]
  [Js.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify Js AddCommGrpCat.{w}]
  (M : _root_.SheafOfModules.{w} (toRingCat Jt Osharp)) (n : ℕ)

/-- The direct image of a sheaf of commutative rings along `G`. -/
noncomputable abbrev pushforwardCommRingSheaf : Sheaf Js CommRingCat.{w} :=
  (G.sheafPushforwardContinuous CommRingCat.{w} Js Jt).obj Osharp

/-- The sheafification of the presheaf of exterior powers commutes with the direct image. -/
noncomputable def sectionwiseExteriorPowerPushforwardIso :
    (sheafPushforwardFunctor.{w} Js G (toRingCat Jt Osharp)).obj
        ((_root_.SheafOfModules.sectionwiseExteriorAlgebra Jt (𝟙 Osharp.obj) M.val).piece
          (n : ℤ)) ≅
      (_root_.SheafOfModules.sectionwiseExteriorAlgebra Js
        (𝟙 (pushforwardCommRingSheaf Js G (Osharp := Osharp)).obj)
        ((sheafPushforwardFunctor.{w} Js G (toRingCat Jt Osharp)).obj M).val).piece (n : ℤ) :=
  (pushforwardSheafifyIso.{w} Js G (toRingCat Jt Osharp) (extPow n M.val)).symm ≪≫
    (sheafification.{w} (𝟙 (pushforwardRingSheaf Js G (toRingCat Jt Osharp)).obj)).mapIso
      (extPowPushforwardIso G n M.val)

section Exterior

variable (A : _root_.SheafOfModules.GradedAlgebra.{w, w} (toRingCat Jt Osharp))
  (gen : M ⟶ A.piece 1)
  (hA : _root_.SheafOfModules.GradedAlgebra.IsExteriorAlgebra A gen)
  (B : _root_.SheafOfModules.GradedAlgebra.{w, w}
    (toRingCat Js (pushforwardCommRingSheaf Js G (Osharp := Osharp))))
  (gen' : (sheafPushforwardFunctor.{w} Js G (toRingCat Jt Osharp)).obj M ⟶ B.piece 1)
  (hB : _root_.SheafOfModules.GradedAlgebra.IsExteriorAlgebra B gen')

/-- The exterior power commutes with the direct image along a continuous and cocontinuous functor.
-/
noncomputable def exteriorPowerPushforwardIso :
    (sheafPushforwardFunctor.{w} Js G (toRingCat Jt Osharp)).obj (A.piece (n : ℤ)) ≅
      B.piece (n : ℤ) :=
  (sheafPushforwardFunctor.{w} Js G (toRingCat Jt Osharp)).mapIso
      (_root_.SheafOfModules.exteriorPieceIso M A gen hA (n : ℤ)).symm ≪≫
    sectionwiseExteriorPowerPushforwardIso Js G M n ≪≫
      _root_.SheafOfModules.exteriorPieceIso (J := Js)
        (Osharp := pushforwardCommRingSheaf Js G (Osharp := Osharp))
        ((sheafPushforwardFunctor.{w} Js G (toRingCat Jt Osharp)).obj M) B gen' hB (n : ℤ)

end Exterior

end DCAG.SheafOfModules

/-! ### Presentations of a free sheaf of modules -/

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
  [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The identity is the cokernel of the zero morphism. -/
noncomputable def isColimitCokernelCoforkId {D : Type u'} [Category.{v'} D]
    [Limits.HasZeroMorphisms D] {A B : D} :
    IsColimit (CokernelCofork.ofπ (f := (0 : A ⟶ B)) (𝟙 B) (by simp)) :=
  Cofork.IsColimit.mk _ (fun s ↦ Cofork.π s) (fun s ↦ by simp)
    (fun s m hm ↦ by simpa using hm)

/-- A presentation of a module as one of an isomorphic module. -/
noncomputable def presentationOfIso {M N : _root_.SheafOfModules.{w} R} (e : M ≅ N)
    (P : M.Presentation) : N.Presentation :=
  _root_.SheafOfModules.Presentation.ofIsIso e.hom P

/-- A free module has a presentation without relations. -/
noncomputable def presentationFree (σ : Type w) :
    (_root_.SheafOfModules.free (R := R) σ).Presentation :=
  _root_.SheafOfModules.presentationOfIsCokernelFree (ι := PEmpty.{w + 1}) 0 (𝟙 _) (by simp)
    isColimitCokernelCoforkId

/-- The structure sheaf has a presentation with one generator and without relations. -/
noncomputable def presentationUnit : (_root_.SheafOfModules.unit R).Presentation :=
  presentationOfIso
    (Limits.coproductUniqueIso (fun _ : PUnit.{w + 1} ↦ _root_.SheafOfModules.unit R))
    (presentationFree PUnit.{w + 1})

end DCAG.SheafOfModules

/-! ### Exterior powers of quasi-coherent modules -/

namespace DCAG.SheafOfModules

open DCAG.SheafOfModules.PushforwardSheafification

/-! #### Every power of a presented module sheaf on a ringed space is presented -/

/-- A cokernel of a morphism of free modules has a presentation. -/
private theorem nonempty_presentation_of_exact_free {Y : RingedSpace.{u, u}}
    {T : ShortComplex (_root_.SheafOfModules.{u} (structureSheafRing Y))} {I₁ I₂ : Type u}
    (hex : T.Exact) (hepi : Epi T.g) (e₁ : T.X₁ ≅ _root_.SheafOfModules.free I₁)
    (e₂ : T.X₂ ≅ _root_.SheafOfModules.free I₂) : Nonempty T.X₃.Presentation := by
  have := hepi
  exact ⟨_root_.SheafOfModules.presentationOfIsCokernelFree
    (e₁.inv ≫ T.f ≫ e₂.hom) (e₂.inv ≫ T.g) (by simp [T.zero])
    (IsCokernel.ofIso _ hex.gIsCokernel _ e₁ e₂ (Iso.refl _) (by simp) (by simp))⟩

/-- The exterior powers of a module with a presentation have one. -/
theorem nonempty_presentation_exteriorPower {Y : RingedSpace.{u, u}}
    {M : _root_.SheafOfModules.{u} (structureSheafRing Y)} (q : M.Presentation)
    (A : _root_.SheafOfModules.TensorExteriorSymmetricAlgebras
      (Opens.grothendieckTopology Y.carrier) M) (n : ℕ) :
    Nonempty (A.exteriorPower n).Presentation := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨presentationOfIso A.exteriorPieceZeroIsoUnit.symm presentationUnit⟩
  · obtain ⟨T, ι₂, ι₁, -, -, -, -, hT₃, hex, hepi, ⟨e₁⟩, ⟨e₂⟩⟩ :=
      exists_free_exteriorPower_presentation
        (S := ShortComplex.mk q.relationsHom q.generators.π q.relationsHom_comp_π)
        (ShortComplex.exact_of_g_is_cokernel _ q.isColimitRelationsHom) q.generators.epi
        (_root_.SheafOfModules.ringedSpaceAlgebras Y _) A
        q.relations.I q.generators.I (Iso.refl _) (Iso.refl _) n hn
    rw [← hT₃]
    exact nonempty_presentation_of_exact_free hex hepi e₁ e₂

/-! #### The open subspace, and transport to the slice site -/

variable {X : RingedSpace.{u, u}} (U : Opens X.carrier)

/-- The functor from the open subsets of the space `U` to the open sets of `X` inside `U`. -/
noncomputable abbrev openSubspaceSiteFunctor : Opens ↥U ⥤ Over U := U.overEquivalence.inverse

/-- The structure sheaf of the open subspace `U`. -/
noncomputable abbrev openSubspaceStructureSheaf :
    Sheaf (Opens.grothendieckTopology ↥U) CommRingCat.{u} :=
  pushforwardCommRingSheaf (Opens.grothendieckTopology ↥U) (openSubspaceSiteFunctor U)
    (Osharp := X.sheaf.over U)

/-- An open subset of a ringed space, as a ringed space. -/
noncomputable abbrev openSubspace : RingedSpace.{u, u} where
  carrier := TopCat.of ↥U
  presheaf := (openSubspaceStructureSheaf U).obj
  IsSheaf := (openSubspaceStructureSheaf U).property

/-- The modules on `X` over `U` are the modules on the open subspace `U`. -/
noncomputable abbrev openSubspaceEquiv :
    _root_.SheafOfModules.{u} ((structureSheafRing X).over U) ≌
      _root_.SheafOfModules.{u} (structureSheafRing (openSubspace U)) :=
  U.sheafOfModulesEquivOver (structureSheafRing X)

/-- A presentation on the open subspace `U` as one over `U`. -/
noncomputable def presentationOfOpenSubspaceIso
    {M : _root_.SheafOfModules.{u} ((structureSheafRing X).over U)}
    {N : _root_.SheafOfModules.{u} (structureSheafRing (openSubspace U))}
    (e : (openSubspaceEquiv U).functor.obj M ≅ N) (P : N.Presentation) : M.Presentation :=
  presentationOfIso
    ((openSubspaceEquiv U).unitIso.app M ≪≫ (openSubspaceEquiv U).inverse.mapIso e).symm
    (P.map (openSubspaceEquiv U).inverse
      (U.sheafOfModulesEquivOverInverseUnit (structureSheafRing X)).symm)

variable (F : _root_.SheafOfModules.{u} (structureSheafRing X))

/-- The tensor, exterior and symmetric algebras of the restriction of `F` to `U`. -/
noncomputable abbrev openSubspaceAlgebras :
    _root_.SheafOfModules.TensorExteriorSymmetricAlgebras
      (Opens.grothendieckTopology (openSubspace U).carrier)
      ((openSubspaceEquiv U).functor.obj (F.over U)) :=
  _root_.SheafOfModules.ringedSpaceAlgebras (openSubspace U)
    ((openSubspaceEquiv U).functor.obj (F.over U))

variable (A : _root_.SheafOfModules.TensorExteriorSymmetricAlgebras
    (Opens.grothendieckTopology X.carrier) F)

/-- The exterior powers of a module with a presentation over an open set have one over this set. -/
theorem nonempty_presentation_exteriorPower_over
    (p : (F.over U).Presentation) (n : ℕ) :
    Nonempty ((A.exteriorPower n).over U).Presentation := by
  have hB := _root_.SheafOfModules.isExteriorAlgebra_sectionwiseExteriorAlgebra_val
    (J := (Opens.grothendieckTopology X.carrier).over U) (Osharp := X.sheaf.over U) (F.over U)
  obtain ⟨q⟩ := nonempty_presentation_exteriorPower
    (p.map (openSubspaceEquiv U).functor
      (U.sheafOfModulesEquivOverUnit (structureSheafRing X)).symm)
    (openSubspaceAlgebras U F) n
  exact ⟨presentationOfIso
    (exteriorPowerOverIso F U n A.exterior A.exteriorGenerator
      A.exterior_isExteriorAlgebra _ _ hB).symm
    (presentationOfOpenSubspaceIso U (exteriorPowerPushforwardIso
      (Opens.grothendieckTopology ↥U) (openSubspaceSiteFunctor U)
      (Jt := (Opens.grothendieckTopology X.carrier).over U) (Osharp := X.sheaf.over U)
      (F.over U) n _ _ hB (openSubspaceAlgebras U F).exterior
      (openSubspaceAlgebras U F).exteriorGenerator
      (openSubspaceAlgebras U F).exterior_isExteriorAlgebra) q)⟩

/-- The exterior powers of a quasi-coherent module on a ringed space are quasi-coherent. -/
@[stacks 01CK "exterior powers of a quasi-coherent module"]
theorem isQuasicoherent_exteriorPower [F.IsQuasicoherent]
    (A : _root_.SheafOfModules.TensorExteriorSymmetricAlgebras
      (Opens.grothendieckTopology X.carrier) F) (n : ℕ) :
    (A.exteriorPower n).IsQuasicoherent := by
  obtain ⟨c⟩ := _root_.SheafOfModules.IsQuasicoherent.nonempty_quasicoherentData (M := F)
  have q : _root_.SheafOfModules.QuasicoherentData.{u, u, u, u} (A.exteriorPower n) :=
    { I := c.I
      X := c.X
      coversTop := c.coversTop
      presentation := fun i ↦
        (nonempty_presentation_exteriorPower_over (c.X i) F A (c.presentation i) n).some }
  exact q.isQuasicoherent

end DCAG.SheafOfModules

end
