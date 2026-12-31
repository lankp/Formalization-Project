/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/SectionTensorGlobalSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.FreeTensorStructureSheaf

/-!
# The global sections of the sheaf of modules of a free module

Let `O` be a sheaf of commutative rings on a site, `A = Γ(C, O)` and `I` a set. If global sections
commute with the coproduct of `I` copies of `𝒪`, then `⨁_I A ⟶ Γ(C, (⨁_I A) ⊗_A 𝒪)` is an
isomorphism.

## Main definitions

* `DCAG.Cohomology.SiteModules.globalSectionsUnitIso`: the isomorphism `A ≅ Γ(C, 𝒪)`.
* `DCAG.Cohomology.SiteModules.sectionTensorFreeHom`: the canonical morphism `(⨁_I A) ⊗_A 𝒪 ⟶
  𝒪^{(I)}`.

## Main results

* `DCAG.Cohomology.SiteModules.isIso_sectionTensorFreeHom`: this morphism is an isomorphism.
* `DCAG.Cohomology.SiteModules.isIso_freeSectionsHom`: the map `⨁_I A ⟶ Γ(C, 𝒪^{(I)})` is an
  isomorphism under the hypothesis on `I`.
* `DCAG.Cohomology.SiteModules.isIso_sectionTensorSheafUnit_free`: the statement above.

## References

* [Stacks Project, Tag 07UZ](https://stacks.math.columbia.edu/tag/07UZ)
* [Stacks Project, Tag 0718](https://stacks.math.columbia.edu/tag/0718)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u₁ v₁ u v r

namespace DCAG.Cohomology.SiteModules

/-- A morphism between two objects that corepresent the same functor is an isomorphism if it
corresponds to the identity. -/
private theorem isIso_of_corepresentableBy {D : Type u₁} [Category.{v₁} D] {F : D ⥤ Type v₁}
    {X X' : D} (e : F.CorepresentableBy X) (e' : F.CorepresentableBy X') (φ : X ⟶ X')
    (hφ : e.homEquiv φ = e'.homEquiv (𝟙 X')) : IsIso φ := by
  refine ⟨e'.homEquiv.symm (e.homEquiv (𝟙 X)), ?_, ?_⟩
  · refine e.homEquiv.injective ?_
    rw [e.homEquiv_comp, hφ, ← e'.homEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  · refine e'.homEquiv.injective ?_
    rw [e'.homEquiv_comp, Equiv.apply_symm_apply, ← e.homEquiv_comp, Category.id_comp, hφ]

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{max u r} RingCat.{max u r})]
  [HasWeakSheafify J AddCommGrpCat.{max u r}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u r}]
  (O : Sheaf J CommRingCat.{max u r})

/-- The map `A ⟶ Γ(C, 𝒪)`, the identity on families of sections. -/
def globalSectionsUnitHom :
    ModuleCat.of (GlobalFunctionRing O) (GlobalFunctionRing O) ⟶
      (globalSectionsFunctor.{u, v, max u r, max u r} (ringSheafOfSite O)).obj
        (SheafOfModules.unit (ringSheafOfSite O)) :=
  ModuleCat.ofHom
    { toFun := fun a => (SheafOfModules.unit (ringSheafOfSite O)).val.sectionsMk
        (fun X => a.val X) (fun _ _ f => a.property f)
      map_add' := fun _ _ => by ext; rfl
      map_smul' := fun _ _ => by ext; rfl }

/-- The map `Γ(C, 𝒪) ⟶ A`, the identity on families of sections. -/
def globalSectionsUnitInv :
    (globalSectionsFunctor.{u, v, max u r, max u r} (ringSheafOfSite O)).obj
        (SheafOfModules.unit (ringSheafOfSite O)) ⟶
      ModuleCat.of (GlobalFunctionRing O) (GlobalFunctionRing O) :=
  ModuleCat.ofHom
    { toFun := fun s => ⟨fun X => s.eval X, fun f => s.property f⟩
      map_add' := fun _ _ => by ext; rfl
      map_smul' := fun _ _ => by ext; rfl }

/-- The isomorphism `A ≅ Γ(C, 𝒪)` of `A`-modules. -/
def globalSectionsUnitIso :
    ModuleCat.of (GlobalFunctionRing O) (GlobalFunctionRing O) ≅
      (globalSectionsFunctor.{u, v, max u r, max u r} (ringSheafOfSite O)).obj
        (SheafOfModules.unit (ringSheafOfSite O)) where
  hom := globalSectionsUnitHom O
  inv := globalSectionsUnitInv O
  hom_inv_id := by ext; rfl
  inv_hom_id := by ext; rfl

omit [HasWeakSheafify J AddCommGrpCat.{max u r}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u r}] in
/-- The map `A ⟶ Γ(C, 𝒪)` sends `1` to the global section of the identity of `𝒪`. -/
theorem globalSectionsUnitHom_one :
    (globalSectionsUnitHom O).hom (1 : GlobalFunctionRing O) =
      (SheafOfModules.unit (ringSheafOfSite O)).unitHomEquiv
        (𝟙 (SheafOfModules.unit (ringSheafOfSite O))) := by
  apply Subtype.ext
  funext X
  rfl

/-- The inclusion of `Γ(C, 𝒪)` into `⨁_I A` as the summand of `i`. -/
def freeGlobalModuleCofanLeg (I : Type (max u r)) (i : I) :
    (globalSectionsFunctor.{u, v, max u r, max u r} (ringSheafOfSite O)).obj
        (SheafOfModules.unit (ringSheafOfSite O)) ⟶ freeGlobalModule O I :=
  (globalSectionsUnitIso O).inv ≫ ModuleCat.ofHom (Finsupp.lsingle i)

/-- The module `⨁_I A` is the coproduct of `I` copies of `Γ(C, 𝒪)`. -/
def isColimitFreeGlobalModuleCofan (I : Type (max u r)) :
    IsColimit (Cofan.mk (freeGlobalModule O I) (freeGlobalModuleCofanLeg O I)) :=
  Cofan.IsColimit.mk _
    (fun t => (freeGlobalModuleHomEquiv O I t.pt).symm
      (fun i => ((globalSectionsUnitIso O).hom ≫ t.inj i).hom (1 : GlobalFunctionRing O)))
    (fun t i => by
      change freeGlobalModuleCofanLeg O I i ≫ _ = _
      rw [freeGlobalModuleCofanLeg, Category.assoc, Iso.inv_comp_eq]
      refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
      change ((freeGlobalModuleHomEquiv O I t.pt).symm _).hom (Finsupp.lsingle i (1 : _)) = _
      rw [Finsupp.lsingle_apply, freeGlobalModuleHomEquiv_symm_single])
    (fun t m hm => by
      refine (freeGlobalModuleHomEquiv O I t.pt).injective (funext fun i => ?_)
      rw [Equiv.apply_symm_apply]
      have h := congrArg
        (fun (f : (globalSectionsFunctor.{u, v, max u r, max u r} (ringSheafOfSite O)).obj
            (SheafOfModules.unit (ringSheafOfSite O)) ⟶ t.pt) =>
          f.hom ((globalSectionsUnitHom O).hom (1 : GlobalFunctionRing O))) (hm i)
      change m.hom (Finsupp.single i (1 : GlobalFunctionRing O)) = _
      exact h)

/-- The map `⨁_I A ⟶ Γ(C, 𝒪^{(I)})` that sends the basis vector of `i` to the global section of `i`.
-/
def freeSectionsHom (I : Type (max u r)) :
    freeGlobalModule O I ⟶
      (globalSectionsFunctor.{u, v, max u r, max u r} (ringSheafOfSite O)).obj
        (SheafOfModules.free (R := ringSheafOfSite O) I) :=
  (freeGlobalModuleHomEquiv O I
    ((globalSectionsFunctor.{u, v, max u r, max u r} (ringSheafOfSite O)).obj
      (SheafOfModules.free (R := ringSheafOfSite O) I))).symm
    (SheafOfModules.freeSection (R := ringSheafOfSite O) (I := I))

/-- The map `freeSectionsHom` sends the basis vector of `i` to the global section of `i`. -/
theorem freeSectionsHom_single (I : Type (max u r)) (i : I) :
    (freeSectionsHom O I).hom (Finsupp.single i (1 : GlobalFunctionRing O)) =
      SheafOfModules.freeSection (R := ringSheafOfSite O) i :=
  freeGlobalModuleHomEquiv_symm_single O I _ _ i

/-- The map `freeSectionsHom` is compatible with the inclusions of the summands. -/
theorem cofanLeg_comp_freeSectionsHom (I : Type (max u r)) (i : I) :
    freeGlobalModuleCofanLeg O I i ≫ freeSectionsHom O I =
      (globalSectionsFunctor.{u, v, max u r, max u r} (ringSheafOfSite O)).map
        (SheafOfModules.ιFree (R := ringSheafOfSite O) i) := by
  rw [freeGlobalModuleCofanLeg, Category.assoc, Iso.inv_comp_eq]
  refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  have hR : ((globalSectionsUnitIso O).hom ≫ (globalSectionsFunctor.{u, v, max u r, max u r}
      (ringSheafOfSite O)).map (SheafOfModules.ιFree (R := ringSheafOfSite O) i)).hom
        (1 : GlobalFunctionRing O) =
      (SheafOfModules.free (R := ringSheafOfSite O) I).unitHomEquiv
        (SheafOfModules.ιFree i) := by
    change SheafOfModules.sectionsMap (SheafOfModules.ιFree (R := ringSheafOfSite O) i)
        ((globalSectionsUnitHom O).hom (1 : GlobalFunctionRing O)) = _
    rw [globalSectionsUnitHom_one, ← SheafOfModules.unitHomEquiv_comp_apply, Category.id_comp]
  have hL : SheafOfModules.freeSection (R := ringSheafOfSite O) (I := I) i =
      (SheafOfModules.free (R := ringSheafOfSite O) I).unitHomEquiv
        (SheafOfModules.ιFree i ≫ 𝟙 _) := rfl
  change (freeSectionsHom O I).hom (Finsupp.lsingle i (1 : GlobalFunctionRing O)) = _
  rw [Finsupp.lsingle_apply, freeSectionsHom_single, hR, hL, Category.comp_id]

/-- The map `⨁_I A ⟶ Γ(C, 𝒪^{(I)})` is an isomorphism if global sections commute with the coproduct
of `I` copies of `𝒪`. -/
theorem isIso_freeSectionsHom (I : Type (max u r))
    (hI : PreservesColimit
      (Discrete.functor (fun _ : I => SheafOfModules.unit (ringSheafOfSite O)))
      (globalSectionsFunctor.{u, v, max u r, max u r} (ringSheafOfSite O))) :
    IsIso (freeSectionsHom O I) := by
  have _hI := hI
  have hmap : IsColimit (Cofan.mk
      ((globalSectionsFunctor.{u, v, max u r, max u r} (ringSheafOfSite O)).obj
        (SheafOfModules.free (R := ringSheafOfSite O) I))
      (fun i => (globalSectionsFunctor.{u, v, max u r, max u r} (ringSheafOfSite O)).map
        (SheafOfModules.ιFree (R := ringSheafOfSite O) i)) :
      Cofan fun _ : I => (globalSectionsFunctor.{u, v, max u r, max u r}
        (ringSheafOfSite O)).obj (SheafOfModules.unit (ringSheafOfSite O))) :=
    isColimitCofanMkObjOfIsColimit _ _ _
      (SheafOfModules.isColimitFreeCofan (R := ringSheafOfSite O) I)
  let f : Cofan.mk _ (freeGlobalModuleCofanLeg O I) ⟶ Cofan.mk _ (fun i =>
      (globalSectionsFunctor.{u, v, max u r, max u r} (ringSheafOfSite O)).map
        (SheafOfModules.ιFree (R := ringSheafOfSite O) i)) :=
    { hom := freeSectionsHom O I
      w := fun ⟨i⟩ => cofanLeg_comp_freeSectionsHom O I i }
  have := IsColimit.hom_isIso (isColimitFreeGlobalModuleCofan O I) hmap f
  exact (Cocone.forget _).map_isIso f

/-- The canonical morphism `(⨁_I A) ⊗_A 𝒪 ⟶ 𝒪^{(I)}`, which corresponds to the global sections of
the basis. -/
def sectionTensorFreeHom (I : Type (max u r)) :
    (sectionTensorSheafFunctor.{u, v, max u r, u} O).obj (freeGlobalModule O I) ⟶
      SheafOfModules.free (R := ringSheafOfSite O) I :=
  (sectionTensorFreeHomEquiv O I (SheafOfModules.free (R := ringSheafOfSite O) I)).symm
    (SheafOfModules.freeSection (R := ringSheafOfSite O) (I := I))

/-- The definition of `sectionTensorFreeHom`. -/
theorem sectionTensorFreeHom_def (I : Type (max u r)) :
    sectionTensorFreeHom O I =
      (sectionTensorFreeHomEquiv O I (SheafOfModules.free (R := ringSheafOfSite O) I)).symm
        (SheafOfModules.freeSection (R := ringSheafOfSite O) (I := I)) := rfl

/-- The morphism `sectionTensorFreeHom` corresponds to the global sections of the basis. -/
theorem sectionTensorFreeHomEquiv_sectionTensorFreeHom (I : Type (max u r)) :
    sectionTensorFreeHomEquiv O I (SheafOfModules.free (R := ringSheafOfSite O) I)
        (sectionTensorFreeHom O I) =
      SheafOfModules.freeSection (R := ringSheafOfSite O) (I := I) := by
  rw [sectionTensorFreeHom_def]
  exact Equiv.apply_symm_apply _ _

/-- The bijection of `corepresentableBySectionTensorFree` is `sectionTensorFreeHomEquiv`. -/
theorem corepresentableBySectionTensorFree_homEquiv (I : Type (max u r))
    (F : SheafOfModules.{max u r} (ringSheafOfSite O))
    (f : (sectionTensorSheafFunctor.{u, v, max u r, u} O).obj (freeGlobalModule O I) ⟶ F) :
    (corepresentableBySectionTensorFree O I).homEquiv f = sectionTensorFreeHomEquiv O I F f := rfl

/-- The identity of `𝒪^{(I)}` corresponds to the global sections of the basis. -/
theorem corepresentableByFree_homEquiv_id (I : Type (max u r)) :
    (corepresentableByFree O I).homEquiv (𝟙 (SheafOfModules.free (R := ringSheafOfSite O) I)) =
      SheafOfModules.freeSection (R := ringSheafOfSite O) (I := I) := rfl

/-- The canonical morphism `(⨁_I A) ⊗_A 𝒪 ⟶ 𝒪^{(I)}` is an isomorphism. -/
theorem isIso_sectionTensorFreeHom (I : Type (max u r)) :
    IsIso (sectionTensorFreeHom O I) := by
  apply isIso_of_corepresentableBy (corepresentableBySectionTensorFree O I)
    (corepresentableByFree O I)
  rw [corepresentableBySectionTensorFree_homEquiv, corepresentableByFree_homEquiv_id,
    sectionTensorFreeHomEquiv_sectionTensorFreeHom]

/-- The bijection `sectionTensorFreeHomEquiv` is the adjunction, followed by the evaluation at the
basis. -/
theorem freeGlobalModuleHomEquiv_homEquiv (I : Type (max u r))
    (F : SheafOfModules.{max u r} (ringSheafOfSite O))
    (f : (sectionTensorSheafFunctor.{u, v, max u r, u} O).obj (freeGlobalModule O I) ⟶ F) :
    freeGlobalModuleHomEquiv O I
        ((globalSectionsFunctor.{u, v, max u r, max u r} (ringSheafOfSite O)).obj F)
        ((sectionTensorSheafAdjunction.{u, v, max u r, u} O).homEquiv _ F f) =
      sectionTensorFreeHomEquiv O I F f := rfl

/-- The map `freeSectionsHom` corresponds to the global sections of the basis. -/
theorem freeGlobalModuleHomEquiv_freeSectionsHom (I : Type (max u r)) :
    freeGlobalModuleHomEquiv O I
        ((globalSectionsFunctor.{u, v, max u r, max u r} (ringSheafOfSite O)).obj
          (SheafOfModules.free (R := ringSheafOfSite O) I)) (freeSectionsHom O I) =
      SheafOfModules.freeSection (R := ringSheafOfSite O) (I := I) :=
  (freeGlobalModuleHomEquiv O I ((globalSectionsFunctor.{u, v, max u r, max u r}
      (ringSheafOfSite O)).obj
    (SheafOfModules.free (R := ringSheafOfSite O) I))).apply_symm_apply
      (SheafOfModules.freeSection (R := ringSheafOfSite O) (I := I))

/-- The composite `⨁_I A ⟶ Γ(C, (⨁_I A) ⊗_A 𝒪) ⟶ Γ(C, 𝒪^{(I)})` is `freeSectionsHom`. -/
theorem sectionTensorSheafUnit_comp_map_sectionTensorFreeHom (I : Type (max u r)) :
    sectionTensorSheafUnit.{u, v, max u r, u} (freeGlobalModule O I) ≫
        (globalSectionsFunctor.{u, v, max u r, max u r} (ringSheafOfSite O)).map
          (sectionTensorFreeHom O I) = freeSectionsHom O I := by
  have h := (sectionTensorSheafAdjunction.{u, v, max u r, u} O).homEquiv_unit
    (X := freeGlobalModule O I) (Y := SheafOfModules.free (R := ringSheafOfSite O) I)
    (f := sectionTensorFreeHom O I)
  rw [sectionTensorSheafAdjunction_unit_app] at h
  rw [← h]
  refine (freeGlobalModuleHomEquiv O I _).injective ?_
  rw [freeGlobalModuleHomEquiv_homEquiv, freeGlobalModuleHomEquiv_freeSectionsHom,
    sectionTensorFreeHomEquiv_sectionTensorFreeHom]

/-- The map `⨁_I A ⟶ Γ(C, (⨁_I A) ⊗_A 𝒪)` is an isomorphism if global sections commute with the
coproduct of `I` copies of `𝒪`. -/
theorem isIso_sectionTensorSheafUnit_free (I : Type (max u r))
    (hI : PreservesColimit
      (Discrete.functor (fun _ : I => SheafOfModules.unit (ringSheafOfSite O)))
      (globalSectionsFunctor.{u, v, max u r, max u r} (ringSheafOfSite O))) :
    IsIso (sectionTensorSheafUnit.{u, v, max u r, u} (freeGlobalModule O I)) := by
  have h₁ : IsIso (sectionTensorFreeHom O I) := isIso_sectionTensorFreeHom O I
  have h₂ : IsIso ((globalSectionsFunctor.{u, v, max u r, max u r} (ringSheafOfSite O)).map
      (sectionTensorFreeHom O I)) :=
    Functor.map_isIso (globalSectionsFunctor.{u, v, max u r, max u r} (ringSheafOfSite O))
      (sectionTensorFreeHom O I)
  have h₃ : IsIso (sectionTensorSheafUnit.{u, v, max u r, u} (freeGlobalModule O I) ≫
      (globalSectionsFunctor.{u, v, max u r, max u r} (ringSheafOfSite O)).map
        (sectionTensorFreeHom O I)) := by
    rw [sectionTensorSheafUnit_comp_map_sectionTensorFreeHom]
    exact isIso_freeSectionsHom O I hI
  exact IsIso.of_isIso_comp_right _
    ((globalSectionsFunctor.{u, v, max u r, max u r} (ringSheafOfSite O)).map
      (sectionTensorFreeHom O I))

end DCAG.Cohomology.SiteModules

end
