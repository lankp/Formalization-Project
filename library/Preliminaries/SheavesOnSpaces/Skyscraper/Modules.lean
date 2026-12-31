/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Skyscraper/Modules.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.Algebra.Category.Ring.Limits

/-!
# The skyscraper sheaf of a module over a sheaf of commutative rings

Let `𝒪` be a sheaf of commutative rings on a space `X`, `z` a point and `V` an `𝒪_z`-module.

## Main definitions

* `DCAG.Modules.skyscraper`: the skyscraper sheaf of `V` at `z`, a sheaf of `𝒪`-modules.
* `DCAG.Modules.skyscraperHomEquiv`: morphisms from a sheaf of modules `G` to the skyscraper sheaf
  of `V` are linear maps `G_z ⟶ V`.
* `DCAG.Modules.skyscraperPresheafHomEquiv`: the same for a presheaf of modules.

## References

* [Stacks Project, Tag 009A](https://stacks.math.columbia.edu/tag/009A)
* [Stacks Project, Tag 009C](https://stacks.math.columbia.edu/tag/009C)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite Limits

universe u

namespace DCAG.Modules

variable {X : TopCat.{u}}

/-- The skyscraper presheaf of an abelian group `V` at `z`: its sections over `U` are `V` if `z ∈ U`
and `0` otherwise. -/
noncomputable def skyscraperAbPresheaf (z : X) (V : Ab.{u}) : X.Presheaf Ab.{u} where
  obj U := AddCommGrpCat.of (PLift (z ∈ U.unop) → V)
  map {_ _} f := AddCommGrpCat.ofHom
    { toFun := fun g h ↦ g ⟨f.unop.le h.down⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }

/-- The restriction maps of the skyscraper presheaf keep the value. -/
@[simp]
lemma skyscraperAbPresheaf_map_apply (z : X) (V : Ab.{u}) {U W : (Opens X)ᵒᵖ} (f : U ⟶ W)
    (g : (skyscraperAbPresheaf z V).obj U) (h : PLift (z ∈ W.unop)) :
    (skyscraperAbPresheaf z V).map f g h = g ⟨f.unop.le h.down⟩ := rfl

/-- The skyscraper presheaf of an abelian group is a sheaf. -/
lemma skyscraperAbPresheaf_isSheaf (z : X) (V : Ab.{u}) :
    (skyscraperAbPresheaf z V).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf cpt
  choose c hc using fun h : PLift (z ∈ iSup U) ↦ Opens.mem_iSup.mp h.down
  have key : ∀ (h : PLift (z ∈ iSup U)) (j : ι) (hj : PLift (z ∈ U j)),
      sf (c h) ⟨hc h⟩ = sf j hj :=
    fun h j hj ↦ congrFun (cpt (c h) j) ⟨⟨hc h, hj.down⟩⟩
  exact ⟨fun h ↦ sf (c h) ⟨hc h⟩, fun i ↦ funext fun h ↦ key ⟨le_iSup U i h.down⟩ i h,
    fun s hs ↦ funext fun h ↦ congrFun (hs (c h)) ⟨hc h⟩⟩

/-- The cocone on the sections of the skyscraper presheaf over the neighbourhoods of `z`, given by
their values. -/
noncomputable def skyscraperAbStalkCocone (z : X) (V : Ab.{u}) :
    Cocone ((OpenNhds.inclusion z).op ⋙ skyscraperAbPresheaf z V) where
  pt := V
  ι :=
    { app := fun U ↦ AddCommGrpCat.ofHom
        (AddMonoidHom.mk' (fun g : PLift (z ∈ U.unop.1) → V ↦ g ⟨U.unop.2⟩) (fun _ _ ↦ rfl))
      naturality := fun _ _ _ ↦ rfl }

/-- The map from the stalk at `z` of the skyscraper presheaf to `V` given by the value. -/
noncomputable def skyscraperAbStalkEval (z : X) (V : Ab.{u}) :
    (skyscraperAbPresheaf z V).stalk z ⟶ V :=
  colimit.desc _ (skyscraperAbStalkCocone z V)

/-- The map `skyscraperAbStalkEval` sends the germ of a section to its value. -/
@[simp]
lemma skyscraperAbStalkEval_germ (z : X) (V : Ab.{u}) (U : Opens X) (hU : z ∈ U)
    (g : (skyscraperAbPresheaf z V).obj (op U)) :
    skyscraperAbStalkEval z V ((skyscraperAbPresheaf z V).germ U z hU g) = g ⟨hU⟩ := by
  rw [← ConcreteCategory.comp_apply]
  exact ConcreteCategory.congr_hom
    (colimit.ι_desc (skyscraperAbStalkCocone z V) (op ⟨U, hU⟩)) g

variable (O : X.Presheaf CommRingCat.{u}) (z : X) (V : ModuleCat.{u} ↑(O.stalk z))

/-- The sections of the skyscraper presheaf over `U` are an `𝒪(U)`-module, through the germs at `z`.
-/
@[instance_reducible]
noncomputable def skyscraperModuleSections (U : (Opens X)ᵒᵖ) :
    Module ↑((O ⋙ forget₂ CommRingCat RingCat.{u}).obj U)
      ((skyscraperAbPresheaf z (AddCommGrpCat.of ↑V)).obj U) :=
  @Pi.module (PLift (z ∈ U.unop)) (fun _ ↦ ↑V)
    ↑((O ⋙ forget₂ CommRingCat RingCat.{u}).obj U) _ _
    (fun h ↦ Module.compHom ↑V (O.germ U.unop z h.down).hom)

attribute [local instance] skyscraperModuleSections

/-- The multiplication by `r ∈ 𝒪(U)` on the skyscraper presheaf is that by the germ of `r`. -/
@[simp]
lemma skyscraperModuleSections_smul_apply (U : (Opens X)ᵒᵖ)
    (r : ↑((O ⋙ forget₂ CommRingCat RingCat.{u}).obj U))
    (g : (skyscraperAbPresheaf z (AddCommGrpCat.of ↑V)).obj U) (h : PLift (z ∈ U.unop)) :
    (r • g) h = (O.germ U.unop z h.down) r • g h := rfl

/-- The skyscraper presheaf of an `𝒪_z`-module, as a presheaf of `𝒪`-modules. -/
noncomputable def skyscraperPresheaf :
    PresheafOfModules.{u} (O ⋙ forget₂ CommRingCat RingCat.{u}) :=
  PresheafOfModules.ofPresheaf (skyscraperAbPresheaf z (AddCommGrpCat.of ↑V))
    (fun {U W} f r m ↦ funext fun h ↦ by
      rw [skyscraperAbPresheaf_map_apply, skyscraperModuleSections_smul_apply,
        skyscraperModuleSections_smul_apply, skyscraperAbPresheaf_map_apply]
      exact congrArg (· • m ⟨f.unop.le h.down⟩) (O.germ_res_apply f.unop z h.down r).symm)

/-- The abelian presheaf of the skyscraper presheaf of a module is that of the abelian group. -/
@[simp]
lemma skyscraperPresheaf_presheaf :
    (skyscraperPresheaf O z V).presheaf = skyscraperAbPresheaf z (AddCommGrpCat.of ↑V) := rfl

variable (G : PresheafOfModules.{u} (O ⋙ forget₂ CommRingCat RingCat.{u}))

/-- The morphism from `G` to the skyscraper presheaf of `V` given by a linear map `G_z ⟶ V`. -/
noncomputable def skyscraperPresheafHom
    (φ : ↑(TopCat.Presheaf.stalk G.presheaf z) →ₗ[↑(O.stalk z)] ↑V) :
    G ⟶ skyscraperPresheaf O z V :=
  PresheafOfModules.homMk
    { app := fun U ↦ AddCommGrpCat.ofHom
        (AddMonoidHom.mk'
          (fun s ↦ (fun h ↦ φ (TopCat.Presheaf.germ G.presheaf U.unop z h.down s) :
            PLift (z ∈ U.unop) → ↑V))
          (fun a b ↦ funext fun h ↦
            (congrArg φ (map_add (TopCat.Presheaf.germ G.presheaf U.unop z h.down).hom a b)).trans
              (map_add φ _ _)))
      naturality := fun {U W} f ↦ by
        ext s
        funext h
        exact congrArg φ (TopCat.Presheaf.germ_res_apply G.presheaf f.unop z h.down s) }
    (fun U r m ↦ funext fun h ↦
      (congrArg φ (PresheafOfModules.germ_smul G z U.unop h.down r m)).trans
        (map_smul φ _ _))

/-- The homomorphism `G_z ⟶ V` given by a morphism from `G` to the skyscraper presheaf of `V`. -/
noncomputable def skyscraperStalkMapAux (ψ : G ⟶ skyscraperPresheaf O z V) :
    TopCat.Presheaf.stalk G.presheaf z ⟶ AddCommGrpCat.of ↑V :=
  (TopCat.Presheaf.stalkFunctor Ab.{u} z).map ((PresheafOfModules.toPresheaf _).map ψ) ≫
    skyscraperAbStalkEval z (AddCommGrpCat.of ↑V)

/-- The homomorphism given by `ψ` sends the germ of `s` to the value of `ψ s`. -/
lemma skyscraperStalkMapAux_germ (ψ : G ⟶ skyscraperPresheaf O z V) (U : Opens X) (hU : z ∈ U)
    (s : ↑(G.presheaf.obj (op U))) :
    skyscraperStalkMapAux O z V G ψ (TopCat.Presheaf.germ G.presheaf U z hU s) =
      ψ.app (op U) s ⟨hU⟩ := by
  refine Eq.trans (congrArg (fun x ↦ skyscraperAbStalkEval z (AddCommGrpCat.of ↑V) x)
    (TopCat.Presheaf.stalkFunctor_map_germ_apply U z hU
      ((PresheafOfModules.toPresheaf _).map ψ) s)) ?_
  exact skyscraperAbStalkEval_germ z _ U hU _

/-- The homomorphism `G_z ⟶ V` given by a morphism of presheaves of modules is linear. -/
lemma skyscraperStalkMapAux_smul (ψ : G ⟶ skyscraperPresheaf O z V) (r : ↑(O.stalk z))
    (m : ↑(TopCat.Presheaf.stalk G.presheaf z)) :
    skyscraperStalkMapAux O z V G ψ (r • m) = r • skyscraperStalkMapAux O z V G ψ m := by
  obtain ⟨U, hU, r', rfl⟩ := TopCat.Presheaf.exists_germ_eq O r
  obtain ⟨W, hW, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq G.presheaf m
  have hT : z ∈ U ⊓ W := ⟨hU, hW⟩
  have e1 : O.germ U z hU r' =
      O.germ (U ⊓ W) z hT (O.map (Opens.infLELeft U W).op r') :=
    (O.germ_res_apply (Opens.infLELeft U W) z hT r').symm
  have e2 : TopCat.Presheaf.germ G.presheaf W z hW s =
      TopCat.Presheaf.germ G.presheaf (U ⊓ W) z hT
        (G.presheaf.map (Opens.infLERight U W).op s) :=
    (TopCat.Presheaf.germ_res_apply G.presheaf (Opens.infLERight U W) z hT s).symm
  rw [e1, e2]
  refine Eq.trans (congrArg (fun x ↦ skyscraperStalkMapAux O z V G ψ x)
    (PresheafOfModules.germ_smul G z (U ⊓ W) hT (O.map (Opens.infLELeft U W).op r')
      (G.presheaf.map (Opens.infLERight U W).op s)).symm) ?_
  refine Eq.trans (skyscraperStalkMapAux_germ O z V G ψ (U ⊓ W) hT _) ?_
  refine Eq.trans (congrFun (map_smul (ψ.app (op (U ⊓ W))).hom _ _) ⟨hT⟩) ?_
  exact congrArg (fun y ↦ O.germ (U ⊓ W) z hT (O.map (Opens.infLELeft U W).op r') • y)
    (skyscraperStalkMapAux_germ O z V G ψ (U ⊓ W) hT _).symm

/-- The linear map `G_z ⟶ V` given by a morphism from `G` to the skyscraper presheaf of `V`. -/
noncomputable def stalkMapOfSkyscraperPresheafHom (ψ : G ⟶ skyscraperPresheaf O z V) :
    ↑(TopCat.Presheaf.stalk G.presheaf z) →ₗ[↑(O.stalk z)] ↑V where
  toFun := skyscraperStalkMapAux O z V G ψ
  map_add' := map_add (skyscraperStalkMapAux O z V G ψ).hom
  map_smul' := skyscraperStalkMapAux_smul O z V G ψ

/-- The linear map given by `ψ` sends the germ of `s` to the value of `ψ s`. -/
lemma stalkMapOfSkyscraperPresheafHom_germ (ψ : G ⟶ skyscraperPresheaf O z V) (U : Opens X)
    (hU : z ∈ U) (s : ↑(G.presheaf.obj (op U))) :
    stalkMapOfSkyscraperPresheafHom O z V G ψ (TopCat.Presheaf.germ G.presheaf U z hU s) =
      ψ.app (op U) s ⟨hU⟩ :=
  skyscraperStalkMapAux_germ O z V G ψ U hU s

/-- Morphisms from a presheaf of modules `G` to the skyscraper presheaf of `V` are linear maps `G_z
⟶ V`. -/
noncomputable def skyscraperPresheafHomEquiv :
    (G ⟶ skyscraperPresheaf O z V) ≃
      (↑(TopCat.Presheaf.stalk G.presheaf z) →ₗ[↑(O.stalk z)] ↑V) where
  toFun := stalkMapOfSkyscraperPresheafHom O z V G
  invFun := skyscraperPresheafHom O z V G
  left_inv ψ := by
    refine PresheafOfModules.hom_ext fun U ↦ ModuleCat.hom_ext
      (LinearMap.ext fun s ↦ funext fun h ↦ ?_)
    exact stalkMapOfSkyscraperPresheafHom_germ O z V G ψ U.unop h.down s
  right_inv φ := by
    refine LinearMap.ext fun m ↦ ?_
    obtain ⟨U, hU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq G.presheaf m
    exact stalkMapOfSkyscraperPresheafHom_germ O z V G _ U hU s

/-- The morphism of skyscraper presheaves given by a linear map. -/
noncomputable def skyscraperPresheafMap {V W : ModuleCat.{u} ↑(O.stalk z)} (φ : V ⟶ W) :
    skyscraperPresheaf O z V ⟶ skyscraperPresheaf O z W :=
  PresheafOfModules.homMk
    { app := fun U ↦ AddCommGrpCat.ofHom
        (AddMonoidHom.mk' (fun g : PLift (z ∈ U.unop) → ↑V ↦ fun h ↦ φ (g h))
          (fun a b ↦ funext fun h ↦ map_add φ.hom (a h) (b h)))
      naturality := by intros; rfl }
    (fun U r m ↦ funext fun h ↦ map_smul φ.hom _ _)

section PresheafAdjunction

variable {O z}

/-- The linear map `G_z ⟶ H_z` given by a morphism of presheaves of modules. -/
noncomputable def stalkLinearMap {G H : PresheafOfModules.{u} (O ⋙ forget₂ CommRingCat RingCat.{u})}
    (ψ : G ⟶ H) :
    ↑(TopCat.Presheaf.stalk G.presheaf z) →ₗ[↑(O.stalk z)]
      ↑(TopCat.Presheaf.stalk H.presheaf z) where
  toFun := (TopCat.Presheaf.stalkFunctor Ab.{u} z).map ((PresheafOfModules.toPresheaf _).map ψ)
  map_add' := map_add
    ((TopCat.Presheaf.stalkFunctor Ab.{u} z).map ((PresheafOfModules.toPresheaf _).map ψ)).hom
  map_smul' r m := by
    obtain ⟨U, hU, r', rfl⟩ := TopCat.Presheaf.exists_germ_eq O r
    obtain ⟨W, hW, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq G.presheaf m
    have hT : z ∈ U ⊓ W := ⟨hU, hW⟩
    have e1 : O.germ U z hU r' =
        O.germ (U ⊓ W) z hT (O.map (Opens.infLELeft U W).op r') :=
      (O.germ_res_apply (Opens.infLELeft U W) z hT r').symm
    have e2 : TopCat.Presheaf.germ G.presheaf W z hW s =
        TopCat.Presheaf.germ G.presheaf (U ⊓ W) z hT
          (G.presheaf.map (Opens.infLERight U W).op s) :=
      (TopCat.Presheaf.germ_res_apply G.presheaf (Opens.infLERight U W) z hT s).symm
    rw [e1, e2]
    refine Eq.trans (congrArg
      (fun x ↦ (TopCat.Presheaf.stalkFunctor Ab.{u} z).map
        ((PresheafOfModules.toPresheaf _).map ψ) x)
      (PresheafOfModules.germ_smul G z (U ⊓ W) hT (O.map (Opens.infLELeft U W).op r')
        (G.presheaf.map (Opens.infLERight U W).op s)).symm) ?_
    refine Eq.trans (TopCat.Presheaf.stalkFunctor_map_germ_apply (U ⊓ W) z hT _ _) ?_
    refine Eq.trans (congrArg (TopCat.Presheaf.germ H.presheaf (U ⊓ W) z hT)
      (map_smul (ψ.app (op (U ⊓ W))).hom _ _)) ?_
    refine Eq.trans (PresheafOfModules.germ_smul H z (U ⊓ W) hT _ _) ?_
    exact congrArg (fun y ↦ O.germ (U ⊓ W) z hT (O.map (Opens.infLELeft U W).op r') • y)
      (TopCat.Presheaf.stalkFunctor_map_germ_apply (U ⊓ W) z hT
        ((PresheafOfModules.toPresheaf _).map ψ)
        (G.presheaf.map (Opens.infLERight U W).op s)).symm

/-- The linear map given by `ψ` sends the germ of `s` to that of `ψ s`. -/
lemma stalkLinearMap_germ
    {G H : PresheafOfModules.{u} (O ⋙ forget₂ CommRingCat RingCat.{u})} (ψ : G ⟶ H)
    (U : Opens X) (hU : z ∈ U) (s : ↑(G.presheaf.obj (op U))) :
    stalkLinearMap ψ (TopCat.Presheaf.germ G.presheaf U z hU s) =
      TopCat.Presheaf.germ H.presheaf U z hU (ψ.app (op U) s) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U z hU _ s

variable (O z)

/-- The functor `G ↦ G_z` from presheaves of `𝒪`-modules to `𝒪_z`-modules. -/
noncomputable def stalkPresheafFunctor :
    PresheafOfModules.{u} (O ⋙ forget₂ CommRingCat RingCat.{u}) ⥤
      ModuleCat.{u} ↑(O.stalk z) where
  obj G := ModuleCat.of _ ↑(TopCat.Presheaf.stalk G.presheaf z)
  map ψ := ModuleCat.ofHom (stalkLinearMap ψ)
  map_id G := ModuleCat.hom_ext (LinearMap.ext fun m ↦ by
    obtain ⟨U, hU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq G.presheaf m
    exact stalkLinearMap_germ (𝟙 G) U hU s)
  map_comp := fun {G _ _} ψ χ ↦ ModuleCat.hom_ext (LinearMap.ext fun m ↦ by
    obtain ⟨U, hU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq G.presheaf m
    refine Eq.trans (stalkLinearMap_germ (ψ ≫ χ) U hU s) ?_
    exact ((congrArg (stalkLinearMap χ) (stalkLinearMap_germ ψ U hU s)).trans
      (stalkLinearMap_germ χ U hU _)).symm)

/-- The functor that sends an `𝒪_z`-module to its skyscraper presheaf at `z`. -/
noncomputable def skyscraperPresheafFunctor :
    ModuleCat.{u} ↑(O.stalk z) ⥤
      PresheafOfModules.{u} (O ⋙ forget₂ CommRingCat RingCat.{u}) where
  obj V := skyscraperPresheaf O z V
  map φ := skyscraperPresheafMap O z φ
  map_id _ := PresheafOfModules.hom_ext fun _ ↦ ModuleCat.hom_ext
    (LinearMap.ext fun _ ↦ funext fun _ ↦ rfl)
  map_comp _ _ := PresheafOfModules.hom_ext fun _ ↦ ModuleCat.hom_ext
    (LinearMap.ext fun _ ↦ funext fun _ ↦ rfl)

end PresheafAdjunction

section Sheaf

variable {X : TopCat.{u}} (R : TopCat.Sheaf CommRingCat.{u} X) (z : X)
  (V : ModuleCat.{u} ↑(TopCat.Presheaf.stalk R.obj z))

/-- The skyscraper sheaf of an `𝒪_z`-module `V` at `z`, a sheaf of `𝒪`-modules. -/
@[stacks 009A "(4)"]
noncomputable def skyscraper :
    SheafOfModules.{u} ((sheafCompose _ (forget₂ CommRingCat RingCat.{u})).obj R) where
  val := skyscraperPresheaf R.obj z V
  isSheaf := skyscraperAbPresheaf_isSheaf z _

/-- The stalk at `z` of a sheaf of `𝒪`-modules is an `𝒪_z`-module. -/
@[instance_reducible]
noncomputable def stalkModule
    (G : SheafOfModules.{u} ((sheafCompose _ (forget₂ CommRingCat RingCat.{u})).obj R)) :
    Module ↑(TopCat.Presheaf.stalk R.obj z) ↑(TopCat.Presheaf.stalk G.val.presheaf z) :=
  PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
    (R := R.obj) G.val z

attribute [local instance] stalkModule

/-- Morphisms of sheaves of modules are morphisms of the presheaves of modules. -/
def homValEquiv
    (G H : SheafOfModules.{u} ((sheafCompose _ (forget₂ CommRingCat RingCat.{u})).obj R)) :
    (G ⟶ H) ≃ (G.val ⟶ H.val) where
  toFun ψ := ψ.val
  invFun ψ := ⟨ψ⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Morphisms from a sheaf of modules `G` to the skyscraper sheaf of `V` are linear maps `G_z ⟶ V`.
-/
@[stacks 009C "sheaves of modules"]
noncomputable def skyscraperHomEquiv
    (G : SheafOfModules.{u} ((sheafCompose _ (forget₂ CommRingCat RingCat.{u})).obj R)) :
    (G ⟶ skyscraper R z V) ≃
      (↑(TopCat.Presheaf.stalk G.val.presheaf z) →ₗ[↑(TopCat.Presheaf.stalk R.obj z)] ↑V) :=
  (homValEquiv R G (skyscraper R z V)).trans (skyscraperPresheafHomEquiv R.obj z V G.val)

/-- The morphism given by `φ : G_z ⟶ V` sends a section to the image of its germ. -/
@[simp]
lemma skyscraperHomEquiv_symm_app_apply
    (G : SheafOfModules.{u} ((sheafCompose _ (forget₂ CommRingCat RingCat.{u})).obj R))
    (φ : ↑(TopCat.Presheaf.stalk G.val.presheaf z) →ₗ[↑(TopCat.Presheaf.stalk R.obj z)] ↑V)
    (U : Opens X) (hU : z ∈ U) (s : ↑(G.val.presheaf.obj (op U))) :
    ((skyscraperHomEquiv R z V G).symm φ).val.app (op U) s ⟨hU⟩ =
      φ (TopCat.Presheaf.germ G.val.presheaf U z hU s) := rfl

end Sheaf

end DCAG.Modules
