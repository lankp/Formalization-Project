/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ModuleSkyscraper/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Colimits

/-!
# The skyscraper sheaf of a module

Let `O` be a sheaf of rings on a space `X`, `x` a point and `M` an `O_x`-module.

## Main definitions

* `DCAG.ModuleSkyscraper.functor`: the functor that sends `M` to its skyscraper sheaf at `x`, a
  sheaf of `O`-modules.
* `DCAG.ModuleSkyscraper.stalkIso`: the stalk at `x` of the skyscraper sheaf of `M` is `M`.
* `DCAG.ModuleSkyscraper.adjunction`: the skyscraper functor is right adjoint to the stalk at `x`.

## References

* [Stacks Project, Tag 009A](https://stacks.math.columbia.edu/tag/009A)
* [Stacks Project, Tag 009C](https://stacks.math.columbia.edu/tag/009C)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TopCat

universe u

namespace DCAG.ModuleSkyscraper

variable {X : TopCat.{u}}
  (O : CategoryTheory.Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (x : X)

/-- The ring `O_x`. It is an abbreviation, so that it has the instances of `TopCat.Presheaf.stalk`.
-/
abbrev Stalk : RingCat.{u} := TopCat.Presheaf.stalk (C := RingCat.{u}) (X := X) O.obj x

/-- The germ of a section of `O`, as a ring homomorphism `O(U) →+* O_x`. It is an abbreviation, so
that the lemmas on germs apply. -/
abbrev germ (U : Opens X) (h : x ∈ U) : O.obj.obj (op U) →+* Stalk O x :=
  (TopCat.Presheaf.germ (C := RingCat.{u}) (X := X) O.obj U x h).hom

variable (M : ModuleCat.{u} (Stalk O x))

/-- The multiplication of a section of the skyscraper sheaf by `r ∈ O(U)`, through the germ of `r`.
-/
local instance smulSections (U : (Opens X)ᵒᵖ) :
    SMul (O.obj.obj U) (PLift (x ∈ unop U) → M) :=
  ⟨fun r s h ↦ germ O x (unop U) h.down r • s h⟩

/-- The multiplication by `r` on the skyscraper sheaf is that by the germ of `r`. -/
lemma smul_sections_apply {U : (Opens X)ᵒᵖ} (r : O.obj.obj U) (s : PLift (x ∈ unop U) → M)
    (h : PLift (x ∈ unop U)) : (r • s) h = germ O x (unop U) h.down r • s h := rfl

/-- The sections of the skyscraper sheaf over `U` are an `O(U)`-module. -/
local instance moduleSections (U : (Opens X)ᵒᵖ) :
    Module (O.obj.obj U) (PLift (x ∈ unop U) → M) where
  one_smul s := by funext h; simp [smul_sections_apply]
  mul_smul r₁ r₂ s := by funext h; simp [smul_sections_apply, mul_smul]
  smul_zero r := by funext h; simp [smul_sections_apply]
  smul_add r s t := by funext h; simp [smul_sections_apply]
  add_smul r₁ r₂ s := by funext h; simp [smul_sections_apply, add_smul]
  zero_smul s := by funext h; simp [smul_sections_apply]

/-- The skyscraper presheaf of `M` at `x`: its sections over `U` are `M` if `x ∈ U` and `0`
otherwise. -/
def presheafObj : PresheafOfModules.{u} O.obj where
  obj U := ModuleCat.of (O.obj.obj U) (PLift (x ∈ unop U) → M)
  map {U V} i := ModuleCat.semilinearMapAddEquiv (O.obj.map i).hom _ _
    { toFun s := fun h ↦ s ⟨i.unop.le h.down⟩
      map_add' s t := rfl
      map_smul' r s := by
        funext h
        simp only [smul_sections_apply]
        exact congrArg (· • s ⟨i.unop.le h.down⟩)
          (TopCat.Presheaf.germ_res_apply' (C := RingCat.{u}) O.obj i x h.down r).symm }

/-- The restriction maps of the skyscraper presheaf keep the value. -/
@[simp] lemma presheafObj_map_apply {U V : (Opens X)ᵒᵖ} (i : U ⟶ V)
    (s : PLift (x ∈ unop U) → M) (h : PLift (x ∈ unop V)) :
    (presheafObj O x M).map i s h = s ⟨i.unop.le h.down⟩ := rfl

/-- The skyscraper presheaf of a module is a sheaf. -/
lemma isSheaf_presheafObj :
    TopCat.Presheaf.IsSheaf (X := X) (presheafObj O x M).presheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hsf
  have key : ∀ (i j : ι) (hi : x ∈ U i) (hj : x ∈ U j), sf i ⟨hi⟩ = sf j ⟨hj⟩ :=
    fun i j hi hj ↦ congrFun (hsf i j) ⟨⟨hi, hj⟩⟩
  refine ⟨fun h ↦ sf (Opens.mem_iSup.1 h.down).choose
      ⟨(Opens.mem_iSup.1 h.down).choose_spec⟩, fun j ↦ funext fun h ↦ ?_,
    fun t ht ↦ funext fun h ↦ ?_⟩
  · exact key _ j _ h.down
  · obtain ⟨j, hj⟩ := Opens.mem_iSup.1 h.down
    exact (congrFun (ht j) ⟨hj⟩).trans (key j _ hj _)

/-- The skyscraper sheaf of `M` at `x`. -/
def sheafObj : SheafOfModules.{u} O := ⟨presheafObj O x M, isSheaf_presheafObj O x M⟩

variable {M} {N : ModuleCat.{u} (Stalk O x)}

/-- The morphism of skyscraper sheaves given by a linear map. -/
def sheafMap (f : M ⟶ N) : sheafObj O x M ⟶ sheafObj O x N :=
  ⟨{ app U := ModuleCat.ofHom
      { toFun s := fun h ↦ f.hom (s h)
        map_add' s t := by funext h; exact map_add f.hom _ _
        map_smul' r s := by
          funext h
          simp only [smul_sections_apply]
          exact map_smul f.hom _ _ } }⟩

/-- The morphism of skyscraper sheaves given by `f` applies `f` to the values. -/
@[simp] lemma sheafMap_apply (f : M ⟶ N) (U : (Opens X)ᵒᵖ)
    (s : PLift (x ∈ unop U) → M) (h : PLift (x ∈ unop U)) :
    (sheafMap O x f).val.app U s h = f.hom (s h) := rfl

variable (M)

/-- The functor that sends an `O_x`-module to its skyscraper sheaf at `x`. -/
def functor : ModuleCat.{u} (Stalk O x) ⥤ SheafOfModules.{u} O where
  obj M := sheafObj O x M
  map f := sheafMap O x f

/-- The stalk at `x` of a sheaf of modules, as an `O_x`-module. It is an abbreviation, so that it
has the instances of `stalkObj`. -/
abbrev stalkMod (P : SheafOfModules.{u} O) : ModuleCat.{u} (Stalk O x) :=
  AlgebraicGeometry.SheafOfModules.stalkObj O x P

/-- The germ at `x` of a section of the skyscraper sheaf. It is an abbreviation, so that the lemmas
on germs apply. -/
abbrev skyGerm (U : Opens X) (h : x ∈ U) (s : PLift (x ∈ U) → M) :
    stalkMod O x (sheafObj O x M) :=
  (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) (X := X)
    (presheafObj O x M).presheaf U x h).hom s

/-- The germ at `x` of the global section of the skyscraper sheaf with value `m`. It is an
abbreviation, so that the lemmas on germs apply. -/
abbrev topGerm (m : M) : stalkMod O x (sheafObj O x M) :=
  skyGerm O x M ⊤ trivial (fun _ ↦ m)

/-- The germ of a section of the skyscraper sheaf is that of the global section with the same value.
-/
lemma skyGerm_eq_top (U : Opens X) (h : x ∈ U) (s : PLift (x ∈ U) → M) :
    skyGerm O x M U h s = topGerm O x M (s ⟨h⟩) :=
  TopCat.Presheaf.germ_res_apply' (C := AddCommGrpCat.{u}) (presheafObj O x M).presheaf
    (homOfLE (le_top : U ≤ ⊤)).op x h (fun _ ↦ s ⟨h⟩)

/-- The germ of the global section with value `r • m`, for the germ `r` of a section of `O`, is `r`
times that with value `m`. -/
lemma topGerm_smul (V : (Opens X)ᵒᵖ) (hV : x ∈ unop V) (r₀ : O.obj.obj V) (m : M) :
    topGerm O x M (germ O x (unop V) hV r₀ • m) =
      germ O x (unop V) hV r₀ • topGerm O x M m := by
  calc topGerm O x M (germ O x (unop V) hV r₀ • m)
      = skyGerm O x M (unop V) hV (fun _ ↦ germ O x (unop V) hV r₀ • m) :=
        (skyGerm_eq_top O x M (unop V) hV (fun _ ↦ germ O x (unop V) hV r₀ • m)).symm
    _ = skyGerm O x M (unop V) hV (r₀ • (fun _ ↦ m : PLift (x ∈ unop V) → M)) := rfl
    _ = germ O x (unop V) hV r₀ • skyGerm O x M (unop V) hV (fun _ ↦ m) :=
        AlgebraicGeometry.SheafOfModules.germ_hom_smul O x (presheafObj O x M) (unop V) hV r₀ _
    _ = germ O x (unop V) hV r₀ • topGerm O x M m := by
        rw [skyGerm_eq_top O x M (unop V) hV (fun _ ↦ m)]

/-- The linear map from `M` to the stalk of its skyscraper sheaf. -/
def toStalkLinear : M →ₗ[Stalk O x] stalkMod O x (sheafObj O x M) where
  toFun m := topGerm O x M m
  map_add' m₁ m₂ := map_add _ _ _
  map_smul' r m := by
    obtain ⟨V, hV, r₀, rfl⟩ := TopCat.Presheaf.exists_germ_eq (C := RingCat.{u}) O.obj r
    exact topGerm_smul O x M (op V) hV r₀ m

/-- The morphism from `M` to the stalk of its skyscraper sheaf. -/
def toStalk : M ⟶ stalkMod O x (sheafObj O x M) := ModuleCat.ofHom (toStalkLinear O x M)

/-- The morphism `toStalk` sends `m` to the germ of the global section with value `m`. -/
@[simp] lemma toStalk_apply (m : M) : (toStalk O x M).hom m = topGerm O x M m := rfl

/-- The morphism from `M` to the stalk of its skyscraper sheaf is an isomorphism. -/
instance isIso_toStalk : IsIso (toStalk O x M) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨fun m m' hm ↦ ?_, fun t ↦ ?_⟩
  · obtain ⟨W, hW, iU, iV, heq⟩ := TopCat.Presheaf.germ_eq (C := AddCommGrpCat.{u})
      (presheafObj O x M).presheaf (U := ⊤) (V := ⊤) x trivial trivial
      (fun _ ↦ m) (fun _ ↦ m') hm
    exact congrFun heq ⟨hW⟩
  · obtain ⟨U, h, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (C := AddCommGrpCat.{u})
      (presheafObj O x M).presheaf t
    exact ⟨s ⟨h⟩, (skyGerm_eq_top O x M U h s).symm⟩

/-- The stalk at `x` of the skyscraper sheaf of `M` is `M`. -/
def stalkIso : M ≅ stalkMod O x (sheafObj O x M) := asIso (toStalk O x M)

/-- The inverse of `stalkIso` sends the germ of the global section with value `m` to `m`. -/
lemma stalkIso_inv_topGerm (m : M) : (stalkIso O x M).inv.hom (topGerm O x M m) = m :=
  ConcreteCategory.congr_hom (stalkIso O x M).hom_inv_id m

/-- The germ at `x` of a section of a sheaf of modules. It is an abbreviation, so that the lemmas on
germs apply. -/
abbrev modGerm (P : SheafOfModules.{u} O) (U : Opens X) (h : x ∈ U) (s : P.val.obj (op U)) :
    stalkMod O x P :=
  (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) (X := X) P.val.presheaf U x h).hom s

variable {M} (P : SheafOfModules.{u} O)

/-- The morphism from `P` to the skyscraper sheaf of `M` given by a linear map `P_x ⟶ M`. -/
def ofStalkHom (ψ : stalkMod O x P ⟶ M) : P ⟶ sheafObj O x M :=
  ⟨{ app U := ModuleCat.ofHom
      { toFun s := fun h ↦ ψ.hom (modGerm O x P (unop U) h.down s)
        map_add' s t := by
          funext h
          exact (congrArg ψ.hom (map_add _ s t)).trans (map_add ψ.hom _ _)
        map_smul' r s := by
          funext h
          exact (congrArg ψ.hom (AlgebraicGeometry.SheafOfModules.germ_hom_smul O x P.val
            (unop U) h.down r s)).trans (map_smul ψ.hom _ _) }
     naturality := by
       intro U V i
       ext s
       funext h
       exact congrArg ψ.hom
         (TopCat.Presheaf.germ_res_apply' (C := AddCommGrpCat.{u}) P.val.presheaf i x h.down s) }⟩

/-- The morphism given by `ψ : P_x ⟶ M` sends a section to the image of its germ. -/
@[simp] lemma ofStalkHom_apply (ψ : stalkMod O x P ⟶ M) (U : (Opens X)ᵒᵖ)
    (s : P.val.obj U) (h : PLift (x ∈ unop U)) :
    (ofStalkHom O x P ψ).val.app U s h = ψ.hom (modGerm O x P (unop U) h.down s) := rfl

/-- A morphism from `P` to a skyscraper sheaf sends the germ of `s` to the germ of the image of `s`.
-/
lemma stalkFunctor_map_modGerm (φ : P ⟶ sheafObj O x M) (U : Opens X) (h : x ∈ U)
    (s : P.val.obj (op U)) :
    ((AlgebraicGeometry.SheafOfModules.stalkFunctor O x).map φ).hom (modGerm O x P U h s) =
      skyGerm O x M U h (φ.val.app (op U) s) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply (C := AddCommGrpCat.{u}) U x h
    ((PresheafOfModules.toPresheaf O.obj).map φ.val) s

/-- The bijection between linear maps `P_x ⟶ M` and morphisms from `P` to the skyscraper sheaf of
`M`. -/
def homEquiv :
    ((AlgebraicGeometry.SheafOfModules.stalkFunctor O x).obj P ⟶ M) ≃
      (P ⟶ (functor O x).obj M) where
  toFun ψ := ofStalkHom O x P ψ
  invFun φ := (AlgebraicGeometry.SheafOfModules.stalkFunctor O x).map φ ≫ (stalkIso O x M).inv
  left_inv ψ := by
    ext t
    obtain ⟨U, h, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (C := AddCommGrpCat.{u})
      P.val.presheaf t
    exact (congrArg (stalkIso O x M).inv.hom
        (stalkFunctor_map_modGerm O x P (ofStalkHom O x P ψ) U h s)).trans
      ((congrArg (stalkIso O x M).inv.hom
          (skyGerm_eq_top O x M U h ((ofStalkHom O x P ψ).val.app (op U) s))).trans
        (stalkIso_inv_topGerm O x M (ψ.hom (modGerm O x P U h s))))
  right_inv φ := by
    ext U s
    funext h
    exact (congrArg (stalkIso O x M).inv.hom
        (stalkFunctor_map_modGerm O x P φ (unop U) h.down s)).trans
      ((congrArg (stalkIso O x M).inv.hom
          (skyGerm_eq_top O x M (unop U) h.down (φ.val.app (op (unop U)) s))).trans
        (stalkIso_inv_topGerm O x M ((φ.val.app (op (unop U)) s) ⟨h.down⟩)))

/-- The skyscraper functor at `x` is right adjoint to the stalk at `x`. -/
def adjunction :
    AlgebraicGeometry.SheafOfModules.stalkFunctor O x ⊣ functor O x :=
  Adjunction.mkOfHomEquiv
    { homEquiv P M := homEquiv O x P (M := M)
      homEquiv_naturality_left_symm := fun {_ _ M₀} f g ↦
        (congrArg (· ≫ (stalkIso O x M₀).inv)
            ((AlgebraicGeometry.SheafOfModules.stalkFunctor O x).map_comp f g)).trans
          (Category.assoc _ _ _)
      homEquiv_naturality_right f g := by
        ext U s
        funext h
        rfl }

/-- The skyscraper functor has a left adjoint. -/
instance : (functor O x).IsRightAdjoint := (adjunction O x).isRightAdjoint

/-- The stalk at `x` has a right adjoint. -/
instance : (AlgebraicGeometry.SheafOfModules.stalkFunctor O x).IsLeftAdjoint :=
  (adjunction O x).isLeftAdjoint

end DCAG.ModuleSkyscraper
