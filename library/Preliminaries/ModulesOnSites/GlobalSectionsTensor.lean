/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/GlobalSectionsTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorBoundedBelow
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Preliminaries.HomologicalAlgebra.Abelian.DeltaFunctor.Effaceable
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules

/-!
# The sheaf of modules of a module over the global functions

Let `O` be a sheaf of commutative rings on a site `(C, J)` and `A = Γ(C, O)` the ring of compatible
families of sections. For an `A`-module `M` the sheafification of the presheaf `U ↦ O(U) ⊗_A M` is a
sheaf of `O`-modules `M ⊗_A 𝒪`. The functor `M ↦ M ⊗_A 𝒪` is left adjoint to global sections.

## Main definitions

* `DCAG.Cohomology.SiteModules.sectionTensorPresheafFunctor`: the functor `M ↦ (U ↦ O(U) ⊗_A M)`.
* `DCAG.Cohomology.SiteModules.sectionTensorSheafFunctor`: the functor `M ↦ M ⊗_A 𝒪`.
* `DCAG.Cohomology.SiteModules.sectionTensorSheafAdjunction`: the adjunction with global sections.

## References

* [Stacks Project, Tag 03CU](https://stacks.math.columbia.edu/tag/03CU)
* [Stacks Project, Tag 071H](https://stacks.math.columbia.edu/tag/071H)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct

universe u v r w

namespace DCAG.Cohomology.SiteModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{r} RingCat.{r})]

section Setup

variable (O : Sheaf J CommRingCat.{r})

/-- The sheaf of rings underlying a sheaf of commutative rings. -/
abbrev ringSheafOfSite : Sheaf J RingCat.{r} :=
  (sheafCompose J (forget₂ CommRingCat.{r} RingCat.{r})).obj O

/-- The ring `Γ(C, O)` of compatible families of sections of `O`. -/
abbrev GlobalFunctionRing := GlobalSectionRing (ringSheafOfSite O)

/-- The ring `Γ(C, O)` is commutative. -/
instance globalFunctionRingCommRing : CommRing (GlobalFunctionRing O) :=
  { (inferInstance : Ring (GlobalFunctionRing O)) with
    mul_comm := fun a b => Subtype.ext (funext fun X =>
      mul_comm (G := O.obj.obj X) (a.val X) (b.val X)) }

/-- The evaluation `Γ(C, O) ⟶ O(X)` at an object `X`. -/
def globalSectionEvalHom (X : Cᵒᵖ) : GlobalFunctionRing O →+* O.obj.obj X where
  toFun a := a.val X
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The ring `O(X)` as an algebra over `Γ(C, O)`. -/
instance algebraGlobalSectionEval (X : Cᵒᵖ) : Algebra (GlobalFunctionRing O) (O.obj.obj X) :=
  (globalSectionEvalHom O X).toAlgebra

/-- The structure map `Γ(C, O) ⟶ O(X)` is the evaluation at `X`. -/
@[simp] theorem algebraMap_globalSectionEval (X : Cᵒᵖ) (a : GlobalFunctionRing O) :
    algebraMap (GlobalFunctionRing O) (O.obj.obj X) a = a.val X := rfl

variable {O}

/-- The evaluations of a global function are compatible with the restriction maps. -/
theorem globalSectionEvalHom_naturality {X Y : Cᵒᵖ} (f : X ⟶ Y) (a : GlobalFunctionRing O) :
    (O.obj.map f).hom (globalSectionEvalHom O X a) = globalSectionEvalHom O Y a := a.2 f

/-- The restriction map of `O` along `f` as a `Γ(C, O)`-linear map. -/
def restrictionLinearMap {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    (O.obj.obj X) →ₗ[GlobalFunctionRing O] (O.obj.obj Y) where
  toFun x := (O.obj.map f).hom x
  map_add' x y := map_add (O.obj.map f).hom x y
  map_smul' a x := by
    change (O.obj.map f).hom (globalSectionEvalHom O X a * x) =
      globalSectionEvalHom O Y a * (O.obj.map f).hom x
    rw [map_mul, globalSectionEvalHom_naturality]

end Setup

section Presheaf

variable {O : Sheaf J CommRingCat.{r}}

/-- The restriction map of the presheaf `U ↦ O(U) ⊗_A M`, as an `A`-linear map. -/
def tensorRestriction (M : ModuleCat.{w} (GlobalFunctionRing O)) {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    TensorProduct (GlobalFunctionRing O) (O.obj.obj X) M →ₗ[GlobalFunctionRing O]
      TensorProduct (GlobalFunctionRing O) (O.obj.obj Y) M :=
  TensorProduct.map (restrictionLinearMap f) LinearMap.id

/-- The restriction map of `U ↦ O(U) ⊗_A M` sends `a ⊗ m` to `a|_Y ⊗ m`. -/
@[simp] theorem tensorRestriction_tmul (M : ModuleCat.{w} (GlobalFunctionRing O))
    {X Y : Cᵒᵖ} (f : X ⟶ Y) (a : O.obj.obj X) (m : M) :
    tensorRestriction M f (a ⊗ₜ[GlobalFunctionRing O] m) =
      ((O.obj.map f).hom a) ⊗ₜ[GlobalFunctionRing O] m := rfl

/-- An additive map from `O(U) ⊗_A M` is semilinear if it is so on pure tensors. -/
private theorem tensor_map_smul_of_tmul {M : ModuleCat.{w} (GlobalFunctionRing O)} {X : Cᵒᵖ}
    {N S G : Type*} [AddCommMonoid N] [DistribSMul S N]
    [FunLike G (TensorProduct (GlobalFunctionRing O) (O.obj.obj X) M) N]
    [AddMonoidHomClass G (TensorProduct (GlobalFunctionRing O) (O.obj.obj X) M) N]
    (g : G) (b : O.obj.obj X) (b' : S)
    (h : ∀ (a : O.obj.obj X) (m : M),
      g (b • (a ⊗ₜ[GlobalFunctionRing O] m)) = b' • g (a ⊗ₜ[GlobalFunctionRing O] m))
    (t : TensorProduct (GlobalFunctionRing O) (O.obj.obj X) M) : g (b • t) = b' • g t := by
  induction t using TensorProduct.inductionOn with
  | tmul a m => exact h a m
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

/-- The restriction map of `U ↦ O(U) ⊗_A M` is semilinear along the restriction map of `O`. -/
theorem tensorRestriction_smul (M : ModuleCat.{w} (GlobalFunctionRing O))
    {X Y : Cᵒᵖ} (f : X ⟶ Y) (b : O.obj.obj X)
    (t : TensorProduct (GlobalFunctionRing O) (O.obj.obj X) M) :
    tensorRestriction M f (b • t) = (O.obj.map f).hom b • tensorRestriction M f t := by
  refine tensor_map_smul_of_tmul (tensorRestriction M f) b ((O.obj.map f).hom b)
    (fun a m => ?_) t
  change tensorRestriction M f ((b * a) ⊗ₜ[GlobalFunctionRing O] m) = _
  exact (tensorRestriction_tmul ..).trans
    (congrArg (· ⊗ₜ[GlobalFunctionRing O] m) (map_mul (O.obj.map f).hom b a))

/-- The restriction map of `U ↦ O(U) ⊗_A M` along the identity is the identity. -/
theorem tensorRestriction_id (M : ModuleCat.{w} (GlobalFunctionRing O)) (X : Cᵒᵖ) :
    tensorRestriction M (𝟙 X) = LinearMap.id := by
  apply TensorProduct.ext'
  intro a m
  change ((O.obj.map (𝟙 X)).hom a) ⊗ₜ[GlobalFunctionRing O] m = a ⊗ₜ[GlobalFunctionRing O] m
  exact congrArg (· ⊗ₜ[GlobalFunctionRing O] m) (ConcreteCategory.congr_hom (O.obj.map_id X) a)

/-- The restriction maps of `U ↦ O(U) ⊗_A M` are compatible with composition. -/
theorem tensorRestriction_comp (M : ModuleCat.{w} (GlobalFunctionRing O))
    {X Y Z : Cᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    tensorRestriction M (f ≫ g) = (tensorRestriction M g).comp (tensorRestriction M f) := by
  apply TensorProduct.ext'
  intro a m
  change ((O.obj.map (f ≫ g)).hom a) ⊗ₜ[GlobalFunctionRing O] m =
    ((O.obj.map g).hom ((O.obj.map f).hom a)) ⊗ₜ[GlobalFunctionRing O] m
  exact congrArg (· ⊗ₜ[GlobalFunctionRing O] m) (ConcreteCategory.congr_hom (O.obj.map_comp f g) a)

/-- The module `O(U) ⊗_A M` over the ring `O(U)`, seen in `RingCat`. -/
instance moduleTensorRingSheafObj (M : ModuleCat.{w} (GlobalFunctionRing O)) (X : Cᵒᵖ) :
    Module ((ringSheafOfSite O).obj.obj X) (TensorProduct (GlobalFunctionRing O) (O.obj.obj X) M) :=
  inferInstanceAs (Module (O.obj.obj X) (TensorProduct (GlobalFunctionRing O) (O.obj.obj X) M))

/-- The `O(U)`-module `O(U) ⊗_A M`. -/
def sectionTensorPresheafObj (M : ModuleCat.{w} (GlobalFunctionRing O)) (X : Cᵒᵖ) :
    ModuleCat.{max r w} ((ringSheafOfSite O).obj.obj X) :=
  ModuleCat.of _ (TensorProduct (GlobalFunctionRing O) (O.obj.obj X) M)

/-- The restriction map of `U ↦ O(U) ⊗_A M`, as a semilinear map. -/
def sectionTensorPresheafMap (M : ModuleCat.{w} (GlobalFunctionRing O)) {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    sectionTensorPresheafObj M X ⟶ (ModuleCat.restrictScalars
      ((ringSheafOfSite O).obj.map f).hom).obj (sectionTensorPresheafObj M Y) :=
  ModuleCat.ofHom (X := sectionTensorPresheafObj M X)
    (Y := (ModuleCat.restrictScalars ((ringSheafOfSite O).obj.map f).hom).obj
      (sectionTensorPresheafObj M Y))
    { toFun := tensorRestriction M f
      map_add' := map_add (tensorRestriction M f)
      map_smul' := tensorRestriction_smul M f }

/-- The presheaf of `O`-modules `U ↦ O(U) ⊗_A M`. -/
def sectionTensorPresheaf (M : ModuleCat.{w} (GlobalFunctionRing O)) :
    PresheafOfModules.{max r w} (ringSheafOfSite O).obj where
  obj X := sectionTensorPresheafObj M X
  map f := sectionTensorPresheafMap M f
  map_id X := by
    ext t
    simp only [ModuleCat.restrictScalarsId', NatIso.ofComponents_inv_app,
      ModuleCat.restrictScalarsId'App_inv_apply]
    exact LinearMap.congr_fun (tensorRestriction_id M X) t
  map_comp {X Y Z} f g := by
    ext t
    simp only [ModuleCat.restrictScalarsComp', NatIso.ofComponents_inv_app,
      ModuleCat.comp_apply]
    exact LinearMap.congr_fun (tensorRestriction_comp M f g) t

/-- The restriction map of `sectionTensorPresheaf M` sends `a ⊗ m` to `a|_Y ⊗ m`. -/
@[simp] theorem sectionTensorPresheaf_map_tmul (M : ModuleCat.{w} (GlobalFunctionRing O))
    {X Y : Cᵒᵖ} (f : X ⟶ Y) (a : O.obj.obj X) (m : M) :
    (sectionTensorPresheaf M).map f (a ⊗ₜ[GlobalFunctionRing O] m) =
      ((O.obj.map f).hom a) ⊗ₜ[GlobalFunctionRing O] m := rfl

/-- We have `1 ⊗ a m = a|_X • (1 ⊗ m)` for `a : A`. -/
theorem sectionTensorPresheaf_one_tmul_smul (M : ModuleCat.{w} (GlobalFunctionRing O))
    (X : Cᵒᵖ) (a : GlobalFunctionRing O) (m : M) :
    (((1 : O.obj.obj X) ⊗ₜ[GlobalFunctionRing O] (a • m)) : (sectionTensorPresheaf M).obj X)
      = a.val X •
        (((1 : O.obj.obj X) ⊗ₜ[GlobalFunctionRing O] m) : (sectionTensorPresheaf M).obj X) := by
  exact (TensorProduct.smul_tmul ..).symm

/-- We have `1 ⊗ (m₁ + m₂) = 1 ⊗ m₁ + 1 ⊗ m₂`. -/
theorem sectionTensorPresheaf_one_tmul_add (M : ModuleCat.{w} (GlobalFunctionRing O))
    (X : Cᵒᵖ) (m₁ m₂ : M) :
    (((1 : O.obj.obj X) ⊗ₜ[GlobalFunctionRing O] (m₁ + m₂)) : (sectionTensorPresheaf M).obj X)
      = (((1 : O.obj.obj X) ⊗ₜ[GlobalFunctionRing O] m₁) : (sectionTensorPresheaf M).obj X)
        + (((1 : O.obj.obj X) ⊗ₜ[GlobalFunctionRing O] m₂) : (sectionTensorPresheaf M).obj X) :=
  TensorProduct.tmul_add _ _ _

/-- The map `O(U) ⊗_A M ⟶ O(U) ⊗_A N` induced by `φ : M ⟶ N`. -/
def tensorCoefficient {M N : ModuleCat.{w} (GlobalFunctionRing O)} (φ : M ⟶ N) (X : Cᵒᵖ) :
    TensorProduct (GlobalFunctionRing O) (O.obj.obj X) M →ₗ[GlobalFunctionRing O]
      TensorProduct (GlobalFunctionRing O) (O.obj.obj X) N :=
  TensorProduct.map LinearMap.id φ.hom

/-- The map `tensorCoefficient φ` sends `a ⊗ m` to `a ⊗ φ m`. -/
@[simp] theorem tensorCoefficient_tmul {M N : ModuleCat.{w} (GlobalFunctionRing O)} (φ : M ⟶ N)
    (X : Cᵒᵖ) (a : O.obj.obj X) (m : M) :
    tensorCoefficient φ X (a ⊗ₜ[GlobalFunctionRing O] m) =
      a ⊗ₜ[GlobalFunctionRing O] (φ.hom m) := rfl

/-- The map `tensorCoefficient φ` is `O(U)`-linear. -/
theorem tensorCoefficient_smul {M N : ModuleCat.{w} (GlobalFunctionRing O)} (φ : M ⟶ N)
    (X : Cᵒᵖ) (b : O.obj.obj X) (t : TensorProduct (GlobalFunctionRing O) (O.obj.obj X) M) :
    tensorCoefficient φ X (b • t) = b • tensorCoefficient φ X t := by
  exact tensor_map_smul_of_tmul (tensorCoefficient φ X) b b (fun _ _ => rfl) t

/-- The map `tensorCoefficient φ` commutes with the restriction maps. -/
theorem tensorCoefficient_comp_tensorRestriction
    {M N : ModuleCat.{w} (GlobalFunctionRing O)} (φ : M ⟶ N) {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    (tensorCoefficient φ Y).comp (tensorRestriction M f) =
      (tensorRestriction N f).comp (tensorCoefficient φ X) := by
  apply TensorProduct.ext'
  intro a m
  rfl

/-- The morphism of presheaves of `O`-modules induced by an `A`-linear map. -/
def sectionTensorPresheafFunctorMap {M N : ModuleCat.{w} (GlobalFunctionRing O)} (φ : M ⟶ N) :
    sectionTensorPresheaf M ⟶ sectionTensorPresheaf N where
  app X := ModuleCat.ofHom (X := sectionTensorPresheafObj M X) (Y := sectionTensorPresheafObj N X)
    { toFun := tensorCoefficient φ X
      map_add' := map_add (tensorCoefficient φ X)
      map_smul' := tensorCoefficient_smul φ X }
  naturality {X Y} f := by
    ext t
    simp only [ModuleCat.comp_apply]
    exact LinearMap.congr_fun (tensorCoefficient_comp_tensorRestriction φ f) t

/-- The morphism `sectionTensorPresheafFunctorMap φ` sends `a ⊗ m` to `a ⊗ φ m`. -/
@[simp] theorem sectionTensorPresheafFunctorMap_app_tmul
    {M N : ModuleCat.{w} (GlobalFunctionRing O)} (φ : M ⟶ N) (X : Cᵒᵖ) (a : O.obj.obj X) (m : M) :
    ((sectionTensorPresheafFunctorMap φ).app X).hom (a ⊗ₜ[GlobalFunctionRing O] m) =
      a ⊗ₜ[GlobalFunctionRing O] (φ.hom m) := rfl

variable (O)

/-- The functor `M ↦ (U ↦ O(U) ⊗_A M)` from `A`-modules to presheaves of `O`-modules. -/
def sectionTensorPresheafFunctor :
    ModuleCat.{w} (GlobalFunctionRing O) ⥤ PresheafOfModules.{max r w} (ringSheafOfSite O).obj where
  obj M := sectionTensorPresheaf M
  map φ := sectionTensorPresheafFunctorMap φ
  map_id M := by
    ext X t
    have h : tensorCoefficient (𝟙 M) X = LinearMap.id :=
      TensorProduct.ext' fun _ _ => rfl
    exact LinearMap.congr_fun h t
  map_comp φ ψ := by
    ext X t
    have h : tensorCoefficient (φ ≫ ψ) X =
        (tensorCoefficient ψ X).comp (tensorCoefficient φ X) :=
      TensorProduct.ext' fun _ _ => rfl
    exact LinearMap.congr_fun h t

end Presheaf

section Sheaf

variable {O : Sheaf J CommRingCat.{r}}

/-- The presheaf of modules underlying a sheaf of modules, as in the sheafification adjunction. -/
abbrev underlyingPresheaf (F : SheafOfModules.{max u r w} (ringSheafOfSite O)) :
    PresheafOfModules.{max u r w} (ringSheafOfSite O).obj :=
  (SheafOfModules.forget (ringSheafOfSite O) ⋙
    PresheafOfModules.restrictScalars (𝟙 (ringSheafOfSite O).obj)).obj F

/-- The `A`-linear map `M ⟶ Γ(C, F)`, `m ↦ ψ(1 ⊗ m)`, of a morphism `ψ` from `U ↦ O(U) ⊗_A M` to
`F`. -/
def sectionsOfTensorPresheafHom {M : ModuleCat.{max u r w} (GlobalFunctionRing O)}
    {F : SheafOfModules.{max u r w} (ringSheafOfSite O)}
    (ψ : sectionTensorPresheaf M ⟶ underlyingPresheaf F) :
    M ⟶ (globalSectionsFunctor (ringSheafOfSite O)).obj F :=
  ModuleCat.ofHom (X := M) (Y := (globalSectionsFunctor (ringSheafOfSite O)).obj F)
    { toFun := fun m => F.val.sectionsMk
        (fun X => (ψ.app X).hom ((1 : O.obj.obj X) ⊗ₜ[GlobalFunctionRing O] m))
        (fun X Y f => by
          have h := PresheafOfModules.naturality_apply ψ f
            ((1 : O.obj.obj X) ⊗ₜ[GlobalFunctionRing O] m)
          have e : (sectionTensorPresheaf M).map f ((1 : O.obj.obj X) ⊗ₜ[GlobalFunctionRing O] m)
              = (1 : O.obj.obj Y) ⊗ₜ[GlobalFunctionRing O] m := by
            rw [sectionTensorPresheaf_map_tmul, map_one]
          exact h.symm.trans (congrArg (ψ.app Y).hom e))
      map_add' := fun m₁ m₂ => Subtype.ext <| funext fun X =>
        (congrArg (ψ.app X).hom (sectionTensorPresheaf_one_tmul_add M X m₁ m₂)).trans
          (map_add _ _ _)
      map_smul' := fun a m => Subtype.ext <| funext fun X =>
        (congrArg (ψ.app X).hom (sectionTensorPresheaf_one_tmul_smul M X a m)).trans
          (map_smul _ _ _) }

/-- The global section of `m` has the value `ψ(1 ⊗ m)` at `X`. -/
@[simp] theorem sectionsOfTensorPresheafHom_eval {M : ModuleCat.{max u r w} (GlobalFunctionRing O)}
    {F : SheafOfModules.{max u r w} (ringSheafOfSite O)}
    (ψ : sectionTensorPresheaf M ⟶ underlyingPresheaf F) (m : M) (X : Cᵒᵖ) :
    ((sectionsOfTensorPresheafHom ψ).hom m).eval X =
      (ψ.app X).hom ((1 : O.obj.obj X) ⊗ₜ[GlobalFunctionRing O] m) := rfl

variable (O) [HasWeakSheafify J AddCommGrpCat.{max u r w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u r w}]

/-- The functor `M ↦ M ⊗_A 𝒪`, the sheafification of `U ↦ O(U) ⊗_A M`. -/
def sectionTensorSheafFunctor : ModuleCat.{max u r w} (GlobalFunctionRing O) ⥤
    SheafOfModules.{max u r w} (ringSheafOfSite O) :=
  sectionTensorPresheafFunctor.{u, v, r, max u r w} O ⋙
    PresheafOfModules.sheafification (𝟙 (ringSheafOfSite O).obj)

variable {O}

/-- The canonical map `M ⟶ Γ(C, M ⊗_A 𝒪)`, `m ↦ 1 ⊗ m`. -/
def sectionTensorSheafUnit (M : ModuleCat.{max u r w} (GlobalFunctionRing O)) :
    M ⟶ (globalSectionsFunctor (ringSheafOfSite O)).obj ((sectionTensorSheafFunctor O).obj M) :=
  sectionsOfTensorPresheafHom
    ((PresheafOfModules.sheafificationAdjunction
      (𝟙 (ringSheafOfSite O).obj)).unit.app (sectionTensorPresheaf M))

/-- The value at `X` of the global section of `M ⊗_A 𝒪` given by `m` is the image of `1 ⊗ m`. -/
@[simp] theorem sectionTensorSheafUnit_eval
    (M : ModuleCat.{max u r w} (GlobalFunctionRing O)) (m : M) (X : Cᵒᵖ) :
    ((sectionTensorSheafUnit M).hom m).eval X =
      (((PresheafOfModules.sheafificationAdjunction
          (𝟙 (ringSheafOfSite O).obj)).unit.app (sectionTensorPresheaf M)).app X).hom
        ((1 : O.obj.obj X) ⊗ₜ[GlobalFunctionRing O] m) := rfl

end Sheaf

section Adjunction

variable {O : Sheaf J CommRingCat.{r}}

/-- A section of `O`, as a section of the underlying sheaf of rings. -/
def ringSheafSection {X : Cᵒᵖ} (a : O.obj.obj X) : (ringSheafOfSite O).obj.obj X := a

/-- The map `ringSheafSection` is multiplicative. -/
theorem ringSheafSection_mul {X : Cᵒᵖ} (a b : O.obj.obj X) :
    ringSheafSection (O := O) (a * b) = ringSheafSection a * ringSheafSection b := rfl

/-- Two additive maps from `O(U) ⊗_A M` are equal if they agree on pure tensors. -/
theorem sectionTensorAddHom_ext {M : ModuleCat.{w} (GlobalFunctionRing O)} {X : Cᵒᵖ}
    {N : Type*} [AddCommMonoid N]
    {g h : TensorProduct (GlobalFunctionRing O) (O.obj.obj X) M →+ N}
    (hgh : ∀ (a : O.obj.obj X) (m : M),
      g (a ⊗ₜ[GlobalFunctionRing O] m) = h (a ⊗ₜ[GlobalFunctionRing O] m))
    (t : TensorProduct (GlobalFunctionRing O) (O.obj.obj X) M) : g t = h t := by
  induction t using TensorProduct.inductionOn with
  | tmul a m => exact hgh a m
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The additive map `O(U) ⊗_A M ⟶ F(U)`, `a ⊗ m ↦ a • θ(m)|_U`, of an `A`-linear map `θ : M ⟶ Γ(C,
F)`. -/
def sectionTensorLift {M : ModuleCat.{max u r w} (GlobalFunctionRing O)}
    {F : SheafOfModules.{max u r w} (ringSheafOfSite O)}
    (θ : M ⟶ (globalSectionsFunctor (ringSheafOfSite O)).obj F) (X : Cᵒᵖ) :
    TensorProduct (GlobalFunctionRing O) (O.obj.obj X) M →+ F.val.obj X :=
  TensorProduct.liftAddHom
    { toFun := fun a =>
        { toFun := fun m => ringSheafSection a • (θ.hom m).eval X
          map_zero' := by rw [map_zero]; exact smul_zero (ringSheafSection a)
          map_add' := fun m₁ m₂ => by rw [map_add]; exact smul_add (ringSheafSection a) _ _ }
      map_zero' := by ext m; exact zero_smul _ _
      map_add' := fun a b => by ext m; exact add_smul (ringSheafSection a) (ringSheafSection b) _ }
    (fun c a m => by
      change ringSheafSection (c • a) • (θ.hom m).eval X =
        ringSheafSection a • (θ.hom (c • m)).eval X
      have hs : (θ.hom (c • m)).eval X = ringSheafSection (c.val X) • (θ.hom m).eval X :=
        congrArg (fun s ↦ s.eval X) (map_smul θ.hom c m)
      have he : ringSheafSection (O := O) (c • a) =
          ringSheafSection a * ringSheafSection (c.val X) :=
        mul_comm (G := O.obj.obj X) (c.val X) a
      rw [hs, smul_smul, he])

/-- The map `sectionTensorLift θ` sends `a ⊗ m` to `a • θ(m)|_X`. -/
@[simp] theorem sectionTensorLift_tmul {M : ModuleCat.{max u r w} (GlobalFunctionRing O)}
    {F : SheafOfModules.{max u r w} (ringSheafOfSite O)}
    (θ : M ⟶ (globalSectionsFunctor (ringSheafOfSite O)).obj F) (X : Cᵒᵖ) (a : O.obj.obj X)
    (m : M) :
    sectionTensorLift θ X (a ⊗ₜ[GlobalFunctionRing O] m) =
      ringSheafSection a • (θ.hom m).eval X := rfl

/-- The map `sectionTensorLift θ` is `O(U)`-linear. -/
theorem sectionTensorLift_smul {M : ModuleCat.{max u r w} (GlobalFunctionRing O)}
    {F : SheafOfModules.{max u r w} (ringSheafOfSite O)}
    (θ : M ⟶ (globalSectionsFunctor (ringSheafOfSite O)).obj F) (X : Cᵒᵖ) (b : O.obj.obj X)
    (t : TensorProduct (GlobalFunctionRing O) (O.obj.obj X) M) :
    sectionTensorLift θ X (b • t) = ringSheafSection b • sectionTensorLift θ X t := by
  refine tensor_map_smul_of_tmul (sectionTensorLift θ X) b (ringSheafSection b)
    (fun a m => ?_) t
  change sectionTensorLift θ X ((b * a) ⊗ₜ[GlobalFunctionRing O] m) = _
  rw [sectionTensorLift_tmul, sectionTensorLift_tmul, smul_smul, ringSheafSection_mul]

/-- The map `sectionTensorLift θ` commutes with the restriction maps. -/
theorem sectionTensorLift_restriction {M : ModuleCat.{max u r w} (GlobalFunctionRing O)}
    {F : SheafOfModules.{max u r w} (ringSheafOfSite O)}
    (θ : M ⟶ (globalSectionsFunctor (ringSheafOfSite O)).obj F) {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (t : TensorProduct (GlobalFunctionRing O) (O.obj.obj X) M) :
    sectionTensorLift θ Y (tensorRestriction M f t) =
      F.val.map f (sectionTensorLift θ X t) := by
  induction t using TensorProduct.inductionOn with
  | tmul a m =>
      rw [tensorRestriction_tmul, sectionTensorLift_tmul, sectionTensorLift_tmul]
      exact ((F.val.map_smul f (ringSheafSection a) ((θ.hom m).eval X)).trans
        (congrArg (_ • ·) (PresheafOfModules.sections_property (θ.hom m) f))).symm
  | add x y hx hy =>
      rw [map_add, map_add, map_add, hx, hy]
      exact (map_add _ _ _).symm

/-- The morphism from the presheaf `U ↦ O(U) ⊗_A M` to `F`, `a ⊗ m ↦ a • θ(m)|_U`, of an `A`-linear
map `θ : M ⟶ Γ(C, F)`. -/
def sectionTensorPresheafHomOfSections {M : ModuleCat.{max u r w} (GlobalFunctionRing O)}
    {F : SheafOfModules.{max u r w} (ringSheafOfSite O)}
    (θ : M ⟶ (globalSectionsFunctor (ringSheafOfSite O)).obj F) :
    sectionTensorPresheaf M ⟶ underlyingPresheaf F where
  app X := ModuleCat.ofHom (X := sectionTensorPresheafObj M X)
    (Y := (underlyingPresheaf F).obj X)
    { toFun := sectionTensorLift θ X
      map_add' := map_add (sectionTensorLift θ X)
      map_smul' := sectionTensorLift_smul θ X }
  naturality {X Y} f := by
    ext t
    simp only [ModuleCat.comp_apply]
    exact sectionTensorLift_restriction θ f t

/-- The morphism `sectionTensorPresheafHomOfSections θ` sends `a ⊗ m` to `a • θ(m)|_X`. -/
@[simp] theorem sectionTensorPresheafHomOfSections_app_tmul
    {M : ModuleCat.{max u r w} (GlobalFunctionRing O)}
    {F : SheafOfModules.{max u r w} (ringSheafOfSite O)}
    (θ : M ⟶ (globalSectionsFunctor (ringSheafOfSite O)).obj F) (X : Cᵒᵖ) (a : O.obj.obj X)
    (m : M) :
    ((sectionTensorPresheafHomOfSections θ).app X).hom (a ⊗ₜ[GlobalFunctionRing O] m) =
      ringSheafSection a • (θ.hom m).eval X := rfl

/-- The component at `X` of a morphism from `U ↦ O(U) ⊗_A M` to `F`, as an additive map. -/
def sectionTensorAppAddHom {M : ModuleCat.{max u r w} (GlobalFunctionRing O)}
    {F : SheafOfModules.{max u r w} (ringSheafOfSite O)}
    (ψ : sectionTensorPresheaf M ⟶ underlyingPresheaf F) (X : Cᵒᵖ) :
    TensorProduct (GlobalFunctionRing O) (O.obj.obj X) M →+ F.val.obj X where
  toFun t := (ψ.app X).hom t
  map_zero' := map_zero (ψ.app X).hom
  map_add' x y := map_add (ψ.app X).hom x y

/-- The morphisms from the presheaf `U ↦ O(U) ⊗_A M` to a sheaf of modules `F` are the `A`-linear
maps `M ⟶ Γ(C, F)`. -/
def sectionTensorPresheafHomEquiv (M : ModuleCat.{max u r w} (GlobalFunctionRing O))
    (F : SheafOfModules.{max u r w} (ringSheafOfSite O)) :
    (sectionTensorPresheaf M ⟶ underlyingPresheaf F) ≃
      (M ⟶ (globalSectionsFunctor (ringSheafOfSite O)).obj F) where
  toFun := sectionsOfTensorPresheafHom
  invFun := sectionTensorPresheafHomOfSections
  left_inv ψ := by
    refine PresheafOfModules.hom_ext (fun X => ModuleCat.hom_ext (LinearMap.ext (fun t => ?_)))
    refine sectionTensorAddHom_ext (g := sectionTensorLift (sectionsOfTensorPresheafHom ψ) X)
      (h := sectionTensorAppAddHom ψ X) (fun a m => ?_) t
    have he : ringSheafSection (O := O) a •
        (((1 : O.obj.obj X) ⊗ₜ[GlobalFunctionRing O] m) : sectionTensorPresheafObj M X)
        = a ⊗ₜ[GlobalFunctionRing O] m := by
      change ((a * 1) ⊗ₜ[GlobalFunctionRing O] m : sectionTensorPresheafObj M X) = _
      rw [mul_one]
    refine Eq.trans ?_ (congrArg (fun s => (ψ.app X).hom s) he)
    exact ((ψ.app X).hom.map_smul (ringSheafSection a)
      (((1 : O.obj.obj X) ⊗ₜ[GlobalFunctionRing O] m) : sectionTensorPresheafObj M X)).symm
  right_inv θ := ModuleCat.hom_ext <| LinearMap.ext fun m => Subtype.ext <| funext fun X =>
    one_smul ((ringSheafOfSite O).obj.obj X) ((θ.hom m).eval X)

/-- The bijection `sectionTensorPresheafHomEquiv` is natural in `M`. -/
theorem sectionTensorPresheafHomOfSections_comp_left
    {M N : ModuleCat.{max u r w} (GlobalFunctionRing O)}
    {F : SheafOfModules.{max u r w} (ringSheafOfSite O)} (φ : M ⟶ N)
    (θ : N ⟶ (globalSectionsFunctor (ringSheafOfSite O)).obj F) :
    sectionTensorPresheafHomOfSections (φ ≫ θ) =
      sectionTensorPresheafFunctorMap φ ≫ sectionTensorPresheafHomOfSections θ := by
  refine PresheafOfModules.hom_ext (fun X => ModuleCat.hom_ext (LinearMap.ext (fun t => ?_)))
  exact sectionTensorAddHom_ext (g := sectionTensorLift (φ ≫ θ) X)
    (h := (sectionTensorLift θ X).comp (tensorCoefficient φ X).toAddMonoidHom)
    (fun a m => rfl) t

/-- The bijection `sectionTensorPresheafHomEquiv` is natural in `F`. -/
theorem sectionsOfTensorPresheafHom_comp_right
    {M : ModuleCat.{max u r w} (GlobalFunctionRing O)}
    {F G : SheafOfModules.{max u r w} (ringSheafOfSite O)}
    (ψ : sectionTensorPresheaf M ⟶ underlyingPresheaf F) (h : F ⟶ G) :
    sectionsOfTensorPresheafHom (ψ ≫ (SheafOfModules.forget (ringSheafOfSite O) ⋙
        PresheafOfModules.restrictScalars (𝟙 (ringSheafOfSite O).obj)).map h) =
      sectionsOfTensorPresheafHom ψ ≫ (globalSectionsFunctor (ringSheafOfSite O)).map h :=
  ModuleCat.hom_ext <| LinearMap.ext fun _ => Subtype.ext <| funext fun _ => rfl

variable (O) [HasWeakSheafify J AddCommGrpCat.{max u r w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u r w}]

/-- The morphisms `M ⊗_A 𝒪 ⟶ F` are the `A`-linear maps `M ⟶ Γ(C, F)`. -/
def sectionTensorHomEquiv (M : ModuleCat.{max u r w} (GlobalFunctionRing O))
    (F : SheafOfModules.{max u r w} (ringSheafOfSite O)) :
    ((sectionTensorSheafFunctor O).obj M ⟶ F) ≃
      (M ⟶ (globalSectionsFunctor (ringSheafOfSite O)).obj F) :=
  ((PresheafOfModules.sheafificationAdjunction
    (𝟙 (ringSheafOfSite O).obj)).homEquiv (sectionTensorPresheaf M) F).trans
    (sectionTensorPresheafHomEquiv M F)

/-- The functor `M ↦ M ⊗_A 𝒪` is left adjoint to global sections. -/
def sectionTensorSheafAdjunction :
    sectionTensorSheafFunctor O ⊣ globalSectionsFunctor (ringSheafOfSite O) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := sectionTensorHomEquiv O
      homEquiv_naturality_left_symm := fun φ θ => by
        refine Eq.trans ?_ ((PresheafOfModules.sheafificationAdjunction
          (𝟙 (ringSheafOfSite O).obj)).homEquiv_naturality_left_symm
            (sectionTensorPresheafFunctorMap φ) (sectionTensorPresheafHomOfSections θ))
        exact congrArg (fun ψ => ((PresheafOfModules.sheafificationAdjunction
          (𝟙 (ringSheafOfSite O).obj)).homEquiv _ _).symm ψ)
          (sectionTensorPresheafHomOfSections_comp_left φ θ)
      homEquiv_naturality_right := fun k h => by
        refine Eq.trans (congrArg (fun ψ => sectionsOfTensorPresheafHom ψ)
          ((PresheafOfModules.sheafificationAdjunction
            (𝟙 (ringSheafOfSite O).obj)).homEquiv_naturality_right k h)) ?_
        exact sectionsOfTensorPresheafHom_comp_right _ h }

/-- The functor `M ↦ M ⊗_A 𝒪` is a left adjoint. -/
instance sectionTensorSheafFunctor_isLeftAdjoint :
    (sectionTensorSheafFunctor O).IsLeftAdjoint :=
  (sectionTensorSheafAdjunction O).isLeftAdjoint

/-- The unit of the adjunction is the canonical map `M ⟶ Γ(C, M ⊗_A 𝒪)`. -/
theorem sectionTensorSheafAdjunction_unit_app
    (M : ModuleCat.{max u r w} (GlobalFunctionRing O)) :
    (sectionTensorSheafAdjunction O).unit.app M = sectionTensorSheafUnit M := by
  change sectionsOfTensorPresheafHom ((PresheafOfModules.sheafificationAdjunction
    (𝟙 (ringSheafOfSite O).obj)).homEquiv (sectionTensorPresheaf M) _ (𝟙 _)) = _
  refine congrArg _ ?_
  rw [Adjunction.homEquiv_unit, CategoryTheory.Functor.map_id]
  exact Category.comp_id _

end Adjunction

end DCAG.Cohomology.SiteModules

end
