/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/GlobalSections/ModuleCohomologyComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Abelian.Injective.Ext
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
public import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.Flat.TorsionFree
public import Preliminaries.HomologicalAlgebra.Abelian.DeltaFunctor.Effaceable
public import Preliminaries.ModulesOnSites.Sheaf.ToSheafColimits
public import Preliminaries.Tags.StacksAttribute

/-!
# Cohomology of a sheaf of modules and of its underlying sheaf of abelian groups

Let `R` be a sheaf of rings on a small site. The right derived functors of the sections over an
object, or of the global sections, on the category of sheaves of `R`-modules agree with those on the
category of sheaves of abelian groups.

Sections over an object `U` are the morphisms from the sheaf associated to `ℤ[Hom(-, U)]`, and
global sections those from the constant sheaf `ℤ`. Both sheaves are torsion-free. An injective sheaf
of modules has no higher `Ext` from a torsion-free sheaf of abelian groups, since extension of
scalars `P ↦ R ⊗ P` keeps the injectivity of `P ⟶ Q` if `Q/P` is torsion-free.

## Main definitions

* `ModuleSheafCohomology.tensorPresheaf`: the presheaf of modules `R ⊗ P` for a presheaf of abelian
  groups `P`.
* `ModuleSheafCohomology.tensorPresheafHomAddEquiv`: the isomorphism `Hom(R ⊗ P, M) ≃+ Hom(P, M)`.
* `ModuleSheafCohomology.extDeltaFunctor`: the `δ`-functor `Ext^n(X, F(-))` for an exact functor
  `F`.
* `ModuleSheafCohomology.rightDerivedCoyonedaSuccIso`: the right derived functors of `Hom(X, -)` in
  positive degree are `Ext^n(X, -)`.
* `ModuleSheafCohomology.extComparisonIso`: the isomorphism `Ext^n(Y, -) ≅ Ext^n(X, F(-))` for an
  exact functor `F` that carries injective objects to objects without higher `Ext` from `X`.
* `ModuleSheafCohomology.globalSectionsRepresentation`,
  `ModuleSheafCohomology.evaluationRepresentation`: the sheaves of abelian groups that represent the
  global sections and the sections over an object.

## Main results

* `ModuleSheafCohomology.ext_eq_zero_of_isTorsionFree`: an injective sheaf of modules has no higher
  `Ext` from a torsion-free sheaf of abelian groups.
* `ModuleSheafCohomology.moduleSheafCohomologyIsoUnderlying`: the two cohomologies agree, naturally
  in the sheaf of modules and compatibly with the canonical maps in degree zero.

## References

* [Stacks Project, Tag 03FD](https://stacks.math.columbia.edu/tag/03FD)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite Limits

namespace ModuleSheafCohomology

open CategoryTheory.Abelian

section TensorProduct

/-- Let `M ⟶ N ⟶ P` be an exact sequence of modules over a Dedekind domain with `M ⟶ N` injective
and `P` torsion-free. Then `T ⊗ M ⟶ T ⊗ N` is injective for every module `T`. -/
lemma lTensor_injective_of_exact_of_isTorsionFree
    {R M N P : Type*} [CommRing R] [IsDedekindDomain R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P] [Module.IsTorsionFree R P]
    (f : M →ₗ[R] N) (g : N →ₗ[R] P) (hf : Function.Injective f)
    (h : Function.Exact f g) (T : Type*) [AddCommGroup T] [Module R T] :
    Function.Injective (f.lTensor T) := by
  apply LinearMap.lTensor_injective_of_exact_of_flat g.rangeRestrict
    g.surjective_rangeRestrict f hf
  intro x
  change (g.rangeRestrict x = 0) ↔ x ∈ Set.range f
  rw [Subtype.ext_iff]
  exact h x

end TensorProduct

section TorsionFreeSheaves

universe w v u

variable {D : Type w} [Category.{v} D] (K : GrothendieckTopology D)
  [HasSheafify K Ab.{u}]

/-- The sheaf associated to a torsion-free presheaf of abelian groups is torsion-free. -/
lemma isTorsionFree_sheafify (F : Dᵒᵖ ⥤ Ab.{u})
    (hF : ∀ X, Module.IsTorsionFree ℤ (F.obj X)) (X : Dᵒᵖ) :
    Module.IsTorsionFree ℤ ((sheafify K F).obj X) := by
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro n x hx
  by_cases hn : n = 0
  · exact Or.inl hn
  right
  have hmono : Mono (n • 𝟙 F) := by
    have (Y : Dᵒᵖ) : Mono ((n • 𝟙 F).app Y) := by
      have := hF Y
      rw [AddCommGrpCat.mono_iff_injective]
      exact IsSMulRegular.of_ne_zero hn
    exact NatTrans.mono_of_mono_app _
  have hm : Mono (((presheafToSheaf K Ab.{u}).map (n • 𝟙 F)).hom.app X) :=
    inferInstance
  have hi := (AddCommGrpCat.mono_iff_injective _).mp hm
  rw [Functor.map_zsmul, CategoryTheory.Functor.map_id] at hi
  change Function.Injective (fun y : (sheafify K F).obj X ↦ n • y) at hi
  apply hi
  simpa only [smul_zero] using hx

/-- A subsheaf of a torsion-free sheaf of abelian groups is torsion-free. -/
lemma isTorsionFree_of_mono {F G : Sheaf K Ab.{u}} (f : F ⟶ G) [Mono f]
    (hG : ∀ X, Module.IsTorsionFree ℤ (G.obj.obj X)) (X : Dᵒᵖ) :
    Module.IsTorsionFree ℤ (F.obj.obj X) := by
  have := hG X
  exact Function.Injective.moduleIsTorsionFree (f.hom.app X)
    ((AddCommGrpCat.mono_iff_injective _).mp inferInstance) (map_zsmul _)

/-- A free abelian group is torsion-free. -/
private lemma isTorsionFree_free_obj (X : Type u) :
    Module.IsTorsionFree ℤ (AddCommGrpCat.free.obj X) :=
  Module.Flat.isTorsionFree (R := ℤ) (M := FreeAbelianGroup X)

/-- The sheaf associated to the free abelian presheaf on a presheaf of sets is torsion-free. -/
lemma isTorsionFree_sheafify_free (Q : Dᵒᵖ ⥤ Type u) (X : Dᵒᵖ) :
    Module.IsTorsionFree ℤ (((presheafToSheaf K Ab.{u}).obj (Q ⋙ AddCommGrpCat.free)).obj.obj X) :=
  isTorsionFree_sheafify K _ (fun _ ↦ isTorsionFree_free_obj _) X

/-- Every sheaf of abelian groups is a quotient of a torsion-free one. -/
lemma exists_isTorsionFree_epi (F : Sheaf K Ab.{u}) :
    ∃ (G : Sheaf K Ab.{u}) (p : G ⟶ F),
      (∀ X, Module.IsTorsionFree ℤ (G.obj.obj X)) ∧ Epi p := by
  let P := F.obj ⋙ forget Ab.{u} ⋙ AddCommGrpCat.free
  let ε : P ⟶ F.obj :=
    { app X := AddCommGrpCat.ofHom (FreeAbelianGroup.lift (fun x : F.obj.obj X ↦ x))
      naturality _ _ f := by
        apply AddCommGrpCat.hom_ext
        apply FreeAbelianGroup.lift_ext
        intro x
        change FreeAbelianGroup.lift (fun x ↦ x)
            (FreeAbelianGroup.map (F.obj.map f) (FreeAbelianGroup.of x)) =
          F.obj.map f (FreeAbelianGroup.lift (fun x ↦ x) (FreeAbelianGroup.of x))
        simp }
  have hε : Epi ε := by
    have (X : Dᵒᵖ) : Epi (ε.app X) := by
      rw [AddCommGrpCat.epi_iff_surjective]
      intro x
      refine ⟨FreeAbelianGroup.of x, ?_⟩
      exact FreeAbelianGroup.lift_apply_of _ x
    exact NatTrans.epi_of_epi_app ε
  refine ⟨(presheafToSheaf K Ab.{u}).obj P,
    (presheafToSheaf K Ab.{u}).map ε ≫ (sheafificationAdjunction K Ab.{u}).counit.app F,
    isTorsionFree_sheafify_free K (F.obj ⋙ forget Ab.{u}), inferInstance⟩

end TorsionFreeSheaves

section TensorPresheaf

universe w v u

open TensorProduct

variable {D : Type w} [Category.{v} D] (R : Dᵒᵖ ⥤ RingCat.{u})

/-- The restriction map of `R ⊗ F` along `f`, as a semilinear map. -/
def tensorPresheafRestrict (F : Dᵒᵖ ⥤ Ab.{u}) {X Y : Dᵒᵖ} (f : X ⟶ Y) :
    (R.obj X ⊗[ℤ] F.obj X) →ₛₗ[(R.map f).hom] (R.obj Y ⊗[ℤ] F.obj Y) where
  toFun := TensorProduct.map (R.map f).hom.toAddMonoidHom.toIntLinearMap
    (F.map f).hom.toIntLinearMap
  map_add' := map_add _
  map_smul' r x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
    | tmul a x => simp [TensorProduct.smul_tmul', smul_eq_mul]

/-- The map `tensorPresheafRestrict` on elementary tensors. -/
lemma tensorPresheafRestrict_tmul (F : Dᵒᵖ ⥤ Ab.{u})
    {X Y : Dᵒᵖ} (f : X ⟶ Y) (r : R.obj X) (x : F.obj X) :
    tensorPresheafRestrict R F f (r ⊗ₜ[ℤ] x) = R.map f r ⊗ₜ[ℤ] F.map f x :=
  TensorProduct.map_tmul _ _ _ _

/-- The presheaf of modules `R ⊗ F` for a presheaf of abelian groups `F`. -/
def tensorPresheaf (F : Dᵒᵖ ⥤ Ab.{u}) : PresheafOfModules.{u} R where
  obj X := ModuleCat.of (R.obj X) (R.obj X ⊗[ℤ] F.obj X)
  map f := (ModuleCat.semilinearMapAddEquiv (R.map f).hom _ _)
    (tensorPresheafRestrict R F f)
  map_id X := by
    apply ModuleCat.hom_ext
    apply TensorProduct.AlgebraTensorModule.ext
    intro a x
    change tensorPresheafRestrict R F (𝟙 X) (a ⊗ₜ[ℤ] x) = a ⊗ₜ[ℤ] x
    simp [tensorPresheafRestrict_tmul]
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply TensorProduct.AlgebraTensorModule.ext
    intro a x
    change tensorPresheafRestrict R F (f ≫ g) (a ⊗ₜ[ℤ] x) =
      tensorPresheafRestrict R F g (tensorPresheafRestrict R F f (a ⊗ₜ[ℤ] x))
    simp [tensorPresheafRestrict_tmul]

/-- The restriction map of `R ⊗ F` on elementary tensors. -/
lemma tensorPresheaf_map_tmul (F : Dᵒᵖ ⥤ Ab.{u})
    {X Y : Dᵒᵖ} (f : X ⟶ Y) (r : R.obj X) (x : F.obj X) :
    (tensorPresheaf R F).map f (r ⊗ₜ[ℤ] x) = R.map f r ⊗ₜ[ℤ] F.map f x :=
  TensorProduct.map_tmul _ _ _ _

/-- The morphism `R ⊗ F ⟶ R ⊗ G` that a morphism `F ⟶ G` induces. -/
def tensorPresheafMap {F G : Dᵒᵖ ⥤ Ab.{u}} (f : F ⟶ G) :
    tensorPresheaf R F ⟶ tensorPresheaf R G where
  app X := ModuleCat.ofHom (AlgebraTensorModule.map (LinearMap.id : R.obj X →ₗ[R.obj X] R.obj X)
    (f.app X).hom.toIntLinearMap)
  naturality {X Y} g := by
    apply ModuleCat.hom_ext
    apply TensorProduct.AlgebraTensorModule.ext
    intro r x
    change R.map g r ⊗ₜ[ℤ] f.app Y (F.map g x) =
      R.map g r ⊗ₜ[ℤ] G.map g (f.app X x)
    rw [NatTrans.naturality_apply]

/-- The morphism `R ⊗ F ⟶ M` of presheaves of modules that a morphism `F ⟶ M` of presheaves of
abelian groups induces. -/
def tensorPresheafLift {F : Dᵒᵖ ⥤ Ab.{u}} {M : PresheafOfModules.{u} R}
    (f : F ⟶ M.presheaf) : tensorPresheaf R F ⟶ M where
  app X := ModuleCat.ofHom
    (X := (tensorPresheaf R F).obj X) (Y := M.obj X)
    (AlgebraTensorModule.lift
      (LinearMap.toSpanSingleton (R.obj X) (F.obj X →ₗ[ℤ] M.obj X)
        (f.app X).hom.toIntLinearMap))
  naturality {X Y} g := by
    apply ModuleCat.hom_ext
    apply TensorProduct.AlgebraTensorModule.ext
    intro r x
    exact (congrArg (R.map g r • ·) (NatTrans.naturality_apply f g x)).trans
      (M.map_smul g r (f.app X x : M.obj X)).symm

/-- The morphism `tensorPresheafLift` on elementary tensors. -/
lemma tensorPresheafLift_app_tmul {F : Dᵒᵖ ⥤ Ab.{u}}
    {M : PresheafOfModules.{u} R} (f : F ⟶ M.presheaf)
    (X : Dᵒᵖ) (r : R.obj X) (x : F.obj X) :
    (tensorPresheafLift R f).app X (r ⊗ₜ[ℤ] x) = r • f.app X x := rfl

/-- The morphism `F ⟶ R ⊗ F` given by `x ↦ 1 ⊗ x`. -/
def tensorPresheafUnit (F : Dᵒᵖ ⥤ Ab.{u}) :
    F ⟶ (tensorPresheaf R F).presheaf where
  app X := AddCommGrpCat.ofHom ((TensorProduct.mk ℤ (R.obj X) (F.obj X) 1).toAddMonoidHom)
  naturality {X Y} f := by
    ext x
    change 1 ⊗ₜ[ℤ] F.map f x = (tensorPresheaf R F).map f (1 ⊗ₜ[ℤ] x)
    rw [tensorPresheaf_map_tmul, map_one]

/-- The composition of `F ⟶ R ⊗ F` with the morphism that `f : F ⟶ M` induces is `f`. -/
lemma tensorPresheafUnit_comp_lift {F : Dᵒᵖ ⥤ Ab.{u}}
    {M : PresheafOfModules.{u} R} (f : F ⟶ M.presheaf) :
    tensorPresheafUnit R F ≫ (PresheafOfModules.toPresheaf R).map
      (tensorPresheafLift R f) = f := by
  ext X x
  change (tensorPresheafLift R f).app X (1 ⊗ₜ[ℤ] x) = f.app X x
  rw [tensorPresheafLift_app_tmul, one_smul]

/-- The morphism `F ⟶ R ⊗ F` is natural in `F`. -/
lemma tensorPresheafUnit_naturality {F G : Dᵒᵖ ⥤ Ab.{u}} (f : F ⟶ G) :
    f ≫ tensorPresheafUnit R G = tensorPresheafUnit R F ≫
      (PresheafOfModules.toPresheaf R).map (tensorPresheafMap R f) := by
  ext X x
  rfl

/-- The isomorphism between the morphisms `R ⊗ F ⟶ M` of presheaves of modules and the morphisms
`F ⟶ M` of presheaves of abelian groups. -/
def tensorPresheafHomAddEquiv (F : Dᵒᵖ ⥤ Ab.{u})
    (M : PresheafOfModules.{u} R) :
    (tensorPresheaf R F ⟶ M) ≃+ (F ⟶ M.presheaf) where
  toFun f := tensorPresheafUnit R F ≫ (PresheafOfModules.toPresheaf R).map f
  invFun := tensorPresheafLift R
  left_inv f := by
    ext1 X
    apply ModuleCat.hom_ext
    apply TensorProduct.AlgebraTensorModule.ext
    intro r x
    exact ((f.app X).hom.map_smul r (1 ⊗ₜ[ℤ] x)).symm.trans
      (congrArg (fun a ↦ (f.app X).hom (a ⊗ₜ[ℤ] x)) (mul_one r))
  right_inv := tensorPresheafUnit_comp_lift R
  map_add' f g := by
    ext X x
    rfl

/-- The isomorphism `tensorPresheafHomAddEquiv` is natural in the presheaf of abelian groups. -/
lemma tensorPresheafHomAddEquiv_map_comp {F G : Dᵒᵖ ⥤ Ab.{u}} (p : F ⟶ G)
    {M : PresheafOfModules.{u} R} (h : tensorPresheaf R G ⟶ M) :
    tensorPresheafHomAddEquiv R F M (tensorPresheafMap R p ≫ h) =
      p ≫ tensorPresheafHomAddEquiv R G M h := by
  ext X x
  rfl

/-- Morphisms of presheaves of modules from `R ⊗ F` to `M` are morphisms of presheaves of abelian
groups from `F` to `M`, naturally in `M`. -/
def tensorPresheafCoyonedaIso (F : Dᵒᵖ ⥤ Ab.{u}) :
    preadditiveCoyoneda.obj (op (tensorPresheaf R F)) ≅
      PresheafOfModules.toPresheaf R ⋙ preadditiveCoyoneda.obj (op F) :=
  NatIso.ofComponents (fun M ↦ (tensorPresheafHomAddEquiv R F M).toAddCommGrpIso)
    (fun _ ↦ by ext; rfl)

end TensorPresheaf

section ExtComparison

universe w v u
variable {A : Type u} [Category.{v} A] [Abelian A]
  [HasExt.{w} A] [HasInjectiveResolutions A]

/-- An epimorphism and its kernel form a short exact sequence. -/
private lemma shortExact_kernel_of_epi {T : Type*} [Category T] [Abelian T] {X Y : T}
    (p : X ⟶ Y) [Epi p] :
    (ShortComplex.mk (kernel.ι p) p (kernel.condition p)).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel p) inferInstance inferInstance

/-- A class of positive degree vanishes after composition with some epimorphism. -/
private lemma ext_exists_epi {X Y : A} (n : ℕ) (e : Ext X Y (n + 1)) :
    ∃ (P : A) (p : P ⟶ X), Epi p ∧ (Ext.mk₀ p).comp e (zero_add _) = 0 := by
  let I := injectiveResolution Y
  obtain ⟨f, hf, rfl⟩ := I.extMk_surjective e (n + 2) rfl
  obtain ⟨P, p, hp, g, hg⟩ := (I.exact_succ n).exact_up_to_refinements f hf
  refine ⟨P, p, hp, ?_⟩
  rw [I.mk₀_comp_extMk, I.extMk_eq_zero_iff _ _ _ _ n rfl]
  exact ⟨g, hg.symm⟩

/-- Let `P` be a class of objects that is closed under subobjects and such that every object is a
quotient of one in `P`. If `Ext^1(X, I) = 0` for all `X` in `P`, then `Ext^{n + 1}(X, I) = 0` for
all `X` in `P`. -/
lemma ext_eq_zero_of_resolving
    (P : A → Prop)
    (hsub : ∀ {X Y : A} (f : X ⟶ Y), Mono f → P Y → P X)
    (henough : ∀ X : A, ∃ (Y : A) (p : Y ⟶ X), P Y ∧ Epi p)
    (I : A) (hI : ∀ X : A, P X → ∀ e : Ext X I 1, e = 0)
    (n : ℕ) (X : A) (hX : P X) (e : Ext X I (n + 1)) : e = 0 := by
  induction n generalizing X with
  | zero => exact hI X hX e
  | succ n ih =>
    obtain ⟨Y, p, hp, he⟩ := ext_exists_epi (n + 1) e
    obtain ⟨Z, q, hZ, hq⟩ := henough Y
    let r := q ≫ p
    have hr : Epi r := inferInstance
    have hre : (Ext.mk₀ r).comp e (zero_add _) = 0 := by
      dsimp [r]
      rw [← Ext.mk₀_comp_mk₀_assoc, he, Ext.comp_zero]
    obtain ⟨a, ha⟩ :=
      Ext.contravariant_sequence_exact₃ (shortExact_kernel_of_epi r) I e hre
      (show 1 + (n + 1) = n + 1 + 1 by lia)
    rw [ih _ (hsub (kernel.ι r) inferInstance hZ) a, Ext.comp_zero] at ha
    exact ha.symm

/-- Suppose that for every short exact sequence with third term in `P` every morphism from the first
term to `I` extends to the second. Then `Ext^1(X, I) = 0` for all `X` in `P`. -/
lemma ext_one_eq_zero_of_extension
    (P : A → Prop) (I : A)
    (hI : ∀ (S : ShortComplex A), S.ShortExact → P S.X₃ →
      ∀ f : S.X₁ ⟶ I, ∃ g : S.X₂ ⟶ I, S.f ≫ g = f)
    (X : A) (hX : P X) (e : Ext X I 1) : e = 0 := by
  obtain ⟨Y, p, hp, he⟩ := ext_exists_epi 0 e
  have hS := shortExact_kernel_of_epi p
  obtain ⟨a, ha⟩ := Ext.contravariant_sequence_exact₃ hS I e he (show 1 + 0 = 1 from rfl)
  obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 a
  obtain ⟨g, hg⟩ := hI _ hS hX f
  rw [← hg, ← Ext.mk₀_comp_mk₀, hS.extClass_comp_assoc] at ha
  exact ha.symm

end ExtComparison

section ExtRightDerived

universe v u

variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{v} A]
  {Y : A} (I : InjectiveResolution Y) (X : A) (n : ℕ)

/-- The part `Hom(X, I^n) ⟶ Hom(X, I^{n + 1}) ⟶ Hom(X, I^{n + 2})` of the complex of morphisms to an
injective resolution `I`. -/
abbrev homShortComplex : ShortComplex Ab.{v} :=
  (((preadditiveCoyoneda.obj (op X)).mapHomologicalComplex (ComplexShape.up ℕ)).obj
    I.cocomplex).sc' n (n + 1) (n + 2)

/-- The class in `Ext^{n + 1}(X, Y)` of a cocycle `X ⟶ I^{n + 1}`. -/
def extCyclesMap :
    (homShortComplex I X n).g.hom.ker →+ Ext X Y (n + 1) where
  toFun f := I.extMk f.val (n + 2) rfl f.property
  map_zero' := I.extMk_zero _ _
  map_add' f g := (I.add_extMk f.val g.val (n + 2) rfl f.property g.property).symm

/-- Every class in `Ext^{n + 1}(X, Y)` is that of a cocycle. -/
lemma extCyclesMap_surjective : Function.Surjective (extCyclesMap I X n) := by
  intro e
  obtain ⟨f, hf, he⟩ := I.extMk_surjective e (n + 2) rfl
  exact ⟨⟨f, hf⟩, he⟩

/-- The class of a cocycle is zero if and only if the cocycle is a boundary. -/
lemma extCyclesMap_eq_zero_iff (f : (homShortComplex I X n).g.hom.ker) :
    extCyclesMap I X n f = 0 ↔
      ∃ g, (homShortComplex I X n).abToCycles g = f :=
  (I.extMk_eq_zero_iff f.val (n + 2) rfl f.property n rfl).trans
    (exists_congr fun _ ↦ ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩)

/-- The group `Ext^{n + 1}(X, Y)` as the homology of the complex of morphisms to an injective
resolution of `Y`. -/
def extLeftHomologyData : (homShortComplex I X n).LeftHomologyData where
  K := (homShortComplex I X n).abLeftHomologyData.K
  H := AddCommGrpCat.of (Ext X Y (n + 1))
  i := (homShortComplex I X n).abLeftHomologyData.i
  π := AddCommGrpCat.ofHom (extCyclesMap I X n)
  wi := (homShortComplex I X n).abLeftHomologyData.wi
  hi := (homShortComplex I X n).abLeftHomologyData.hi
  wπ := by
    ext g
    apply (extCyclesMap_eq_zero_iff I X n _).2
    exact ⟨g, rfl⟩
  hπ := by
    have : Epi (AddCommGrpCat.ofHom (extCyclesMap I X n)) :=
      (AddCommGrpCat.epi_iff_surjective _).mpr (extCyclesMap_surjective I X n)
    apply ShortComplex.Exact.gIsCokernel (S := ShortComplex.mk
      (AddCommGrpCat.ofHom (homShortComplex I X n).abToCycles)
      (AddCommGrpCat.ofHom (extCyclesMap I X n)) (by
        ext g
        exact (extCyclesMap_eq_zero_iff I X n _).2 ⟨g, rfl⟩))
    rw [ShortComplex.ab_exact_iff]
    intro f hf
    exact (extCyclesMap_eq_zero_iff I X n f).1 hf

/-- The morphism of short complexes `homShortComplex` that a morphism of injective resolutions
induces. -/
abbrev homShortComplexMap {Y' : A} {I' : InjectiveResolution Y'}
    {f : Y ⟶ Y'} (φ : I.Hom I' f) : homShortComplex I X n ⟶ homShortComplex I' X n :=
  (HomologicalComplex.shortComplexFunctor' Ab.{v} (ComplexShape.up ℕ) n (n + 1) (n + 2)).map
    (((preadditiveCoyoneda.obj (op X)).mapHomologicalComplex _).map φ.hom)

/-- On `Ext^{n + 1}(X, Y)`, seen as homology by `extLeftHomologyData`, a morphism of resolutions
acts as the morphism that it resolves. -/
def extLeftHomologyMapData {Y' : A} {I' : InjectiveResolution Y'}
    {f : Y ⟶ Y'} (φ : I.Hom I' f) :
    ShortComplex.LeftHomologyMapData (homShortComplexMap I X n φ)
      (extLeftHomologyData I X n) (extLeftHomologyData I' X n) where
  φK := AddCommGrpCat.ofHom
    { toFun t := ⟨t.val ≫ φ.hom.f (n + 1), by
        let a : X ⟶ I.cocomplex.X (n + 1) := t.val
        have ha : a ≫ I.cocomplex.d (n + 1) (n + 2) = 0 := t.property
        change (a ≫ φ.hom.f (n + 1)) ≫ I'.cocomplex.d (n + 1) (n + 2) = 0
        rw [Category.assoc, φ.hom.comm, reassoc_of% ha, zero_comp]⟩
      map_zero' := by apply Subtype.ext; exact zero_comp
      map_add' _ _ := by apply Subtype.ext; apply Preadditive.add_comp }
  φH := (extFunctorObj X (n + 1)).map f
  commi := by ext t; rfl
  commf' := by
    ext t
    apply Subtype.ext
    let a : X ⟶ I.cocomplex.X n := t
    change (a ≫ I.cocomplex.d n (n + 1)) ≫ φ.hom.f (n + 1) =
      (a ≫ φ.hom.f n) ≫ I'.cocomplex.d n (n + 1)
    simp only [Category.assoc, φ.hom.comm]
  commπ := by
    ext t
    exact I.extMk_comp_mk₀ t.val (n + 2) rfl t.property φ

variable [HasInjectiveResolutions A]

/-- The isomorphism between the right derived functor of `Hom(X, -)` in degree `n + 1` and
`Ext^{n + 1}(X, -)`. -/
def rightDerivedCoyonedaSuccIso :
    (preadditiveCoyoneda.obj (op X)).rightDerived (n + 1) ≅ extFunctorObj X (n + 1) :=
  NatIso.ofComponents (fun Y ↦
    (injectiveResolution Y).isoRightDerivedObj (preadditiveCoyoneda.obj (op X)) (n + 1) ≪≫
      (HomologicalComplex.homologyFunctorIso' Ab.{v} (ComplexShape.up ℕ) n (n + 1) (n + 2)
        (by simp) (by simp)).app _ ≪≫
      (extLeftHomologyData (injectiveResolution Y) X n).homologyIso) (by
    intro Y Y' f
    let φ : (injectiveResolution Y).Hom (injectiveResolution Y') f :=
      ⟨InjectiveResolution.desc f _ _, by
        simpa using InjectiveResolution.desc_commutes_zero f _ _⟩
    have h₁ := InjectiveResolution.isoRightDerivedObj_hom_naturality f _ _ φ.hom
      (by simpa using φ.ι_f_zero_comp_hom_f_zero) (preadditiveCoyoneda.obj (op X)) (n + 1)
    have h₂ := (HomologicalComplex.homologyFunctorIso' Ab.{v} (ComplexShape.up ℕ)
      n (n + 1) (n + 2) (by simp) (by simp)).hom.naturality
        (((preadditiveCoyoneda.obj (op X)).mapHomologicalComplex _).map φ.hom)
    have h₃ := (extLeftHomologyMapData _ X n φ).homologyMap_comm
    exact ((CommSq.mk h₁).vert_comp ((CommSq.mk h₂).vert_comp (CommSq.mk h₃))).w)

end ExtRightDerived

section ExtDeltaFunctor

universe w v v' u u'

variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{w} A]
  {B : Type u'} [Category.{v'} B] [Abelian B]
  (F : B ⥤ A) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] (X : A)

/-- The connecting maps `Ext^n(X, S₃) ⟶ Ext^{n + 1}(X, S₁)` of short exact sequences `S` are natural
in `S`. -/
lemma comp_extClass_naturality {S T : ShortComplex A} (hS : S.ShortExact) (hT : T.ShortExact)
    (φ : S ⟶ T) {X : A} {n : ℕ} (e : Ext X S.X₃ n) :
    (e.comp (Ext.mk₀ φ.τ₃) (add_zero n)).comp hT.extClass rfl =
      (e.comp hS.extClass rfl).comp (Ext.mk₀ φ.τ₁) (add_zero (n + 1)) := by
  rw [Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_third_deg_zero,
    hS.extClass_naturality hT φ]

/-- The `δ`-functor `Ext^n(X, F(-))` for an exact functor `F`. -/
@[sga "4 V 2.1.1" "more general"]
def extDeltaFunctor : DeltaFunctor B Ab.{w} where
  functor n := F ⋙ extFunctorObj X n
  δ hS n :=
    AddCommGrpCat.ofHom ((hS.map_of_exact F).extClass.postcomp X (rfl : n + 1 = n + 1))
  map_g_δ hS n := by
    ext e
    change Ext X _ n at e
    exact (Ext.comp_assoc_of_second_deg_zero e _ _ rfl).trans
      ((congrArg (e.comp · rfl) (hS.map_of_exact F).comp_extClass).trans (e.comp_zero _ _ _ rfl))
  δ_map_f hS n := by
    ext e
    change Ext X _ n at e
    exact (Ext.comp_assoc_of_third_deg_zero e _ _ rfl).trans
      ((congrArg (e.comp · rfl) (hS.map_of_exact F).extClass_comp).trans (e.comp_zero _ _ _ rfl))
  mono_map_f hS := by
    have := hS.mono_f
    exact Ext.mono_postcomp_mk₀_of_mono X (F.map _)
  exact_map hS n := by
    exact Ext.covariant_sequence_exact₂' X (hS.map_of_exact F) n
  exact_δ₁ hS n := by
    exact Ext.covariant_sequence_exact₃' X (hS.map_of_exact F) n (n + 1) rfl
  exact_δ₂ hS n := by
    exact Ext.covariant_sequence_exact₁' X (hS.map_of_exact F) n (n + 1) rfl
  δ_naturality hS hT φ n := by
    ext e
    change Ext X _ n at e
    exact comp_extClass_naturality (hS.map_of_exact F) (hT.map_of_exact F)
      (F.mapShortComplex.map φ) e

/-- The `δ`-functor `Ext^n(X, F(-))` is universal if `Ext^{n + 1}(X, F(I)) = 0` for every injective
object `I`. -/
lemma extDeltaFunctor_isUniversal [EnoughInjectives B]
    (h : ∀ (I : B) [Injective I] (n : ℕ) (e : Ext X (F.obj I) (n + 1)), e = 0) :
    (extDeltaFunctor F X).IsUniversal := by
  apply DeltaFunctor.isUniversal_of_isZero_injective
  intro n I hI
  have : Subsingleton (Ext X (F.obj I) (n + 1)) :=
    subsingleton_of_forall_eq 0 (h I n)
  exact AddCommGrpCat.isZero_of_subsingleton (AddCommGrpCat.of (Ext X (F.obj I) (n + 1)))

end ExtDeltaFunctor

section ExtComparisonIso

universe w v u u'

variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{v} A]
  {B : Type u'} [Category.{v} B] [Abelian B] [HasExt.{v} B]

/-- Under `Ext^0(X, Y) = Hom(X, Y)`, the product of a class with a morphism `f : Y ⟶ Z` is
composition with `f`. -/
theorem addEquiv₀_comp_mk₀ {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{w} A]
    {X Y Z : A} (e : Ext X Y 0) (f : Y ⟶ Z) :
    Ext.addEquiv₀ (e.comp (Ext.mk₀ f) (add_zero 0)) = Ext.addEquiv₀ e ≫ f := by
  apply Ext.addEquiv₀.symm.injective
  simp only [AddEquiv.symm_apply_apply, Ext.addEquiv₀_symm_apply, ← Ext.mk₀_comp_mk₀,
    Ext.mk₀_addEquiv₀_apply]

/-- The isomorphism `Ext^0(X, -) ≅ Hom(X, -)`. -/
def extZeroIsoCoyoneda (X : A) :
    extFunctorObj X 0 ≅ preadditiveCoyoneda.obj (op X) :=
  NatIso.ofComponents (fun Y ↦ Ext.addEquiv₀.toAddCommGrpIso) (by
    intro Y Y' f
    ext e
    exact addEquiv₀_comp_mk₀ e f)

/-- Let `F : B ⥤ A` be an exact functor with `Hom(Y, -) ≅ Hom(X, F(-))` and with
`Ext^{n + 1}(X, F(I)) = 0` for every injective object `I`. This is the resulting isomorphism
`Ext^n(Y, -) ≅ Ext^n(X, F(-))`. The condition is weaker than that `F` preserves injective
objects. -/
def extComparisonIso [EnoughInjectives B]
    (F : B ⥤ A) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (X : A) (Y : B)
    (h : ∀ (I : B) [Injective I] (n : ℕ) (e : Ext X (F.obj I) (n + 1)), e = 0)
    (e : preadditiveCoyoneda.obj (op Y) ≅ F ⋙ preadditiveCoyoneda.obj (op X))
    (n : ℕ) : extFunctorObj Y n ≅ F ⋙ extFunctorObj X n := by
  let D := extDeltaFunctor (𝟭 B) Y
  let E := extDeltaFunctor F X
  have : D.IsUniversal := extDeltaFunctor_isUniversal (𝟭 B) Y
    (by
      intro I hI n a
      change Ext Y I (n + 1) at a
      exact Ext.eq_zero_of_injective a)
  have : E.IsUniversal := extDeltaFunctor_isUniversal F X h
  let e₀ : D.functor 0 ≅ E.functor 0 :=
    Functor.leftUnitor _ ≪≫ extZeroIsoCoyoneda Y ≪≫ e ≪≫
      Functor.isoWhiskerLeft F (extZeroIsoCoyoneda X).symm
  let α : D ≅ E := DeltaFunctor.IsUniversal.isoOfIso e₀
  exact (Functor.leftUnitor _).symm ≪≫
    { hom := α.hom.app n
      inv := α.inv.app n
      hom_inv_id := congrArg (fun η ↦ η.app n) α.hom_inv_id
      inv_hom_id := congrArg (fun η ↦ η.app n) α.inv_hom_id }

/-- Isomorphic functors have isomorphic right derived functors. -/
def rightDerivedIso [HasInjectiveResolutions A]
    {F G : A ⥤ B} [F.Additive] [G.Additive] (e : F ≅ G) (n : ℕ) :
    F.rightDerived n ≅ G.rightDerived n where
  hom := NatTrans.rightDerived e.hom n
  inv := NatTrans.rightDerived e.inv n
  hom_inv_id := by rw [← NatTrans.rightDerived_comp, e.hom_inv_id, NatTrans.rightDerived_id]
  inv_hom_id := by rw [← NatTrans.rightDerived_comp, e.inv_hom_id, NatTrans.rightDerived_id]

/-- Under the hypotheses of `extComparisonIso`, the right derived functors in positive degree of
`Hom(X, F(-))` are those of `Hom(X, -)` after `F`. -/
private def rightDerivedCoyonedaCompIso [HasInjectiveResolutions A]
    [HasInjectiveResolutions B] [EnoughInjectives B]
    (F : B ⥤ A) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (X : A) (Y : B)
    (h : ∀ (I : B) [Injective I] (n : ℕ) (e : Ext X (F.obj I) (n + 1)), e = 0)
    (e : preadditiveCoyoneda.obj (op Y) ≅ F ⋙ preadditiveCoyoneda.obj (op X))
    (n : ℕ) :
    (F ⋙ preadditiveCoyoneda.obj (op X)).rightDerived (n + 1) ≅
      F ⋙ (preadditiveCoyoneda.obj (op X)).rightDerived (n + 1) :=
  rightDerivedIso e.symm (n + 1) ≪≫ rightDerivedCoyonedaSuccIso Y n ≪≫
    extComparisonIso F X Y h e (n + 1) ≪≫
      Functor.isoWhiskerLeft F (rightDerivedCoyonedaSuccIso X n).symm

/-- Under the hypotheses of `extComparisonIso`, for a functor `G ≅ Hom(X, -)` the right derived
functors in positive degree of `F ⋙ G` are those of `G` after `F`. -/
private def rightDerivedCompIsoOfRepresentable [HasInjectiveResolutions A]
    [HasInjectiveResolutions B] [EnoughInjectives B]
    (F : B ⥤ A) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (G : A ⥤ Ab.{v}) [G.Additive] (X : A) (Y : B)
    (h : ∀ (I : B) [Injective I] (n : ℕ) (e : Ext X (F.obj I) (n + 1)), e = 0)
    (α : G ≅ preadditiveCoyoneda.obj (op X))
    (β : preadditiveCoyoneda.obj (op Y) ≅ F ⋙ preadditiveCoyoneda.obj (op X))
    (n : ℕ) : (F ⋙ G).rightDerived (n + 1) ≅ F ⋙ G.rightDerived (n + 1) :=
  rightDerivedIso (Functor.isoWhiskerLeft F α) (n + 1) ≪≫
    rightDerivedCoyonedaCompIso F X Y h β n ≪≫
      Functor.isoWhiskerLeft F (rightDerivedIso α.symm (n + 1))

end ExtComparisonIso

universe u v u'

/-- Isomorphisms between the right derived functors of `F ⋙ G` and those of `G` after `F` in
positive degree extend to all degrees, compatibly with the canonical maps in degree zero. -/
private theorem exists_rightDerived_comp_iso_of_succ
    {A B D : Type*} [Category A] [Category B] [Category D]
    [Abelian A] [Abelian B] [Abelian D]
    [HasInjectiveResolutions A] [HasInjectiveResolutions B]
    (F : A ⥤ B) [F.Additive] (G : B ⥤ D) [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteLimits (F ⋙ G)]
    (h : ∀ n : ℕ, Nonempty ((F ⋙ G).rightDerived (n + 1) ≅
      F ⋙ G.rightDerived (n + 1))) :
    ∃ e : ∀ n : ℕ, (F ⋙ G).rightDerived n ≅ F ⋙ G.rightDerived n,
      (F ⋙ G).toRightDerivedZero ≫ (e 0).hom =
        Functor.whiskerLeft F G.toRightDerivedZero := by
  classical
  refine ⟨(fun n ↦ match n with
    | 0 => (F ⋙ G).rightDerivedZeroIsoSelf ≪≫
        Functor.isoWhiskerLeft F G.rightDerivedZeroIsoSelf.symm
    | n + 1 => (h n).some), ?_⟩
  simp

/-- If a left exact functor `G` is isomorphic to `Hom(X, -)`, then its right derived functors are
`Ext^n(X, -)`. -/
@[sga "3 XXIV 1.13" "more general", sga "4 V 2.1.1" "more general"]
theorem nonempty_extFunctorObj_iso_rightDerived
    {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{v} A] [HasInjectiveResolutions A]
    (G : A ⥤ Ab.{v}) [G.Additive] [PreservesFiniteLimits G] (X : A)
    (α : G ≅ preadditiveCoyoneda.obj (op X)) (n : ℕ) :
    Nonempty (extFunctorObj X n ≅ G.rightDerived n) := by
  cases n with
  | zero => exact ⟨extZeroIsoCoyoneda X ≪≫ α.symm ≪≫ G.rightDerivedZeroIsoSelf.symm⟩
  | succ n => exact ⟨(rightDerivedCoyonedaSuccIso X n).symm ≪≫ rightDerivedIso α.symm (n + 1)⟩

section InjectiveModules

universe w v' u₁

variable {C : Type u₁} [Category.{v'} C] (J : GrothendieckTopology C)

/-- The presheaf of modules underlying an injective sheaf of modules is injective. -/
theorem injective_forget_obj
    {D : Type*} [Category D] {K : GrothendieckTopology D}
    (R : Sheaf K RingCat.{u}) [HasSheafify K Ab.{v}]
    [K.WEqualsLocallyBijective Ab.{v}]
    (I : SheafOfModules.{v} R) [Injective I] :
    Injective ((SheafOfModules.forget R).obj I) :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).map_injective I inferInstance

variable [HasSheafify J Ab.{v}]

/-- Let `S` be a short exact sequence of sheaves of abelian groups with torsion-free third term.
Then the first map of `S` stays injective after the tensor product with a presheaf of rings. -/
private lemma mono_tensorPresheafMap_of_shortExact
    (R : Cᵒᵖ ⥤ RingCat.{v}) (S : ShortComplex (Sheaf J Ab.{v}))
    (hS : S.ShortExact) (hP : ∀ X, Module.IsTorsionFree ℤ (S.X₃.obj.obj X)) :
    Mono (tensorPresheafMap R S.f.hom) := by
  have := hS.mono_f
  apply PresheafOfModules.mono_of_injective
  intro X
  have := hP X
  let E := sheafToPresheaf J Ab.{v} ⋙ (evaluation Cᵒᵖ Ab.{v}).obj X
  have hE : (S.map E).Exact :=
    ((Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono E).mp
      inferInstance S hS).1
  exact lTensor_injective_of_exact_of_isTorsionFree
    (S.f.hom.app X).hom.toIntLinearMap (S.g.hom.app X).hom.toIntLinearMap
    ((AddCommGrpCat.mono_iff_injective _).mp inferInstance)
    ((ShortComplex.ab_exact_iff_function_exact (S.map E)).mp hE) (R.obj X)

variable [J.WEqualsLocallyBijective Ab.{v}]

/-- Let `I` be an injective sheaf of modules and `S` a short exact sequence of sheaves of abelian
groups with torsion-free third term. Then every morphism from the first term of `S` to `I` extends
to the second term. -/
lemma exists_extension_of_isTorsionFree
    (R : Sheaf J RingCat.{v}) (I : SheafOfModules.{v} R) [Injective I]
    (S : ShortComplex (Sheaf J Ab.{v})) (hS : S.ShortExact)
    (hP : ∀ X, Module.IsTorsionFree ℤ (S.X₃.obj.obj X))
    (f : S.X₁ ⟶ (SheafOfModules.toSheaf R).obj I) :
    ∃ g : S.X₂ ⟶ (SheafOfModules.toSheaf R).obj I, S.f ≫ g = f := by
  have : Injective I.val := injective_forget_obj R I
  have := mono_tensorPresheafMap_of_shortExact J R.obj S hS hP
  let g := Injective.factorThru (tensorPresheafLift R.obj f.hom) (tensorPresheafMap R.obj S.f.hom)
  refine ⟨⟨tensorPresheafHomAddEquiv R.obj S.X₂.obj I.val g⟩, Sheaf.hom_ext ?_⟩
  exact (tensorPresheafHomAddEquiv_map_comp R.obj S.f.hom g).symm.trans
    ((congrArg (tensorPresheafHomAddEquiv R.obj S.X₁.obj I.val)
      (Injective.comp_factorThru _ _)).trans (tensorPresheafUnit_comp_lift R.obj f.hom))

variable [HasExt.{w} (Sheaf J Ab.{v})]

/-- Let `I` be an injective sheaf of modules and `X` a torsion-free sheaf of abelian groups. Then
`Ext^{n + 1}(X, I) = 0` in the category of sheaves of abelian groups. -/
lemma ext_eq_zero_of_isTorsionFree [EnoughInjectives (Sheaf J Ab.{v})]
    (R : Sheaf J RingCat.{v}) (I : SheafOfModules.{v} R) [Injective I]
    (X : Sheaf J Ab.{v}) (hX : ∀ U, Module.IsTorsionFree ℤ (X.obj.obj U))
    (n : ℕ) (e : Ext.{w} X ((SheafOfModules.toSheaf R).obj I) (n + 1)) : e = 0 :=
  ext_eq_zero_of_resolving (fun F : Sheaf J Ab.{v} ↦ ∀ U, Module.IsTorsionFree ℤ (F.obj.obj U))
    (fun f _ hG ↦ isTorsionFree_of_mono J f hG) (exists_isTorsionFree_epi J) _
    (ext_one_eq_zero_of_extension _ _ (exists_extension_of_isTorsionFree J R I)) n X hX e

end InjectiveModules

section Corepresentation

universe w

/-- For an adjunction `F ⊣ G` with `F` additive, morphisms from `Y` to `G(Z)` are morphisms from
`F(Y)` to `Z`, naturally in `Z`. -/
def coyonedaAdjunctionIso {A : Type*} [Category.{w} A] [Preadditive A]
    {B : Type*} [Category.{w} B] [Preadditive B] {F : B ⥤ A} {G : A ⥤ B}
    (adj : F ⊣ G) [F.Additive] (Y : B) :
    G ⋙ preadditiveCoyoneda.obj (op Y) ≅ preadditiveCoyoneda.obj (op (F.obj Y)) :=
  NatIso.ofComponents (fun Z ↦ (adj.homAddEquiv Y Z).symm.toAddCommGrpIso)
    (fun {_ _} g ↦ by ext f; exact adj.homEquiv_naturality_right_symm f g)

/-- Let `P` be a presheaf of abelian groups. Morphisms from the sheaf of modules associated to
`R ⊗ P` to `M` are morphisms of sheaves of abelian groups from the sheaf associated to `P` to `M`,
naturally in `M`. -/
@[no_expose]
def tensorSheafHomIso {C : Type u'} [Category.{u} C] (J : GrothendieckTopology C)
    [HasSheafify J Ab.{u}] [J.WEqualsLocallyBijective Ab.{u}] (R : Sheaf J RingCat.{u})
    (P : Cᵒᵖ ⥤ Ab.{u}) :
    preadditiveCoyoneda.obj (op
      ((PresheafOfModules.sheafification (𝟙 R.obj)).obj (tensorPresheaf R.obj P))) ≅
    SheafOfModules.toSheaf R ⋙ preadditiveCoyoneda.obj
      (op ((presheafToSheaf J Ab.{u}).obj P)) :=
  have : (PresheafOfModules.sheafification (𝟙 R.obj)).Additive :=
    (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).left_adjoint_additive
  have : (presheafToSheaf J Ab.{u}).Additive :=
    (sheafificationAdjunction J Ab.{u}).left_adjoint_additive
  (coyonedaAdjunctionIso (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj))
      (tensorPresheaf R.obj P)).symm ≪≫
    Functor.isoWhiskerLeft (SheafOfModules.forget R ⋙
        PresheafOfModules.restrictScalars (𝟙 R.obj)) (tensorPresheafCoyonedaIso R.obj P) ≪≫
      Functor.isoWhiskerLeft (SheafOfModules.toSheaf R)
        (coyonedaAdjunctionIso (sheafificationAdjunction J Ab.{u}) P)

end Corepresentation

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)

/-- The functor of global sections of sheaves of abelian groups is additive. -/
local instance : (Sheaf.Γ J Ab.{u}).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- The functor of sections over `U` of sheaves of abelian groups is additive. -/
local instance (U : C) : ((sheafSections J Ab.{u}).obj (op U)).Additive where
  map_add := rfl

/-- The functor of sections over `U` of sheaves of abelian groups is left exact. -/
local instance (U : C) :
    PreservesFiniteLimits ((sheafSections J Ab.{u}).obj (op U)) :=
  preservesFiniteLimits_of_natIso (sheafSectionsNatIsoEvaluation J Ab.{u}).symm

/-- The forgetful functor from sheaves of modules to sheaves of abelian groups preserves finite
colimits. -/
local instance toSheaf_preservesFiniteColimits (R : Sheaf J RingCat.{u}) :
    PreservesFiniteColimits (SheafOfModules.toSheaf.{u} R) :=
  ⟨fun _ _ _ ↦ SheafOfModules.preservesColimitsOfShape_toSheaf R⟩

/-- Let `P` be a torsion-free presheaf of abelian groups and `G` a functor that the sheaf associated
to `P` represents. Then the right derived functors in positive degree of `G` on sheaves of modules
are those on the underlying sheaves of abelian groups. -/
private theorem represented_succ_comparison (R : Sheaf J RingCat.{u})
    (P : Cᵒᵖ ⥤ Ab.{u}) (hP : ∀ point, Module.IsTorsionFree ℤ (P.obj point))
    (G : Sheaf J Ab.{u} ⥤ Ab.{u}) [G.Additive]
    (representation : G ≅ preadditiveCoyoneda.obj
      (op ((presheafToSheaf J Ab.{u}).obj P))) (degree : ℕ) :
    Nonempty ((SheafOfModules.toSheaf R ⋙ G).rightDerived (degree + 1) ≅
      SheafOfModules.toSheaf R ⋙ G.rightDerived (degree + 1)) := by
  refine ⟨rightDerivedCompIsoOfRepresentable (SheafOfModules.toSheaf R) G
    ((presheafToSheaf J Ab.{u}).obj P)
    ((PresheafOfModules.sheafification (𝟙 R.obj)).obj (tensorPresheaf R.obj P))
    ?_ representation (tensorSheafHomIso J R P) degree⟩
  intro injectiveObject instanceInjective index extension
  exact ext_eq_zero_of_isTorsionFree J R injectiveObject _
    (isTorsionFree_sheafify J P hP) index extension

/-- The constant sheaf `ℤ` represents the global sections of sheaves of abelian groups. -/
def globalSectionsRepresentation :
    Sheaf.Γ J Ab.{u} ≅ preadditiveCoyoneda.obj
      (op ((constantSheaf J Ab.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ)))) := by
  refine (NatIso.ofComponents (fun F ↦
    (((constantSheafΓAdj J Ab.{u}).homAddEquiv (AddCommGrpCat.of (ULift.{u} ℤ)) F).trans
      (AddCommGrpCat.uliftZMultiplesAddEquiv _)).toAddCommGrpIso) ?_).symm
  intro F G map
  ext element
  exact ConcreteCategory.congr_hom
    ((constantSheafΓAdj J Ab.{u}).homEquiv_naturality_right element map) (ULift.up (1 : ℤ))

/-- The presheaf `ℤ[Hom(-, U)]` represents the sections over `U` of presheaves of abelian groups. -/
@[sga "4 Vbis 2.3.1" "partial"]
def freeEvaluationHomAddEquiv {C : Type u'} [Category.{u} C] (U : C) (F : Cᵒᵖ ⥤ Ab.{u}) :
    (yoneda.obj U ⋙ AddCommGrpCat.free ⟶ F) ≃+ F.obj (op U) where
  toEquiv := ((AddCommGrpCat.adj.whiskerRight Cᵒᵖ).homEquiv (yoneda.obj U) F).trans yonedaEquiv
  map_add' _ _ := rfl

/-- The sheaf associated to `ℤ[Hom(-, U)]` represents the sections over `U` of sheaves of abelian
groups. -/
def evaluationRepresentation (U : C) :
    (sheafSections J Ab.{u}).obj (op U) ≅ preadditiveCoyoneda.obj
      (op ((presheafToSheaf J Ab.{u}).obj (yoneda.obj U ⋙ AddCommGrpCat.free))) := by
  refine (NatIso.ofComponents (fun F ↦
    (((sheafificationAdjunction J Ab.{u}).homAddEquiv
      (yoneda.obj U ⋙ AddCommGrpCat.free) F).trans
      (freeEvaluationHomAddEquiv U F.obj)).toAddCommGrpIso) ?_).symm
  intro F G map
  ext element
  exact congrArg (freeEvaluationHomAddEquiv U G.obj)
    ((sheafificationAdjunction J Ab.{u}).homEquiv_naturality_right element map)

/-- An injective sheaf of modules has no higher `Ext` from the sheaf associated to
`ℤ[Hom(-, U)]`. -/
theorem ext_eq_zero_of_injective_toSheaf (R : Sheaf J RingCat.{u})
    (I : SheafOfModules.{u} R) [Injective I] (U : C) (n : ℕ)
    (e : Ext.{u} ((presheafToSheaf J Ab.{u}).obj (yoneda.obj U ⋙ AddCommGrpCat.free))
      ((SheafOfModules.toSheaf R).obj I) (n + 1)) :
    e = 0 :=
  ext_eq_zero_of_isTorsionFree J R I _ (isTorsionFree_sheafify_free J (yoneda.obj U)) n e

/-- The right derived functors of the global sections, and those of the sections over an object `U`,
are the same on sheaves of modules and on the underlying sheaves of abelian groups. The isomorphisms
are natural in the sheaf of modules and compatible with the canonical maps in degree zero. -/
@[stacks 03FD, stacks 03F2 "the degree one case", sga "4 V 3.5"]
theorem moduleSheafCohomologyIsoUnderlying (R : Sheaf J RingCat.{u}) :
    ∃ eSite : ∀ i : ℕ,
        (SheafOfModules.toSheaf.{u} R ⋙ Sheaf.Γ J Ab.{u}).rightDerived i ≅
          SheafOfModules.toSheaf.{u} R ⋙ (Sheaf.Γ J Ab.{u}).rightDerived i,
      (SheafOfModules.toSheaf.{u} R ⋙ Sheaf.Γ J Ab.{u}).toRightDerivedZero ≫
          (eSite 0).hom =
        Functor.whiskerLeft (SheafOfModules.toSheaf.{u} R)
          (Sheaf.Γ J Ab.{u}).toRightDerivedZero ∧
      ∀ U : C,
        ∃ eU : ∀ i : ℕ,
            (SheafOfModules.toSheaf.{u} R ⋙
                (sheafSections J Ab.{u}).obj (op U)).rightDerived i ≅
              SheafOfModules.toSheaf.{u} R ⋙
                ((sheafSections J Ab.{u}).obj (op U)).rightDerived i,
          (SheafOfModules.toSheaf.{u} R ⋙
                (sheafSections J Ab.{u}).obj (op U)).toRightDerivedZero ≫
              (eU 0).hom =
            Functor.whiskerLeft (SheafOfModules.toSheaf.{u} R)
              ((sheafSections J Ab.{u}).obj (op U)).toRightDerivedZero := by
  obtain ⟨eSite, heSite⟩ := exists_rightDerived_comp_iso_of_succ
    (SheafOfModules.toSheaf.{u} R) (Sheaf.Γ J Ab.{u})
    (represented_succ_comparison J R
      ((Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{u} ℤ)))
      (fun _ ↦ by
        change Module.IsTorsionFree ℤ (ULift.{u} ℤ)
        exact Module.Flat.isTorsionFree) (Sheaf.Γ J Ab.{u}) (globalSectionsRepresentation J))
  refine ⟨eSite, heSite, ?_⟩
  intro U
  exact exists_rightDerived_comp_iso_of_succ
    (SheafOfModules.toSheaf.{u} R) ((sheafSections J Ab.{u}).obj (op U))
    (represented_succ_comparison J R (yoneda.obj U ⋙ AddCommGrpCat.free)
      (fun _ ↦ isTorsionFree_free_obj _) ((sheafSections J Ab.{u}).obj (op U))
      (evaluationRepresentation J U))

end ModuleSheafCohomology

end
