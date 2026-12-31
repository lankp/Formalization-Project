/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/BigSiteColimits/SheafifiedCokernel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification

/-!
# The cokernel in sheaves of modules as a sheafification

Let `N` be the cokernel of a morphism `a : Q ⟶ P` of sheaves of modules.

## Main results

* `CategoryTheory.Limits.isIso_of_isColimit_cofork`: two coequalizers are isomorphic.
* `CategoryTheory.Presheaf.exists_mem_forall_map_eq`: two sections with the same image under a
  locally injective morphism agree locally.
* `PresheafOfModules.isIso_sheafification_map_cokernelDesc`: `N` is the sheafification of the
  presheaf cokernel of `a`.
* `SheafOfModules.isLocallyInjective_toPresheaf_map_cokernelDesc`: the morphism from the presheaf
  cokernel to `N` is locally injective.

## References

* [Stacks Project, Tag 03DW](https://stacks.math.columbia.edu/tag/03DW)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe w u v r m

namespace CategoryTheory.Limits

/-- A morphism between two coequalizers of the same morphisms that is compatible with the
projections is an isomorphism. -/
theorem isIso_of_isColimit_cofork {D : Type u} [Category.{v} D] {X Y : D} {f g : X ⟶ Y}
    {c c' : Cofork f g} (hc : IsColimit c) (hc' : IsColimit c') {φ : c.pt ⟶ c'.pt}
    (hφ : c.π ≫ φ = c'.π) : IsIso φ := by
  have := IsColimit.hom_isIso hc hc' (Cofork.mkHom φ hφ)
  exact (Cocone.forget _).map_isIso (Cofork.mkHom φ hφ)

end CategoryTheory.Limits

namespace CategoryTheory.Presheaf

/-- Two sections of a presheaf with the same image under a locally injective morphism agree along a
covering sieve. -/
theorem exists_mem_forall_map_eq {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    {F G : Cᵒᵖ ⥤ Type w} (θ : F ⟶ G) [IsLocallyInjective J θ] (Z : C) (x y : F.obj (op Z))
    (h : θ.app (op Z) x = θ.app (op Z) y) :
    ∃ S : Sieve Z, S ∈ J Z ∧ ∀ ⦃V : C⦄ (f : V ⟶ Z), S f → F.map f.op x = F.map f.op y := by
  refine ⟨equalizerSieve (F := F) (X := op Z) x y, equalizerSieve_mem J θ x y h,
    fun _ _ hf ↦ ?_⟩
  exact hf

end CategoryTheory.Presheaf

namespace PresheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{r}}
  [HasWeakSheafify J AddCommGrpCat.{m}] [J.WEqualsLocallyBijective AddCommGrpCat.{m}]

/-- The morphism from the sheafification of the underlying presheaf of a sheaf of modules `M` to
`M`. -/
noncomputable def sheafificationCounit (M : SheafOfModules.{m} R) :
    (sheafification.{m} (𝟙 R.obj)).obj M.val ⟶ M :=
  (sheafificationAdjunction (𝟙 R.obj)).counit.app M

/-- The morphism `sheafificationCounit M` is an isomorphism. -/
instance (M : SheafOfModules.{m} R) : IsIso (sheafificationCounit M) :=
  inferInstanceAs (IsIso ((sheafificationAdjunction (𝟙 R.obj)).counit.app M))

/-- The morphism `sheafificationCounit` is natural. -/
lemma sheafificationCounit_naturality {M N : SheafOfModules.{m} R} (f : M ⟶ N) :
    (sheafification.{m} (𝟙 R.obj)).map f.val ≫ sheafificationCounit N =
      sheafificationCounit M ≫ f :=
  (sheafificationAdjunction (𝟙 R.obj)).counit.naturality f

/-- The morphism from a presheaf of modules to its sheafification is locally injective. -/
instance isLocallyInjective_toPresheaf_map_sheafificationAdjunction_unit_app
    (M : PresheafOfModules.{m} R.obj) :
    Presheaf.IsLocallyInjective J ((toPresheaf R.obj).map
      ((sheafificationAdjunction (𝟙 R.obj)).unit.app M)) :=
  inferInstanceAs (Presheaf.IsLocallyInjective J (CategoryTheory.toSheafify J M.presheaf))

/-- The cokernel of `a` is the cokernel of the sheafification of the underlying morphism of
presheaves. -/
noncomputable def isColimitCokernelCoforkSheafificationVal
    {Q P N : SheafOfModules.{m} R} (a : Q ⟶ P) (b : P ⟶ N) (hab : a ≫ b = 0)
    (hN : IsColimit (CokernelCofork.ofπ b hab)) :
    IsColimit (CokernelCofork.ofπ (sheafificationCounit P ≫ b)
      (by rw [← Category.assoc, sheafificationCounit_naturality a, Category.assoc, hab,
        comp_zero]) :
      Cofork ((sheafification.{m} (𝟙 R.obj)).map a.val) 0) := by
  refine Cofork.isColimitOfIsos _ hN _ (asIso (sheafificationCounit Q)).symm
    (asIso (sheafificationCounit P)).symm (Iso.refl N) ?_ ?_ ?_
  · dsimp only [Iso.symm_hom, asIso_inv]
    rw [IsIso.inv_comp_eq, ← Category.assoc, ← sheafificationCounit_naturality a,
      Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  · dsimp only [Iso.symm_hom, asIso_inv]
    rw [comp_zero, zero_comp]
  · simp

/-- The sheafification of the morphism from the presheaf cokernel of `a` to its cokernel is an
isomorphism. -/
theorem isIso_sheafification_map_cokernelDesc
    {Q P N : SheafOfModules.{m} R} (a : Q ⟶ P) (b : P ⟶ N) (hab : a ≫ b = 0)
    (hN : IsColimit (CokernelCofork.ofπ b hab)) (hab' : a.val ≫ b.val = 0) :
    IsIso ((sheafification.{m} (𝟙 R.obj)).map (cokernel.desc a.val b.val hab')) := by
  have key : IsIso ((sheafification.{m} (𝟙 R.obj)).map (cokernel.desc a.val b.val hab') ≫
      sheafificationCounit N) := by
    refine isIso_of_isColimit_cofork
      (isColimitOfHasCokernelOfPreservesColimit (sheafification.{m} (𝟙 R.obj)) a.val)
      (isColimitCokernelCoforkSheafificationVal a b hab hN) ?_
    have h : (sheafification.{m} (𝟙 R.obj)).map (cokernel.π a.val) ≫
        (sheafification.{m} (𝟙 R.obj)).map (cokernel.desc a.val b.val hab') =
        (sheafification.{m} (𝟙 R.obj)).map b.val := by
      rw [← Functor.map_comp, cokernel.π_desc]
    rw [Cofork.π_ofπ, Cofork.π_ofπ, ← Category.assoc _ _ (sheafificationCounit N), h]
    exact sheafificationCounit_naturality b
  exact IsIso.of_isIso_comp_right _ (sheafificationCounit N)

/-- A morphism of presheaves of modules whose sheafification is an isomorphism is locally
injective. -/
theorem isLocallyInjective_of_isIso_sheafification_map
    {M N : PresheafOfModules.{m} R.obj} (u : M ⟶ N)
    (hu : IsIso ((sheafification.{m} (𝟙 R.obj)).map u)) :
    Presheaf.IsLocallyInjective J ((toPresheaf R.obj).map u) := by
  have := hu
  have hnat : u ≫ (sheafificationAdjunction (𝟙 R.obj)).unit.app N =
      (sheafificationAdjunction (𝟙 R.obj)).unit.app M ≫
        (SheafOfModules.forget R ⋙ restrictScalars (𝟙 R.obj)).map
          ((sheafification.{m} (𝟙 R.obj)).map u) :=
    (sheafificationAdjunction (𝟙 R.obj)).unit.naturality u
  have hiso : Presheaf.IsLocallyInjective J ((toPresheaf R.obj).map
      ((SheafOfModules.forget R ⋙ restrictScalars (𝟙 R.obj)).map
        ((sheafification.{m} (𝟙 R.obj)).map u))) := inferInstance
  rw [← Presheaf.isLocallyInjective_comp_iff J ((toPresheaf R.obj).map u)
      ((toPresheaf R.obj).map ((sheafificationAdjunction (𝟙 R.obj)).unit.app N)),
    ← Functor.map_comp, hnat, Functor.map_comp]
  exact Presheaf.isLocallyInjective_comp J _ _

end PresheafOfModules

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{r}}
  [HasWeakSheafify J AddCommGrpCat.{m}] [J.WEqualsLocallyBijective AddCommGrpCat.{m}]
  {Q P N : SheafOfModules.{m} R}

/-- The morphism from the presheaf cokernel of `a` to its cokernel is locally injective. -/
theorem isLocallyInjective_toPresheaf_map_cokernelDesc
    (a : Q ⟶ P) (b : P ⟶ N) (hab : a ≫ b = 0)
    (hN : IsColimit (CokernelCofork.ofπ b hab)) (hab' : a.val ≫ b.val = 0) :
    Presheaf.IsLocallyInjective J
      ((PresheafOfModules.toPresheaf R.obj).map (cokernel.desc a.val b.val hab')) :=
  PresheafOfModules.isLocallyInjective_of_isIso_sheafification_map _
    (PresheafOfModules.isIso_sheafification_map_cokernelDesc a b hab hN hab')

/-- Two sections of the presheaf cokernel of `a` with the same image in the cokernel agree along a
covering sieve. -/
theorem exists_mem_forall_map_eq_of_cokernelDesc_app_eq
    (a : Q ⟶ P) (b : P ⟶ N) (hab : a ≫ b = 0)
    (hN : IsColimit (CokernelCofork.ofπ b hab)) (hab' : a.val ≫ b.val = 0) (Z : C)
    (x y : ((cokernel a.val).presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{m}).obj (op Z))
    (h : (Functor.whiskerRight
          ((PresheafOfModules.toPresheaf R.obj).map (cokernel.desc a.val b.val hab'))
          (CategoryTheory.forget AddCommGrpCat.{m})).app (op Z) x =
        (Functor.whiskerRight
          ((PresheafOfModules.toPresheaf R.obj).map (cokernel.desc a.val b.val hab'))
          (CategoryTheory.forget AddCommGrpCat.{m})).app (op Z) y) :
    ∃ S : Sieve Z, S ∈ J Z ∧ ∀ ⦃V : C⦄ (f : V ⟶ Z), S f →
      ((cokernel a.val).presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{m}).map f.op x =
        ((cokernel a.val).presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{m}).map f.op y := by
  have := isLocallyInjective_toPresheaf_map_cokernelDesc a b hab hN hab'
  exact Presheaf.exists_mem_forall_map_eq J (Functor.whiskerRight
    ((PresheafOfModules.toPresheaf R.obj).map (cokernel.desc a.val b.val hab'))
    (CategoryTheory.forget AddCommGrpCat.{m})) Z x y h

end SheafOfModules
