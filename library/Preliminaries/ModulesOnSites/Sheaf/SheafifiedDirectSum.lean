/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SheafifiedDirectSum.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Preliminaries.ModulesOnSites.Sheaf.UngradedRealization

/-!
# Sheafification of direct sums of presheaves of modules
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u w

namespace DCAG

/-! ### A presheaf of modules mapping locally bijectively into a sheaf of modules -/

section Sheafify

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {M₀ : PresheafOfModules.{w} R.obj} {M : SheafOfModules.{w} R} (c : M₀ ⟶ M.val)

/-- The morphism from the sheafification of `M₀` of one from `M₀` to a sheaf of modules. -/
noncomputable def sheafifyHomOfPresheafHom :
    (PresheafOfModules.sheafification (𝟙 R.obj)).obj M₀ ⟶ M :=
  (PresheafOfModules.sheafificationHomEquiv (𝟙 R.obj) (P := M₀) (F := M)).symm c

/-- `sheafifyHomOfPresheafHom` on the sheaves of abelian groups. -/
theorem toSheaf_map_sheafifyHomOfPresheafHom :
    (SheafOfModules.toSheaf.{w} R).map (sheafifyHomOfPresheafHom c) =
      (presheafToSheaf J AddCommGrpCat.{w}).map ((PresheafOfModules.toPresheaf R.obj).map c) ≫
        (CategoryTheory.sheafificationAdjunction J AddCommGrpCat.{w}).counit.app
          ((SheafOfModules.toSheaf.{w} R).obj M) :=
  (PresheafOfModules.toSheaf_map_sheafificationHomEquiv_symm (𝟙 R.obj) (P := M₀) (F := M) c).trans
    (Adjunction.homEquiv_counit
      (CategoryTheory.sheafificationAdjunction J AddCommGrpCat.{w}) _ _ _)

variable (hinj : Presheaf.IsLocallyInjective J ((PresheafOfModules.toPresheaf R.obj).map c))
  (hsurj : Presheaf.IsLocallySurjective J ((PresheafOfModules.toPresheaf R.obj).map c))

include hinj hsurj

/-- A locally bijective morphism to a sheaf induces an isomorphism from the sheafification. -/
theorem isIso_sheafifyHomOfPresheafHom : IsIso (sheafifyHomOfPresheafHom c) := by
  have := hinj
  have := hsurj
  have h : IsIso ((presheafToSheaf J AddCommGrpCat.{w}).map
      ((PresheafOfModules.toPresheaf R.obj).map c)) :=
    (J.W_iff _).mp (GrothendieckTopology.W_of_isLocallyBijective J
      ((PresheafOfModules.toPresheaf R.obj).map c))
  have : IsIso ((SheafOfModules.toSheaf.{w} R).map (sheafifyHomOfPresheafHom c)) := by
    rw [toSheaf_map_sheafifyHomOfPresheafHom]
    exact IsIso.comp_isIso' h (CategoryTheory.isIso_sheafificationAdjunction_counit _)
  exact isIso_of_reflects_iso _ (SheafOfModules.toSheaf.{w} R)

/-- A sheaf of modules with a locally bijective morphism from `M₀` is the sheafification of `M₀`. -/
noncomputable def sheafifyIsoOfLocallyBijective :
    (PresheafOfModules.sheafification (𝟙 R.obj)).obj M₀ ≅ M :=
  haveI := isIso_sheafifyHomOfPresheafHom c hinj hsurj
  asIso (sheafifyHomOfPresheafHom c)

end Sheafify

/-! ### Local bijectivity of morphisms of presheaves of modules -/

section LocallyBijective

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {R : Cᵒᵖ ⥤ RingCat.{w}}
  {M₀ M₁ M₂ : PresheafOfModules.{w} R} (f : M₀ ⟶ M₁) (g : M₁ ⟶ M₂)

/-- The composition of locally injective morphisms is locally injective. -/
lemma isLocallyInjective_toPresheaf_map_comp
    (hf : Presheaf.IsLocallyInjective J ((PresheafOfModules.toPresheaf R).map f))
    (hg : Presheaf.IsLocallyInjective J ((PresheafOfModules.toPresheaf R).map g)) :
    Presheaf.IsLocallyInjective J ((PresheafOfModules.toPresheaf R).map (f ≫ g)) := by
  have := hf
  have := hg
  rw [Functor.map_comp]
  infer_instance

/-- The composition of locally surjective morphisms is locally surjective. -/
lemma isLocallySurjective_toPresheaf_map_comp
    (hf : Presheaf.IsLocallySurjective J ((PresheafOfModules.toPresheaf R).map f))
    (hg : Presheaf.IsLocallySurjective J ((PresheafOfModules.toPresheaf R).map g)) :
    Presheaf.IsLocallySurjective J ((PresheafOfModules.toPresheaf R).map (f ≫ g)) := by
  have := hf
  have := hg
  rw [Functor.map_comp]
  infer_instance

end LocallyBijective

/-! ### Sections of a zero sheaf of modules -/

section IsZero

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}

/-- A zero sheaf of modules has only zero sections. -/
theorem subsingleton_of_isZero {M : SheafOfModules.{w} R} (hM : IsZero M) (X : Cᵒᵖ) :
    Subsingleton (M.val.obj X) := by
  have key : ∀ x : M.val.obj X, x = 0 := fun x ↦ by
    have h : (𝟙 M : M ⟶ M).val.app X x = (0 : M ⟶ M).val.app X x := by
      rw [hM.eq_of_src (𝟙 M) 0]
    have h0 : (0 : M ⟶ M).val.app X x = 0 := by
      change (0 : M.val ⟶ M.val).app X x = 0
      simp
    simpa [h0] using h
  exact subsingleton_of_forall_eq 0 key

end IsZero

/-! ### The sheafified direct sum of a family of sheaves of modules -/

section DirectSum

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {ι : Type} [DecidableEq ι] (N : ι → SheafOfModules.{w} R)

/-- The sheafifications of the presheaves of the `N i` are the `N i`. -/
noncomputable def sheafificationDirectSumComponentIso :
    Discrete.functor (fun i ↦ (N i).val) ⋙ PresheafOfModules.sheafification (𝟙 R.obj) ≅
      Discrete.functor N :=
  Discrete.natIso fun i ↦
    (asIso (PresheafOfModules.sheafificationAdjunction.{w} (𝟙 R.obj)).counit).app (N i.as)

variable [HasCoproduct N]

/-- The sheafification of the direct sum of the presheaves of the `N i` is their coproduct. -/
noncomputable def sheafifyDirectSumIso :
    (PresheafOfModules.sheafification (𝟙 R.obj)).obj (directSum fun i ↦ (N i).val) ≅ ∐ N :=
  (isColimitOfPreserves (PresheafOfModules.sheafification (𝟙 R.obj))
      (directSumIsColimit fun i ↦ (N i).val)).coconePointUniqueUpToIso
    ((IsColimit.precomposeHomEquiv (sheafificationDirectSumComponentIso N) _).symm
      (colimit.isColimit (Discrete.functor N)))

end DirectSum

/-! ### The direct sum over the nonnegative degrees -/

section Reindex

variable {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ RingCat.{w}} (P : ℤ → PresheafOfModules.{w} R)

/-- The direct sum over nonnegative degrees is contained in that over all degrees. -/
noncomputable def directSumNatToInt : directSum (fun n : ℕ ↦ P (n : ℤ)) ⟶ directSum P :=
  directSumDesc _ fun n ↦ inclHom P (n : ℤ)

/-- `directSumNatToInt` on sections. -/
noncomputable def directSumNatToIntApp (X : Cᵒᵖ) :
    DirectSumType (fun n : ℕ ↦ P (n : ℤ)) X →+ DirectSumType P X where
  toFun z := (directSumNatToInt P).app X z
  map_zero' := map_zero ((directSumNatToInt P).app X).hom
  map_add' z z' := map_add ((directSumNatToInt P).app X).hom z z'

/-- `directSumNatToIntApp` preserves homogeneous sections. -/
@[simp]
lemma directSumNatToIntApp_of (X : Cᵒᵖ) (n : ℕ) (x : (P (n : ℤ)).obj X) :
    directSumNatToIntApp P X (DirectSum.of _ n x) =
      DirectSum.of (fun m : ℤ ↦ ((P m).obj X : Type w)) (n : ℤ) x :=
  congrArg (fun f : P (n : ℤ) ⟶ directSum P ↦ f.app X x)
    (inclHom_directSumDesc (fun m : ℕ ↦ P (m : ℤ)) (fun m ↦ inclHom P (m : ℤ)) n)

/-- `directSumNatToIntApp` preserves the components of nonnegative degree. -/
lemma directSumNatToIntApp_apply_natCast (X : Cᵒᵖ) (m : ℕ)
    (z : DirectSumType (fun n : ℕ ↦ P (n : ℤ)) X) :
    directSumNatToIntApp P X z (m : ℤ) = z m := by
  induction z using DirectSum.induction_on with
  | zero => rw [map_zero, DirectSum.zero_apply, DirectSum.zero_apply]
  | of n x =>
    rw [directSumNatToIntApp_of]
    rcases eq_or_ne n m with rfl | hnm
    · rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ fun h ↦ hnm (Nat.cast_injective h).symm,
        DirectSum.of_eq_of_ne _ _ _ fun h ↦ hnm h.symm]
  | add z z' hz hz' => rw [map_add, DirectSum.add_apply, hz, hz', DirectSum.add_apply]

/-- `directSumNatToIntApp` is bijective if the family is zero in negative degrees. -/
theorem bijective_directSumNatToIntApp (X : Cᵒᵖ)
    (hP : ∀ n : ℤ, n < 0 → Subsingleton ((P n).obj X)) :
    Function.Bijective (directSumNatToIntApp P X) := by
  refine ⟨fun z z' h ↦ DirectSum.ext fun m ↦ ?_, fun y ↦ ?_⟩
  · rw [← directSumNatToIntApp_apply_natCast, ← directSumNatToIntApp_apply_natCast, h]
  induction y using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | of n x =>
    rcases lt_or_ge n 0 with hn | hn
    · have := hP n hn
      exact ⟨0, by rw [map_zero, Subsingleton.elim x 0, map_zero]⟩
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      exact ⟨DirectSum.of _ m x, directSumNatToIntApp_of P X m x⟩
  | add y y' hy hy' =>
    obtain ⟨z, rfl⟩ := hy
    obtain ⟨z', rfl⟩ := hy'
    exact ⟨z + z', map_add _ z z'⟩

variable (J : GrothendieckTopology C)
  (hP : ∀ (n : ℤ), n < 0 → ∀ X : Cᵒᵖ, Subsingleton ((P n).obj X))

include hP

/-- `directSumNatToInt` is locally injective. -/
lemma isLocallyInjective_directSumNatToInt :
    Presheaf.IsLocallyInjective J
      ((PresheafOfModules.toPresheaf R).map (directSumNatToInt P)) :=
  Presheaf.isLocallyInjective_of_injective J _ fun X ↦
    (bijective_directSumNatToIntApp P X fun n hn ↦ hP n hn X).1

/-- `directSumNatToInt` is locally surjective. -/
lemma isLocallySurjective_directSumNatToInt :
    Presheaf.IsLocallySurjective J
      ((PresheafOfModules.toPresheaf R).map (directSumNatToInt P)) :=
  Presheaf.isLocallySurjective_of_surjective J _ fun X ↦
    (bijective_directSumNatToIntApp P X fun n hn ↦ hP n hn X).2

end Reindex

/-! ### The module underlying the ungraded realization -/

namespace GradedAlgebra

section

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
  {ι : Type} [DecidableEq ι] [AddMonoid ι] {P : ι → PresheafOfModules.{w} R.obj}
  (A : GradedAlgebra P)

/-- `r • a` is the product of the image of `r` and `a`. -/
lemma smul_eq_structureMap_mul {X : Cᵒᵖ} (r : R.obj.obj X) (a : A.Total X) :
    r • a = A.structureMap X r * a := by
  have h : A.structureMap X r * a = r • (1 : A.Total X) * a := rfl
  rw [h, A.smul_mul_eq, _root_.one_mul]

variable {T : Sheaf J RingCat.{w}} (σ : R ⟶ T) (β : A.totalPresheaf ⟶ T.obj)

/-- A morphism of presheaves of rings that respects the structure morphisms is semilinear. -/
lemma map_smul_totalPresheaf (fac : A.structureHom ≫ β = σ.hom) (X : Cᵒᵖ) (r : R.obj.obj X)
    (a : A.Total X) :
    (β.app X).hom (r • a) = (σ.hom.app X).hom r * (β.app X).hom a := by
  have hr : (β.app X).hom (A.structureMap X r) = (σ.hom.app X).hom r :=
    congrArg (fun f : R.obj ⟶ T.obj ↦ (f.app X).hom r) fac
  rw [A.smul_eq_structureMap_mul]
  exact (map_mul (β.app X).hom _ _).trans (by rw [hr])

/-- The morphism from the direct sum of the pieces of a graded algebra to a sheaf of rings. -/
noncomputable def directSumHom (fac : A.structureHom ≫ β = σ.hom) :
    directSum P ⟶ ((SheafOfModules.restrictScalars.{w} σ).obj (SheafOfModules.unit T)).val where
  app X := ModuleCat.ofHom
      (Y := (ModuleCat.restrictScalars (σ.hom.app X).hom).obj
        (ModuleCat.of (T.obj.obj X) (T.obj.obj X)))
    { toFun := fun z ↦ (β.app X).hom z
      map_add' := fun z z' ↦ map_add (β.app X).hom z z'
      map_smul' := fun r z ↦ A.map_smul_totalPresheaf σ β fac X r z }
  naturality {X Y} f := by
    refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)
    exact CategoryTheory.congr_fun (β.naturality f) z

/-- `directSumHom` is locally injective if the morphism of rings is. -/
lemma isLocallyInjective_toPresheaf_map_directSumHom
    (fac : A.structureHom ≫ β = σ.hom) (hβ : Presheaf.IsLocallyInjective J β) :
    Presheaf.IsLocallyInjective J
      ((PresheafOfModules.toPresheaf R.obj).map (A.directSumHom σ β fac)) :=
  have := hβ
  ⟨fun x y h ↦ Presheaf.equalizerSieve_mem J β x y h⟩

/-- `directSumHom` is locally surjective if the morphism of rings is. -/
lemma isLocallySurjective_toPresheaf_map_directSumHom
    (fac : A.structureHom ≫ β = σ.hom) (hβ : Presheaf.IsLocallySurjective J β) :
    Presheaf.IsLocallySurjective J
      ((PresheafOfModules.toPresheaf R.obj).map (A.directSumHom σ β fac)) :=
  have := hβ
  ⟨fun s ↦ Presheaf.imageSieve_mem J β s⟩

end

end GradedAlgebra

end DCAG
