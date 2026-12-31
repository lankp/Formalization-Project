/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/BigSiteColimits/PresentationLifting.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.CategoryTheory.Limits.Shapes.CombinedProducts
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentCokernels

/-!
# Lifts of morphisms from coproducts of copies of the structure sheaf

## Main definitions

* `ModuleCat.uliftSelfGen`, `ModuleCat.uliftSelfHom`: the generator `1` of a ring in a higher
  universe, and the linear map that sends it to a given element.
* `PresheafOfModules.overTerminal`: the restrictions of a section over a terminal object.
* `PresheafOfModules.sectionsEquivObjOfIsTerminal`: global sections are the sections over a terminal
  object.
* `SheafOfModules.fromUliftUnit`, `SheafOfModules.uliftUnitHomEquiv`: morphisms from the structure
  sheaf are the sections over a terminal object.

## Main results

* `SheafOfModules.exists_lift_cofan_of_surjective_val_app`: a morphism from a coproduct of copies of
  the structure sheaf lifts along a morphism that is surjective on the sections over a terminal
  object.
* `SheafOfModules.HasGlobalPresentation.of_isColimit_cokernelCofork_of_surjective_val_app`: a global
  presentation of a cokernel.

## References

* [Stacks Project, Tag 0GNB](https://stacks.math.columbia.edu/tag/0GNB)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe w u v r m t

namespace CategoryTheory.Limits

/-- A morphism from a coproduct lifts along `b` if every morphism from a summand does. -/
theorem exists_lift_of_isColimit_cofan {D : Type u} [Category.{v} D] {I : Type w}
    {O F P N : D} {ν : ∀ _ : I, O ⟶ F} (hF : IsColimit (Cofan.mk F ν)) {b : P ⟶ N}
    (hb : ∀ h : O ⟶ N, ∃ k : O ⟶ P, k ≫ b = h) (g : F ⟶ N) :
    ∃ l : F ⟶ P, l ≫ b = g := by
  choose k hk using fun i ↦ hb (ν i ≫ g)
  refine ⟨Cofan.IsColimit.desc hF k, Cofan.IsColimit.hom_ext hF _ _ fun i ↦ ?_⟩
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ b) (Cofan.IsColimit.fac hF k i)).trans (hk i))

end CategoryTheory.Limits

namespace ModuleCat

/-- The element `1` of a ring in a higher universe. -/
def uliftSelfGen (A : RingCat.{r}) : ULift.{t} A := ULift.up 1

/-- Every element of the lift of a ring is a multiple of `uliftSelfGen`. -/
@[simp]
lemma smul_uliftSelfGen {A : RingCat.{r}} (a : ULift.{t} A) :
    a.down • uliftSelfGen.{r, t} A = a :=
  ULift.ext (mul_one a.down)

/-- The linear map from the lift of `A` to `M` that sends `uliftSelfGen` to `y`. -/
noncomputable def uliftSelfHom {A : RingCat.{r}} (M : ModuleCat.{max t r} A) (y : M) :
    ModuleCat.of A (ULift.{t} A) ⟶ M :=
  ModuleCat.ofHom ((LinearMap.toSpanSingleton A M y).comp
    (ULift.moduleEquiv (R := A) (M := A)).toLinearMap)

/-- The map `uliftSelfHom M y` sends `a` to `a • y`. -/
@[simp]
lemma uliftSelfHom_apply {A : RingCat.{r}} (M : ModuleCat.{max t r} A) (y : M)
    (a : ULift.{t} A) : uliftSelfHom.{r, t} M y a = a.down • y := rfl

/-- The map `uliftSelfHom M y` sends `uliftSelfGen` to `y`. -/
@[simp]
lemma uliftSelfHom_uliftSelfGen {A : RingCat.{r}} (M : ModuleCat.{max t r} A) (y : M) :
    uliftSelfHom.{r, t} M y (uliftSelfGen.{r, t} A) = y := one_smul _ y

/-- Every linear map from the lift of a ring is `uliftSelfHom` of the image of `uliftSelfGen`. -/
lemma uliftSelfHom_eq {A : RingCat.{r}} {M : ModuleCat.{max t r} A}
    (g : ModuleCat.of A (ULift.{t} A) ⟶ M) :
    uliftSelfHom.{r, t} M (g (uliftSelfGen.{r, t} A)) = g := by
  apply ModuleCat.hom_ext
  ext a
  rw [uliftSelfHom_apply, ← map_smul g.hom, smul_uliftSelfGen]

end ModuleCat

namespace PresheafOfModules

variable {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ RingCat.{r}}

/-- The restriction to `Y` of a section over a terminal object. -/
noncomputable def overTerminal (M : PresheafOfModules.{w} R) {Z : C} (hZ : IsTerminal Z)
    (x : M.obj (op Z)) (Y : Cᵒᵖ) : M.obj Y :=
  M.map (hZ.from Y.unop).op x

/-- The sections `overTerminal` are compatible with restriction. -/
lemma overTerminal_map (M : PresheafOfModules.{w} R) {Z : C} (hZ : IsTerminal Z)
    (x : M.obj (op Z)) {Y Y' : Cᵒᵖ} (f : Y ⟶ Y') :
    M.map f (M.overTerminal hZ x Y) = M.overTerminal hZ x Y' := by
  rw [overTerminal, overTerminal, ← map_comp_apply]
  exact M.congr_map_apply (Quiver.Hom.unop_inj (hZ.hom_ext _ _)) x

/-- The global section given by a section over a terminal object. -/
noncomputable def sectionsOfIsTerminal (M : PresheafOfModules.{w} R) {Z : C}
    (hZ : IsTerminal Z) (x : M.obj (op Z)) : M.sections :=
  sectionsMk (M.overTerminal hZ x) (fun {_ _} f ↦ M.overTerminal_map hZ x f)

/-- The restriction of a section over the terminal object to this object is the section itself. -/
lemma overTerminal_self (M : PresheafOfModules.{w} R) {Z : C} (hZ : IsTerminal Z)
    (x : M.obj (op Z)) : M.overTerminal hZ x (op Z) = x := by
  rw [overTerminal]
  refine (M.congr_map_apply
    (congrArg Quiver.Hom.op (hZ.hom_ext (hZ.from Z) (𝟙 Z))) x).trans ?_
  rw [op_id]
  exact CategoryTheory.congr_fun (M.map_id (op Z)) x

/-- The global sections of a presheaf of modules are its sections over a terminal object. -/
noncomputable def sectionsEquivObjOfIsTerminal (M : PresheafOfModules.{w} R) {Z : C}
    (hZ : IsTerminal Z) : M.sections ≃ M.obj (op Z) where
  toFun s := s.val (op Z)
  invFun := M.sectionsOfIsTerminal hZ
  left_inv s := sections_ext _ _ fun _ ↦ sections_property s _
  right_inv := M.overTerminal_self hZ

end PresheafOfModules

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{r}}

/-- The unit section of the structure sheaf in a higher universe. -/
def uliftUnitGen (R : Sheaf J RingCat.{r}) (Y : Cᵒᵖ) :
    (uliftForPresentation.{u, v, r, r, t} (unit R)).val.obj Y :=
  ModuleCat.uliftSelfGen.{r, t} (R.obj.obj Y)

/-- The sections `uliftUnitGen` are compatible with restriction. -/
lemma uliftForPresentation_unit_val_map_uliftUnitGen {Y Y' : Cᵒᵖ} (f : Y ⟶ Y') :
    (uliftForPresentation.{u, v, r, r, t} (unit R)).val.map f
        (uliftUnitGen.{u, v, r, t} R Y) = uliftUnitGen.{u, v, r, t} R Y' :=
  congrArg ULift.up (PresheafOfModules.unit_map_one (R := R.obj) f)

/-- The morphism from the structure sheaf that sends the unit section to a given section over a
terminal object. -/
noncomputable def fromUliftUnit {X : SheafOfModules.{max t r} R} {Z : C} (hZ : IsTerminal Z)
    (x : X.val.obj (op Z)) : uliftForPresentation.{u, v, r, r, t} (unit R) ⟶ X where
  val :=
    { app := fun Y ↦ ModuleCat.uliftSelfHom.{r, t} (X.val.obj Y) (X.val.overTerminal hZ x Y)
      naturality := fun {Y Y'} f ↦ by
        have key : ∀ a : ULift.{t} (R.obj.obj Y),
            ModuleCat.uliftSelfHom.{r, t} (X.val.obj Y') (X.val.overTerminal hZ x Y')
                (ULift.up (R.obj.map f a.down)) =
              X.val.map f (ModuleCat.uliftSelfHom.{r, t} (X.val.obj Y)
                (X.val.overTerminal hZ x Y) a) := fun a ↦ by
          rw [ModuleCat.uliftSelfHom_apply, ModuleCat.uliftSelfHom_apply,
            PresheafOfModules.map_smul, X.val.overTerminal_map hZ x f]
          rfl
        apply ModuleCat.hom_ext
        ext a
        exact key a }

/-- The morphism `fromUliftUnit` on the sections over `Y`. -/
lemma fromUliftUnit_val_app {X : SheafOfModules.{max t r} R} {Z : C} (hZ : IsTerminal Z)
    (x : X.val.obj (op Z)) (Y : Cᵒᵖ) :
    (fromUliftUnit.{u, v, r, t} hZ x).val.app Y =
      ModuleCat.uliftSelfHom.{r, t} (X.val.obj Y) (X.val.overTerminal hZ x Y) := rfl

/-- A morphism from the structure sheaf is `fromUliftUnit` of the image of the unit section. -/
lemma fromUliftUnit_val_app_uliftUnitGen {X : SheafOfModules.{max t r} R} {Z : C}
    (hZ : IsTerminal Z) (φ : uliftForPresentation.{u, v, r, r, t} (unit R) ⟶ X) :
    fromUliftUnit.{u, v, r, t} hZ (φ.val.app (op Z) (uliftUnitGen.{u, v, r, t} R (op Z))) = φ := by
  have h2 : ∀ Y : Cᵒᵖ,
      X.val.overTerminal hZ (φ.val.app (op Z) (uliftUnitGen.{u, v, r, t} R (op Z))) Y =
        φ.val.app Y (uliftUnitGen.{u, v, r, t} R Y) := fun Y ↦ by
    rw [PresheafOfModules.overTerminal, ← PresheafOfModules.naturality_apply,
      uliftForPresentation_unit_val_map_uliftUnitGen.{u, v, r, t}]
  refine (forget R).map_injective (PresheafOfModules.hom_ext fun Y ↦ ?_)
  exact (congrArg (ModuleCat.uliftSelfHom.{r, t} (X.val.obj Y)) (h2 Y)).trans
    (ModuleCat.uliftSelfHom_eq (A := R.obj.obj Y) (φ.val.app Y))

/-- The morphisms from the structure sheaf to `X` are the sections of `X` over a terminal object. -/
noncomputable def uliftUnitHomEquiv {Z : C} (hZ : IsTerminal Z) (X : SheafOfModules.{max t r} R) :
    (uliftForPresentation.{u, v, r, r, t} (unit R) ⟶ X) ≃ X.val.obj (op Z) where
  toFun φ := φ.val.app (op Z) (uliftUnitGen.{u, v, r, t} R (op Z))
  invFun := fromUliftUnit.{u, v, r, t} hZ
  left_inv := fromUliftUnit_val_app_uliftUnitGen.{u, v, r, t} hZ
  right_inv x := by
    change ModuleCat.uliftSelfHom.{r, t} (X.val.obj (op Z)) (X.val.overTerminal hZ x (op Z))
      (ModuleCat.uliftSelfGen.{r, t} (R.obj.obj (op Z))) = x
    rw [ModuleCat.uliftSelfHom_uliftSelfGen, X.val.overTerminal_self hZ]

/-- The bijection `uliftUnitHomEquiv` is natural in the target. -/
lemma uliftUnitHomEquiv_comp {Z : C} (hZ : IsTerminal Z) {X Y : SheafOfModules.{max t r} R}
    (φ : uliftForPresentation.{u, v, r, r, t} (unit R) ⟶ X) (p : X ⟶ Y) :
    uliftUnitHomEquiv.{u, v, r, t} hZ Y (φ ≫ p) =
      p.val.app (op Z) (uliftUnitHomEquiv.{u, v, r, t} hZ X φ) := rfl

/-- A morphism from the structure sheaf lifts along a morphism that is surjective on the sections
over a terminal object. -/
theorem exists_lift_of_surjective_val_app {P N : SheafOfModules.{max t r} R} {b : P ⟶ N}
    {Z : C} (hZ : IsTerminal Z) (hb : Function.Surjective (b.val.app (op Z)))
    (h : uliftForPresentation.{u, v, r, r, t} (unit R) ⟶ N) :
    ∃ k : uliftForPresentation.{u, v, r, r, t} (unit R) ⟶ P, k ≫ b = h := by
  obtain ⟨x, hx⟩ := hb (uliftUnitHomEquiv.{u, v, r, t} hZ N h)
  refine ⟨fromUliftUnit.{u, v, r, t} hZ x,
    (uliftUnitHomEquiv.{u, v, r, t} hZ N).injective ?_⟩
  rw [uliftUnitHomEquiv_comp,
    show uliftUnitHomEquiv.{u, v, r, t} hZ P (fromUliftUnit.{u, v, r, t} hZ x) = x from
      (uliftUnitHomEquiv.{u, v, r, t} hZ P).apply_symm_apply x, hx]

/-- A morphism from a coproduct of copies of the structure sheaf lifts along a morphism that is
surjective on the sections over a terminal object. -/
theorem exists_lift_cofan_of_surjective_val_app {I : Type w} {P N F : SheafOfModules.{max t r} R}
    {ν : ∀ _ : I, uliftForPresentation.{u, v, r, r, t} (unit R) ⟶ F}
    (hF : IsColimit (Cofan.mk F ν)) {b : P ⟶ N} {Z : C} (hZ : IsTerminal Z)
    (hb : Function.Surjective (b.val.app (op Z))) (g : F ⟶ N) :
    ∃ l : F ⟶ P, l ≫ b = g :=
  exists_lift_of_isColimit_cofan hF (exists_lift_of_surjective_val_app.{u, v, r, t} hZ hb) g

/-- Let `T` be the cokernel of `f : M ⟶ N`. If `N` has a global presentation `Q ⟶ P ⟶ N` with
`P ⟶ N` surjective on the sections over a terminal object, and `M` is a quotient of a coproduct of
copies of the structure sheaf, then `T` has a global presentation. -/
theorem HasGlobalPresentation.of_isColimit_cokernelCofork_of_surjective_val_app
    {M N T : SheafOfModules.{m} R} {f : M ⟶ N} {π : N ⟶ T}
    {I K I' : Type (max u v r m)} {P Q F : SheafOfModules.{max u v r m} R}
    {ι : ∀ _ : I,
      uliftForPresentation.{u, v, r, r, max u v m} (SheafOfModules.unit R) ⟶ P}
    {κ : ∀ _ : K,
      uliftForPresentation.{u, v, r, r, max u v m} (SheafOfModules.unit R) ⟶ Q}
    {ν : ∀ _ : I',
      uliftForPresentation.{u, v, r, r, max u v m} (SheafOfModules.unit R) ⟶ F}
    (hP : IsColimit (Cofan.mk P ι)) (hQ : IsColimit (Cofan.mk Q κ))
    (hF : IsColimit (Cofan.mk F ν)) [HasBinaryCoproduct Q F]
    {a : Q ⟶ P} {b : P ⟶ uliftForPresentation.{u, v, r, m, max u v r} N}
    (hab : a ≫ b = 0) (hb : IsColimit (CokernelCofork.ofπ b hab))
    {Z : C} (hZ : IsTerminal Z) (hbΓ : Function.Surjective (b.val.app (op Z)))
    {p : F ⟶ uliftForPresentation.{u, v, r, m, max u v r} M} [Epi p]
    (hfπ : uliftForPresentationMap.{u, v, r, m, max u v r} f ≫
      uliftForPresentationMap.{u, v, r, m, max u v r} π = 0)
    (hπ : IsColimit (CokernelCofork.ofπ
      (uliftForPresentationMap.{u, v, r, m, max u v r} π) hfπ)) :
    HasGlobalPresentation T :=
  have ⟨_, hl⟩ := exists_lift_cofan_of_surjective_val_app hF hZ hbΓ
    (p ≫ uliftForPresentationMap.{u, v, r, m, max u v r} f)
  HasGlobalPresentation.of_isColimit_cokernelCofork_of_lift hP hQ hF hab hb hl hfπ hπ

end SheafOfModules
