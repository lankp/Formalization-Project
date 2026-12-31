/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/
ClosedEmbeddingProjectionFormulaStalks.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkwiseIsomorphism
public import Mathlib.CategoryTheory.Limits.SmallComplete
public import Mathlib.CategoryTheory.RepresentedBy
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ClosedEmbedding
public import Preliminaries.CohomologyOfSheaves.ProjectionFormulaMap.Basic
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackTensorComparisonIso
public import Preliminaries.SheavesOfModules.Duality.ProjectionFormulaSections
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Sheaf
public import Preliminaries.SheavesOfModules.SectionsColimit.Basic
public import Preliminaries.Topology.OpensMapFinal
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChange.Sections
public import SchemeTheory.FunctorsAndMorphisms.Duality.ProjectionFormulaAffineBase
public import SchemeTheory.LimitsOfSchemes.SchemeRestriction
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Openness
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.Basic
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree

/-!
# The projection formula for a closed embedding, for sheaves of modules

Let `f : X ⟶ Y` be a morphism of ringed spaces that is a homeomorphism onto a closed subset of `Y`.
For sheaves of modules `G` on `X` and `H` on `Y`, the canonical morphism
`f_* G ⊗ H ⟶ f_*(G ⊗ f^* H)` is an isomorphism. Outside the image both stalks are zero. At `f x` the
morphism on stalks is `G_x ⊗_R H_(f x) ⟶ G_x ⊗_S (S ⊗_R H_(f x))` for `R = O_(Y, f x)` and
`S = O_(X, x)`.

## Main definitions

* `DCAG.ClosedEmbeddingProjectionFormula.stalkPushforwardEquiv`: the isomorphism
  `(f_* E)_(f x) ≅ E_x`.
* `DCAG.ClosedEmbeddingProjectionFormula.projectionFormulaIso`: the projection formula.

## Main results

* `DCAG.ClosedEmbeddingProjectionFormula.isIso_projectionFormulaMap'_of_isClosedEmbedding`: the
  morphism is an isomorphism.

## References

* [Stacks Project, Tag 0B55](https://stacks.math.columbia.edu/tag/0B55)
* [Stacks Project, Tag 01CB](https://stacks.math.columbia.edu/tag/01CB)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RingedSpaceModuleAdjunction DCAG.RingedSpace _root_.PresheafOfModules
open scoped TensorProduct CategoryTheory.Prod

universe u

noncomputable section

namespace DCAG.ProjectionFormula

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
  (G : SheafOfModules.{u} (structureRingSheaf X))
  (H : SheafOfModules.{u} (structureRingSheaf Y))

/-! ### The morphism on local sections -/

/-- The projection formula morphism on local sections, as a composite of the morphism that
corresponds to the comparison of pullback and tensor product and of the counit in the first
factor. -/
private lemma projectionFormulaMap'_app_eq (U : (Opens Y.carrier)ᵒᵖ)
    (m : ((pushforwardFunctor f).obj G).val.obj U) (k : H.val.obj U) :
    Hom.app (projectionFormulaMap' f G H).val U
        (Hom.app ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction Y.sheaf).unit.app
            (PresheafOfModules.tensorObj (O := (Y).presheaf)
            (((pushforwardFunctor f).obj G)).val (H).val)) U (m ⊗ₜ k)) =
      Hom.app (((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor
          ⟨(X).presheaf, (X).IsSheaf⟩))).map
          (((pullbackAdjunction f).counit.app G, 𝟙 ((pullbackFunctor f).obj H)) :
            ((((pullbackFunctor f).obj ((pushforwardFunctor f).obj G)),
              ((pullbackFunctor f).obj H)) : _ × _) ⟶ (G, (pullbackFunctor f).obj H))).val
        ((opensMap f).op.obj U)
        (Hom.app ((pullbackAdjunction f).homEquiv _ _
            (comparison f ((pushforwardFunctor f).obj G) H)).val U
          (Hom.app ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction Y.sheaf).unit.app
              (PresheafOfModules.tensorObj (O := (Y).presheaf)
              (((pushforwardFunctor f).obj G)).val (H).val)) U (m ⊗ₜ k))) := rfl

/-- Let `m` be a section of `f_* G` and `k` a section of `H` over an open subset `U` of `Y`. The
projection formula morphism carries `m ⊗ k` to `m ⊗ f^* k`. -/
lemma projectionFormulaMap'_unit_tmul (U : (Opens Y.carrier)ᵒᵖ)
    (m : ((pushforwardFunctor f).obj G).val.obj U) (k : H.val.obj U) :
    Hom.app (projectionFormulaMap' f G H).val U
        (Hom.app ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction Y.sheaf).unit.app
            (PresheafOfModules.tensorObj (O := (Y).presheaf)
            (((pushforwardFunctor f).obj G)).val (H).val)) U (m ⊗ₜ k)) =
      Hom.app ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction X.sheaf).unit.app
          (PresheafOfModules.tensorObj (O := (X).presheaf) (G).val
          (((pullbackFunctor f).obj H)).val))
        ((opensMap f).op.obj U) (m ⊗ₜ pullbackUnit f H U k) := by
  refine (projectionFormulaMap'_app_eq f G H U m k).trans ?_
  refine Eq.trans (congrArg
    (fun z ↦ Hom.app
        (((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨(X).presheaf, (X).IsSheaf⟩))).map
        (((pullbackAdjunction f).counit.app G, 𝟙 ((pullbackFunctor f).obj H)) :
          ((((pullbackFunctor f).obj ((pushforwardFunctor f).obj G)),
            ((pullbackFunctor f).obj H)) : _ × _) ⟶ (G, (pullbackFunctor f).obj H))).val
      ((opensMap f).op.obj U) z)
    (comparison_homEquiv_unit_tmul f ((pushforwardFunctor f).obj G) H U m k)) ?_
  refine Eq.trans (tensorSheaf_map_unit_tmul X
      ((pullbackAdjunction f).counit.app G) (𝟙 ((pullbackFunctor f).obj H))
      ((opensMap f).op.obj U)
      (pullbackUnit f ((pushforwardFunctor f).obj G) U m)
      (pullbackUnit f H U k)) ?_
  exact congrArg (fun z ↦ Hom.app
      ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction X.sheaf).unit.app
        (PresheafOfModules.tensorObj (O := (X).presheaf) (G).val (((pullbackFunctor f).obj H)).val))
      ((opensMap f).op.obj U) (z ⊗ₜ pullbackUnit f H U k))
    (counit_pullbackUnit f G U m)

end DCAG.ProjectionFormula

namespace DCAG.ClosedEmbeddingProjectionFormula

open DCAG.ProjectionFormula

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
  (G : SheafOfModules.{u} (structureRingSheaf X))
  (H : SheafOfModules.{u} (structureRingSheaf Y))

/-! ### Both stalks vanish off the image -/

/-- A tensor product with a trivial left factor is trivial. -/
private lemma tensorProduct_subsingleton_of_subsingleton_left {R M N : Type u} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Subsingleton M] :
    Subsingleton (M ⊗[R] N) := by
  have h : ∀ t : M ⊗[R] N, t = 0 := by
    intro t
    induction t using TensorProduct.inductionOn with
    | add p q hp hq => rw [hp, hq, add_zero]
    | tmul a b => rw [Subsingleton.elim a 0, TensorProduct.zero_tmul]
  exact ⟨fun a b ↦ (h a).trans (h b).symm⟩

/-- A sheaf of `O_Y`-modules as a module over `structureSheafRing Y`. It is reducible since it only
changes the form of the sheaf of rings. -/
private noncomputable abbrev atY (M : SheafOfModules.{u} (structureRingSheaf Y)) :
    SheafOfModules.{u} (structureSheafRing Y) := M

/-- The stalk of `f_* G ⊗ H` at a point outside the image of `f` is zero. -/
theorem isZero_stalk_source_of_notMemRange
    (hf : Topology.IsClosedEmbedding (ConcreteCategory.hom f.hom.base)) (y : Y.carrier)
    (hy : y ∉ Set.range (ConcreteCategory.hom f.hom.base)) :
    IsZero ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y).obj
      ((ExtensionByZeroModules.toAb (structureRingSheaf Y)).obj
        (((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor
            ⟨(Y).presheaf, (Y).IsSheaf⟩))).obj ((pushforwardFunctor f).obj G, H)))) := by
  have hpush : Subsingleton ↑(DCAG.SheafOfModules.TensorStalkRingedSpace.grpStalk Y
      (atY ((pushforwardFunctor f).obj G)).val y) :=
    ModuleCat.subsingleton_of_isZero
      (DCAG.ClosedImmersion.isZero_stalk_modulePushforward_of_notMemRange f hf G y hy)
  have hten : Subsingleton
      (TensorProduct ↑(DCAG.SheafOfModules.TensorStalkRingedSpace.ringStalk Y y)
        ↑(DCAG.SheafOfModules.TensorStalkRingedSpace.grpStalk Y
          (atY ((pushforwardFunctor f).obj G)).val y)
        ↑(DCAG.SheafOfModules.TensorStalkRingedSpace.grpStalk Y (atY H).val y)) :=
    @tensorProduct_subsingleton_of_subsingleton_left _ _ _ _ _ _ _ _ hpush
  have hsrc : Subsingleton ↑((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y).obj
      ((ExtensionByZeroModules.toAb (structureRingSheaf Y)).obj
        (((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor
            ⟨(Y).presheaf, (Y).IsSheaf⟩))).obj ((pushforwardFunctor f).obj G, H)))) :=
    @Equiv.subsingleton _ _
      (DCAG.SheafOfModules.TensorStalkRingedSpace.tensorStalkIso Y y
        (atY ((pushforwardFunctor f).obj G)) (atY H)).toEquiv hten
  exact @AddCommGrpCat.isZero_of_subsingleton _ hsrc

/-- The stalk of `f_*(G ⊗ f^* H)` at a point outside the image of `f` is zero. -/
theorem isZero_stalk_target_of_notMemRange
    (hf : Topology.IsClosedEmbedding (ConcreteCategory.hom f.hom.base)) (y : Y.carrier)
    (hy : y ∉ Set.range (ConcreteCategory.hom f.hom.base)) :
    IsZero ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y).obj
      ((ExtensionByZeroModules.toAb (structureRingSheaf Y)).obj
        ((pushforwardFunctor f).obj
            (((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor
            ⟨(X).presheaf, (X).IsSheaf⟩))).obj (G, (pullbackFunctor f).obj H))))) := by
  have htgt : Subsingleton ↑((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y).obj
      ((ExtensionByZeroModules.toAb (structureRingSheaf Y)).obj
        ((pushforwardFunctor f).obj
            (((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor
            ⟨(X).presheaf, (X).IsSheaf⟩))).obj (G, (pullbackFunctor f).obj H))))) :=
    ModuleCat.subsingleton_of_isZero
      (DCAG.ClosedImmersion.isZero_stalk_modulePushforward_of_notMemRange f hf
        (((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor
            ⟨(X).presheaf, (X).IsSheaf⟩))).obj (G, (pullbackFunctor f).obj H)) y hy)
  exact @AddCommGrpCat.isZero_of_subsingleton _ htgt

/-- The projection formula morphism is an isomorphism on the stalks at the points outside the image
of `f`. -/
@[stacks 0B55 "stalks at the points outside the image"]
theorem isIso_stalkMap_projectionFormulaMap'_of_notMemRange
    (hf : Topology.IsClosedEmbedding (ConcreteCategory.hom f.hom.base)) (y : Y.carrier)
    (hy : y ∉ Set.range (ConcreteCategory.hom f.hom.base)) :
    IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y).map
      ((ExtensionByZeroModules.toAb (structureRingSheaf Y)).map
        (projectionFormulaMap' f G H))) := by
  have hs := isZero_stalk_source_of_notMemRange f G H hf y hy
  have ht := isZero_stalk_target_of_notMemRange f G H hf y hy
  rw [hs.eq_of_src ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y).map
    ((ExtensionByZeroModules.toAb (structureRingSheaf Y)).map (projectionFormulaMap' f G H)))
    (hs.iso ht).hom]
  exact (hs.iso ht).isIso_hom

/-! ### The stalk over a point of the image -/

section InImage

open DCAG.SheafOfModules.TensorStalkRingedSpace

/-- A sheaf of `O_X`-modules as a module over `structureSheafRing X`. It is reducible since it only
changes the form of the sheaf of rings. -/
private noncomputable abbrev atX (M : SheafOfModules.{u} (structureRingSheaf X)) :
    SheafOfModules.{u} (structureSheafRing X) := M

/-- The pushforward `f_* E` as a module over `structureSheafRing Y`. It is reducible since it only
changes the form of the sheaf of rings. -/
noncomputable abbrev pushforwardAt (E : SheafOfModules.{u} (structureSheafRing X)) :
    SheafOfModules.{u} (structureSheafRing Y) :=
  (pushforwardFunctor f).obj E

variable (E : SheafOfModules.{u} (structureSheafRing X)) (x : X.carrier)

/-- The canonical homomorphism `(f_* E)_(f x) ⟶ E_x` of stalks. It is reducible since it only
abbreviates `TopCat.Presheaf.stalkPushforward`. -/
noncomputable abbrev stalkPushforwardHom :
    grpStalk Y (pushforwardAt f E).val (f.hom.base x) ⟶ grpStalk X E.val x :=
  TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} f.hom.base E.val.presheaf x

/-- The comparison carries the germ at `f x` of a section of `f_*E` over `U` to the germ at `x`
of the same section, read over `f⁻¹U`. -/
lemma stalkPushforwardHom_germ (U : Opens Y.carrier) (hU : f.hom.base x ∈ U)
    (m : (pushforwardAt f E).val.obj (op U)) :
    (stalkPushforwardHom f E x).hom
        (grpGerm Y (pushforwardAt f E).val (f.hom.base x) U hU m) =
      grpGerm X E.val x ((opensMap f).obj U) hU m :=
  TopCat.Presheaf.stalkPushforward_germ_apply AddCommGrpCat.{u} f.hom.base E.val.presheaf U x hU m

/-- The homomorphism `O_(Y, f x) ⟶ O_(X, x)` carries the germ of a section `r` to the germ of its
image in `f_* O_X`. -/
lemma stalkMap_ringGerm (U : Opens Y.carrier) (hU : f.hom.base x ∈ U)
    (r : Y.presheaf.obj (op U)) :
    (f.hom.stalkMap x).hom (ringGerm Y (f.hom.base x) U hU r) =
      ringGerm X x ((opensMap f).obj U) hU ((f.hom.c.app (op U)).hom r) :=
  congrArg (fun q ↦ (ConcreteCategory.hom q) r)
    (AlgebraicGeometry.PresheafedSpace.stalkMap_germ (C := CommRingCat.{u}) f.hom U x hU)

/-- A germ at `x` of a section over `U₁` is the germ of a section over each smaller open subset `U`
that contains `x`. -/
private lemma exists_germ_eq_of_le {C : Type (u + 1)} [Category.{u} C] [HasColimits C]
    {FC : C → C → Type*} {CC : C → Type u} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
    [ConcreteCategory.{u} C FC] {T : TopCat.{u}} (F : T.Presheaf C) {U₁ U : Opens T} (h : U ≤ U₁)
    {x : T} (hx : x ∈ U) {s : ToType (F.obj (op U₁))} {m : ToType (F.stalk x)}
    (hs : F.germ U₁ x (h hx) s = m) : ∃ t : ToType (F.obj (op U)), F.germ U x hx t = m :=
  ⟨F.map (homOfLE h).op s, (F.germ_res_apply (homOfLE h) x hx s).trans hs⟩

/-- The homomorphism `(f_* E)_(f x) ⟶ E_x` is linear over `O_(Y, f x) ⟶ O_(X, x)`. -/
lemma stalkPushforwardHom_smul (r : ringStalk Y (f.hom.base x))
    (m : grpStalk Y (pushforwardAt f E).val (f.hom.base x)) :
    (stalkPushforwardHom f E x).hom (r • m) =
      (f.hom.stalkMap x).hom r • (stalkPushforwardHom f E x).hom m := by
  obtain ⟨U₁, hU₁, r₁, hr₁⟩ := Y.presheaf.exists_germ_eq r
  obtain ⟨U₂, hU₂, m₂, hm₂⟩ :=
    DCAG.SheafOfModules.exists_grpGerm_eq Y (pushforwardAt f E).val (f.hom.base x) m
  have hU : f.hom.base x ∈ U₁ ⊓ U₂ := ⟨hU₁, hU₂⟩
  obtain ⟨s, rfl⟩ : ∃ s : Y.presheaf.obj (op (U₁ ⊓ U₂)),
      ringGerm Y (f.hom.base x) (U₁ ⊓ U₂) hU s = r :=
    exists_germ_eq_of_le (C := CommRingCat.{u}) _ inf_le_left hU hr₁
  obtain ⟨n, rfl⟩ : ∃ n : (pushforwardAt f E).val.obj (op (U₁ ⊓ U₂)),
      grpGerm Y (pushforwardAt f E).val (f.hom.base x) (U₁ ⊓ U₂) hU n = m :=
    exists_germ_eq_of_le (C := AddCommGrpCat.{u}) _ inf_le_right hU hm₂
  rw [← stalkModule_germ_smul Y (pushforwardAt f E).val (f.hom.base x) _ hU s n,
    stalkPushforwardHom_germ, stalkPushforwardHom_germ, stalkMap_ringGerm]
  exact stalkModule_germ_smul X E.val x ((opensMap f).obj (U₁ ⊓ U₂)) hU
    ((f.hom.c.app (op (U₁ ⊓ U₂))).hom s) (show E.val.obj (op ((opensMap f).obj (U₁ ⊓ U₂))) from n)

variable (hf : Topology.IsInducing (ConcreteCategory.hom f.hom.base))

/-- For a morphism `f` that is a homeomorphism onto its image, the isomorphism `(f_* E)_(f x) ≅ E_x`
of `O_(Y, f x)`-modules. -/
@[ega "0 3.4.5" "special case"]
noncomputable def stalkPushforwardEquiv :
    letI : Module ↑(ringStalk Y (f.hom.base x)) ↑(grpStalk X E.val x) :=
      Module.compHom _ (f.hom.stalkMap x).hom
    ↑(grpStalk Y (pushforwardAt f E).val (f.hom.base x)) ≃ₗ[↑(ringStalk Y (f.hom.base x))]
      ↑(grpStalk X E.val x) := by
  let _ : Module ↑(ringStalk Y (f.hom.base x)) ↑(grpStalk X E.val x) :=
    Module.compHom _ (f.hom.stalkMap x).hom
  have hiso : IsIso (stalkPushforwardHom f E x) :=
    TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
      AddCommGrpCat.{u} hf E.val.presheaf x
  exact { AddEquiv.ofBijective (ConcreteCategory.hom (stalkPushforwardHom f E x))
            (ConcreteCategory.bijective_of_isIso (stalkPushforwardHom f E x)) with
          map_smul' := stalkPushforwardHom_smul f E x }

/-- `stalkPushforwardEquiv` on a germ: it is `stalkPushforwardHom_germ`, since the equivalence is
built on that map. -/
lemma stalkPushforwardEquiv_germ (U : Opens Y.carrier) (hU : f.hom.base x ∈ U)
    (m : (pushforwardAt f E).val.obj (op U)) :
    letI : Module ↑(ringStalk Y (f.hom.base x)) ↑(grpStalk X E.val x) :=
      Module.compHom _ (f.hom.stalkMap x).hom
    stalkPushforwardEquiv f E x hf
        (grpGerm Y (pushforwardAt f E).val (f.hom.base x) U hU m) =
      grpGerm X E.val x ((opensMap f).obj U) hU m :=
  stalkPushforwardHom_germ f E x U hU m

/-- Let `A` be an `R`-algebra, `eM : M₀ ≃ M` an isomorphism of `R`-modules with `M` an `A`-module,
and `eP : P ≃ A ⊗ N` an isomorphism of `A`-modules. An additive map `M₀ ⊗_R N ⟶ M ⊗_A P` that
carries `m ⊗ n` to `eM m ⊗ eP⁻¹(1 ⊗ n)` is bijective. -/
private lemma tensorProjectionMap_bijective
    {R A M₀ M N P : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M₀] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module R M₀] [Module R M] [Module A M] [IsScalarTower R A M]
    [Module R N] [Module R P] [Module A P] [IsScalarTower R A P]
    (eM : M₀ ≃ₗ[R] M) (eP : P ≃ₗ[A] A ⊗[R] N) (g : (M₀ ⊗[R] N) →+ (M ⊗[A] P))
    (hg : ∀ (m : M₀) (n : N), g (m ⊗ₜ[R] n) = eM m ⊗ₜ[A] eP.symm ((1 : A) ⊗ₜ[R] n)) :
    Function.Bijective g := by
  let q₁ : (M₀ ⊗[R] N) ≃ₗ[R] M ⊗[R] N := TensorProduct.congr eM (LinearEquiv.refl R N)
  let q₂ : (M ⊗[R] N) ≃ₗ[R] M ⊗[A] (A ⊗[R] N) :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R A A M N).symm.restrictScalars R
  let q₃ : (M ⊗[A] (A ⊗[R] N)) ≃ₗ[R] M ⊗[A] P :=
    (TensorProduct.congr (LinearEquiv.refl A M) eP.symm).restrictScalars R
  let q := (q₁.trans q₂).trans q₃
  have hgq : ⇑g = q := by
    funext z
    induction z using TensorProduct.inductionOn with
    | tmul m n => exact (hg m n).trans (by simp [q, q₁, q₂, q₃])
    | add z w hz hw => rw [map_add, map_add, hz, hw]
  rw [hgq]
  exact q.bijective

variable (K : SheafOfModules.{u} (structureSheafRing Y))

/-- The projection formula morphism as a morphism of modules over `structureSheafRing Y`. It is
reducible since it only changes the form of the sheaf of rings. -/
private noncomputable abbrev projectionFormulaMapAt :
    (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨((Y)).presheaf, ((Y)).IsSheaf⟩).obj
        ((pushforwardAt f E))).obj (K)) ⟶
      pushforwardAt f
        ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨((X)).presheaf, ((X)).IsSheaf⟩).obj (E)).obj
            ((pullbackSheaf f K)))) :=
  projectionFormulaMap' f E K

/-- The sheaf `E ⊗ f^* K`. It is reducible since it only abbreviates a value of `sheafTensor`. -/
private noncomputable abbrev tensorPullback : SheafOfModules.{u} (structureSheafRing X) :=
  ((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf, X.IsSheaf⟩).obj E).obj (pullbackSheaf f K)

/-- The sheaf `f_* E ⊗ K`. It is reducible since it only abbreviates a value of `sheafTensor`. -/
private noncomputable abbrev pushforwardTensor : SheafOfModules.{u} (structureSheafRing Y) :=
  ((DCAG.SheafOfModules.Tensor.sheafTensor ⟨Y.presheaf, Y.IsSheaf⟩).obj (pushforwardAt f E)).obj K

/-- The homomorphism of stalks `(f_* E ⊗ K)_(f x) ⟶ E_x ⊗ (f^* K)_x` given by the projection formula
morphism. -/
private noncomputable def stalkProjectionHom :
    grpStalk Y (pushforwardTensor f E K).val (f.hom.base x) →+
      grpStalk X E.val x ⊗[ringStalk X x] grpStalk X (pullbackSheaf f K).val x :=
  (tensorStalkIso X x E (pullbackSheaf f K)).toAddMonoidHom.comp
    ((stalkPushforwardHom f (tensorPullback f E K) x).hom.comp
      (stalkMapL Y (pushforwardTensor f E K).val (pushforwardAt f (tensorPullback f E K)).val
        (projectionFormulaMapAt f E K).val (f.hom.base x)).toAddMonoidHom)

/-- The homomorphism `stalkProjectionHom` carries the germ of `m ⊗ n` to the tensor product of the
germs of `m` and `f^* n`. -/
private lemma stalkProjectionHom_germ (U : Opens Y.carrier) (hU : f.hom.base x ∈ U)
    (m : (pushforwardAt f E).val.obj (op U)) (n : K.val.obj (op U)) :
    stalkProjectionHom f E x K ((tensorStalkIso Y (f.hom.base x) (pushforwardAt f E) K).symm
        (grpGerm Y (pushforwardAt f E).val (f.hom.base x) U hU m ⊗ₜ
          grpGerm Y K.val (f.hom.base x) U hU n)) =
      grpGerm X E.val x ((opensMap f).obj U) hU m ⊗ₜ
        grpGerm X (pullbackSheaf f K).val x ((opensMap f).obj U) hU
          (pullbackUnit f K (op U) n) := by
  rw [← tensorStalkIso_germ Y (f.hom.base x) (pushforwardAt f E) K U hU m n,
    LinearEquiv.symm_apply_apply]
  refine (congrArg (fun z ↦ tensorStalkIso X x E (pullbackSheaf f K)
    ((stalkPushforwardHom f (tensorPullback f E K) x).hom z))
      ((DCAG.SheafOfModules.TensorStalkRingedSpace.stalkMapL_germ Y
        (projectionFormulaMapAt f E K).val (f.hom.base x) U hU
        _).trans (congrArg (fun t ↦ grpGerm Y (pushforwardAt f (tensorPullback f E K)).val
          (f.hom.base x) U hU t) (projectionFormulaMap'_unit_tmul f E K (op U) m n)))).trans ?_
  refine (congrArg (tensorStalkIso X x E (pullbackSheaf f K))
    (stalkPushforwardHom_germ f (tensorPullback f E K) x U hU _)).trans ?_
  exact tensorStalkIso_germ X x E (pullbackSheaf f K) ((opensMap f).obj U) hU
    (show E.val.obj (op ((opensMap f).obj U)) from m) (pullbackUnit f K (op U) n)

include hf in
/-- The homomorphism `stalkProjectionHom` is bijective. -/
private lemma stalkProjectionHom_bijective : Function.Bijective (stalkProjectionHom f E x K) := by
  let _ : Algebra (ringStalk Y (f.hom.base x)) (ringStalk X x) := (f.hom.stalkMap x).hom.toAlgebra
  let _ : Module (ringStalk Y (f.hom.base x)) (grpStalk X E.val x) :=
    Module.compHom _ (f.hom.stalkMap x).hom
  let _ : Module (ringStalk Y (f.hom.base x)) (grpStalk X (pullbackSheaf f K).val x) :=
    Module.compHom _ (f.hom.stalkMap x).hom
  let _ : IsScalarTower (ringStalk Y (f.hom.base x)) (ringStalk X x) (grpStalk X E.val x) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  let _ : IsScalarTower (ringStalk Y (f.hom.base x)) (ringStalk X x)
      (grpStalk X (pullbackSheaf f K).val x) := .of_algebraMap_smul fun _ _ ↦ rfl
  let eS := tensorStalkIso Y (f.hom.base x) (pushforwardAt f E) K
  refine (Function.Bijective.of_comp_iff _ eS.symm.bijective).1 (tensorProjectionMap_bijective
    (stalkPushforwardEquiv f E x hf) (pullbackStalkEquiv f K x)
    ((stalkProjectionHom f E x K).comp eS.symm.toAddMonoidHom) fun m n ↦ ?_)
  obtain ⟨U₁, hU₁, m₁, hm₁⟩ :=
    DCAG.SheafOfModules.exists_grpGerm_eq Y (pushforwardAt f E).val (f.hom.base x) m
  obtain ⟨U₂, hU₂, n₂, hn₂⟩ := DCAG.SheafOfModules.exists_grpGerm_eq Y K.val (f.hom.base x) n
  have hU : f.hom.base x ∈ U₁ ⊓ U₂ := ⟨hU₁, hU₂⟩
  obtain ⟨m', rfl⟩ : ∃ m' : (pushforwardAt f E).val.obj (op (U₁ ⊓ U₂)),
      grpGerm Y (pushforwardAt f E).val (f.hom.base x) (U₁ ⊓ U₂) hU m' = m :=
    exists_germ_eq_of_le (C := AddCommGrpCat.{u}) _ inf_le_left hU hm₁
  obtain ⟨n', rfl⟩ : ∃ n' : K.val.obj (op (U₁ ⊓ U₂)),
      grpGerm Y K.val (f.hom.base x) (U₁ ⊓ U₂) hU n' = n :=
    exists_germ_eq_of_le (C := AddCommGrpCat.{u}) _ inf_le_right hU hn₂
  refine (stalkProjectionHom_germ f E x K _ hU m' n').trans ?_
  exact congrArg₂ (· ⊗ₜ ·) (stalkPushforwardEquiv_germ f E x hf _ hU m').symm
    (pullbackStalkEquiv_symm_one_tmul f K x _ hU n').symm

include hf in
/-- The projection formula morphism is an isomorphism on the stalks at the points `f x`. -/
@[stacks 0B55 "stalks at the points of the image"]
theorem isIso_stalkMap_projectionFormulaMap'_of_memRange :
    IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (f.hom.base x)).map
      ((ExtensionByZeroModules.toAb (structureRingSheaf Y)).map
        (projectionFormulaMap' f E K))) := by
  have hiso : IsIso (stalkPushforwardHom f (tensorPullback f E K) x) :=
    TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
      AddCommGrpCat.{u} hf (tensorPullback f E K).val.presheaf x
  have h := stalkProjectionHom_bijective f E x hf K
  exact (ConcreteCategory.isIso_iff_bijective _).2
    (((tensorStalkIso X x E (pullbackSheaf f K)).bijective.comp
      (ConcreteCategory.bijective_of_isIso (stalkPushforwardHom f (tensorPullback f E K) x))
        ).of_comp_iff' _ |>.1 h)

end InImage

/-! ### The projection formula for a closed embedding -/

/-- Let `f : X ⟶ Y` be a morphism of ringed spaces that is a homeomorphism onto a closed subset. For
sheaves of modules `G` on `X` and `H` on `Y`, the morphism `f_* G ⊗ H ⟶ f_*(G ⊗ f^* H)` is an
isomorphism. -/
@[stacks 0B55 "for sheaves of modules",
  sga "3 VIB 11.5" "Clause (a), special case"]
theorem isIso_projectionFormulaMap'_of_isClosedEmbedding
    (hf : Topology.IsClosedEmbedding (ConcreteCategory.hom f.hom.base)) :
    IsIso (projectionFormulaMap' f G H) := by
  refine ExtensionByZeroModules.isIso_of_stalk_isIso (structureRingSheaf Y)
    (projectionFormulaMap' f G H) fun y ↦ ?_
  by_cases hy : y ∈ Set.range (ConcreteCategory.hom f.hom.base)
  · obtain ⟨x, rfl⟩ := hy
    exact isIso_stalkMap_projectionFormulaMap'_of_memRange f (atX G) x hf.isInducing (atY H)
  · exact isIso_stalkMap_projectionFormulaMap'_of_notMemRange f G H hf y hy

/-- For a homeomorphism `f` onto a closed subset, the isomorphism `f_* G ⊗ H ≅ f_*(G ⊗ f^* H)`. -/
noncomputable def projectionFormulaIso
    (hf : Topology.IsClosedEmbedding (ConcreteCategory.hom f.hom.base)) :
    ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨(Y).presheaf, (Y).IsSheaf⟩))).obj ((pushforwardFunctor f).obj G, H) ≅
      (pushforwardFunctor f).obj (((Functor.uncurry.obj
          (DCAG.SheafOfModules.Tensor.sheafTensor ⟨(X).presheaf, (X).IsSheaf⟩))).obj (G,
          (pullbackFunctor f).obj H)) :=
  have := isIso_projectionFormulaMap'_of_isClosedEmbedding f G H hf
  asIso (projectionFormulaMap' f G H)

end DCAG.ClosedEmbeddingProjectionFormula

end

end
