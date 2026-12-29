/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/IteratedDerivedChangeOfRings.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Homology.BifunctorAssociator
public import Mathlib.Algebra.Homology.BifunctorFlip
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Preliminaries.MoreOnAlgebra.KFlat.ChosenResolution
public import Preliminaries.MoreOnAlgebra.KFlat.Iso
public import Preliminaries.MoreOnAlgebra.KFlat.LargeUniverse
public import Preliminaries.MoreOnAlgebra.KFlat.QuasiIso
public import Preliminaries.MoreOnAlgebra.KFlat.ScalarBaseChange
public import Preliminaries.MoreOnAlgebra.TensorComplex.Monoidal
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRings
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorLargeUniverse
public import Preliminaries.Tags.StacksAttribute

@[expose] public noncomputable section

/-!
# Iterated derived change of rings

Let `A → B → C` be ring maps, let `N` be a complex of `B`-modules and `K` a complex of
`C`-modules. A complex of `A`-modules can be tensored with `N` over `A` and the result then
tensored with `K` over `B`; it can also be tensored in one step against the single right factor
`N ⊗_B K`; and the two right factors can be interchanged, at the cost of the Koszul sign. This
file proves that all three derived constructions agree, that each comparison is the *unique*
one compatible with the specified counits of the derived change-of-rings construction, and that
the resulting identification factors as derived extension of scalars followed by derived
tensoring over `C`.

This is the mathematics of `Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRings` one step further
out:
that file builds, for a single ring map, the derived tensor-total functor with its counit and its
change-of-rings factorization; here two such constructions are composed.

As in the source argument the two right factors are replaced by K-flat complexes before any
ordinary triple tensor product is formed, so no derived triple tensor product of possibly
nonflat factors is ever needed. The replacements are the chosen ones of
`CochainComplex.KFlat.chosenResolution`, and the ordinary associator and interchange are pinned
down on homogeneous tensor generators through the `tensorElement` projections of the two
constructions. The derived comparisons are then characterized by commuting with the counits, and
that characterization is what makes them canonical rather than merely existent.

The three ring universes are independent, and the common module universe, which holds the
modules of all three rings, is independent of them as well. K-flatness at that generality is
`CochainComplex.KFlat`.

## Main definitions

* `CochainComplex.DerivedTensor.IteratedChangeOfRings.compositeCounit`: the counit of an
  iterated derived tensor product, as an explicit composite of the two specified counits.
* `CochainComplex.DerivedTensor.IteratedChangeOfRings.doubleBaseChangeIso`: the associativity
  isomorphism `(- ⊗ᴸ_A N) ⋙ (- ⊗ᴸ_B K) ≅ - ⊗ᴸ_A (N ⊗ᴸ_B K)`.

## Implementation notes

Mathlib's monoidal structure on `ModuleCat` requires the module universe to agree with the
ring's, and instance search reaches it before the lifted structure of
`Preliminaries.ModulesOnSites.Monoidal.LargeUniverse`. A universe unification failure
there is not read as "this instance does not apply", so the search does not fall through to the
lifted one; the lifted instances are therefore installed by hand at every point where a tensor
product of large-universe modules is formed.

The declarations between `compositeCounit` and the main theorem are private auxiliaries of its
proof: the ordinary associator and interchange of the tensor-total complex, their element-level
normalizations, and the two left-derived-functor recognition principles. The flip isomorphism of
the tensor-total complex and the preservation of quasi-isomorphisms by `TleftCochain` come from
`Preliminaries.MoreOnAlgebra.Tor.DerivedTensorLargeUniverse` rather than being rebuilt here.

## References

* [The Stacks Project, Tag 08YU](https://stacks.math.columbia.edu/tag/08YU)
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct ChangeOfRings

universe uA uB uC v uR uS w

namespace CochainComplex.DerivedTensor.IteratedChangeOfRings

attribute [local instance] HasDerivedCategory.standard

/-- The counit of an iterated derived tensor product: the composite of the two specified counits
of the constructions being iterated, whiskered into place. It is an actual composite of named
counits, not an abstract comparison, and it is what pins the iterated comparison down. -/
public def compositeCounit
    {A : Type uA} {B : Type uB} {C : Type uC} [CommRing A] [CommRing B] [CommRing C]
    {f : A →+* B} {g : B →+* C}
    {N : CochainComplex (ModuleCat.{max v uA uB uC} B) ℤ}
    {K : CochainComplex (ModuleCat.{max v uA uB uC} C) ℤ}
    (S : DerivedTensorChangeOfRings.{uA, uB, max v uA uB uC} f N)
    (T : DerivedTensorChangeOfRings.{uB, uC, max v uA uB uC} g K) :
    DerivedCategory.Q ⋙ (S.F ⋙ T.F) ⟶
      (S.directTensor ⋙ T.directTensor) ⋙ DerivedCategory.Q :=
  (Functor.associator _ _ _).inv ≫ Functor.whiskerRight S.alphaF T.F ≫
    (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft S.directTensor T.alphaF ≫
    (Functor.associator _ _ _).inv

private lemma isIso_of_isIso_app_kFlat
    {R : Type uA} [CommRing R] {D : Type*} [Category* D]
    {F G : DerivedCategory (ModuleCat.{max v uA} R) ⥤ D} (t : F ⟶ G)
    (ht : ∀ M : CochainComplex (ModuleCat.{max v uA} R) ℤ,
      CochainComplex.KFlat.{uA, v} M → IsIso (t.app (DerivedCategory.Q.obj M))) : IsIso t := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro X
  rw [← NatTrans.isIso_app_iff_of_iso t (DerivedCategory.Q.objObjPreimageIso X)]
  let M := DerivedCategory.Q.objPreimage X
  let P := CochainComplex.KFlat.chosenResolution M
  have : QuasiIso P.π := P.quasiIso
  have : IsIso (DerivedCategory.Q.map P.π) := by
    rw [DerivedCategory.isIso_Q_map_iff_quasiIso]
    infer_instance
  have := ht P.complex P.kFlat
  rw [← isIso_comp_left_iff (F.map (DerivedCategory.Q.map P.π)), t.naturality]
  infer_instance

private lemma isLeftDerivedFunctor_of_isIso_app_kFlat
    {R : Type uA} [CommRing R] {D : Type*} [Category* D]
    (T : CochainComplex (ModuleCat.{max v uA} R) ℤ ⥤ D)
    (F G : DerivedCategory (ModuleCat.{max v uA} R) ⥤ D)
    (α : DerivedCategory.Q ⋙ F ⟶ T) (β : DerivedCategory.Q ⋙ G ⟶ T)
    [F.IsLeftDerivedFunctor α
      (HomologicalComplex.quasiIso (ModuleCat.{max v uA} R) (ComplexShape.up ℤ))]
    (hα : ∀ M : CochainComplex (ModuleCat.{max v uA} R) ℤ,
      CochainComplex.KFlat.{uA, v} M → IsIso (α.app M))
    (hβ : ∀ M : CochainComplex (ModuleCat.{max v uA} R) ℤ,
      CochainComplex.KFlat.{uA, v} M → IsIso (β.app M)) :
    G.IsLeftDerivedFunctor β
      (HomologicalComplex.quasiIso (ModuleCat.{max v uA} R) (ComplexShape.up ℤ)) := by
  let W := HomologicalComplex.quasiIso (ModuleCat.{max v uA} R) (ComplexShape.up ℤ)
  apply (F.isLeftDerivedFunctor_iff_isIso_leftDerivedLift α W G β).2
  apply isIso_of_isIso_app_kFlat
  intro M hM
  have := hα M hM
  have := hβ M hM
  have : IsIso ((F.leftDerivedLift α W G β).app (DerivedCategory.Q.obj M) ≫ α.app M) := by
    rw [Functor.leftDerived_fac_app]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (α.app M)

private def extendScalarsComp
    {A : Type uA} {B : Type uB} {C : Type uC} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) :
    ModuleCat.extendScalars.{uA, uC, max v uA uB uC} (g.comp f) ≅
      ModuleCat.extendScalars.{uA, uB, max v uA uB uC} f ⋙
        ModuleCat.extendScalars.{uB, uC, max v uA uB uC} g :=
  (conjugateIsoEquiv
    ((ModuleCat.extendRestrictScalarsAdj.{max v uA uB uC, uA, uB} f).comp
      (ModuleCat.extendRestrictScalarsAdj.{max v uA uB uC, uB, uC} g))
    (ModuleCat.extendRestrictScalarsAdj.{max v uA uB uC, uA, uC} (g.comp f))).symm
      (ModuleCat.restrictScalarsComp f g).symm

private def moduleTensorChange
    {A : Type uA} {B : Type uB} [CommRing A] [CommRing B] (f : A →+* B) :
    ModuleCat.{max v uA uB} A ⥤ ModuleCat.{max v uA uB} B ⥤
      ModuleCat.{max v uA uB} B := by
  letI := ModuleCat.liftedModuleMonoidalStruct.{uB, max v uA} (R := B)
  letI := ModuleCat.liftedModuleMonoidal.{uB, max v uA} (R := B)
  exact ModuleCat.extendScalars f ⋙ curriedTensor (ModuleCat.{max v uA uB} B)

private def extendScalarsTensorIso
    {A : Type uA} {B : Type uB} [CommRing A] [CommRing B] (f : A →+* B)
    (M N : ModuleCat.{max v uA uB} A) :
    letI := ModuleCat.liftedModuleMonoidalStruct.{uA, max v uB} (R := A)
    letI := ModuleCat.liftedModuleMonoidal.{uA, max v uB} (R := A)
    letI := ModuleCat.liftedModuleMonoidalStruct.{uB, max v uA} (R := B)
    letI := ModuleCat.liftedModuleMonoidal.{uB, max v uA} (R := B)
    (ModuleCat.extendScalars f).obj (M ⊗ N) ≅
      (ModuleCat.extendScalars f).obj M ⊗ (ModuleCat.extendScalars f).obj N := by
  letI := ModuleCat.liftedModuleMonoidalStruct.{uA, max v uB} (R := A)
  letI := ModuleCat.liftedModuleMonoidal.{uA, max v uB} (R := A)
  letI := ModuleCat.liftedModuleMonoidalStruct.{uB, max v uA} (R := B)
  letI := ModuleCat.liftedModuleMonoidal.{uB, max v uA} (R := B)
  letI := f.toAlgebra
  exact (TensorProduct.AlgebraTensorModule.distribBaseChange A B M N).toModuleIso

private def moduleTensorChangeAssociator
    {A : Type uA} {B : Type uB} {C : Type uC} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C)
    (M : ModuleCat.{max v uA uB uC} A) (N : ModuleCat.{max v uA uB uC} B)
    (K : ModuleCat.{max v uA uB uC} C) :
    ((moduleTensorChange.{uB, uC, max v uA} g).obj
        (((moduleTensorChange.{uA, uB, max v uC} f).obj M).obj N)).obj K ≅
      ((moduleTensorChange.{uA, uC, max v uB} (g.comp f)).obj M).obj
        (((moduleTensorChange.{uB, uC, max v uA} g).obj N).obj K) := by
  letI := ModuleCat.liftedModuleMonoidalStruct.{uB, max v uA uC} (R := B)
  letI := ModuleCat.liftedModuleMonoidal.{uB, max v uA uC} (R := B)
  letI := ModuleCat.liftedModuleMonoidalStruct.{uC, max v uA uB} (R := C)
  letI := ModuleCat.liftedModuleMonoidal.{uC, max v uA uB} (R := C)
  exact tensorIso (extendScalarsTensorIso.{uB, uC, max v uA} g _ _) (Iso.refl K) ≪≫
    tensorIso (tensorIso ((extendScalarsComp.{uA, uB, uC, v} f g).symm.app M) (Iso.refl _))
      (Iso.refl K) ≪≫
      α_ _ _ _

private lemma extendScalarsTensorIso_naturality
    {A : Type uA} {B : Type uB} [CommRing A] [CommRing B] (f : A →+* B)
    {M M' N N' : ModuleCat.{max v uA uB} A} (m : M ⟶ M') (n : N ⟶ N') :
    letI := ModuleCat.liftedModuleMonoidalStruct.{uA, max v uB} (R := A)
    letI := ModuleCat.liftedModuleMonoidal.{uA, max v uB} (R := A)
    letI := ModuleCat.liftedModuleMonoidalStruct.{uB, max v uA} (R := B)
    letI := ModuleCat.liftedModuleMonoidal.{uB, max v uA} (R := B)
    (ModuleCat.extendScalars f).map (m ⊗ₘ n) ≫ (extendScalarsTensorIso f M' N').hom =
      (extendScalarsTensorIso f M N).hom ≫
        ((ModuleCat.extendScalars f).map m ⊗ₘ (ModuleCat.extendScalars f).map n) := by
  let := ModuleCat.liftedModuleMonoidalStruct.{uA, max v uB} (R := A)
  let := ModuleCat.liftedModuleMonoidal.{uA, max v uB} (R := A)
  let := ModuleCat.liftedModuleMonoidalStruct.{uB, max v uA} (R := B)
  let := ModuleCat.liftedModuleMonoidal.{uB, max v uA} (R := B)
  apply ((ModuleCat.extendRestrictScalarsAdj.{max v uA uB, uA, uB} f).homEquiv _ _).injective
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x y
  rfl

private lemma moduleTensorChangeAssociator_naturality
    {A : Type uA} {B : Type uB} {C : Type uC} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C)
    {M M' : ModuleCat.{max v uA uB uC} A} {N N' : ModuleCat.{max v uA uB uC} B}
    {K K' : ModuleCat.{max v uA uB uC} C} (m : M ⟶ M') (n : N ⟶ N') (k : K ⟶ K') :
    letI := ModuleCat.liftedModuleMonoidalStruct.{uB, max v uA uC} (R := B)
    letI := ModuleCat.liftedModuleMonoidal.{uB, max v uA uC} (R := B)
    letI := ModuleCat.liftedModuleMonoidalStruct.{uC, max v uA uB} (R := C)
    letI := ModuleCat.liftedModuleMonoidal.{uC, max v uA uB} (R := C)
    ((ModuleCat.extendScalars g).map ((ModuleCat.extendScalars f).map m ⊗ₘ n) ⊗ₘ k) ≫
        (moduleTensorChangeAssociator f g M' N' K').hom =
      (moduleTensorChangeAssociator f g M N K).hom ≫
        ((ModuleCat.extendScalars (g.comp f)).map m ⊗ₘ
          ((ModuleCat.extendScalars g).map n ⊗ₘ k)) := by
  let := ModuleCat.liftedModuleMonoidalStruct.{uB, max v uA uC} (R := B)
  let := ModuleCat.liftedModuleMonoidal.{uB, max v uA uC} (R := B)
  let := ModuleCat.liftedModuleMonoidalStruct.{uC, max v uA uB} (R := C)
  let := ModuleCat.liftedModuleMonoidal.{uC, max v uA uB} (R := C)
  dsimp only [moduleTensorChange] at *
  simp only [moduleTensorChangeAssociator, moduleTensorChange, Iso.trans_hom, tensorIso,
    Iso.refl_hom, Iso.app_hom, Iso.symm_hom]
  simp only [Category.assoc]
  rw [← associator_naturality]
  simp only [← Category.assoc, tensorHom_comp_tensorHom,
    Category.comp_id, Category.id_comp]
  rw [extendScalarsTensorIso_naturality]
  simp only [Category.assoc, tensorHom_comp_tensorHom, Category.comp_id]
  rw [← Functor.comp_map, (extendScalarsComp.{uA, uB, uC, v} f g).inv.naturality m]

set_option backward.isDefEq.respectTransparency false in
-- Nested natural isomorphisms require comparing three functor categories.
private def moduleTensorChangeAssociatorNatIso
    {A : Type uA} {B : Type uB} {C : Type uC} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) :
    bifunctorComp₁₂ (moduleTensorChange.{uA, uB, max v uC} f)
        (moduleTensorChange.{uB, uC, max v uA} g) ≅
      bifunctorComp₂₃ (moduleTensorChange.{uA, uC, max v uB} (g.comp f))
        (moduleTensorChange.{uB, uC, max v uA} g) := by
  letI := ModuleCat.liftedModuleMonoidalStruct.{uB, max v uA uC} (R := B)
  letI := ModuleCat.liftedModuleMonoidal.{uB, max v uA uC} (R := B)
  letI := ModuleCat.liftedModuleMonoidalStruct.{uC, max v uA uB} (R := C)
  letI := ModuleCat.liftedModuleMonoidal.{uC, max v uA uB} (R := C)
  refine NatIso.ofComponents (fun M : ModuleCat.{max v uA uB uC} A =>
    NatIso.ofComponents (fun N : ModuleCat.{max v uA uB uC} B =>
      NatIso.ofComponents (fun K : ModuleCat.{max v uA uB uC} C =>
        moduleTensorChangeAssociator.{uA, uB, uC, v} f g M N K) ?_) ?_) ?_
  · intro K K' k
    simpa [moduleTensorChange, bifunctorComp₁₂, bifunctorComp₁₂Obj,
      bifunctorComp₂₃, bifunctorComp₂₃Obj] using
      moduleTensorChangeAssociator_naturality.{uA, uB, uC, v} f g (𝟙 M) (𝟙 N) k
  · intro N N' n
    apply NatTrans.ext
    funext K
    simpa [moduleTensorChange, bifunctorComp₁₂, bifunctorComp₁₂Obj,
      bifunctorComp₂₃, bifunctorComp₂₃Obj] using
      moduleTensorChangeAssociator_naturality.{uA, uB, uC, v} f g (𝟙 M) n (𝟙 K)
  · intro M M' m
    apply NatTrans.ext
    funext N
    apply NatTrans.ext
    funext K
    simpa [moduleTensorChange, bifunctorComp₁₂, bifunctorComp₁₂Obj,
      bifunctorComp₂₃, bifunctorComp₂₃Obj] using
      moduleTensorChangeAssociator_naturality.{uA, uB, uC, v} f g m (𝟙 N) (𝟙 K)

private lemma moduleTensorChange_additive
    {A : Type uA} {B : Type uB} [CommRing A] [CommRing B] (f : A →+* B) :
    (moduleTensorChange.{uA, uB, v} f).Additive := by
  let := ModuleCat.liftedModuleMonoidalStruct.{uB, max v uA} (R := B)
  let := ModuleCat.liftedModuleMonoidal.{uB, max v uA} (R := B)
  let := ModuleCat.liftedModuleMonoidalPreadditive.{uB, max v uA} (R := B)
  let := (ModuleCat.extendRestrictScalarsAdj.{max v uA uB, uA, uB} f).left_adjoint_additive
  change (ModuleCat.extendScalars f ⋙ curriedTensor (ModuleCat.{max v uA uB} B)).Additive
  infer_instance

private lemma moduleTensorChange_obj_additive
    {A : Type uA} {B : Type uB} [CommRing A] [CommRing B] (f : A →+* B)
    (M : ModuleCat.{max v uA uB} A) :
    ((moduleTensorChange.{uA, uB, v} f).obj M).Additive := by
  let := ModuleCat.liftedModuleMonoidalStruct.{uB, max v uA} (R := B)
  let := ModuleCat.liftedModuleMonoidal.{uB, max v uA} (R := B)
  let := ModuleCat.liftedModuleMonoidalPreadditive.{uB, max v uA} (R := B)
  exact inferInstanceAs (((curriedTensor (ModuleCat.{max v uA uB} B)).obj
    ((ModuleCat.extendScalars f).obj M)).Additive)

private lemma moduleTensorChange_preservesColimits
    {A : Type uA} {B : Type uB} [CommRing A] [CommRing B] (f : A →+* B)
    (M : ModuleCat.{max v uA uB} A) :
    CategoryTheory.Limits.PreservesColimits ((moduleTensorChange.{uA, uB, v} f).obj M) := by
  let := ModuleCat.liftedModuleMonoidalStruct.{uB, max v uA} (R := B)
  let := ModuleCat.liftedModuleMonoidal.{uB, max v uA} (R := B)
  let := ModuleCat.liftedModuleMonoidalClosed.{uB, max v uA} (R := B)
  exact inferInstanceAs (CategoryTheory.Limits.PreservesColimits
    ((curriedTensor (ModuleCat.{max v uA uB} B)).obj ((ModuleCat.extendScalars f).obj M)))

private lemma moduleTensorChange_flip_preservesColimits
    {A : Type uA} {B : Type uB} [CommRing A] [CommRing B] (f : A →+* B)
    (N : ModuleCat.{max v uA uB} B) :
    CategoryTheory.Limits.PreservesColimits ((moduleTensorChange.{uA, uB, v} f).flip.obj N) := by
  let := ModuleCat.liftedModuleMonoidalStruct.{uB, max v uA} (R := B)
  let := ModuleCat.liftedModuleMonoidal.{uB, max v uA} (R := B)
  let := ModuleCat.liftedModuleMonoidalClosed.{uB, max v uA} (R := B)
  let := (ModuleCat.extendRestrictScalarsAdj.{max v uA uB, uA, uB} f).isLeftAdjoint
  let e : ((moduleTensorChange.{uA, uB, v} f).flip.obj N) ≅
      ModuleCat.extendScalars f ⋙ MonoidalCategory.tensorLeft N :=
    NatIso.ofComponents
      (fun M => (TensorProduct.comm B ((ModuleCat.extendScalars f).obj M) N).toModuleIso)
      (by
        intro M M' m
        apply ModuleCat.hom_ext
        apply TensorProduct.ext'
        intro x n
        rfl)
  exact CategoryTheory.Limits.preservesColimits_of_natIso e.symm

attribute [local instance] moduleTensorChange_additive moduleTensorChange_obj_additive
  moduleTensorChange_preservesColimits moduleTensorChange_flip_preservesColimits

private abbrev tensorChange
    {A : Type uA} {B : Type uB} [CommRing A] [CommRing B] (f : A →+* B) :
    CochainComplex (ModuleCat.{max v uA uB} A) ℤ ⥤
      CochainComplex (ModuleCat.{max v uA uB} B) ℤ ⥤
        CochainComplex (ModuleCat.{max v uA uB} B) ℤ := by
  letI : (moduleTensorChange.{uA, uB, v} f).Additive := moduleTensorChange_additive.{uA, uB, v} f
  letI : ∀ M, ((moduleTensorChange.{uA, uB, v} f).obj M).Additive :=
    moduleTensorChange_obj_additive.{uA, uB, v} f
  exact (moduleTensorChange.{uA, uB, v} f).map₂CochainComplex

private def tensorChangeAssociator
    {A : Type uA} {B : Type uB} {C : Type uC} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C)
    (M : CochainComplex (ModuleCat.{max v uA uB uC} A) ℤ)
    (N : CochainComplex (ModuleCat.{max v uA uB uC} B) ℤ)
    (K : CochainComplex (ModuleCat.{max v uA uB uC} C) ℤ) :
    ((tensorChange.{uB, uC, max v uA} g).obj
      (((tensorChange.{uA, uB, max v uC} f).obj M).obj N)).obj K ≅
    ((tensorChange.{uA, uC, max v uB} (g.comp f)).obj M).obj
      (((tensorChange.{uB, uC, max v uA} g).obj N).obj K) :=
  by
  letI : (moduleTensorChange.{uA, uB, max v uC} f).Additive :=
    moduleTensorChange_additive.{uA, uB, max v uC} f
  letI : (moduleTensorChange.{uB, uC, max v uA} g).Additive :=
    moduleTensorChange_additive.{uB, uC, max v uA} g
  letI : (moduleTensorChange.{uA, uC, max v uB} (g.comp f)).Additive :=
    moduleTensorChange_additive.{uA, uC, max v uB} _
  letI : ∀ M, ((moduleTensorChange.{uA, uB, max v uC} f).obj M).Additive :=
    moduleTensorChange_obj_additive.{uA, uB, max v uC} f
  letI : ∀ M, ((moduleTensorChange.{uB, uC, max v uA} g).obj M).Additive :=
    moduleTensorChange_obj_additive.{uB, uC, max v uA} g
  letI : ∀ M, ((moduleTensorChange.{uA, uC, max v uB} (g.comp f)).obj M).Additive :=
    moduleTensorChange_obj_additive.{uA, uC, max v uB} _
  letI : ∀ M, Limits.PreservesColimits ((moduleTensorChange.{uB, uC, max v uA} g).flip.obj M) :=
    moduleTensorChange_flip_preservesColimits.{uB, uC, max v uA} g
  letI : ∀ M, Limits.PreservesColimits ((moduleTensorChange.{uA, uC, max v uB} (g.comp f)).obj M) :=
    moduleTensorChange_preservesColimits.{uA, uC, max v uB} _
  letI : ∀ M, Limits.PreservesColimitsOfSize.{0, 0}
      ((moduleTensorChange.{uB, uC, max v uA} g).flip.obj M) := fun M =>
    Limits.preservesSmallestColimits_of_preservesColimits _
  letI : ∀ M, Limits.PreservesColimitsOfSize.{0, 0}
      ((moduleTensorChange.{uA, uC, max v uB} (g.comp f)).obj M) := fun M =>
    Limits.preservesSmallestColimits_of_preservesColimits _
  letI : HomologicalComplex.HasGoodTrifunctor₁₂Obj
      (moduleTensorChange.{uA, uB, max v uC} f) (moduleTensorChange.{uB, uC, max v uA} g)
      M N K (.up ℤ) (.up ℤ) := fun i j => by infer_instance
  letI : HomologicalComplex.HasGoodTrifunctor₂₃Obj
      (moduleTensorChange.{uA, uC, max v uB} (g.comp f)) (moduleTensorChange.{uB, uC, max v uA} g)
      M N K (.up ℤ) (.up ℤ) (.up ℤ) := fun i j => by infer_instance
  exact HomologicalComplex.mapBifunctorAssociator
    (moduleTensorChangeAssociatorNatIso.{uA, uB, uC, v} f g) M N K (.up ℤ) (.up ℤ) (.up ℤ)

set_option backward.isDefEq.respectTransparency false in
private def tensorChangeComparison
    {A : Type uA} {B : Type uB} [CommRing A] [CommRing B] (f : A →+* B)
    (N : CochainComplex (ModuleCat.{max v uA uB} B) ℤ) :
    (tensorChange.{uA, uB, v} f).flip.obj N ≅
      extendScalarsLarge.{v, uA, uB} f ⋙ tensorRightLarge.{uB, max v uA} N :=
  Iso.refl _

section AssociatorNaturality

open HomologicalComplex Category Limits

variable {C₁ C₂ C₁₂ C₂₃ C₃ C₄ : Type*}
  [Category* C₁] [Category* C₂] [Category* C₃] [Category* C₄] [Category* C₁₂] [Category* C₂₃]
  [HasZeroMorphisms C₁] [HasZeroMorphisms C₂] [HasZeroMorphisms C₃]
  [Preadditive C₁₂] [Preadditive C₂₃] [Preadditive C₄]
  {F₁₂ : C₁ ⥤ C₂ ⥤ C₁₂} {G : C₁₂ ⥤ C₃ ⥤ C₄}
  {F : C₁ ⥤ C₂₃ ⥤ C₄} {G₂₃ : C₂ ⥤ C₃ ⥤ C₂₃}
  [F₁₂.PreservesZeroMorphisms] [∀ (X₁ : C₁), (F₁₂.obj X₁).PreservesZeroMorphisms]
  [G.Additive] [∀ (X₁₂ : C₁₂), (G.obj X₁₂).PreservesZeroMorphisms]
  [G₂₃.PreservesZeroMorphisms] [∀ (X₂ : C₂), (G₂₃.obj X₂).PreservesZeroMorphisms]
  [F.PreservesZeroMorphisms] [∀ (X₁ : C₁), (F.obj X₁).Additive]
  (associator : bifunctorComp₁₂ F₁₂ G ≅ bifunctorComp₂₃ F G₂₃)
  {ι₁ ι₂ ι₃ ι₁₂ ι₂₃ ι₄ : Type*} [DecidableEq ι₄] [DecidableEq ι₁₂] [DecidableEq ι₂₃]
  {c₁ : ComplexShape ι₁} {c₂ : ComplexShape ι₂} {c₃ : ComplexShape ι₃}
  {K₁ L₁ : HomologicalComplex C₁ c₁} (φ : K₁ ⟶ L₁) (K₂ : HomologicalComplex C₂ c₂)
  (K₃ : HomologicalComplex C₃ c₃)
  (c₁₂ : ComplexShape ι₁₂) (c₂₃ : ComplexShape ι₂₃) (c₄ : ComplexShape ι₄)
  [TotalComplexShape c₁ c₂ c₁₂] [TotalComplexShape c₁₂ c₃ c₄]
  [TotalComplexShape c₂ c₃ c₂₃] [TotalComplexShape c₁ c₂₃ c₄]
  [HomologicalComplex.HasMapBifunctor K₁ K₂ F₁₂ c₁₂]
  [HomologicalComplex.HasMapBifunctor K₂ K₃ G₂₃ c₂₃]
  [HomologicalComplex.HasMapBifunctor L₁ K₂ F₁₂ c₁₂]
  [ComplexShape.Associative c₁ c₂ c₃ c₁₂ c₂₃ c₄]
  [HomologicalComplex.HasMapBifunctor
    (HomologicalComplex.mapBifunctor K₁ K₂ F₁₂ c₁₂) K₃ G c₄]
  [HomologicalComplex.HasMapBifunctor K₁
    (HomologicalComplex.mapBifunctor K₂ K₃ G₂₃ c₂₃) F c₄]
  [HasGoodTrifunctor₁₂Obj F₁₂ G K₁ K₂ K₃ c₁₂ c₄]
  [HasGoodTrifunctor₂₃Obj F G₂₃ K₁ K₂ K₃ c₁₂ c₂₃ c₄]
  [HomologicalComplex.HasMapBifunctor
    (HomologicalComplex.mapBifunctor L₁ K₂ F₁₂ c₁₂) K₃ G c₄]
  [HomologicalComplex.HasMapBifunctor L₁
    (HomologicalComplex.mapBifunctor K₂ K₃ G₂₃ c₂₃) F c₄]
  [HasGoodTrifunctor₁₂Obj F₁₂ G L₁ K₂ K₃ c₁₂ c₄]
  [HasGoodTrifunctor₂₃Obj F G₂₃ L₁ K₂ K₃ c₁₂ c₂₃ c₄]

omit [HasGoodTrifunctor₁₂Obj F₁₂ G K₁ K₂ K₃ c₁₂ c₄]
  [HasGoodTrifunctor₁₂Obj F₁₂ G L₁ K₂ K₃ c₁₂ c₄] in
set_option backward.isDefEq.respectTransparency false in
private lemma ι₁₂_map (i₁ : ι₁) (i₂ : ι₂) (i₃ : ι₃) (j : ι₄)
    (h : ComplexShape.r c₁ c₂ c₃ c₁₂ c₄ (i₁, i₂, i₃) = j) :
    mapBifunctor₁₂.ι F₁₂ G K₁ K₂ K₃ c₁₂ c₄ i₁ i₂ i₃ j h ≫
      (mapBifunctorMap (mapBifunctorMap φ (𝟙 K₂) F₁₂ c₁₂) (𝟙 K₃) G c₄).f j =
    ((G.map ((F₁₂.map (φ.f i₁)).app (K₂.X i₂))).app (K₃.X i₃)) ≫
      mapBifunctor₁₂.ι F₁₂ G L₁ K₂ K₃ c₁₂ c₄ i₁ i₂ i₃ j h := by
  rw [mapBifunctor₁₂.ι_eq _ _ _ _ _ _ _ i₁ i₂ i₃ _ j rfl h,
    mapBifunctor₁₂.ι_eq _ _ _ _ _ _ _ i₁ i₂ i₃ _ j rfl h]
  simp only [assoc, ι_mapBifunctorMap, id_f]
  simp only [← assoc, ← NatTrans.comp_app, ← Functor.map_comp, ι_mapBifunctorMap]
  simp

omit [DecidableEq ι₁₂] [HasGoodTrifunctor₂₃Obj F G₂₃ K₁ K₂ K₃ c₁₂ c₂₃ c₄]
  [HasGoodTrifunctor₂₃Obj F G₂₃ L₁ K₂ K₃ c₁₂ c₂₃ c₄] in
set_option backward.isDefEq.respectTransparency false in
private lemma ι₂₃_map (i₁ : ι₁) (i₂ : ι₂) (i₃ : ι₃) (j : ι₄)
    (h : ComplexShape.r c₁ c₂ c₃ c₁₂ c₄ (i₁, i₂, i₃) = j) :
    mapBifunctor₂₃.ι F G₂₃ K₁ K₂ K₃ c₁₂ c₂₃ c₄ i₁ i₂ i₃ j h ≫
      (mapBifunctorMap φ (𝟙 (HomologicalComplex.mapBifunctor K₂ K₃ G₂₃ c₂₃)) F c₄).f j =
    (F.map (φ.f i₁)).app _ ≫
      mapBifunctor₂₃.ι F G₂₃ L₁ K₂ K₃ c₁₂ c₂₃ c₄ i₁ i₂ i₃ j h := by
  have h' : ComplexShape.π c₁ c₂₃ c₄ (i₁, ComplexShape.π c₂ c₃ c₂₃ (i₂, i₃)) = j := by
    rw [← h, ComplexShape.r, ComplexShape.assoc c₁ c₂ c₃ c₁₂ c₂₃ c₄]
  have e₁ := mapBifunctor₂₃.ι_eq F G₂₃ K₁ K₂ K₃ c₁₂ c₂₃ c₄ i₁ i₂ i₃ _ j rfl h'
  have e₂ := mapBifunctor₂₃.ι_eq F G₂₃ L₁ K₂ K₃ c₁₂ c₂₃ c₄ i₁ i₂ i₃ _ j rfl h'
  rw [e₁, e₂]
  simp only [assoc, ι_mapBifunctorMap, id_f]
  simp only [← assoc, NatTrans.naturality]
  rw [CategoryTheory.Functor.map_id, comp_id]

set_option backward.isDefEq.respectTransparency false in
private lemma mapBifunctorAssociator_hom_naturality₁ :
    mapBifunctorMap (mapBifunctorMap φ (𝟙 K₂) F₁₂ c₁₂) (𝟙 K₃) G c₄ ≫
      (mapBifunctorAssociator associator L₁ K₂ K₃ c₁₂ c₂₃ c₄).hom =
    (mapBifunctorAssociator associator K₁ K₂ K₃ c₁₂ c₂₃ c₄).hom ≫
      mapBifunctorMap φ (𝟙 _) F c₄ := by
  ext j i₁ i₂ i₃ h
  dsimp [mapBifunctorAssociator]
  rw [reassoc_of% ι₁₂_map, ι_mapBifunctorAssociatorX_hom, ι_mapBifunctorAssociatorX_hom_assoc,
    ι₂₃_map]
  have := NatTrans.naturality_app_app associator.hom (φ.f i₁) (K₂.X i₂) (K₃.X i₃)
  exact (reassoc_of% this) _
end AssociatorNaturality

set_option backward.isDefEq.respectTransparency false in
private lemma tensorChangeAssociator_naturality
    {A : Type uA} {B : Type uB} {C : Type uC} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C)
    {M M' : CochainComplex (ModuleCat.{max v uA uB uC} A) ℤ} (m : M ⟶ M')
    (N : CochainComplex (ModuleCat.{max v uA uB uC} B) ℤ)
    (K : CochainComplex (ModuleCat.{max v uA uB uC} C) ℤ) :
    ((tensorChange.{uB, uC, max v uA} g).map
      (((tensorChange.{uA, uB, max v uC} f).map m).app N)).app K ≫
      (tensorChangeAssociator.{uA, uB, uC, v} f g M' N K).hom =
    (tensorChangeAssociator.{uA, uB, uC, v} f g M N K).hom ≫
      ((tensorChange.{uA, uC, max v uB} (g.comp f)).map m).app
        (((tensorChange.{uB, uC, max v uA} g).obj N).obj K) := by
  let : (moduleTensorChange.{uA, uB, max v uC} f).Additive :=
    moduleTensorChange_additive.{uA, uB, max v uC} f
  let : (moduleTensorChange.{uB, uC, max v uA} g).Additive :=
    moduleTensorChange_additive.{uB, uC, max v uA} g
  let : (moduleTensorChange.{uA, uC, max v uB} (g.comp f)).Additive :=
    moduleTensorChange_additive.{uA, uC, max v uB} _
  let : ∀ M, ((moduleTensorChange.{uA, uB, max v uC} f).obj M).Additive :=
    moduleTensorChange_obj_additive.{uA, uB, max v uC} f
  let : ∀ M, ((moduleTensorChange.{uB, uC, max v uA} g).obj M).Additive :=
    moduleTensorChange_obj_additive.{uB, uC, max v uA} g
  let : ∀ M, ((moduleTensorChange.{uA, uC, max v uB} (g.comp f)).obj M).Additive :=
    moduleTensorChange_obj_additive.{uA, uC, max v uB} _
  let : ∀ M, Limits.PreservesColimits ((moduleTensorChange.{uB, uC, max v uA} g).flip.obj M) :=
    moduleTensorChange_flip_preservesColimits.{uB, uC, max v uA} g
  let : ∀ M, Limits.PreservesColimits ((moduleTensorChange.{uA, uC, max v uB} (g.comp f)).obj M) :=
    moduleTensorChange_preservesColimits.{uA, uC, max v uB} _
  let : ∀ M, Limits.PreservesColimitsOfSize.{0, 0}
      ((moduleTensorChange.{uB, uC, max v uA} g).flip.obj M) := fun M =>
    Limits.preservesSmallestColimits_of_preservesColimits _
  let : ∀ M, Limits.PreservesColimitsOfSize.{0, 0}
      ((moduleTensorChange.{uA, uC, max v uB} (g.comp f)).obj M) := fun M =>
    Limits.preservesSmallestColimits_of_preservesColimits _
  let : HomologicalComplex.HasGoodTrifunctor₁₂Obj
      (moduleTensorChange.{uA, uB, max v uC} f) (moduleTensorChange.{uB, uC, max v uA} g)
      M' N K (.up ℤ) (.up ℤ) := fun i j => by infer_instance
  let : HomologicalComplex.HasGoodTrifunctor₂₃Obj
      (moduleTensorChange.{uA, uC, max v uB} (g.comp f)) (moduleTensorChange.{uB, uC, max v uA} g)
      M' N K (.up ℤ) (.up ℤ) (.up ℤ) := fun i j => by infer_instance
  let : HomologicalComplex.HasGoodTrifunctor₁₂Obj
      (moduleTensorChange.{uA, uB, max v uC} f) (moduleTensorChange.{uB, uC, max v uA} g)
      M N K (.up ℤ) (.up ℤ) := fun i j => by infer_instance
  let : HomologicalComplex.HasGoodTrifunctor₂₃Obj
      (moduleTensorChange.{uA, uC, max v uB} (g.comp f)) (moduleTensorChange.{uB, uC, max v uA} g)
      M N K (.up ℤ) (.up ℤ) (.up ℤ) := fun i j => by infer_instance
  exact mapBifunctorAssociator_hom_naturality₁ _ m N K _ _ _

set_option backward.isDefEq.respectTransparency false in
private lemma isIso_map_of_quasiIso {R : Type uR} {S : Type uS} [CommRing R] [CommRing S]
    {f : R →+* S}
    {L N : CochainComplex (ModuleCat.{max w uR uS} S) ℤ}
    (X : DerivedTensorChangeOfRings.{uR, uS, w} f L)
    (Y : DerivedTensorChangeOfRings.{uR, uS, w} f N) (r : L ⟶ N) [QuasiIso r] :
    IsIso (X.map Y r) := by
  apply isIso_of_isIso_app_kFlat.{uR, max w uS}
  intro M hM
  have hX := X.isIso_alphaF M hM
  have hY := Y.isIso_alphaF M hM
  have hE := CochainComplex.KFlat.ScalarBaseChange.kFlat_extendScalars.{uR, uS, w} f M hM
  have hq : QuasiIso ((TleftCochain ((extendScalarsLarge.{w, uR, uS} f).obj M)).map r) :=
    quasiIso_tleft_map_of_kFlat.{uS, max w uR} _ hE r
  have hfac := NatTrans.congr_app (X.map_fac Y r) M
  simp only [Functor.comp_obj, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app] at hfac
  have : IsIso (DerivedCategory.Q.map ((X.directTensorMap Y r).app M)) := by
    rw [DerivedCategory.isIso_Q_map_iff_quasiIso]
    simp only [DerivedTensorChangeOfRings.directTensorMap, NatTrans.comp_app,
      Functor.whiskerLeft_app]
    exact quasiIso_comp (hφ := quasiIso_of_isIso _)
      (hφ' := quasiIso_comp (hφ := hq) (hφ' := quasiIso_of_isIso _) _ _) _ _
  have : IsIso ((X.map Y r).app (DerivedCategory.Q.obj M) ≫ Y.alphaF.app M) := by
    rw [hfac]; infer_instance
  exact IsIso.of_isIso_comp_right _ (Y.alphaF.app M)

private def directTensorIso
    {A : Type uA} {B : Type uB} [CommRing A] [CommRing B] {f : A →+* B}
    {N : CochainComplex (ModuleCat.{max v uA uB} B) ℤ}
    (T : DerivedTensorChangeOfRings.{uA, uB, v} f N) :
    T.directTensor ≅ (tensorChange.{uA, uB, v} f).flip.obj N :=
  T.directTensorComparison ≪≫ (tensorChangeComparison.{uA, uB, v} f N).symm

private def tensorChangeAssociatorNatIso
    {A : Type uA} {B : Type uB} {C : Type uC} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C)
    (N : CochainComplex (ModuleCat.{max v uA uB uC} B) ℤ)
    (K : CochainComplex (ModuleCat.{max v uA uB uC} C) ℤ) :
    (tensorChange.{uA, uB, max v uC} f).flip.obj N ⋙
        (tensorChange.{uB, uC, max v uA} g).flip.obj K ≅
      (tensorChange.{uA, uC, max v uB} (g.comp f)).flip.obj
        (((tensorChange.{uB, uC, max v uA} g).obj N).obj K) :=
  NatIso.ofComponents (fun M => tensorChangeAssociator.{uA, uB, uC, v} f g M N K)
    (fun m => tensorChangeAssociator_naturality.{uA, uB, uC, v} f g m N K)

/-- The two direct tensor functors composed, identified with one tensor against `N ⊗ K`. -/
private def iteratedDirectTensorIso
    {A : Type uA} {B : Type uB} {C : Type uC} [CommRing A] [CommRing B] [CommRing C]
    {f : A →+* B} {g : B →+* C}
    {N : CochainComplex (ModuleCat.{max v uA uB uC} B) ℤ}
    {K : CochainComplex (ModuleCat.{max v uA uB uC} C) ℤ}
    (S : DerivedTensorChangeOfRings.{uA, uB, max v uA uB uC} f N)
    (T : DerivedTensorChangeOfRings.{uB, uC, max v uA uB uC} g K) :
    S.directTensor ⋙ T.directTensor ≅
      (tensorChange.{uA, uC, max v uB} (g.comp f)).flip.obj
        (((tensorChange.{uB, uC, max v uA} g).obj N).obj K) :=
  Functor.isoWhiskerLeft S.directTensor (directTensorIso.{uB, uC, max v uA uB uC} T) ≪≫
    Functor.isoWhiskerRight (directTensorIso.{uA, uB, max v uA uB uC} S) _ ≪≫
    tensorChangeAssociatorNatIso.{uA, uB, uC, v} f g N K

private def ordinaryAssociatorIso
    {A : Type uA} {B : Type uB} {C : Type uC} [CommRing A] [CommRing B] [CommRing C]
    {f : A →+* B} {g : B →+* C}
    {N : CochainComplex (ModuleCat.{max v uA uB uC} B) ℤ}
    {K : CochainComplex (ModuleCat.{max v uA uB uC} C) ℤ}
    (S : DerivedTensorChangeOfRings.{uA, uB, max v uA uB uC} f N)
    (T : DerivedTensorChangeOfRings.{uB, uC, max v uA uB uC} g K)
    (U : DerivedTensorChangeOfRings.{uA, uC, max v uA uB uC} (g.comp f)
      (T.directTensor.obj N)) :
    S.directTensor ⋙ T.directTensor ≅ U.directTensor :=
  iteratedDirectTensorIso.{uA, uB, uC, v} S T ≪≫
    (tensorChange.{uA, uC, max v uB} (g.comp f)).flip.mapIso
      ((directTensorIso.{uB, uC, max v uA uB uC} T).app N).symm ≪≫
    (directTensorIso.{uA, uC, max v uA uB uC} U).symm

section KFlatTensor

open Limits
variable {R : Type uA} [CommRing R]
attribute [local instance] ModuleCat.liftedModuleMonoidalStruct
  ModuleCat.liftedModuleMonoidal ModuleCat.liftedModuleMonoidalPreadditive
  ModuleCat.liftedModuleMonoidalClosed

set_option backward.isDefEq.respectTransparency false in
private lemma kFlat_tensorObj (X Y : CochainComplex (ModuleCat.{max v uA} R) ℤ)
    (hX : CochainComplex.KFlat.{uA, v} X)
    (hY : CochainComplex.KFlat.{uA, v} Y) :
    CochainComplex.KFlat.{uA, v} (HomologicalComplex.tensorObj X Y) := by
  intro M hM
  have hflip : ∀ N : ModuleCat.{max v uA} R,
      PreservesColimits ((curriedTensor (ModuleCat.{max v uA} R)).flip.obj N) := fun N =>
    preservesColimits_of_natIso (NatIso.ofComponents
      (fun P => (TensorProduct.comm R N P).toModuleIso)
      (by intro P P' p; apply ModuleCat.hom_ext; apply TensorProduct.ext'; intro x n; rfl) :
        MonoidalCategory.tensorLeft N ≅ (curriedTensor (ModuleCat.{max v uA} R)).flip.obj N)
  let : ∀ M : ModuleCat.{max v uA} R, PreservesColimitsOfSize.{0, 0}
      ((curriedTensor (ModuleCat.{max v uA} R)).flip.obj M) := fun M =>
    have := hflip M
    preservesSmallestColimits_of_preservesColimits _
  let : ∀ M : ModuleCat.{max v uA} R, PreservesColimitsOfSize.{0, 0}
      ((curriedTensor (ModuleCat.{max v uA} R)).obj M) := fun M =>
    preservesSmallestColimits_of_preservesColimits _
  let : HomologicalComplex.HasGoodTensor₁₂ M X Y := fun i j => by infer_instance
  let : HomologicalComplex.HasGoodTensor₂₃ M X Y := fun i j => by infer_instance
  exact HomologicalComplex.Acyclic.of_iso (HomologicalComplex.associator M X Y)
    (hY _ (hX M hM))
end KFlatTensor

set_option backward.isDefEq.respectTransparency false in
private lemma kFlat_directTensor_obj {A : Type uA} {B : Type uB} [CommRing A] [CommRing B]
    {f : A →+* B} {N : CochainComplex (ModuleCat.{max w uA uB} B) ℤ}
    (T : DerivedTensorChangeOfRings.{uA, uB, w} f N)
    (hN : CochainComplex.KFlat.{uB, max w uA} N)
    (M : CochainComplex (ModuleCat.{max w uA uB} A) ℤ)
    (hM : CochainComplex.KFlat.{uA, max w uB} M) :
    CochainComplex.KFlat.{uB, max w uA} (T.directTensor.obj M) :=
  CochainComplex.KFlat.of_iso.{uB, max w uA} (T.directTensorComparison.app M).symm
    (kFlat_tensorObj.{uB, max w uA} _ N
      (CochainComplex.KFlat.ScalarBaseChange.kFlat_extendScalars.{uA, uB, w} f M hM) hN)

private lemma isIso_compositeCounit_app
    {A : Type uA} {B : Type uB} {C : Type uC} [CommRing A] [CommRing B] [CommRing C]
    {f : A →+* B} {g : B →+* C}
    {N : CochainComplex (ModuleCat.{max v uA uB uC} B) ℤ}
    {K : CochainComplex (ModuleCat.{max v uA uB uC} C) ℤ}
    (S : DerivedTensorChangeOfRings.{uA, uB, max v uA uB uC} f N)
    (T : DerivedTensorChangeOfRings.{uB, uC, max v uA uB uC} g K)
    (M : CochainComplex (ModuleCat.{max v uA uB uC} A) ℤ)
    [IsIso (S.alphaF.app M)] [IsIso (T.alphaF.app (S.directTensor.obj M))] :
    IsIso ((compositeCounit.{uA, uB, uC, v} S T).app M) := by
  simp only [compositeCounit, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Functor.associator_inv_app, Functor.associator_hom_app,
    Category.id_comp, Category.comp_id]
  infer_instance

private lemma isLeftDerivedFunctor_comp_iso {C D H : Type*} [Category C] [Category D] [Category H]
    (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W]
    {T T' : C ⥤ H} (F : D ⥤ H) (α : L ⋙ F ⟶ T) [F.IsLeftDerivedFunctor α W] (e : T ≅ T') :
    F.IsLeftDerivedFunctor (α ≫ e.hom) W := by
  rw [Functor.isLeftDerivedFunctor_iff_isRightKanExtension]
  rw [← Functor.isRightKanExtension_iff_of_iso₂ α (α ≫ e.hom) e (Iso.refl F) (by simp)]
  exact Functor.IsLeftDerivedFunctor.isRightKanExtension F α W

/-- The associativity isomorphism `(- ⊗ᴸ_A N) ⋙ (- ⊗ᴸ_B K) ≅ - ⊗ᴸ_A (N ⊗ᴸ_B K)` of
`CochainComplex.DerivedTensor.IteratedChangeOfRings.derivedTensorProduct_doubleBaseChange`,
built rather than quantified over.

It is the same isomorphism: both are `CategoryTheory.Functor.leftDerivedNatIso` at the iterated
and at the composed comparison, and that theorem pins its `doubleBaseChange` uniquely by the very
equation `CategoryTheory.Functor.leftDerivedNatTrans_fac` supplies here. The witnesses it
quantifies over are all constructions: the two K-flat replacements are `asIso` of the maps
induced by the chosen K-flat resolutions, and the ordinary associator is
`CochainComplex.DerivedTensor.IteratedChangeOfRings.ordinaryAssociatorIso`. -/
@[no_expose]
public def doubleBaseChangeIso
    {A : Type uA} {B : Type uB} {C : Type uC} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C)
    (N : CochainComplex (ModuleCat.{max v uA uB uC} B) ℤ)
    (K : CochainComplex (ModuleCat.{max v uA uB uC} C) ℤ) :
    (canonicalDerivedTensorChangeOfRings.{uA, uB, max v uA uB uC} f N).F ⋙
        (canonicalDerivedTensorChangeOfRings.{uB, uC, max v uA uB uC} g K).F ≅
      (canonicalDerivedTensorChangeOfRings.{uA, uC, max v uA uB uC} (g.comp f)
        ((canonicalDerivedTensorChangeOfRings.{uB, uC, max v uA uB uC} g
            (CochainComplex.KFlat.chosenResolution.{uC, max v uA uB} K).complex).directTensor.obj
          (CochainComplex.KFlat.chosenResolution.{uB, max v uA uC} N).complex)).F := by
  let PN := CochainComplex.KFlat.chosenResolution.{uB, max v uA uC} N
  let LK := CochainComplex.KFlat.chosenResolution.{uC, max v uA uB} K
  let AN := canonicalDerivedTensorChangeOfRings.{uA, uB, max v uA uB uC} f N
  let BK := canonicalDerivedTensorChangeOfRings.{uB, uC, max v uA uB uC} g K
  let BL := canonicalDerivedTensorChangeOfRings.{uB, uC, max v uA uB uC} g LK.complex
  let AC := canonicalDerivedTensorChangeOfRings.{uA, uC, max v uA uB uC}
    (g.comp f) (BL.directTensor.obj PN.complex)
  change AN.F ⋙ BK.F ≅ AC.F
  let Q_A := DerivedCategory.Q (C := ModuleCat.{max v uA uB uC} A)
  let Q_C := DerivedCategory.Q (C := ModuleCat.{max v uA uB uC} C)
  let W_A := HomologicalComplex.quasiIso (ModuleCat.{max v uA uB uC} A) (ComplexShape.up ℤ)
  let AP := canonicalDerivedTensorChangeOfRings.{uA, uB, max v uA uB uC} f PN.complex
  have := PN.quasiIso
  have := LK.quasiIso
  have hN : IsIso (AP.map AN PN.π) := isIso_map_of_quasiIso AP AN PN.π
  have hK : IsIso (BL.map BK LK.π) := isIso_map_of_quasiIso BL BK LK.π
  let iterated := AN.F ⋙ BK.F
  let together := AC.F
  let replaceIterated := Functor.isoWhiskerRight (asIso (AP.map AN PN.π)) BL.F ≪≫
    Functor.isoWhiskerLeft AN.F (asIso (BL.map BK LK.π))
  let direct := (AP.directTensor ⋙ BL.directTensor) ⋙ Q_C
  let iteratedComparison : Q_A ⋙ iterated ⟶ direct :=
    Functor.whiskerLeft Q_A replaceIterated.inv ≫ compositeCounit.{uA, uB, uC, v} AP BL
  let togetherComparison : Q_A ⋙ together ⟶ direct :=
    AC.alphaF ≫ Functor.whiskerRight (ordinaryAssociatorIso.{uA, uB, uC, v} AP BL AC).inv Q_C
  have hT : together.IsLeftDerivedFunctor togetherComparison W_A :=
    isLeftDerivedFunctor_comp_iso Q_A W_A AC.F AC.alphaF
      (Functor.isoWhiskerRight (ordinaryAssociatorIso.{uA, uB, uC, v} AP BL AC).symm Q_C)
  have hTiso : ∀ M : CochainComplex (ModuleCat.{max v uA uB uC} A) ℤ,
      CochainComplex.KFlat.{uA, max v uB uC} M → IsIso (togetherComparison.app M) := by
    intro M hM
    have := AC.isIso_alphaF M hM
    simp only [togetherComparison, NatTrans.comp_app, Functor.whiskerRight_app]
    infer_instance
  have hIiso : ∀ M : CochainComplex (ModuleCat.{max v uA uB uC} A) ℤ,
      CochainComplex.KFlat.{uA, max v uB uC} M → IsIso (iteratedComparison.app M) := by
    intro M hM
    have := AP.isIso_alphaF M hM
    have := BL.isIso_alphaF (AP.directTensor.obj M)
      (kFlat_directTensor_obj.{uA, uB, max v uA uB uC} AP PN.kFlat M hM)
    have := isIso_compositeCounit_app.{uA, uB, uC, v} AP BL M
    simp only [iteratedComparison, NatTrans.comp_app, Functor.whiskerLeft_app]
    infer_instance
  have hI : iterated.IsLeftDerivedFunctor iteratedComparison W_A :=
    isLeftDerivedFunctor_of_isIso_app_kFlat.{uA, max v uB uC} _ together iterated
      togetherComparison iteratedComparison hTiso hIiso
  exact Functor.leftDerivedNatIso iterated together iteratedComparison togetherComparison W_A
    (Iso.refl direct)

end CochainComplex.DerivedTensor.IteratedChangeOfRings

end
