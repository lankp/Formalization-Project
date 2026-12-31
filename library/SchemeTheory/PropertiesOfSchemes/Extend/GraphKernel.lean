/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QuasiCoherent/Extend/GraphKernel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.CohomologyOfSchemes.PullbackSections.Qcqs
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Limits.SmallComplete
public import Mathlib.CategoryTheory.Sites.Abelian
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.SheavesOfModules.SectionsColimit.Basic
public import Preliminaries.Topology.OpensMapFinal
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChange.Sections
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import SchemeTheory.PropertiesOfSchemes.GabberResult.Abelian
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.BasicOpen

/-!
# Graph kernels along a quasi-compact open immersion

Let `j : U ⟶ X` be an open immersion of schemes, `F` a module on `X`, `G` a module on `U` and
`φ : G ⟶ j^*F` a morphism. The *graph kernel* of `φ` is the kernel of `F ⊞ j_*G ⟶ j_*j^*F`,
`(a, b) ↦ η a - j_*φ b`, where `η` is the unit of `j^* ⊣ j_*`. Its restriction to `U` is `G`, and it
is quasi-coherent when `j` is quasi-compact and `F` and `G` are quasi-coherent.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.graphKernel`: the graph kernel.
* `AlgebraicGeometry.Scheme.Modules.graphKernelProjection`: its projection to `F`.
* `CategoryTheory.Limits.kernelBiprodDescIdNegIso`: the graph of `f : B ⟶ A` identifies `B` with the
  kernel of `A ⊞ B ⟶ A`, `(a, b) ↦ a - f b`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.graphKernel_isQuasicoherent`: the graph kernel is
  quasi-coherent.
* `AlgebraicGeometry.Scheme.Modules.graphKernelPullbackIso`: the restriction of the graph kernel to
  `U` is `G`; by `AlgebraicGeometry.Scheme.Modules.graphKernelPullbackIso_hom_comp` the projection
  restricts to `φ`.
* `AlgebraicGeometry.Scheme.Modules.graphKernelProjection_mono`: the projection is a monomorphism
  when `φ` is.

## References

* [Stacks Project, Tag 01PE](https://stacks.math.columbia.edu/tag/01PE)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]

/-- The graph of `f : B ⟶ A` identifies `B` with the kernel of `A ⊞ B ⟶ A`, `(a, b) ↦ a - f b`. -/
def kernelBiprodDescIdNegIso {A B : C} (f : B ⟶ A)
    [HasKernel (biprod.desc (𝟙 A) (-f))] : kernel (biprod.desc (𝟙 A) (-f)) ≅ B where
  hom := kernel.ι (biprod.desc (𝟙 A) (-f)) ≫ biprod.snd
  inv := kernel.lift (biprod.desc (𝟙 A) (-f)) (biprod.lift f (𝟙 B)) (by simp)
  hom_inv_id := by
    refine (cancel_mono (kernel.ι (biprod.desc (𝟙 A) (-f)))).1 ?_
    rw [Category.assoc, kernel.lift_ι, Category.id_comp]
    refine biprod.hom_ext _ _ ?_ ?_
    · have h : kernel.ι (biprod.desc (𝟙 A) (-f)) ≫ biprod.fst
          + -(kernel.ι (biprod.desc (𝟙 A) (-f)) ≫ biprod.snd ≫ f) = 0 := by
        simpa [biprod.desc_eq] using kernel.condition (biprod.desc (𝟙 A) (-f))
      simpa using (add_neg_eq_zero.mp h).symm
    · simp
  inv_hom_id := by
    rw [← Category.assoc, kernel.lift_ι]
    simp

/-- The two components of the kernel of `biprod.desc f g`, followed by `f` and `g`, have sum zero.
-/
lemma kernel_ι_comp_biprod_desc_add {A B W : C} (f : A ⟶ W) (g : B ⟶ W)
    [HasKernel (biprod.desc f g)] :
    kernel.ι (biprod.desc f g) ≫ biprod.fst ≫ f +
      kernel.ι (biprod.desc f g) ≫ biprod.snd ≫ g = 0 := by
  rw [← Preadditive.comp_add, ← biprod.desc_eq]
  exact kernel.condition _

/-- The isomorphism `kernelBiprodDescIdNegIso f` is the kernel inclusion followed by the second
projection. -/
@[simp]
lemma kernelBiprodDescIdNegIso_hom {A B : C} (f : B ⟶ A)
    [HasKernel (biprod.desc (𝟙 A) (-f))] :
    (kernelBiprodDescIdNegIso f).hom = kernel.ι (biprod.desc (𝟙 A) (-f)) ≫ biprod.snd :=
  rfl

end CategoryTheory.Limits

namespace AlgebraicGeometry.Scheme.Modules

/-- A biproduct of two quasi-coherent modules on a scheme is quasi-coherent. -/
instance isQuasicoherent_biprod {X : Scheme.{u}} (M N : X.Modules)
    [M.IsQuasicoherent] [N.IsQuasicoherent] : (M ⊞ N).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso (biprod.isoProd M N).symm
    (isQuasicoherent_binaryProduct X)

variable {U X : Scheme.{u}} (j : U ⟶ X) (F : X.Modules) (G : U.Modules)
  (φ : G ⟶ (pullback j).obj F)

/-- The morphism `F ⊞ j_*G ⟶ j_*j^*F`, `(a, b) ↦ η a - j_*φ b`, where `η` is the unit of `j^* ⊣
j_*`. -/
def graphKernelMap :
    F ⊞ (pushforward j).obj G ⟶ (pushforward j).obj ((pullback j).obj F) :=
  biprod.desc ((pullbackPushforwardAdjunction j).unit.app F) (-(pushforward j).map φ)

/-- The graph kernel of `φ : G ⟶ j^*F`: the kernel of `F ⊞ j_*G ⟶ j_*j^*F`, `(a, b) ↦ η a - j_*φ b`.
-/
@[implicit_reducible]
def graphKernel : X.Modules := kernel (graphKernelMap j F G φ)

/-- The projection of the graph kernel to `F`. -/
def graphKernelProjection : graphKernel j F G φ ⟶ F :=
  kernel.ι (graphKernelMap j F G φ) ≫ biprod.fst

/-- On the graph kernel, the first component followed by the unit equals the second component
followed by `j_*φ`. -/
lemma graphKernel_ι_comp_fst_unit :
    kernel.ι (graphKernelMap j F G φ) ≫ biprod.fst ≫
        (pullbackPushforwardAdjunction j).unit.app F =
      kernel.ι (graphKernelMap j F G φ) ≫ biprod.snd ≫ (pushforward j).map φ := by
  have h := kernel_ι_comp_biprod_desc_add
    ((pullbackPushforwardAdjunction j).unit.app F) (-(pushforward j).map φ)
  rw [Preadditive.comp_neg, Preadditive.comp_neg] at h
  exact add_neg_eq_zero.mp h

/-- The graph kernel of a map between quasi-coherent modules along a quasi-compact open immersion
is quasi-coherent. -/
instance graphKernel_isQuasicoherent [IsOpenImmersion j] [QuasiCompact j]
    [F.IsQuasicoherent] [G.IsQuasicoherent] : (graphKernel j F G φ).IsQuasicoherent :=
  inferInstanceAs (kernel (graphKernelMap j F G φ)).IsQuasicoherent

/-- Inverse image along an open immersion preserves finite limits. -/
instance pullback_preservesFiniteLimits [IsOpenImmersion j] :
    PreservesFiniteLimits (pullback j) :=
  preservesFiniteLimits_of_natIso (restrictFunctorIsoPullback j)

/-- The counit of `j^* ⊣ j_*` is an isomorphism for an open immersion `j`. -/
instance pullbackPushforwardAdjunction_counit_isIso [IsOpenImmersion j] :
    IsIso (pullbackPushforwardAdjunction j).counit :=
  Adjunction.counit_isIso_of_R_fully_faithful _

/-- Inverse image preserves binary biproducts. -/
instance pullback_preservesBinaryBiproducts :
    PreservesBinaryBiproducts (pullback j) :=
  preservesBinaryBiproducts_of_preservesBinaryCoproducts _

/-- For an open immersion `j`, the pullback of `F ⊞ j_*G` is `j^*F ⊞ G`. -/
def graphKernelSourceIso [IsOpenImmersion j] :
    (pullback j).obj (F ⊞ (pushforward j).obj G) ≅ (pullback j).obj F ⊞ G :=
  (pullback j).mapBiprod F ((pushforward j).obj G) ≪≫
    biprod.mapIso (Iso.refl _) (asIso ((pullbackPushforwardAdjunction j).counit.app G))

/-- For an open immersion `j`, the counit is an isomorphism from `j^*j_*j^*F` to `j^*F`. -/
def graphKernelTargetIso [IsOpenImmersion j] :
    (pullback j).obj ((pushforward j).obj ((pullback j).obj F)) ≅ (pullback j).obj F :=
  asIso ((pullbackPushforwardAdjunction j).counit.app ((pullback j).obj F))

/-- The isomorphism `graphKernelTargetIso j F` is the counit of `j^* ⊣ j_*` at `j^*F`. -/
@[simp]
lemma graphKernelTargetIso_hom [IsOpenImmersion j] :
    (graphKernelTargetIso j F).hom =
      (pullbackPushforwardAdjunction j).counit.app ((pullback j).obj F) :=
  rfl

/-- The inverse of `graphKernelSourceIso` restricts on `j^*F` to `j^*` of the first inclusion. -/
lemma graphKernelSourceIso_inv_inl [IsOpenImmersion j] :
    biprod.inl ≫ (graphKernelSourceIso j F G).inv = (pullback j).map biprod.inl := by
  rw [graphKernelSourceIso, Iso.trans_inv, biprod.mapIso_inv, ← Category.assoc, biprod.inl_map,
    Iso.refl_inv, Category.id_comp]
  exact biprod.inl_desc _ _

/-- The inverse of `graphKernelSourceIso` restricts on `G` to the inverse of the counit followed
by `j^*` of the second inclusion. -/
lemma graphKernelSourceIso_inv_inr [IsOpenImmersion j] :
    biprod.inr ≫ (graphKernelSourceIso j F G).inv =
      inv ((pullbackPushforwardAdjunction j).counit.app G) ≫ (pullback j).map biprod.inr := by
  rw [graphKernelSourceIso, Iso.trans_inv, biprod.mapIso_inv, ← Category.assoc, biprod.inr_map,
    Category.assoc]
  exact congrArg (fun x ↦ inv ((pullbackPushforwardAdjunction j).counit.app G) ≫ x)
    (biprod.inr_desc ((pullback j).map biprod.inl) ((pullback j).map biprod.inr))

/-- The second component of `graphKernelSourceIso` is `j^*` of the second projection followed by
the counit. -/
lemma graphKernelSourceIso_hom_snd [IsOpenImmersion j] :
    (graphKernelSourceIso j F G).hom ≫ biprod.snd =
      (pullback j).map biprod.snd ≫ (pullbackPushforwardAdjunction j).counit.app G := by
  rw [graphKernelSourceIso, Iso.trans_hom, biprod.mapIso_hom, Category.assoc, biprod.map_snd,
    ← Category.assoc]
  exact congrArg (fun x ↦ x ≫ (pullbackPushforwardAdjunction j).counit.app G)
    (biprod.lift_snd ((pullback j).map biprod.fst) ((pullback j).map biprod.snd))

/-- The counit of `j^* ⊣ j_*` is natural in `φ`. -/
lemma counit_app_comp [IsOpenImmersion j] :
    (pullbackPushforwardAdjunction j).counit.app G ≫ φ =
      (pullback j).map ((pushforward j).map φ) ≫ (graphKernelTargetIso j F).hom :=
  ((pullbackPushforwardAdjunction j).counit.naturality φ).symm

/-- Under the identifications of source and target, the pullback of `graphKernelMap` is `(a, b) ↦ a
- φ b`. -/
lemma graphKernelSourceIso_inv_map_comp [IsOpenImmersion j] :
    (graphKernelSourceIso j F G).inv ≫ (pullback j).map (graphKernelMap j F G φ) ≫
        (graphKernelTargetIso j F).hom = biprod.desc (𝟙 ((pullback j).obj F)) (-φ) := by
  refine biprod.hom_ext' _ _ ?_ ?_
  · rw [← Category.assoc, graphKernelSourceIso_inv_inl]
    calc (pullback j).map biprod.inl ≫ (pullback j).map (graphKernelMap j F G φ) ≫
            (graphKernelTargetIso j F).hom
        = (pullback j).map (biprod.inl ≫ graphKernelMap j F G φ) ≫
            (graphKernelTargetIso j F).hom := by rw [← Category.assoc, ← Functor.map_comp]
      _ = (pullback j).map ((pullbackPushforwardAdjunction j).unit.app F) ≫
            (pullbackPushforwardAdjunction j).counit.app ((pullback j).obj F) := by
            rw [graphKernelMap, biprod.inl_desc, graphKernelTargetIso_hom]
      _ = 𝟙 ((pullback j).obj F) := Adjunction.left_triangle_components _ F
      _ = biprod.inl ≫ biprod.desc (𝟙 ((pullback j).obj F)) (-φ) := (biprod.inl_desc _ _).symm
  · rw [← Category.assoc, graphKernelSourceIso_inv_inr]
    calc (inv ((pullbackPushforwardAdjunction j).counit.app G) ≫ (pullback j).map biprod.inr) ≫
            (pullback j).map (graphKernelMap j F G φ) ≫ (graphKernelTargetIso j F).hom
        = inv ((pullbackPushforwardAdjunction j).counit.app G) ≫
            (pullback j).map (biprod.inr ≫ graphKernelMap j F G φ) ≫
              (graphKernelTargetIso j F).hom := by
            rw [Category.assoc, ← Category.assoc ((pullback j).map biprod.inr), ← Functor.map_comp]
      _ = inv ((pullbackPushforwardAdjunction j).counit.app G) ≫
            (-((pullback j).map ((pushforward j).map φ) ≫ (graphKernelTargetIso j F).hom)) := by
            rw [graphKernelMap, biprod.inr_desc, Functor.map_neg, Preadditive.neg_comp]
      _ = -φ := by
            rw [← counit_app_comp j F G φ, Preadditive.comp_neg, IsIso.inv_hom_id_assoc]
      _ = biprod.inr ≫ biprod.desc (𝟙 ((pullback j).obj F)) (-φ) := (biprod.inr_desc _ _).symm

/-- The restriction of the graph kernel of `φ : G ⟶ j^*F` along `j` is `G`. -/
def graphKernelPullbackIso [IsOpenImmersion j] :
    (pullback j).obj (graphKernel j F G φ) ≅ G :=
  PreservesKernel.iso (pullback j) (graphKernelMap j F G φ) ≪≫
    kernel.mapIso ((pullback j).map (graphKernelMap j F G φ))
      (biprod.desc (𝟙 ((pullback j).obj F)) (-φ)) (graphKernelSourceIso j F G)
      (graphKernelTargetIso j F)
      (by rw [← graphKernelSourceIso_inv_map_comp j F G φ, Iso.hom_inv_id_assoc]) ≪≫
    kernelBiprodDescIdNegIso φ

/-- The isomorphism `graphKernelPullbackIso` is the pullback of the second projection followed by
the counit. -/
lemma graphKernelPullbackIso_hom [IsOpenImmersion j] :
    (graphKernelPullbackIso j F G φ).hom =
      (pullback j).map (kernel.ι (graphKernelMap j F G φ) ≫ biprod.snd) ≫
        (pullbackPushforwardAdjunction j).counit.app G := by
  rw [graphKernelPullbackIso, Iso.trans_hom, Iso.trans_hom, kernelBiprodDescIdNegIso_hom,
    kernel.mapIso_hom, kernel.lift_ι_assoc, PreservesKernel.iso_hom, Category.assoc,
    kernelComparison_comp_ι_assoc, graphKernelSourceIso_hom_snd, ← Category.assoc,
    ← Functor.map_comp]

/-- The projection of the graph kernel to `F` restricts to `φ`. -/
lemma graphKernelPullbackIso_hom_comp [IsOpenImmersion j] :
    (graphKernelPullbackIso j F G φ).hom ≫ φ =
      (pullback j).map (graphKernelProjection j F G φ) := by
  rw [graphKernelPullbackIso_hom, Category.assoc, counit_app_comp j F G φ, ← Category.assoc,
    ← Functor.map_comp, Category.assoc, ← graphKernel_ι_comp_fst_unit, graphKernelTargetIso_hom,
    show kernel.ι (graphKernelMap j F G φ) ≫ biprod.fst ≫
        (pullbackPushforwardAdjunction j).unit.app F =
        graphKernelProjection j F G φ ≫ (pullbackPushforwardAdjunction j).unit.app F from
      (Category.assoc _ _ _).symm,
    Functor.map_comp, Category.assoc, Adjunction.left_triangle_components, Category.comp_id]

/-- The projection of the graph kernel to `F` is a monomorphism when `φ` is. -/
instance graphKernelProjection_mono [Mono φ] :
    Mono (graphKernelProjection j F G φ) := by
  have hmono : Mono ((pushforward j).map φ) := inferInstance
  refine ⟨fun {Z} a b hab ↦ ?_⟩
  have hfst : a ≫ kernel.ι (graphKernelMap j F G φ) ≫ biprod.fst =
      b ≫ kernel.ι (graphKernelMap j F G φ) ≫ biprod.fst := hab
  refine (cancel_mono (kernel.ι (graphKernelMap j F G φ))).1 (biprod.hom_ext _ _ ?_ ?_)
  · rw [Category.assoc, Category.assoc]
    exact hfst
  · refine (cancel_mono ((pushforward j).map φ)).1 ?_
    calc ((a ≫ kernel.ι (graphKernelMap j F G φ)) ≫ biprod.snd) ≫ (pushforward j).map φ
        = a ≫ kernel.ι (graphKernelMap j F G φ) ≫ biprod.fst ≫
            (pullbackPushforwardAdjunction j).unit.app F := by
          rw [graphKernel_ι_comp_fst_unit]
          simp only [Category.assoc]
      _ = b ≫ kernel.ι (graphKernelMap j F G φ) ≫ biprod.fst ≫
            (pullbackPushforwardAdjunction j).unit.app F := by
          rw [← Category.assoc (kernel.ι (graphKernelMap j F G φ)), ← Category.assoc a,
            ← Category.assoc b, hfst]
      _ = ((b ≫ kernel.ι (graphKernelMap j F G φ)) ≫ biprod.snd) ≫ (pushforward j).map φ := by
          rw [graphKernel_ι_comp_fst_unit]
          simp only [Category.assoc]

end AlgebraicGeometry.Scheme.Modules
