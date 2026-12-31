/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteTypeSubalgebras.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteAlgebraColimits

/-!
# Quasi-coherent subalgebras of finite type

## Main definitions

* `AlgebraicGeometry.Space.FiniteTypeSubalgebra`: the quasi-coherent subalgebras of finite type of
  an algebra on an algebraic space, with their diagram and cocone.

## Main results

* `AlgebraicGeometry.Space.AlgebraSheaf.injective_app_of_mono`: a monomorphism of algebra sheaves
  is injective on sections.
* `AlgebraicGeometry.Space.isFiltered_finiteSubalgebra_of_isFiltered_finiteTypeSubalgebra`,
  `AlgebraicGeometry.Space.nonempty_isColimit_finiteSubalgebraCocone_of_finiteTypeSubalgebraCocone`:
  for an integral algebra, the finite subalgebras are directed with colimit the algebra if those of
  finite type are.

## References

* [Stacks Project, Tag 082B](https://stacks.math.columbia.edu/tag/082B)
* [Stacks Project, Tag 082C](https://stacks.math.columbia.edu/tag/082C)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u m

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hF : IsAlgebraicSpace B S hS F)

namespace AlgebraSheaf

variable {B S hS F hF}

/-! ### The kernel pair of a morphism of algebra sheaves -/

/-- The kernel pair of a morphism of algebra sheaves: the fibre product of the sheaves of rings,
with the diagonal structure map. -/
private noncomputable def kernelPair {A C : AlgebraSheaf.{u, m} B S hS F hF} (f : A ⟶ C) :
    AlgebraSheaf.{u, m} B S hS F hF where
  right := pullback f.right f.right
  algebraMap U := ((pullback.lift (𝟙 A.right) (𝟙 A.right) rfl :
    A.right ⟶ pullback f.right f.right).hom.app U).hom.comp (A.algebraMap U)
  algebraMap_natural {U V} g r := by
    rw [RingHom.comp_apply, RingHom.comp_apply, ← A.algebraMap_natural g r]
    exact (ConcreteCategory.congr_hom ((pullback.lift (𝟙 A.right) (𝟙 A.right) rfl :
      A.right ⟶ pullback f.right f.right).hom.naturality g) (A.algebraMap U r)).symm

/-- The first projection of the kernel pair. -/
private noncomputable def kernelPairFst {A C : AlgebraSheaf.{u, m} B S hS F hF} (f : A ⟶ C) :
    kernelPair f ⟶ A where
  right := pullback.fst f.right f.right
  comm U r := congrArg (fun φ : A.right ⟶ A.right ↦ φ.hom.app U (A.algebraMap U r))
    (pullback.lift_fst (𝟙 A.right) (𝟙 A.right) rfl)

/-- The second projection of the kernel pair. -/
private noncomputable def kernelPairSnd {A C : AlgebraSheaf.{u, m} B S hS F hF} (f : A ⟶ C) :
    kernelPair f ⟶ A where
  right := pullback.snd f.right f.right
  comm U r := congrArg (fun φ : A.right ⟶ A.right ↦ φ.hom.app U (A.algebraMap U r))
    (pullback.lift_snd (𝟙 A.right) (𝟙 A.right) rfl)

/-- The two projections of the kernel pair of `f` agree after `f`. -/
private theorem kernelPairFst_comp {A C : AlgebraSheaf.{u, m} B S hS F hF} (f : A ⟶ C) :
    kernelPairFst f ≫ f = kernelPairSnd f ≫ f :=
  Hom.ext pullback.condition

/-! ### Monomorphisms of algebra sheaves -/

/-- A monomorphism of algebra sheaves is a monomorphism of sheaves of rings. -/
theorem mono_right_of_mono {A C : AlgebraSheaf.{u, m} B S hS F hF} (f : A ⟶ C) [Mono f] :
    Mono f.right := by
  have key : pullback.fst f.right f.right = pullback.snd f.right f.right :=
    congrArg Hom.right ((cancel_mono f).1 (kernelPairFst_comp f))
  exact ⟨fun g h hgh ↦ (pullback.lift_fst g h hgh).symm.trans
    ((pullback.lift g h hgh ≫= key).trans (pullback.lift_snd g h hgh))⟩

/-- A monomorphism of algebra sheaves is injective on sections. -/
theorem injective_app_of_mono {A C : AlgebraSheaf.{u, m} B S hS F hF} (f : A ⟶ C) [Mono f]
    (U : (SmallEtale B S hS F)ᵒᵖ) : Function.Injective (f.right.hom.app U).hom := by
  have := mono_right_of_mono f
  have : Mono ((sheafToPresheaf (SmallEtale.topology B S hS F) CommRingCat.{m}).map f.right) :=
    inferInstance
  have : Mono (f.right.hom.app U) := (NatTrans.mono_iff_mono_app f.right.hom).1 this U
  exact ConcreteCategory.injective_of_mono_of_preservesPullback (f.right.hom.app U)

/-- The inclusion of a subalgebra is injective on sections. -/
theorem injective_subobject_arrow_app {A : AlgebraSheaf.{u, m} B S hS F hF} (C : Subobject A)
    (U : (SmallEtale B S hS F)ᵒᵖ) :
    Function.Injective (C.arrow.right.hom.app U).hom :=
  injective_app_of_mono C.arrow U

end AlgebraSheaf

/-! ### Quasi-coherent subalgebras of finite type -/

/-- The quasi-coherent subalgebras of finite type of `A`. -/
abbrev FiniteTypeSubalgebra (A : AlgebraSheaf.{u, m} B S hS F hF) :=
  ObjectProperty.FullSubcategory fun C : Subobject A ↦
    (C : AlgebraSheaf.{u, m} B S hS F hF).IsQuasicoherent ∧
      (C : AlgebraSheaf.{u, m} B S hS F hF).IsFiniteType

/-- The inclusion diagram of the quasi-coherent subalgebras of finite type of `A`. -/
noncomputable def finiteTypeSubalgebraDiagram (A : AlgebraSheaf.{u, m} B S hS F hF) :
    FiniteTypeSubalgebra B S hS F hF A ⥤ AlgebraSheaf.{u, m} B S hS F hF :=
  ObjectProperty.ι _ ⋙ Subobject.underlying

/-- The cocone of the inclusions of the quasi-coherent subalgebras of finite type of `A`. -/
noncomputable def finiteTypeSubalgebraCocone (A : AlgebraSheaf.{u, m} B S hS F hF) :
    Cocone (finiteTypeSubalgebraDiagram B S hS F hF A) :=
  Cocone.mk A
    { app := fun C ↦ C.obj.arrow
      naturality := fun _ _ f ↦ Subobject.underlying_arrow f.hom }

/-- The quasi-coherent subalgebras of finite type of `A` are filtered if there is one and any two
have an upper bound. -/
theorem isFiltered_finiteTypeSubalgebra_of_cocone_objs (A : AlgebraSheaf.{u, m} B S hS F hF)
    (h₀ : Nonempty (FiniteTypeSubalgebra B S hS F hF A))
    (h : ∀ C D : FiniteTypeSubalgebra B S hS F hF A,
      ∃ (E : FiniteTypeSubalgebra B S hS F hF A) (_ : C ⟶ E) (_ : D ⟶ E), True) :
    IsFiltered (FiniteTypeSubalgebra B S hS F hF A) where
  cocone_objs := h
  cocone_maps _ Y _ _ := ⟨Y, 𝟙 Y, ObjectProperty.hom_ext _ (Subsingleton.elim _ _)⟩
  nonempty := h₀

/-! ### Finite subalgebras of an integral algebra -/

/-- A quasi-coherent subalgebra of an integral algebra is finite if and only if it is of finite
type. -/
private theorem isQuasicoherent_and_isFinite_eq (A : AlgebraSheaf.{u, m} B S hS F hF)
    (hA : A.IsIntegral) :
    (fun C : Subobject A ↦ (C : AlgebraSheaf.{u, m} B S hS F hF).IsQuasicoherent ∧
        (C : AlgebraSheaf.{u, m} B S hS F hF).IsFinite) =
      fun C : Subobject A ↦ (C : AlgebraSheaf.{u, m} B S hS F hF).IsQuasicoherent ∧
        (C : AlgebraSheaf.{u, m} B S hS F hF).IsFiniteType :=
  funext fun C ↦ propext (and_congr_right fun _ ↦ ⟨AlgebraSheaf.IsFinite.isFiniteType,
    AlgebraSheaf.IsFinite.of_isFiniteType_of_injective C.arrow
      (AlgebraSheaf.injective_subobject_arrow_app C) hA⟩)

/-- The finite quasi-coherent subalgebras of an integral algebra are filtered if those of finite
type are. -/
theorem isFiltered_finiteSubalgebra_of_isFiltered_finiteTypeSubalgebra
    (A : AlgebraSheaf.{u, m} B S hS F hF) (hA : A.IsIntegral)
    (h : IsFiltered (FiniteTypeSubalgebra B S hS F hF A)) :
    IsFiltered (FiniteSubalgebra B S hS F hF A) :=
  (congrArg (fun P : ObjectProperty (Subobject A) ↦ IsFiltered P.FullSubcategory)
    (isQuasicoherent_and_isFinite_eq B S hS F hF A hA)).mpr h

/-- An integral algebra is the colimit of its finite quasi-coherent subalgebras if it is the
colimit of those of finite type. -/
theorem nonempty_isColimit_finiteSubalgebraCocone_of_finiteTypeSubalgebraCocone
    (A : AlgebraSheaf.{u, m} B S hS F hF) (hA : A.IsIntegral)
    (h : Nonempty (IsColimit (finiteTypeSubalgebraCocone B S hS F hF A))) :
    Nonempty (IsColimit (finiteSubalgebraCocone B S hS F hF A)) :=
  (congrArg (fun P : ObjectProperty (Subobject A) ↦ Nonempty (IsColimit (Cocone.mk A
    { app := fun C ↦ C.obj.arrow
      naturality := fun _ _ f ↦ Subobject.underlying_arrow f.hom } :
      Cocone (P.ι ⋙ Subobject.underlying))))
    (isQuasicoherent_and_isFinite_eq B S hS F hF A hA)).mpr h

end AlgebraicGeometry.Space
