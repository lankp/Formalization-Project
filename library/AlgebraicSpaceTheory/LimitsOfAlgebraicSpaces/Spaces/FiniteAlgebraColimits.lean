/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteAlgebraColimits.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Separated
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction

/-!
# Algebras on an algebraic space and their finite subalgebras

## Main definitions

* `AlgebraicGeometry.Space.AlgebraSheaf`: a sheaf of commutative `𝒪_F`-algebras on the small étale
  site of `F`.
* `AlgebraicGeometry.Space.AlgebraSheaf.IsQuasicoherent`, `IsFinite`, `IsIntegral`, `IsFiniteType`,
  `IsFinitePresentation`: its properties, the last four on the affine étale charts.
* `AlgebraicGeometry.Space.FiniteSubalgebra`: the finite quasi-coherent subalgebras, with their
  diagram and cocone.

## Main results

* `AlgebraicGeometry.Space.AlgebraSheaf.IsFinite.of_isFiniteType_of_injective`: a subalgebra of
  finite type of an integral algebra is finite.

## Implementation notes

The sections of an algebra may live in another universe than the schemes; its structure is
therefore a family of ring homomorphisms, not a morphism of sheaves.

## References

* [Stacks Project, Tag 02JJ](https://stacks.math.columbia.edu/tag/02JJ)
* [Stacks Project, Tag 082A](https://stacks.math.columbia.edu/tag/082A)
* [Stacks Project, Tag 082B](https://stacks.math.columbia.edu/tag/082B)
* [Stacks Project, Tag 082C](https://stacks.math.columbia.edu/tag/082C)
* [Stacks Project, Tag 086Z](https://stacks.math.columbia.edu/tag/086Z)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u m

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hF : IsAlgebraicSpace B S hS F)

/-- A sheaf of commutative algebras over the structure sheaf of the small étale site of the
algebraic space `F`. -/
structure AlgebraSheaf where
  /-- The underlying sheaf of commutative rings. -/
  right : Sheaf (SmallEtale.topology B S hS F) CommRingCat.{m}
  /-- The structure map on each étale chart. -/
  algebraMap (U : (SmallEtale B S hS F)ᵒᵖ) :
    (structureSheaf B S hS F hF).obj.obj U →+* right.obj.obj U
  /-- The structure maps commute with restriction. -/
  algebraMap_natural {U V : (SmallEtale B S hS F)ᵒᵖ} (f : U ⟶ V)
      (r : (structureSheaf B S hS F hF).obj.obj U) :
    right.obj.map f (algebraMap U r) =
      algebraMap V ((structureSheaf B S hS F hF).obj.map f r)

namespace AlgebraSheaf

variable {B S hS F hF}

/-- A morphism of algebra sheaves: a morphism of the sheaves of rings compatible with the structure
maps. -/
@[ext]
structure Hom (A C : AlgebraSheaf.{u, m} B S hS F hF) where
  /-- The underlying morphism of sheaves of rings. -/
  right : A.right ⟶ C.right
  /-- Compatibility with the structure maps. -/
  comm (U : (SmallEtale B S hS F)ᵒᵖ)
      (r : (structureSheaf B S hS F hF).obj.obj U) :
    right.hom.app U (A.algebraMap U r) = C.algebraMap U r

/-- Algebra sheaves form a category, with morphisms `AlgebraSheaf.Hom`. -/
instance : Category (AlgebraSheaf.{u, m} B S hS F hF) where
  Hom := Hom
  id A := ⟨𝟙 A.right, fun _ _ ↦ rfl⟩
  comp f g := ⟨f.right ≫ g.right, fun U r ↦ by
    change g.right.hom.app U (f.right.hom.app U _) = _
    rw [f.comm, g.comm]⟩

/-- The underlying morphism of sheaves of rings of the identity is the identity. -/
@[simp]
theorem id_right (A : AlgebraSheaf.{u, m} B S hS F hF) :
    Hom.right (𝟙 A) = 𝟙 A.right :=
  rfl

/-- The underlying morphism of sheaves of rings of a composite is the composite. -/
@[simp]
theorem comp_right {A C D : AlgebraSheaf.{u, m} B S hS F hF} (f : A ⟶ C) (g : C ⟶ D) :
    (f ≫ g).right = f.right ≫ g.right :=
  rfl

/-- Forget the algebra structure, keeping the underlying sheaf of rings. -/
def forget : AlgebraSheaf.{u, m} B S hS F hF ⥤
    Sheaf (SmallEtale.topology B S hS F) CommRingCat.{m} where
  obj A := A.right
  map f := f.right

/-- The forgetful functor from algebra sheaves to sheaves of rings is faithful. -/
instance : (forget (B := B) (S := S) (hS := hS) (F := F) (hF := hF)).Faithful where
  map_injective h := Hom.ext h

/-- The structure map of an algebra sheaf, as a morphism of sheaves of rings. -/
def hom (A : AlgebraSheaf.{u, u} B S hS F hF) :
    structureSheaf B S hS F hF ⟶ A.right where
  hom :=
    { app := fun U ↦ CommRingCat.ofHom (A.algebraMap U)
      naturality := fun _ _ f ↦ by
        ext r
        exact (A.algebraMap_natural f r).symm }

/-- The algebra sheaf of a morphism of sheaves of rings out of the structure sheaf. -/
def ofHom {R : Sheaf (SmallEtale.topology B S hS F) CommRingCat.{u}}
    (f : structureSheaf B S hS F hF ⟶ R) :
    AlgebraSheaf.{u, u} B S hS F hF where
  right := R
  algebraMap U := (f.hom.app U).hom
  algebraMap_natural g r := (ConcreteCategory.congr_hom (f.hom.naturality g) r).symm

/-- The `𝒪_F`-module underlying an algebra sheaf. -/
noncomputable def underlyingModule (A : AlgebraSheaf.{u, m} B S hS F hF) :
    Modules.{u, m} B S hS F hF := by
  let R := (structureSheaf B S hS F hF).obj ⋙ forget₂ CommRingCat.{u} RingCat.{u}
  let M := A.right.obj ⋙ forget₂ CommRingCat.{m} RingCat.{m} ⋙
    forget₂ RingCat.{m} AddCommGrpCat.{m}
  letI : ∀ U, Module (R.obj U) (M.obj U) :=
    fun U ↦ Module.compHom (A.right.obj.obj U) (A.algebraMap U)
  refine
    { val := PresheafOfModules.ofPresheaf (R := R) M ?_
      isSheaf := (SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf A.right))).isSheaf }
  intro U V f r x
  change A.right.obj.obj U at x
  change A.right.obj.map f (A.algebraMap U r * x) =
    A.algebraMap V ((structureSheaf B S hS F hF).obj.map f r) * A.right.obj.map f x
  rw [map_mul, A.algebraMap_natural]

/-- An algebra sheaf is quasi-coherent if its underlying module is. -/
abbrev IsQuasicoherent (A : AlgebraSheaf.{u, m} B S hS F hF) : Prop :=
  SheafOfModules.IsQuasicoherentOnSite.{u + 1, u, u, m} (underlyingModule A)

/-- An algebra sheaf is finite if its structure map is so on every affine étale chart. -/
def IsFinite (A : AlgebraSheaf.{u, m} B S hS F hF) : Prop :=
  ∀ U : SmallEtale B S hS F,
    IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj U) →
      RingHom.Finite (A.algebraMap (.op U))

/-- An algebra sheaf is integral if its structure map is so on every affine étale chart. -/
def IsIntegral (A : AlgebraSheaf.{u, m} B S hS F hF) : Prop :=
  ∀ U : SmallEtale B S hS F,
    IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj U) →
      RingHom.IsIntegral (A.algebraMap (.op U))

/-- An algebra sheaf is of finite type if its structure map is so on every affine étale chart. -/
def IsFiniteType (A : AlgebraSheaf.{u, m} B S hS F hF) : Prop :=
  ∀ U : SmallEtale B S hS F,
    IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj U) →
      RingHom.FiniteType (A.algebraMap (.op U))

/-- An algebra sheaf is of finite presentation if its structure map is so on every affine étale
chart. -/
def IsFinitePresentation (A : AlgebraSheaf.{u, m} B S hS F hF) : Prop :=
  ∀ U : SmallEtale B S hS F,
    IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj U) →
      RingHom.FinitePresentation (A.algebraMap (.op U))

/-- An algebra sheaf is finite if and only if it is integral and of finite type. -/
theorem isFinite_iff_isIntegral_and_isFiniteType (A : AlgebraSheaf.{u, m} B S hS F hF) :
    A.IsFinite ↔ A.IsIntegral ∧ A.IsFiniteType := by
  simp only [IsFinite, IsIntegral, IsFiniteType, RingHom.finite_iff_isIntegral_and_finiteType,
    forall_and]

/-- A finite algebra sheaf is of finite type. -/
theorem IsFinite.isFiniteType {A : AlgebraSheaf.{u, m} B S hS F hF} (h : A.IsFinite) :
    A.IsFiniteType :=
  ((isFinite_iff_isIntegral_and_isFiniteType A).1 h).2

/-- An algebra sheaf of finite presentation is of finite type. -/
theorem IsFinitePresentation.isFiniteType {A : AlgebraSheaf.{u, m} B S hS F hF}
    (h : A.IsFinitePresentation) : A.IsFiniteType :=
  fun U hU ↦ RingHom.FiniteType.of_finitePresentation (h U hU)

/-- A morphism of algebra sheaves commutes with the structure maps on sections. -/
theorem comp_algebraMap {A C : AlgebraSheaf.{u, m} B S hS F hF} (f : A ⟶ C)
    (U : (SmallEtale B S hS F)ᵒᵖ) :
    ((f.right.hom.app U).hom).comp (A.algebraMap U) = C.algebraMap U :=
  RingHom.ext fun r ↦ f.comm U r

/-- If `f : A ⟶ C` is injective on sections and `C` is integral, then so is `A`. -/
theorem IsIntegral.of_injective {A C : AlgebraSheaf.{u, m} B S hS F hF} (f : A ⟶ C)
    (hf : ∀ U : (SmallEtale B S hS F)ᵒᵖ, Function.Injective (f.right.hom.app U).hom)
    (hC : C.IsIntegral) : A.IsIntegral := by
  intro U hU
  refine RingHom.IsIntegral.tower_bot (A.algebraMap (.op U)) ((f.right.hom.app (.op U)).hom)
    (hf (.op U)) ?_
  rw [comp_algebraMap f (.op U)]
  exact hC U hU

/-- If `f : A ⟶ C` is injective on sections, `C` is integral and `A` is of finite type, then `A` is
finite. -/
theorem IsFinite.of_isFiniteType_of_injective {A C : AlgebraSheaf.{u, m} B S hS F hF}
    (f : A ⟶ C)
    (hf : ∀ U : (SmallEtale B S hS F)ᵒᵖ, Function.Injective (f.right.hom.app U).hom)
    (hC : C.IsIntegral) (hA : A.IsFiniteType) : A.IsFinite :=
  (isFinite_iff_isIntegral_and_isFiniteType A).2 ⟨IsIntegral.of_injective f hf hC, hA⟩

end AlgebraSheaf

/-! ### Finite quasi-coherent subalgebras -/

/-- The finite quasi-coherent subalgebras of `A`. -/
abbrev FiniteSubalgebra (A : AlgebraSheaf.{u, m} B S hS F hF) :=
  ObjectProperty.FullSubcategory fun C : Subobject A ↦
    (C : AlgebraSheaf.{u, m} B S hS F hF).IsQuasicoherent ∧
      (C : AlgebraSheaf.{u, m} B S hS F hF).IsFinite

/-- The inclusion diagram of the finite quasi-coherent subalgebras of `A`. -/
noncomputable def finiteSubalgebraDiagram (A : AlgebraSheaf.{u, m} B S hS F hF) :
    FiniteSubalgebra B S hS F hF A ⥤ AlgebraSheaf.{u, m} B S hS F hF :=
  ObjectProperty.ι _ ⋙ Subobject.underlying

/-- The cocone of the inclusions of the finite quasi-coherent subalgebras of `A`. -/
noncomputable def finiteSubalgebraCocone (A : AlgebraSheaf.{u, m} B S hS F hF) :
    Cocone (finiteSubalgebraDiagram B S hS F hF A) :=
  Cocone.mk A
    { app := fun C ↦ C.obj.arrow
      naturality := fun _ _ f ↦ Subobject.underlying_arrow f.hom }

end AlgebraicGeometry.Space
