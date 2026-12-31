/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ExteriorPowerDegreeOne.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.CommutativeAlgebra.TensorAlgebra.ToTensorPowerRange
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorExteriorSymmetricConstruction

/-!
# The first exterior power of a sheaf of modules

## References

* [Stacks Project, Tag 01CG](https://stacks.math.columbia.edu/tag/01CG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Sheaf

universe v u w a

namespace PresheafOfModules

section Sectionwise

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}}
  (F : PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat))

/-- The map from `F` to its exterior algebra is injective on sections. -/
theorem exteriorAlgebraGen_injective (X : Cᵒᵖ) :
    Function.Injective (PresheafOfModules.Hom.app (exteriorAlgebraGen F) X) := fun m m' h ↦
  (ExteriorAlgebra.ι_inj ((O ⋙ forget₂ _ RingCat).obj X) m m').1
    (congrArg (exteriorAlgebraPieceVal 1 F X) h)

/-- The degree-one part of the exterior algebra is the image of `F`. -/
theorem mem_range_ι_of_exteriorAlgebraPieceVal_one (X : Cᵒᵖ)
    (z : (exteriorAlgebraPiece 1 F).obj X) :
    exteriorAlgebraPieceVal 1 F X z ∈
      LinearMap.range (ExteriorAlgebra.ι ((O ⋙ forget₂ _ RingCat).obj X) :
        F.obj X →ₗ[(O ⋙ forget₂ _ RingCat).obj X] _) :=
  ExteriorAlgebra.intPiece_one ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X) ▸
    (z : ↥(ExteriorAlgebra.intPiece ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X) 1)).2

/-- The map from `F` to the degree-one part of its exterior algebra is surjective on sections. -/
theorem exteriorAlgebraGen_surjective (X : Cᵒᵖ) :
    Function.Surjective (PresheafOfModules.Hom.app (exteriorAlgebraGen F) X) := fun z ↦ by
  obtain ⟨m, hm⟩ := mem_range_ι_of_exteriorAlgebraPieceVal_one F X z
  exact ⟨m, exteriorAlgebraPieceVal_injective 1 F X hm⟩

/-- The first exterior power of a presheaf of modules `F` is `F`. -/
noncomputable def exteriorAlgebraGenIso : F ≅ exteriorAlgebraPiece 1 F := by
  have hiso : ∀ X : Cᵒᵖ, IsIso ((exteriorAlgebraGen F).app X) := fun X ↦
    (ConcreteCategory.isIso_iff_bijective _).mpr
      ⟨exteriorAlgebraGen_injective F X, exteriorAlgebraGen_surjective F X⟩
  refine isoMk (fun X ↦ asIso ((exteriorAlgebraGen F).app X)) ?_
  intro X Y f
  exact (exteriorAlgebraGen F).naturality f

/-- `exteriorAlgebraGenIso` is `exteriorAlgebraGen`. -/
@[simp]
theorem exteriorAlgebraGenIso_hom : (exteriorAlgebraGenIso F).hom = exteriorAlgebraGen F := rfl

end Sectionwise

end PresheafOfModules

namespace SheafOfModules

open PresheafOfModules

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  (F : SheafOfModules.{w} (toRingCat J Osharp))

/-- The sheafified first exterior power of `F` is `F`. -/
noncomputable def sheafifiedExteriorPieceOneIso :
    (PresheafOfModules.sheafification (𝟙 (toRingCat J Osharp).obj)).obj
        (exteriorAlgebraPiece (1 : ℤ) F.val) ≅ F :=
  (PresheafOfModules.sheafification (𝟙 (toRingCat J Osharp).obj)).mapIso
      (exteriorAlgebraGenIso F.val).symm ≪≫
    sheafifiedValIso J F

/-- `F` is the degree-one part of its sheafified exterior algebra. -/
noncomputable def sheafifiedExteriorGeneratorIso :
    F ≅ (sheafifiedExteriorAlgebra J F).piece 1 :=
  (sheafifiedExteriorPieceOneIso J F).symm

/-- `sheafifiedExteriorGeneratorIso` is the generator in degree one. -/
theorem sheafifiedExteriorGeneratorIso_hom :
    (sheafifiedExteriorGeneratorIso J F).hom = sheafifiedExteriorGenerator J F := rfl

/-- The isomorphisms from `F` to the degree-one parts of two exterior algebras are compatible. -/
private theorem generatorIso_hom_comp_pieceIso_hom {A : GradedAlgebra.{w, w} (toRingCat J Osharp)}
    {ι : F ⟶ A.piece 1} (hA : GradedAlgebra.IsExteriorAlgebra A ι) :
    (sheafifiedExteriorGeneratorIso J F).hom ≫
      ((isExteriorAlgebra_sheafifiedExteriorAlgebra J F).pieceIso hA 1).hom = ι := by
  rw [sheafifiedExteriorGeneratorIso_hom]
  exact GradedAlgebra.IsExteriorAlgebra.pieceIso_generator _ hA

namespace TensorExteriorSymmetricAlgebras

variable {J F} (A : TensorExteriorSymmetricAlgebras J F)

/-- The first exterior power of a sheaf of modules `F` is `F`. -/
noncomputable def exteriorGeneratorIso : F ≅ A.exterior.piece 1 :=
  sheafifiedExteriorGeneratorIso J F ≪≫
    (isExteriorAlgebra_sheafifiedExteriorAlgebra J F).pieceIso A.exterior_isExteriorAlgebra 1

/-- `exteriorGeneratorIso` is the generator in degree one. -/
theorem exteriorGeneratorIso_hom : A.exteriorGeneratorIso.hom = A.exteriorGenerator := by
  exact generatorIso_hom_comp_pieceIso_hom J F A.exterior_isExteriorAlgebra

/-- **`⋀¹ F ≅ F`**, with the degree-one piece spelled as the exterior power. -/
noncomputable def exteriorPowerOneIso : A.exteriorPower 1 ≅ F :=
  A.exteriorGeneratorIso.symm

end TensorExteriorSymmetricAlgebras

end SheafOfModules
