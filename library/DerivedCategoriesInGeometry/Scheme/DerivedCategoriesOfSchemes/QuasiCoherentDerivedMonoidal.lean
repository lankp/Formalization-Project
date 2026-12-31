/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/DerivedTilde/QuasiCoherentDerivedMonoidal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import SchemeTheory.Descent.FpqcHomSheafRefinement
public import SchemeTheory.Descent.QuasiCoherent.TopologyComparison
public import SchemeTheory.EtaleCohomology.Topologies.Fpqc.FinerTopologies
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStructureSheaf
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedTensor
public import SchemeTheory.PropertiesOfSchemes.DerivedMonoidal

/-!
# The monoidal category `D_QCoh(𝒪_X)`

For a scheme `X`, the complexes with quasi-coherent cohomology form a monoidal subcategory
`D_QCoh(𝒪_X)` of `D(𝒪_X)` with the derived tensor product.  The tensor product and the unit are
`quasiCoherentDerivedTensor X` and the structure sheaf, by definition.

## Main definitions

* `DCAG.Duality.quasiCoherentDerivedMonoidal`: the monoidal structure.

## Main results

* `DCAG.Duality.quasiCoherent_isMonoidal`: `D_QCoh(𝒪_X)` contains the unit and is closed under
  tensor products, [Stacks, Tag 08DX], part (1).

## References

* [Stacks Project, Tag 08DX](https://stacks.math.columbia.edu/tag/08DX)
-/

-- The locally small derived categories, which are not global instances.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory

universe u

namespace DCAG.Duality

variable (X : Scheme.{u})

/-- The complexes with quasi-coherent cohomology contain `𝒪_X` and are closed under the derived
tensor product ([Stacks, Tag 08DX], part (1)). -/
theorem quasiCoherent_isMonoidal :
    @ObjectProperty.IsMonoidal _ _ (Scheme.Modules.canonicalDerivedMonoidal X)
      (DerivedCategoryB.derivedCategoryB (A := X.Modules)
        (SheafOfModules.isQuasicoherent X.ringCatSheaf)) :=
  let := Scheme.Modules.canonicalDerivedMonoidal X
  { prop_unit := (DerivedPushforward.derivedStructureSheaf X).property
    prop_tensor := fun K L hK hL ↦ isQuasicoherent_homology_derivedTensor X ⟨K, hK⟩ ⟨L, hL⟩ }

/-- The tensor product of `D_QCoh(𝒪_X)` with a morphism in the second variable is that of `D(𝒪_X)`.
-/
lemma quasiCoherentDerivedTensor_obj_map_hom (K : quasiCoherentDerivedCategory X)
    {L L' : quasiCoherentDerivedCategory X} (g : L ⟶ L') :
    (((quasiCoherentDerivedTensor X).obj K).map g).hom =
      ((derivedTensor X).obj K.obj).map g.hom := by
  have h : (((quasiCoherentDerivedTensor X).obj K).map g).hom =
      ((derivedTensor X).map (𝟙 K.obj)).app L.obj ≫ ((derivedTensor X).obj K.obj).map g.hom :=
    rfl
  rw [h, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]

/-- The tensor product of `D_QCoh(𝒪_X)` with a morphism in the first variable is that of `D(𝒪_X)`.
-/
lemma quasiCoherentDerivedTensor_map_app_hom {K K' : quasiCoherentDerivedCategory X} (f : K ⟶ K')
    (L : quasiCoherentDerivedCategory X) :
    (((quasiCoherentDerivedTensor X).map f).app L).hom =
      ((derivedTensor X).map f.hom).app L.obj := by
  have h : (((quasiCoherentDerivedTensor X).map f).app L).hom =
      ((derivedTensor X).map f.hom).app L.obj ≫ ((derivedTensor X).obj K'.obj).map (𝟙 L.obj) :=
    rfl
  rw [h, CategoryTheory.Functor.map_id, Category.comp_id]

/-- The tensor product of the monoidal subcategory `D_QCoh(𝒪_X)` of `D(𝒪_X)` is
`quasiCoherentDerivedTensor X`. -/
def quasiCoherentCurriedTensorIso :
    letI := Scheme.Modules.canonicalDerivedMonoidal X
    letI := quasiCoherent_isMonoidal X
    curriedTensor (quasiCoherentDerivedCategory X) ≅ quasiCoherentDerivedTensor X :=
  letI := Scheme.Modules.canonicalDerivedMonoidal X
  letI := quasiCoherent_isMonoidal X
  NatIso.ofComponents
    (fun K ↦ NatIso.ofComponents (fun L ↦ Iso.refl _) (fun {L L'} g ↦ by
      ext
      exact ((Category.comp_id _).trans (quasiCoherentDerivedTensor_obj_map_hom X K g).symm).trans
        (Category.id_comp _).symm))
    (fun {K K'} f ↦ by
      ext L
      exact ((Category.comp_id _).trans (quasiCoherentDerivedTensor_map_app_hom X f L).symm).trans
        (Category.id_comp _).symm)

/-- The monoidal category `D_QCoh(𝒪_X)`, with tensor product `quasiCoherentDerivedTensor X` and the
structure sheaf as unit. -/
@[instance_reducible]
def quasiCoherentDerivedMonoidal : MonoidalCategory (quasiCoherentDerivedCategory X) :=
  letI := Scheme.Modules.canonicalDerivedMonoidal X
  letI := quasiCoherent_isMonoidal X
  @MonoidalCategory.reseat _ _ (ObjectProperty.fullMonoidalSubcategory _) _ _
    (quasiCoherentCurriedTensorIso X) (Iso.refl (DerivedPushforward.derivedStructureSheaf X))

end DCAG.Duality
