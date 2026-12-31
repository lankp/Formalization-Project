/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/StalkTotalComplex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.TotalComplexTransport
public import Preliminaries.SheavesOfModules.StalkAcyclic
public import Preliminaries.SheavesOfModules.StalkCokernel

/-!
# The stalk of a total complex

## Main definitions

* `AlgebraicGeometry.SheafOfModules.stalkTotalComplexIso`: Let the bifunctor `F` on sheaves of
  modules correspond to the bifunctor `F'` on stalks. Then the stalk of the total complex of `F K L`
  is the total complex of `F'` on the stalks of `K` and `L`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

noncomputable section

namespace AlgebraicGeometry.SheafOfModules

variable {X : TopCat.{u}}
  (𝒪 : CategoryTheory.Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (x : X)

/-- The stalk preserves the direct sums that form the total complex of a double complex. -/
lemma stalkFunctor_preservesAntidiagonalCoproducts (n : ℤ) :
    PreservesColimitsOfShape
      (Discrete ↥(ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ) ⁻¹' {n}))
      (stalkFunctor 𝒪 x) :=
  let := stalkFunctor_preservesSmallestColimits 𝒪 x
  inferInstance

/-- Let the bifunctor `F` on sheaves of modules correspond to the bifunctor `F'` on stalks.  Then
the stalk of the total complex of `F K L` is the total complex of `F'` on the stalks of `K` and `L`.
-/
noncomputable def stalkTotalComplexIso
    (F : _root_.SheafOfModules.{u} 𝒪 ⥤ _root_.SheafOfModules.{u} 𝒪 ⥤ _root_.SheafOfModules.{u} 𝒪)
    (F' : ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u}) (X := X) 𝒪.obj x) ⥤
      ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u}) (X := X) 𝒪.obj x) ⥤
      ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u}) (X := X) 𝒪.obj x))
    [F.PreservesZeroMorphisms] [∀ M, (F.obj M).PreservesZeroMorphisms]
    [F'.PreservesZeroMorphisms] [∀ M, (F'.obj M).PreservesZeroMorphisms]
    (ε : ∀ (M N : _root_.SheafOfModules.{u} 𝒪),
      (stalkFunctor 𝒪 x).obj ((F.obj M).obj N) ≅
        (F'.obj ((stalkFunctor 𝒪 x).obj M)).obj ((stalkFunctor 𝒪 x).obj N))
    (hε₁ : ∀ {M M' : _root_.SheafOfModules.{u} 𝒪} (f : M ⟶ M') (N : _root_.SheafOfModules.{u} 𝒪),
      (stalkFunctor 𝒪 x).map ((F.map f).app N) ≫ (ε M' N).hom =
        (ε M N).hom ≫ (F'.map ((stalkFunctor 𝒪 x).map f)).app ((stalkFunctor 𝒪 x).obj N))
    (hε₂ : ∀ (M : _root_.SheafOfModules.{u} 𝒪) {N N' : _root_.SheafOfModules.{u} 𝒪} (g : N ⟶ N'),
      (stalkFunctor 𝒪 x).map ((F.obj M).map g) ≫ (ε M N').hom =
        (ε M N).hom ≫ (F'.obj ((stalkFunctor 𝒪 x).obj M)).map ((stalkFunctor 𝒪 x).map g))
    (K L : CochainComplex (_root_.SheafOfModules.{u} 𝒪) ℤ)
    [HomologicalComplex.HasMapBifunctor K L F (ComplexShape.up ℤ)]
    [HomologicalComplex.HasMapBifunctor
      (((stalkFunctor 𝒪 x).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
      (((stalkFunctor 𝒪 x).mapHomologicalComplex (ComplexShape.up ℤ)).obj L) F'
      (ComplexShape.up ℤ)]
    [HomologicalComplex₂.HasTotal (HomologicalComplex₂.mapBicomplex (stalkFunctor 𝒪 x)
      (((F.mapBifunctorHomologicalComplex (ComplexShape.up ℤ)
        (ComplexShape.up ℤ)).obj K).obj L)) (ComplexShape.up ℤ)] :
    ((stalkFunctor 𝒪 x).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (HomologicalComplex.mapBifunctor K L F (ComplexShape.up ℤ)) ≅
      HomologicalComplex.mapBifunctor
        (((stalkFunctor 𝒪 x).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
        (((stalkFunctor 𝒪 x).mapHomologicalComplex (ComplexShape.up ℤ)).obj L) F'
        (ComplexShape.up ℤ) :=
  letI := fun n : ℤ ↦ stalkFunctor_preservesAntidiagonalCoproducts 𝒪 x n
  CategoryTheory.Functor.mapBifunctorTotalIso F F' (stalkFunctor 𝒪 x) (stalkFunctor 𝒪 x)
    (stalkFunctor 𝒪 x) ε (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
    hε₁ hε₂ K L

end AlgebraicGeometry.SheafOfModules

end

end
