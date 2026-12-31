/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InvertibleDerivedAssocTot.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.InvertibleDerived.Associated
public import Preliminaries.MoreOnAlgebra.TotalComplexTransport
public import Preliminaries.SheavesOfModules.AssociatedSheaf.Tensor
import Preliminaries.SheavesOfModules.AssociatedSheaf.TensorNaturality

/-!
# The associated sheaf functor and total tensor complexes

Let $(Y, \mathcal O_Y)$ be a ringed space and $R = \Gamma(Y, \mathcal O_Y)$.  The functor $\mathcal
F$ from $R$-modules to $\mathcal O_Y$-modules satisfies The functor $\mathcal F$ commutes with total
tensor products: $\mathcal F(\mathrm{Tot}(P \otimes_R P'))$ is isomorphic to $\mathrm{Tot}(\mathcal
F(P) \otimes \mathcal F(P'))$.

## Main definitions

* `DCAG.Cohomology.InvertibleDerived.assocTotIso`: this isomorphism.

## References

* [Stacks Project, Tag 01BH](https://stacks.math.columbia.edu/tag/01BH)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open Opposite TopologicalSpace DCAG.SheafOfModules.DerivedMonoidal DCAG.AssociatedSheaf

universe u

namespace DCAG.Cohomology.InvertibleDerived

variable (Y : RingedSpace.{u, u})

/-- $\mathcal F(M \otimes_R N) \cong \mathcal F(M) \otimes \mathcal F(N)$, for `sheafTensor`. -/
def assocTensorSheafTensorIso (M N : ModuleCat.{u} (GlobalRing Y)) :
    (assocF Y).obj (M ⊗ N) ≅
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
          ⟨(Y).presheaf, (Y).IsSheaf⟩).obj ((assocF Y).obj M)).obj
        ((assocF Y).obj N) :=
  associatedSheafTensorIso Y (RingHom.id (GlobalRing Y)) M N

/-- $\mathcal F(M \otimes_R N) \cong \mathcal F(M) \otimes \mathcal F(N)$ is natural in $M$. -/
theorem associatedSheafTensorIso_naturality_left {M M' : ModuleCat.{u} (GlobalRing Y)}
    (f : M ⟶ M') (N : ModuleCat.{u} (GlobalRing Y)) :
    (associatedSheafFunctor.{u, u} Y (RingHom.id (GlobalRing Y))).map (f ▷ N) ≫
        (associatedSheafTensorIso Y (RingHom.id (GlobalRing Y)) M' N).hom =
      (associatedSheafTensorIso Y (RingHom.id (GlobalRing Y)) M N).hom ≫
        ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} ⟨(Y).presheaf, (Y).IsSheaf⟩).map
            ((associatedSheafFunctor.{u, u} Y (RingHom.id (GlobalRing Y))).map f)).app
          ((associatedSheafFunctor.{u, u} Y (RingHom.id (GlobalRing Y))).obj N) :=
  assocTensorIso_naturality_left Y (RingHom.id (GlobalRing Y)) f N

/-- $\mathcal F(M \otimes_R N) \cong \mathcal F(M) \otimes \mathcal F(N)$ is natural in $N$. -/
theorem associatedSheafTensorIso_naturality_right (M : ModuleCat.{u} (GlobalRing Y))
    {N N' : ModuleCat.{u} (GlobalRing Y)} (g : N ⟶ N') :
    (associatedSheafFunctor.{u, u} Y (RingHom.id (GlobalRing Y))).map (M ◁ g) ≫
        (associatedSheafTensorIso Y (RingHom.id (GlobalRing Y)) M N').hom =
      (associatedSheafTensorIso Y (RingHom.id (GlobalRing Y)) M N).hom ≫
        ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} ⟨(Y).presheaf, (Y).IsSheaf⟩).obj
            ((associatedSheafFunctor.{u, u} Y (RingHom.id (GlobalRing Y))).obj M)).map
          ((associatedSheafFunctor.{u, u} Y (RingHom.id (GlobalRing Y))).map g) :=
  assocTensorIso_naturality_right Y (RingHom.id (GlobalRing Y)) M g

/-- The functor $\mathcal F$, with values in modules over `Tensor.ringSheaf`. -/
def assocR : ModuleCat.{u} (GlobalRing Y) ⥤
    SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Y.sheaf) :=
  assocF Y

/-- $\mathcal F$ is additive. -/
instance assocR_additive : (assocR Y).Additive :=
  ⟨fun {_ _ f g} ↦ (assocF Y).map_add (f := f) (g := g)⟩

/-- $\mathcal F$ preserves colimits. -/
instance assocR_preservesColimits : PreservesColimitsOfSize.{0, 0} (assocR Y) :=
  (assocAdj Y).leftAdjoint_preservesColimits

/-- The tensor product of $\mathcal O_Y$-modules preserves zero morphisms in the first variable. -/
instance sheafTensor_preservesZeroMorphisms :
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨(Y).presheaf, (Y).IsSheaf⟩).PreservesZeroMorphisms :=
  @Functor.preservesZeroMorphisms_of_additive _ _ _ _ _ _ _
    (DCAG.SheafOfModules.Tensor.sheafTensor_additive
      (J := Opens.grothendieckTopology Y.carrier) Y.sheaf)

/-- The tensor product of $\mathcal O_Y$-modules preserves zero morphisms in the second variable. -/
instance sheafTensor_obj_preservesZeroMorphisms
    (A : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Y.sheaf)) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨(Y).presheaf, (Y).IsSheaf⟩).obj A).PreservesZeroMorphisms :=
  @Functor.preservesZeroMorphisms_of_additive _ _ _ _ _ _
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf).obj A)
    (DCAG.SheafOfModules.Tensor.sheafTensor_obj_additive
      (J := Opens.grothendieckTopology Y.carrier) Y.sheaf A)

/-- The functor $\mathcal F$ commutes with total tensor products:
$\mathcal F(\mathrm{Tot}(P \otimes_R P'))$ is isomorphic to
$\mathrm{Tot}(\mathcal F(P) \otimes \mathcal F(P'))$. -/
def assocTotIso (P P' : CochainComplex (ModuleCat.{u} (GlobalRing Y)) ℤ) :
    letI : (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        Y.sheaf).PreservesZeroMorphisms :=
      sheafTensor_preservesZeroMorphisms Y
    letI : ∀ A : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Y.sheaf),
        ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf).obj
          A).PreservesZeroMorphisms :=
      fun A ↦ sheafTensor_obj_preservesZeroMorphisms Y A
    ((assocR Y).mapHomologicalComplex (ComplexShape.up ℤ)).obj (P ⊗ P') ≅
      HomologicalComplex.mapBifunctor
        (((assocR Y).mapHomologicalComplex (ComplexShape.up ℤ)).obj P)
        (((assocR Y).mapHomologicalComplex (ComplexShape.up ℤ)).obj P')
        (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf) (ComplexShape.up ℤ) :=
  letI : (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      Y.sheaf).PreservesZeroMorphisms :=
    sheafTensor_preservesZeroMorphisms Y
  letI : ∀ A : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Y.sheaf),
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf).obj
        A).PreservesZeroMorphisms :=
    fun A ↦ sheafTensor_obj_preservesZeroMorphisms Y A
  Functor.mapBifunctorTotalIso (curriedTensor _)
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)
    (assocR Y) (assocR Y) (assocR Y) (associatedSheafTensorIso Y (RingHom.id (GlobalRing Y)))
    (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
    (fun f b ↦ associatedSheafTensorIso_naturality_left Y f b)
    (fun a _ _ g ↦ associatedSheafTensorIso_naturality_right Y a g) P P'

end DCAG.Cohomology.InvertibleDerived

end
