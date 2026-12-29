/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InvertibleDerivedAssocTot.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Preliminaries.SheavesOfModules.AssociatedSheaf.TensorNaturality
public import Preliminaries.CohomologyOfSheaves.InvertibleDerivedAssociated
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalSheafTensor
public import Preliminaries.MoreOnAlgebra.TotalComplexTransport

/-!
# Construction (3) of Stacks 01BH and the total tensor complex

For bounded complexes `P`, `P'` of modules over `R = Γ(Y, 𝒪_Y)`, the associated complexes of
sheaves satisfy `ℱ(Tot(P ⊗_R P')) ≅ Tot(ℱP ⊗_{𝒪_Y} ℱP')`.

## References

* [Stacks Project, Tag 01BH](https://stacks.math.columbia.edu/tag/01BH)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open Opposite TopologicalSpace DCAG.SheafOfModules.DerivedMonoidal DCAG.AssociatedSheaf

universe u

namespace DCAG.Cohomology.InvertibleDerived

variable (Y : RingedSpace.{u, u})

/-- **Construction (3) carries the tensor product to the sheaf tensor bifunctor.**

This is `DCAG.AssociatedSheaf.associatedSheafTensorIso` over the global sections of `𝒪_Y`,
seated at the sheaf tensor bifunctor of `Y.sheaf`. -/
public def assocTensorSheafTensorIso (M N : ModuleCat.{u} (GlobalRing Y)) :
    (assocF Y).obj (M ⊗ N) ≅
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
          ⟨(Y).presheaf, (Y).IsSheaf⟩).obj ((assocF Y).obj M)).obj
        ((assocF Y).obj N) :=
  associatedSheafTensorIso Y (RingHom.id (GlobalRing Y)) M N

/-- Naturality of `DCAG.AssociatedSheaf.associatedSheafTensorIso` in its first variable, over
the global sections of `𝒪_Y`, with the sheaf tensor bifunctor on the right. This is the
square `Functor.mapBifunctorTotalIso` asks for. -/
public theorem associatedSheafTensorIso_naturality_left {M M' : ModuleCat.{u} (GlobalRing Y)}
    (f : M ⟶ M') (N : ModuleCat.{u} (GlobalRing Y)) :
    (associatedSheafFunctor.{u, u} Y (RingHom.id (GlobalRing Y))).map (f ▷ N) ≫
        (associatedSheafTensorIso Y (RingHom.id (GlobalRing Y)) M' N).hom =
      (associatedSheafTensorIso Y (RingHom.id (GlobalRing Y)) M N).hom ≫
        ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} ⟨(Y).presheaf, (Y).IsSheaf⟩).map
            ((associatedSheafFunctor.{u, u} Y (RingHom.id (GlobalRing Y))).map f)).app
          ((associatedSheafFunctor.{u, u} Y (RingHom.id (GlobalRing Y))).obj N) :=
  assocTensorIso_naturality_left Y (RingHom.id (GlobalRing Y)) f N

/-- Naturality of `DCAG.AssociatedSheaf.associatedSheafTensorIso` in its second variable, over
the global sections of `𝒪_Y`, with the sheaf tensor bifunctor on the right. -/
public theorem associatedSheafTensorIso_naturality_right (M : ModuleCat.{u} (GlobalRing Y))
    {N N' : ModuleCat.{u} (GlobalRing Y)} (g : N ⟶ N') :
    (associatedSheafFunctor.{u, u} Y (RingHom.id (GlobalRing Y))).map (M ◁ g) ≫
        (associatedSheafTensorIso Y (RingHom.id (GlobalRing Y)) M N').hom =
      (associatedSheafTensorIso Y (RingHom.id (GlobalRing Y)) M N).hom ≫
        ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} ⟨(Y).presheaf, (Y).IsSheaf⟩).obj
            ((associatedSheafFunctor.{u, u} Y (RingHom.id (GlobalRing Y))).obj M)).map
          ((associatedSheafFunctor.{u, u} Y (RingHom.id (GlobalRing Y))).map g) :=
  assocTensorIso_naturality_right Y (RingHom.id (GlobalRing Y)) M g

/-- Construction (3) of Stacks 01BH, with values in sheaves of modules over the ring sheaf. -/
public def assocR : ModuleCat.{u} (GlobalRing Y) ⥤
    SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Y.sheaf) :=
  assocF Y

/-- Construction (3) is an additive functor. -/
public instance assocR_additive : (assocR Y).Additive :=
  ⟨fun {_ _ f g} => (assocF Y).map_add (f := f) (g := g)⟩

/-- Construction (3) preserves colimits, being a left adjoint. -/
public instance assocR_preservesColimits : PreservesColimitsOfSize.{0, 0} (assocR Y) :=
  (assocAdj Y).leftAdjoint_preservesColimits

/-- The sheaf tensor bifunctor preserves zero morphisms, being additive. -/
public instance sheafTensor_preservesZeroMorphisms :
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨(Y).presheaf, (Y).IsSheaf⟩).PreservesZeroMorphisms :=
  @Functor.preservesZeroMorphisms_of_additive _ _ _ _ _ _ _
    (DCAG.SheafOfModules.Tensor.sheafTensor_additive
      (J := Opens.grothendieckTopology Y.carrier) Y.sheaf)

/-- Tensoring with a fixed sheaf of modules preserves zero morphisms, being additive. -/
public instance sheafTensor_obj_preservesZeroMorphisms
    (A : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Y.sheaf)) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨(Y).presheaf, (Y).IsSheaf⟩).obj A).PreservesZeroMorphisms :=
  @Functor.preservesZeroMorphisms_of_additive _ _ _ _ _ _
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf).obj A)
    (DCAG.SheafOfModules.Tensor.sheafTensor_obj_additive
      (J := Opens.grothendieckTopology Y.carrier) Y.sheaf A)

/-- **Construction (3) carries the total tensor complex to the total tensor complex.** -/
public def assocTotIso (P P' : CochainComplex (ModuleCat.{u} (GlobalRing Y)) ℤ) :
    letI : (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        Y.sheaf).PreservesZeroMorphisms :=
      sheafTensor_preservesZeroMorphisms Y
    letI : ∀ A : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Y.sheaf),
        ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf).obj
          A).PreservesZeroMorphisms :=
      fun A => sheafTensor_obj_preservesZeroMorphisms Y A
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
    fun A => sheafTensor_obj_preservesZeroMorphisms Y A
  Functor.mapBifunctorTotalIso (curriedTensor _)
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)
    (assocR Y) (assocR Y) (assocR Y) (associatedSheafTensorIso Y (RingHom.id (GlobalRing Y)))
    (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
    (fun f b => associatedSheafTensorIso_naturality_left Y f b)
    (fun a _ _ g => associatedSheafTensorIso_naturality_right Y a g) P P'

end DCAG.Cohomology.InvertibleDerived

end
