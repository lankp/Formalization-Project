/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/StalkAcyclic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Exactness
public import Preliminaries.SheavesOfModules.StalkExactness

/-!
# Exactness and quasi-isomorphisms on stalks

## Main results

* `AlgebraicGeometry.SheafOfModules.stalkFunctor_comp_forget₂`: the stalk of a sheaf of modules, as
  a group, is that of its sheaf of groups.
* `AlgebraicGeometry.SheafOfModules.exactAt_iff_forall_stalk_exactAt`: a complex of sheaves of
  modules is exact in degree `i` if and only if its stalks are.
* `AlgebraicGeometry.SheafOfModules.acyclic_iff_forall_stalk_acyclic`: a complex of sheaves of
  modules is acyclic if and only if its stalks are.
* `AlgebraicGeometry.SheafOfModules.isIso_iff_forall_isIso_stalkFunctor_map`: a morphism of sheaves
  of modules is an isomorphism if and only if it is so on stalks.
* `AlgebraicGeometry.SheafOfModules.isIso_homologyMap_iff_forall_stalk`: a morphism of complexes is
  an isomorphism on homology in degree `i` if and only if it is so on stalks.
* `AlgebraicGeometry.SheafOfModules.quasiIsoAt_iff_forall_stalk_quasiIsoAt`: a morphism of complexes
  is a quasi-isomorphism in degree `i` if and only if it is so on stalks.
* `AlgebraicGeometry.SheafOfModules.quasiIso_iff_forall_stalk_quasiIso`: a morphism of complexes is
  a quasi-isomorphism if and only if it is so on stalks.
* `AlgebraicGeometry.SheafOfModules.quasiIso_of_forall_stalk_quasiIso`: a morphism of complexes that
  is a quasi-isomorphism on stalks is a quasi-isomorphism.

## References

* [Stacks Project, Tag 01AG](https://stacks.math.columbia.edu/tag/01AG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

noncomputable section

namespace AlgebraicGeometry.SheafOfModules

variable {X : TopCat.{u}}
  (𝒪 : CategoryTheory.Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (x : X)

/-- The stalk of sheaves of modules is an additive functor. -/
instance stalkFunctor_additive : (stalkFunctor 𝒪 x).Additive :=
  haveI := preservesBinaryBiproducts_of_preservesBinaryCoproducts (stalkFunctor 𝒪 x)
  Functor.additive_of_preservesBinaryBiproducts _

/-- The stalk of a sheaf of modules, as a group, is that of its sheaf of groups. -/
theorem stalkFunctor_comp_forget₂ :
    stalkFunctor 𝒪 x ⋙
        forget₂ (ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u}) (X := X) 𝒪.obj x))
          AddCommGrpCat.{u} =
      stalkAddCommGroupFunctor 𝒪 x :=
  rfl

/-- Exactness of a stalk complex in one degree is the same for modules and for groups. -/
theorem exact_stalk_sc_iff_stalkShortComplex_exact
    (K : CochainComplex (_root_.SheafOfModules.{u} 𝒪) ℤ) (i : ℤ) :
    ((((stalkFunctor 𝒪 x).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).sc i).Exact ↔
      (stalkShortComplex 𝒪 (K.sc i) x).Exact :=
  (((K.sc i).map (stalkFunctor 𝒪 x)).exact_map_iff_of_faithful
    (forget₂ (ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u}) (X := X) 𝒪.obj x))
      AddCommGrpCat.{u})).symm

/-- A complex of sheaves of modules is exact in degree `i` if and only if its stalks are. -/
theorem exactAt_iff_forall_stalk_exactAt
    (K : CochainComplex (_root_.SheafOfModules.{u} 𝒪) ℤ) (i : ℤ) :
    K.ExactAt i ↔ ∀ x : X,
      (((stalkFunctor 𝒪 x).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).ExactAt i := by
  rw [HomologicalComplex.exactAt_iff, exact_iff_stalkShortComplex_exact]
  exact forall_congr' fun x ↦ (exact_stalk_sc_iff_stalkShortComplex_exact 𝒪 x K i).symm

/-- A complex of sheaves of modules is acyclic if and only if its stalks are. -/
theorem acyclic_iff_forall_stalk_acyclic (K : CochainComplex (_root_.SheafOfModules.{u} 𝒪) ℤ) :
    K.Acyclic ↔ ∀ x : X,
      (((stalkFunctor 𝒪 x).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).Acyclic := by
  constructor
  · intro h x i
    exact (exactAt_iff_forall_stalk_exactAt 𝒪 K i).1 (h i) x
  · intro h i
    exact (exactAt_iff_forall_stalk_exactAt 𝒪 K i).2 fun x ↦ h x i

/-- A morphism of sheaves of modules is an isomorphism if and only if it is so on stalks. -/
theorem isIso_iff_forall_isIso_stalkFunctor_map
    {M N : _root_.SheafOfModules.{u} 𝒪} (g : M ⟶ N) :
    IsIso g ↔ ∀ x : X, IsIso ((stalkFunctor 𝒪 x).map g) := by
  rw [isIso_iff_bijective_stalkMap]
  exact forall_congr' fun x ↦ (ConcreteCategory.isIso_iff_bijective _).symm

/-- A morphism of complexes is an isomorphism on homology in degree `i` if and only if it is so on
stalks. -/
theorem isIso_homologyMap_iff_forall_stalk
    {K L : CochainComplex (_root_.SheafOfModules.{u} 𝒪) ℤ} (f : K ⟶ L) (i : ℤ) :
    IsIso (HomologicalComplex.homologyMap f i) ↔ ∀ x : X,
      IsIso (HomologicalComplex.homologyMap
        (((stalkFunctor 𝒪 x).mapHomologicalComplex (ComplexShape.up ℤ)).map f) i) := by
  rw [isIso_iff_forall_isIso_stalkFunctor_map]
  exact forall_congr' fun x ↦ (NatIso.isIso_map_iff
    (ShortComplex.homologyFunctorIso (stalkFunctor 𝒪 x))
    ((HomologicalComplex.shortComplexFunctor _ (ComplexShape.up ℤ) i).map f)).symm

/-- A morphism of complexes is a quasi-isomorphism in degree `i` if and only if it is so on stalks.
-/
theorem quasiIsoAt_iff_forall_stalk_quasiIsoAt
    {K L : CochainComplex (_root_.SheafOfModules.{u} 𝒪) ℤ} (f : K ⟶ L) (i : ℤ) :
    QuasiIsoAt f i ↔ ∀ x : X,
      QuasiIsoAt (((stalkFunctor 𝒪 x).mapHomologicalComplex (ComplexShape.up ℤ)).map f) i := by
  rw [_root_.quasiIsoAt_iff_isIso_homologyMap, isIso_homologyMap_iff_forall_stalk]
  exact forall_congr' fun x ↦ (_root_.quasiIsoAt_iff_isIso_homologyMap _ i).symm

/-- A morphism of complexes is a quasi-isomorphism if and only if it is so on stalks. -/
theorem quasiIso_iff_forall_stalk_quasiIso
    {K L : CochainComplex (_root_.SheafOfModules.{u} 𝒪) ℤ} (f : K ⟶ L) :
    QuasiIso f ↔ ∀ x : X,
      QuasiIso (((stalkFunctor 𝒪 x).mapHomologicalComplex (ComplexShape.up ℤ)).map f) := by
  simp only [_root_.quasiIso_iff]
  exact ⟨fun h x i ↦ (quasiIsoAt_iff_forall_stalk_quasiIsoAt 𝒪 f i).1 (h i) x,
    fun h i ↦ (quasiIsoAt_iff_forall_stalk_quasiIsoAt 𝒪 f i).2 fun x ↦ h x i⟩

/-- A morphism of complexes that is a quasi-isomorphism on stalks is a quasi-isomorphism. -/
theorem quasiIso_of_forall_stalk_quasiIso
    {K L : CochainComplex (_root_.SheafOfModules.{u} 𝒪) ℤ} (f : K ⟶ L)
    (h : ∀ x : X,
      QuasiIso (((stalkFunctor 𝒪 x).mapHomologicalComplex (ComplexShape.up ℤ)).map f)) :
    QuasiIso f :=
  (quasiIso_iff_forall_stalk_quasiIso 𝒪 f).2 h

end AlgebraicGeometry.SheafOfModules

end

end
