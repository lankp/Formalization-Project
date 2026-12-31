/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistTensor/MultiplicationAssociativity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.LeftDualSheaf
public import Preliminaries.ModulesOnSites.Sheaf.TensorExactness
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafWorldBridge
public import SchemeTheory.ConstructionsOfSchemes.TwistTensor.Basic
public import SchemeTheory.Descent.FpqcQuasiFinite
public import SchemeTheory.Descent.SchemeProperty.FpqcLocal
public import SchemeTheory.Descent.SurjectiveEtaleDescent
public import SchemeTheory.EtaleCohomology.Topologies.SmallEtaleGlobalFunctions
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.ChosenEtaleSite
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite

/-!
# The multiplication of the twists on `Proj S` is associative

Let `S` be a graded ring and `X = Proj S`.  The multiplication maps `𝒪(a) ⊗ 𝒪(b) ⟶ 𝒪(a + b)`
are given on local sections by the product of the values at each point.  This product is
associative.

## Main definitions

* `DCAG.AlgebraicGeometry.TwistTensor.projStructureRing`: the structure sheaf of `Proj S`, as a
  sheaf of rings.
* `DCAG.AlgebraicGeometry.TwistTensor.monoidalCategoryProj`: the monoidal category of sheaves of
  modules over it.
* `DCAG.AlgebraicGeometry.TwistTensor.twist`, `DCAG.AlgebraicGeometry.TwistTensor.twistMul`: the
  twists and their multiplication, in this category.
* `DCAG.AlgebraicGeometry.TwistTensor.mulSection`: the product of a section of `𝒪(a)` and a section
  of `𝒪(b)`.

## Main results

* `DCAG.AlgebraicGeometry.TwistTensor.mulSection_apply`: the values of the product.
* `DCAG.AlgebraicGeometry.TwistTensor.mulSection_assoc`: the product is associative.

## Implementation notes

`projStructureRing` is a definition and not an abbreviation, so that instance search finds
`monoidalCategoryProj`.  Its tensor product is by definition the source of
`DCAG.AlgebraicGeometry.ProjInvertibleLocus.twistMultiplicationMap`.

## References

* [Stacks Project, Tag 01MO](https://stacks.math.columbia.edu/tag/01MO)
* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [Stacks Project, Tag 01MU](https://stacks.math.columbia.edu/tag/01MU)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory TopologicalSpace Opposite
open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open PresheafOfModules
open DCAG.AlgebraicGeometry.ProjInvertibleLocus
open scoped TensorProduct

namespace DCAG.AlgebraicGeometry.TwistTensor

universe u w

variable {S : Type u} {σ : Type w} [CommRing S] [SetLike σ S] [AddSubgroupClass σ S]
  (𝒮 : ℕ → σ) [GradedRing 𝒮]

attribute [local instance_reducible] ProjectiveSpectrum.top

/-- The topology of open covers on the opens of `Proj S`. -/
abbrev projSite : GrothendieckTopology (Opens (ProjectiveSpectrum.top 𝒮)) :=
  Opens.grothendieckTopology (ProjectiveSpectrum.top 𝒮)

/-- The structure sheaf of `Proj S`, as a sheaf of not necessarily commutative rings. -/
def projStructureRing : Sheaf (projSite 𝒮) RingCat.{u} :=
  CategoryTheory.Sheaf.toRingCat (projSite 𝒮) (ProjectiveSpectrum.Proj.structureSheaf 𝒮)

/-- The presheaf of rings underlying the structure sheaf of `Proj S` is a sheaf. -/
theorem isSheaf_structureRingPresheaf :
    Presheaf.IsSheaf (projSite 𝒮)
      (ringPresheaf
        (ProjectiveSpectrum.Proj.structureSheaf 𝒮).obj) :=
  (CategoryTheory.Sheaf.toRingCat (projSite 𝒮)
    (ProjectiveSpectrum.Proj.structureSheaf 𝒮)).property

/-- The monoidal category of sheaves of modules on `Proj S` ([Stacks, Tag 01CA]). -/
@[instance_reducible]
def monoidalCategoryProj : MonoidalCategory (SheafOfModules.{u} (projStructureRing 𝒮)) :=
  DCAG.TensorSheafWorld.monoidalCategory (ProjectiveSpectrum.Proj.structureSheaf 𝒮)

attribute [local instance] monoidalCategoryProj

/-- The twist `𝒪(a)` on `Proj S`, as a sheaf of modules over `projStructureRing`. -/
@[ega "II 2.5.10"]
def twist (a : ℤ) : SheafOfModules.{u} (projStructureRing 𝒮) := twistingSheaf 𝒮 a

/-- The tensor product `𝒪(a) ⊗ 𝒪(b)`, as a value of `DCAG.SheafOfModules.Tensor.sheafTensor`. -/
abbrev twistTensorObj (a b : ℤ) : SheafOfModules.{u} (projStructureRing 𝒮) :=
  ((DCAG.SheafOfModules.Tensor.sheafTensor (ProjectiveSpectrum.Proj.structureSheaf 𝒮)).obj
    (twist 𝒮 a)).obj (twist 𝒮 b)

/-- The multiplication map `𝒪(a) ⊗ 𝒪(b) ⟶ 𝒪(a + b)`, as a morphism out of `twistTensorObj`. -/
def twistMul (a b : ℤ) : twistTensorObj 𝒮 a b ⟶ twist 𝒮 (a + b) :=
  twistMultiplicationMap 𝒮 a b

/-- Two sections of a twist are equal if their values at all points are. -/
theorem twist_section_ext {d : ℤ} (U : (Opens (ProjectiveSpectrum.top 𝒮))ᵒᵖ)
    (s t : (twist 𝒮 d).val.obj U) (h : ∀ x : U.unop, s.1 x = t.1 x) : s = t :=
  Subtype.ext (funext h)

/-- The isomorphism `𝒪(d) ≅ 𝒪(d')` for `d = d'` does not change the values of a section. -/
theorem eqToHom_twist_val_app_apply {d d' : ℤ} (h : d = d')
    (U : (Opens (ProjectiveSpectrum.top 𝒮))ᵒᵖ) (s : (twist 𝒮 d).val.obj U) (x : U.unop) :
    ((eqToHom (congrArg (twist 𝒮) h)).val.app U s).1 x = s.1 x := by
  subst h
  rfl

/-- The value of a composite of morphisms of sheaves of modules on a section. -/
theorem comp_val_app_apply {A B C : SheafOfModules.{u} (projStructureRing 𝒮)} (f : A ⟶ B)
    (g : B ⟶ C) (U : (Opens (ProjectiveSpectrum.top 𝒮))ᵒᵖ) (s : A.val.obj U) :
    (f ≫ g).val.app U s = g.val.app U (f.val.app U s) := rfl

/-- The product of a section of `𝒪(a)` and a section of `𝒪(b)`: the image of their pure tensor in
`𝒪(a + b)`. -/
def mulSection (a b : ℤ) (U : (Opens (ProjectiveSpectrum.top 𝒮))ᵒᵖ)
    (s : (twist 𝒮 a).val.obj U) (t : (twist 𝒮 b).val.obj U) : (twist 𝒮 (a + b)).val.obj U :=
  (twistMul 𝒮 a b).val.app U
    ((tensorSheafUnit (twist 𝒮 a) (twist 𝒮 b)).app U (s ⊗ₜ t))

/-- The value of the product of two sections at a point is the product of their values. -/
theorem mulSection_apply (a b : ℤ) (U : (Opens (ProjectiveSpectrum.top 𝒮))ᵒᵖ)
    (s : (twist 𝒮 a).val.obj U) (t : (twist 𝒮 b).val.obj U) (x : U.unop) :
    (mulSection 𝒮 a b U s t).1 x = s.1 x * t.1 x :=
  twistMultiplicationMap_tmul 𝒮 a b U.unop s t x

/-- The product of sections of twists is associative, up to the isomorphism
`𝒪(a + (b + c)) ≅ 𝒪(a + b + c)`. -/
theorem mulSection_assoc (a b c : ℤ) (U : (Opens (ProjectiveSpectrum.top 𝒮))ᵒᵖ)
    (p : (twist 𝒮 a).val.obj U) (q : (twist 𝒮 b).val.obj U)
    (r : (twist 𝒮 c).val.obj U) :
    mulSection 𝒮 (a + b) c U (mulSection 𝒮 a b U p q) r =
      (eqToHom (congrArg (twist 𝒮) (add_assoc a b c).symm)).val.app U
        (mulSection 𝒮 a (b + c) U p (mulSection 𝒮 b c U q r)) := by
  refine twist_section_ext 𝒮 U _ _ fun x ↦ ?_
  refine Eq.trans ?_ (eqToHom_twist_val_app_apply 𝒮 (add_assoc a b c).symm U _ x).symm
  simp only [mulSection_apply]
  exact mul_assoc _ _ _

end DCAG.AlgebraicGeometry.TwistTensor
